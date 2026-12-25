#!/usr/bin/env python3
"""Builds chosen files with Loial and compares them with the ones that Lake has made.

    python3 scripts/compare_with_lake.py LIST --folder PROJECT [-j CORES] [--loial PROGRAM] [--passes fresh,replay]

LIST has one source file or module on each line; `#` starts a comment. A JSON file with an array of them works, too. Lake must have built the project, at
best without its artifact cache. Loial builds the files in the process that stays, as `loial build FILE` does: first with
searches, then from its recordings. Lake's files are put back in the end, also after an interrupted run.

The result is 0 only if Loial has built every file and each part has the same content. A part may name the folder of the
source, which can be another one if the project was copied after Lake had built it.
"""

import argparse
import collections
import hashlib
import json
import os
import pathlib
import re
import struct
import subprocess
import sys
import time

PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean")
CONSTRUCTORS = range(245)
ARRAY, SCALAR_ARRAY, STRING, NUMBER = 246, 248, 249, 250
WRAPPERS = {251: 16, 252: 24, 253: 16}


def digest(*pieces):
    result = hashlib.blake2b(digest_size=12)
    for piece in pieces:
        result.update(piece)
    return result.digest()


class Objects:
    """The objects of the parts of one module, by address, with a digest of the content of each."""

    def __init__(self, own_path):
        self.known = {}
        self.source = own_path.encode()
        self.own_path = re.compile(rb"/[^\0\n:\"]*?/" + re.escape(self.source))
        self.names_folder = False

    def digest_of(self, value):
        return b"scalar" + value.to_bytes(8, "little") if value & 1 else self.known[value][0]

    def text(self, raw):
        text = self.own_path.sub(lambda _: self.source, raw)
        self.names_folder = self.names_folder or text != raw
        return text

    def read(self, data):
        """Returns the address of the root. Objects come after those that they use."""
        if data[:5] != b"olean":
            raise ValueError("not a compiled Lean file")
        base, root = struct.unpack_from("<QQ", data, 80)
        place = 96
        while place < len(data):
            _, size, count, tag = struct.unpack_from("<iHBB", data, place)
            children, rest = (), b""
            if tag in CONSTRUCTORS:
                children = struct.unpack_from(f"<{count}Q", data, place + 8)
                rest = data[place + 8 + 8 * count : place + size]
            elif tag == ARRAY:
                length = struct.unpack_from("<Q", data, place + 8)[0]
                children, size = struct.unpack_from(f"<{length}Q", data, place + 24), 24 + 8 * length
            elif tag == SCALAR_ARRAY:
                length = struct.unpack_from("<Q", data, place + 8)[0]
                size = 24 + length * count
                rest = data[place + 24 : place + size]
            elif tag == STRING:
                length = struct.unpack_from("<Q", data, place + 8)[0]
                size, rest = 32 + length, self.text(data[place + 32 : place + 31 + length])
            elif tag == NUMBER:
                length = struct.unpack_from("<i", data, place + 12)[0]
                size = 24 + 8 * abs(length)
                rest = data[place + 12 : place + 16] + data[place + 24 : place + size]
            elif tag in WRAPPERS:
                children, size = struct.unpack_from("<Q", data, place + 8), WRAPPERS[tag]
            else:
                raise ValueError(f"unknown object {tag}")
            content = digest(bytes([tag]), len(children).to_bytes(8, "little"), *map(self.digest_of, children), rest)
            self.known[base + place] = (content, children, rest)
            place += (size + 7) & ~7
        return root

    def name(self, value):
        pieces = []
        while not value & 1:
            value, last = self.known[value][1]
            pieces.append(str(last >> 1) if last & 1 else self.known[last][2].decode())
        return ".".join(reversed(pieces))

    def fields(self, root):
        """The fields of the module's data, and the entries of each extension."""
        children = self.known[root][1]
        entries = {}
        for pair in self.known[children[-1]][1]:
            name, array = self.known[pair][1]
            entries[self.name(name)] = [self.digest_of(entry) for entry in self.known[array][1]]
        return [self.digest_of(child) for child in children[:-1]] + [self.known[root][2]], entries


# Lean writes some warnings more than once, and how often can change from one run of `lean` to the next.
WARNINGS = "Lean.Linter.lintLogExt"


def differences(theirs, ours, source):
    """What differs between two folders with the parts of one module: descriptions, and whether only the folder's name does."""
    names = [part for part in PARTS if (theirs / part).exists() or (ours / part).exists()]
    if missing := [part for part in names if not ((theirs / part).exists() and (ours / part).exists())]:
        return [f"{part}: only one of them has it" for part in missing], False
    contents = {part: ((theirs / part).read_bytes(), (ours / part).read_bytes()) for part in names}
    changed = [part for part in names if contents[part][0] != contents[part][1]]
    found = [part for part in changed if not part.startswith(".olean")]
    if not any(part.startswith(".olean") for part in changed):
        return found, False
    sides = [Objects(source), Objects(source)]
    repeated = False
    for part in [part for part in names if part.startswith(".olean")]:
        (fields, entries), (own_fields, own_entries) = (
            side.fields(side.read(data)) for side, data in zip(sides, contents[part], strict=True)
        )
        if fields != own_fields:
            found.append(f"{part}: constants or imports")
        if list(entries) != list(own_entries):
            found.append(f"{part}: extensions")
        for name in entries.keys() & own_entries.keys():
            if name == WARNINGS and set(entries[name]) == set(own_entries[name]):
                repeated = repeated or entries[name] != own_entries[name]
            elif entries[name] != own_entries[name]:
                same_set = sorted(entries[name]) == sorted(own_entries[name])
                found.append(f"{part}: {name}, {'other order' if same_set else 'other entries'}")
    if not found and repeated:
        return ["equal except for how often some warnings are written"], True
    if not found and not all(side.names_folder for side in sides):
        found.append("same content, but other bytes: " + ", ".join(changed))
    return found, not found


class Project:
    def __init__(self, folder, sources):
        self.folder = folder
        self.compiled = folder / ".lake/build/lib/lean"
        self.saved = folder / ".lake/build/compare-with-lake"
        self.sources = sources

    def files(self, source):
        stem = self.compiled / source.removesuffix(".lean")
        return [path for path in stem.parent.glob(stem.name + ".*") if path.name[len(stem.name) :].count(".") <= 3]

    def save(self):
        """Moves Lake's files away. Without its record, Loial builds a file again."""
        for source in self.sources:
            self.take_out(source, self.saved / source)

    def take_out(self, source, target):
        target.mkdir(parents=True)
        stem = pathlib.Path(source).stem
        for path in self.files(source):
            path.rename(target / path.name.removeprefix(stem))

    def remove(self):
        """Deletes what was built since `save`."""
        for source in self.sources:
            if (self.saved / source).is_dir():
                for path in self.files(source):
                    path.unlink()

    def put_back(self):
        for folder in [folder for folder in self.saved.rglob("*.lean") if folder.is_dir()]:
            source = str(folder.relative_to(self.saved))
            for path in self.files(source):
                path.unlink()
            stem = self.compiled / source.removesuffix(".lean")
            for path in folder.iterdir():
                path.rename(stem.parent / (stem.name + path.name))
            folder.rmdir()
        for folder in sorted((path for path in self.saved.rglob("*")), reverse=True):
            folder.rmdir()
        if self.saved.exists():
            self.saved.rmdir()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("list", type=pathlib.Path)
    parser.add_argument("--folder", type=pathlib.Path, required=True)
    parser.add_argument("--loial", default="loial")
    parser.add_argument("-j", dest="cores", default="4")
    parser.add_argument("--passes", default="fresh,replay")
    options = parser.parse_args()
    project = Project(options.folder.resolve(), read_list(options.list))
    project.put_back()
    if absent := [source for source in project.sources if not any(p.suffix == ".trace" for p in project.files(source))]:
        sys.exit(f"Lake hasn't built {len(absent)} of the files, such as {absent[0]}")
    all_equal = True
    try:
        project.save()
        for name in options.passes.split(","):
            all_equal = run(project, name, options) and all_equal
    finally:
        project.put_back()
    sys.exit(0 if all_equal else 1)


def read_list(path):
    if path.suffix == ".json":
        names = json.loads(path.read_text())
    else:
        names = [line.split("#")[0].strip() for line in path.read_text().splitlines()]
    return [name if name.endswith(".lean") else name.replace(".", "/") + ".lean" for name in names if name]


def run(project, name, options):
    ours = project.folder / ".lake/build/compare-with-lake-ours"
    command = [options.loial, "build", "-j", options.cores, *(["--fresh"] if name == "fresh" else []), *project.sources]
    start = time.monotonic()
    result = subprocess.run(command, cwd=project.folder, capture_output=True, text=True, check=False)
    last = (result.stdout.strip() or result.stderr.strip()).splitlines()[-1:]
    print(f"{name}: {time.monotonic() - start:.1f} s, exit code {result.returncode}; {''.join(last)}")
    counts, examples = collections.Counter(), {}
    for source in project.sources:
        mine = Project(project.folder, [source])
        folder = ours / source
        mine.take_out(source, folder)
        if not (folder / ".trace").exists():
            kinds = ["not built"]
        else:
            kinds, only_folder = differences(project.saved / source, folder, source)
            kinds = kinds or (["equal except for the folder of the source"] if only_folder else ["equal"])
        for kind in kinds:
            counts[kind] += 1
            examples.setdefault(kind, source)
        for path in folder.iterdir():
            path.unlink()
    for folder, _, _ in os.walk(ours, topdown=False):
        os.rmdir(folder)
    for kind, count in counts.most_common():
        print(f"  {count:4} {kind}" + ("" if kind.startswith("equal") else f"  ({examples[kind]})"))
    sys.stdout.flush()
    return result.returncode == 0 and all(kind.startswith("equal") for kind in counts)


if __name__ == "__main__":
    main()
