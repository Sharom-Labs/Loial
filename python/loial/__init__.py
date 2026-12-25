"""Loial, a build tool for large Lean 4 projects. This version has no build tool in it yet."""

import sys


def main() -> int:
    """Says where Loial is, and fails with the code that means that nothing was checked."""
    print("This package doesn't contain Loial yet. See https://github.com/Sharom-Labs/Loial", file=sys.stderr)
    return 2
