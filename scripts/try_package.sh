#!/bin/bash
# scripts/try_package.sh WHEEL LEAN_VERSION: installs a wheel with uv and uses it in a new project. It needs uv and elan.
set -euo pipefail
wheel=$(realpath "$1")
uv tool install "$wheel"
export PATH="$(uv tool dir --bin):$PATH"
loial --version

expect() {
    local wanted=$1 code=0
    shift
    echo "\$ $*"
    "$@" || code=$?
    [ "$code" = "$wanted" ] || { echo "exit code $code instead of $wanted" >&2; exit 1; }
}

project=$(mktemp -d)
cd "$project"
echo "leanprover/lean4:v$2" > lean-toolchain
printf 'name = "p"\ndefaultTargets = ["P"]\n[[lean_lib]]\nname = "P"\nglobs = ["P.+"]\n' > lakefile.toml
mkdir P
echo 'theorem one (n : Nat) : n + 0 = n := by simp' > P/A.lean
second() { printf 'import P.A\ntheorem two (n : Nat) : %s\n' "$1" > P/B.lean; }

second '0 + n + 0 = n := by simp'
expect 0 loial build
expect 0 lake build
second '0 + n + 0 = n := by simp [Nat.zero_add]'
expect 0 loial build
expect 0 loial check P/B.lean
second '0 + n + 0 = n + 1 := by simp'
expect 1 loial check P/B.lean
expect 1 loial build
second '0 + n + 0 = n := by sorry'
expect 0 loial build
expect 1 loial build --strict
expect 1 loial check --strict P/B.lean
expect 0 loial stop --all
echo "all steps ended as expected"
