#!/bin/sh
# scripts/build_packages.sh wheel|sdist: builds a package for PyPI in dist/. It needs uv, and Rust for a wheel.
#
# A wheel is for the system on which this runs: macOS on Apple silicon, or Linux on ARM64 or x86-64. Build all of them from the commit
# that gets the tag, because the program says from which commit it is.
set -eu
cd "$(dirname "$0")/.."
root=$(pwd -P)
[ -z "$(git status --porcelain)" ] || { echo "there are changes that aren't committed" >&2; exit 1; }
maturin="maturin[zig]==1.17.3"

if [ "$1" = sdist ]; then
    exec uvx --from "$maturin" maturin sdist --out dist
fi

# No paths of this machine in the program.
export RUSTFLAGS="--remap-path-prefix=$HOME=/build --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo --remap-path-prefix=$root=/loial"
case "$(uname -s) $(uname -m)" in
"Darwin arm64")
    export MACOSX_DEPLOYMENT_TARGET=11.0
    exec uvx --from "$maturin" maturin build --release --locked --target aarch64-apple-darwin --out dist ;;
"Linux aarch64" | "Linux x86_64")
    # Zig links with an old version of glibc, so that the program runs on old systems, too.
    exec uvx --from "$maturin" maturin build --release --locked --target "$(uname -m)-unknown-linux-gnu" --compatibility manylinux2014 --zig --out dist ;;
*) echo "no wheel for this system" >&2; exit 1 ;;
esac
