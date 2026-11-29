#!/bin/bash
# build.sh [MAXP] [THREADS]: the root entry point. Unless MATHLIB_PACKAGES is set, fetches Mathlib at the pinned commit into
# mathlib-env/ (lake exe cache get, then lake build Mathlib); unless LEAN is set, uses the lean of the toolchain in lean-toolchain
# (through elan). Then checks SHA256SUMS, runs the pre-flight, the clean build (MAXP parallel Lean processes of THREADS threads each,
# defaults 8 and 4; output in BUILD.log) and the check. See README.md for time and memory.
set -eu
T=$(cd "$(dirname "$0")" && pwd)
MAXP=${1:-8}
THREADS=${2:-4}
if [ -z "${MATHLIB_PACKAGES:-}" ]; then
  (cd "$T/mathlib-env" && lake exe cache get && lake build Mathlib)
  export MATHLIB_PACKAGES="$T/mathlib-env/.lake/packages"
fi
if [ -z "${LEAN:-}" ]; then
  LEAN=$(cd "$T" && elan which lean)
  export LEAN
fi
cd "$T"
sha256sum -c --quiet SHA256SUMS
python3 build_release.py 0 1
python3 build_release.py "$MAXP" "$THREADS" > BUILD.log 2>&1 || true
python3 check_release.py
