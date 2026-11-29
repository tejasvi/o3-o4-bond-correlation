#!/bin/bash
# kit/build_lib.sh FAMILY [OUTDIR]: compiles the native library of a replay family (R5xN4, R5xN3F, R4X or R3Y) from the C sources in
# kit/c, which are the output of `lean -c` for the modules listed in kit/families.tsv, and prints its sha256 next to the reference
# value of families.tsv (equal only with the same toolchain and C compiler; a different hash does not invalidate a replay).
# Environment: LEANC, the leanc of toolchain v4.35.0-rc3 (default: leanc on PATH). With REGEN_C=1 each C file is first regenerated
# from src/ (needs LEAN and LEAN_PATH holding the kernel build, see README) and the script stops if it differs from kit/c.
set -eu
K=$(cd "$(dirname "$0")" && pwd)
T=$(dirname "$K")
FAM=$1
OUT=${2:-$K/lib}
row=$(awk -F'\t' -v f="$FAM" '$1 == f' "$K/families.tsv")
[ -n "$row" ] || { echo "unknown family $FAM"; exit 2; }
LIB=$(echo "$row" | cut -f2)
MODS=$(echo "$row" | cut -f3)
REF=$(echo "$row" | cut -f4)
mkdir -p "$OUT"
CS=""
for m in $MODS; do
  c="$K/c/$(echo "$m" | tr . _).c"
  if [ "${REGEN_C:-0}" = 1 ]; then
    new="$OUT/$(basename "$c")"
    "${LEAN:-lean}" -R "$T/src" -DautoImplicit=false -c "$new" "$T/src/$(echo "$m" | tr . /).lean"
    cmp -s "$new" "$c" || { echo "C output differs for $m"; exit 1; }
  fi
  CS="$CS $c"
done
"${LEANC:-leanc}" -shared -fPIC -O3 -DLEAN_EXPORTING -o "$OUT/$LIB" $CS
echo "$FAM $OUT/$LIB sha256 $(sha256sum "$OUT/$LIB" | cut -c1-64) (reference $REF)"
