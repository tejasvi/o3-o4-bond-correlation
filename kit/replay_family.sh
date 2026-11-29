#!/bin/bash
# kit/replay_family.sh FAMILY [K ...]: recompiles the replay modules of FAMILY (all of them, or the listed interval indices K) with the
# family library kit/lib/<library> (built by kit/build_lib.sh), so that each native evaluation runs again. Writes into build_replay/
# and compares every new .olean with the pinned one (kit/pins_replay.tsv): SAME or DIFFERENT. Needs a finished kernel build (build2/,
# from build_release.py) for the imports. Environment: LEAN and MATHLIB_PACKAGES, as for build_release.py. One module at a time; to
# use a larger machine, run several families or index lists in parallel (time and memory per module: README).
set -u
K=$(cd "$(dirname "$0")" && pwd)
T=$(dirname "$K")
FAM=$1
shift
LIB=$(awk -F'\t' -v f="$FAM" '$1 == f {print $2}' "$K/families.tsv")
[ -n "$LIB" ] && [ -f "$K/lib/$LIB" ] || { echo "build the library first: kit/build_lib.sh $FAM"; exit 2; }
P=${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES}
DEPS=""
for x in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible; do DEPS="$DEPS:$P/$x/.lake/build/lib/lean"; done
export LEAN_PATH="${DEPS#:}:$T/build2"
mkdir -p "$T/build_replay"
awk -F'\t' -v f="$FAM" 'NR > 1 && $2 == f {print $1 "\t" $3 "\t" $5}' "$K/pins_replay.tsv" | while IFS=$'\t' read -r m k ref; do
  if [ $# -gt 0 ]; then
    case " $* " in *" $k "*) ;; *) continue ;; esac
  fi
  rel=$(echo "$m" | tr . /)
  mkdir -p "$T/build_replay/$(dirname "$rel")"
  t0=$(date +%s)
  "${LEAN:-lean}" -R "$T/src" -s 262144 -DautoImplicit=false --load-dynlib="$K/lib/$LIB" -o "$T/build_replay/$rel.olean" \
    -i "$T/build_replay/$rel.ilean" "$T/src/$rel.lean" > "$T/build_replay/$rel.log" 2>&1
  rc=$?
  new=$(sha256sum "$T/build_replay/$rel.olean" 2>/dev/null | cut -c1-64)
  if [ "$new" = "$ref" ]; then v=SAME; else v=DIFFERENT; fi
  echo "$m rc=$rc wall_s=$(( $(date +%s) - t0 )) olean $v"
done
