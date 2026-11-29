# Lean formalization of Theorem 1.4(ii)

Tejasvi Singh Tomar

This tree is a formalization in Lean 4, with Mathlib, of Theorem 1.4(ii) of the paper *Positive correlation of bond energies in the O(3) and O(4) models*.

- This formalization as a citable record: https://doi.org/10.5281/zenodo.24641021 (cite it as in CITATION.cff)
- The paper (version 4): https://doi.org/10.5281/zenodo.24641022
- The programs and records of the paper: https://doi.org/10.5281/zenodo.24641019

## The theorem

`T3_final_closed`: for N ∈ {3, 4}, every n ≥ 3, every J with 0 < J ≤ 20, and all distinct edges e ≠ f of the grid P_3 × P_n, the O(N) model with spins on the sphere S^{N−1} and uniform coupling J satisfies Cov(σ_x·σ_y, σ_u·σ_v) > 0, where e = {x, y} and f = {u, v}. The theorem has no hypotheses beyond these.

In Lean the top theorem is `G2Num.T3Final.T3_final_closed` in `src/G2Num/T3FinalSJ3.lean`. It states Theorem 1.4(ii) for N = 3 and
N = 4, with no hypotheses:

    ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f)

`T3_N3_closed` and `T3_N4_closed` state the two cases separately. The axioms module `src/G2Num/T3FinalAxioms.lean` prints the
axioms of these and of nine intermediate theorems (twelve in all); `check_release.py` compares them with the expected lists.

## What the kernel checks, and what native evaluation adds

Every module except the 599 replay modules is checked by the kernel of Lean, including its built-in arithmetic on natural numbers.
None uses `sorry`, `admit` or `native_decide`, and the only
axioms they use are Lean's three standard ones: `propext`, `Classical.choice` and `Quot.sound`.

The replay modules are `src/G2Num/R5xN4/Nat*.lean` (177), `R5xN3F` (191), `R4X` (116) and `R3Y` (115). Each proves, by
`native_decide`, that the certificate check of one parameter interval returns `true`. The check is a Boolean function of the
interval data (also in `src/`); `native_decide` evaluates it with compiled code, loaded from the family's native library, and Lean
records the result as one axiom, `G2Num.<family>.ok<K>._native.native_decide.ax_1_1`. These evaluations are trusted to the Lean
compiler, the C compiler and the machine that ran them; everything that combines their results is checked by the kernel.
`T3_final_closed` depends on the three standard axioms and on exactly these 599 evaluation axioms (177 + 191 + 116 + 115).

The 599 compiled replay modules are shipped in `build/`; `kit/pins_replay.tsv` gives the sha256 of each and of its source, so the
kernel build below does not repeat the native evaluations. Lean loads an imported .olean without checking its declarations again
in the kernel. Using the shipped objects, you therefore trust that each was produced by Lean from its listed source with its
family's native library, and that the native evaluation returned `true`. What is checked: every proof that uses a replay theorem is
checked by the kernel against that theorem's exact statement (the certificate check of one interval, on interval data compiled
from `src/`); `check_release.py` checks that the shipped objects are unchanged (SHA256SUMS) and that each of the twelve theorems depends
on exactly its expected axioms: the three standard ones and, per family, that family's evaluation axioms (all 599 for
`T3_final_closed`). What cannot be checked this way is that an evaluation returned `true`; only
repeating it does (see below).

## Requirements and pins

- Lean toolchain `leanprover/lean4:v4.35.0-rc3` (file `lean-toolchain`; with elan it is selected automatically).
- Mathlib at commit `c55e6e786f49471c72fbddbec5415808896aec1e`, with its dependencies at the revisions in
  `mathlib-env/lake-manifest.json`. `mathlib-env/` is a minimal Lake project for exactly this environment.
- Python 3.9 or later, and `sha256sum`.
- For the native replay only: a C compiler usable by `leanc` (part of the toolchain).

## Reproduce the kernel build

The root entry point does everything:

    tar xzf o3-o4-bond-correlation-lean-v1.tar.gz
    cd o3-o4-bond-correlation-lean-v1
    bash build.sh 24 4          # 24 parallel compiles of 4 threads each; adjust to the machine (defaults 8 and 4)

It fetches Mathlib into `mathlib-env/` (`lake exe cache get`, `lake build Mathlib`) unless `MATHLIB_PACKAGES` is set, finds `lean`
through elan unless `LEAN` is set, checks `SHA256SUMS`, runs the pre-flight and the build, and ends with the output of
`check_release.py`. The steps by hand:

    sha256sum -c SHA256SUMS
    export LEAN=/path/to/toolchain/bin/lean
    export MATHLIB_PACKAGES=/path/to/mathlib-env/.lake/packages
    python3 build_release.py 0 1                      # pre-flight: files, duplicate declarations, toolchain
    python3 build_release.py 24 4 > BUILD.log 2>&1    # the clean build
    python3 check_release.py                          # expects ALL CHECKS PASS

The build compiles the 2616 kernel-checked modules from source into `build2/` and writes `AXIOMS.txt`, `LINT.tsv` (modules that
rely on automatically bound implicit variables; two do) and `PEAK_RSS.tsv` (peak memory of each compile).

Time and memory (decimal units), measured on a clean build of this tree on 2026-11-29, on a machine with 192 vCPUs and 1.6 TB
of memory: the 2616 modules compiled in 1148 s (19.1 min) of wall time with 24 parallel Lean processes of 4 threads each, about
3.2 core-hours; the axioms step took 3 s and the lint pass 538 s (about 3.3 core-hours). The largest compile, G2S4a/Tet3b, peaked
at 8.7 GB of resident memory; 2 modules exceeded 8 GB. A clean build of the same code in another folder gave byte-identical
.olean files, except that 265 modules record the absolute path of their source file.

## Repeat the native evaluations (optional)

    export LEAN=/path/to/toolchain/bin/lean
    export LEANC=/path/to/toolchain/bin/leanc
    export MATHLIB_PACKAGES=/path/to/mathlib-env/.lake/packages
    bash kit/build_lib.sh R4X           # compiles kit/lib/libSJ4rx.so from kit/c and prints its sha256
    bash kit/replay_family.sh R4X       # recompiles the 116 R4X modules into build_replay/: SAME or DIFFERENT per module

The same for R5xN4, R5xN3F and R3Y; `kit/replay_family.sh` needs the finished kernel build (`build2/`). `kit/families.tsv` lists,
per family, the library, its C modules and a reference library hash (equal only with the same toolchain and C compiler). The C
sources in `kit/c` are the output of `lean -c` for the listed modules; `REGEN_C=1 bash kit/build_lib.sh <family>` regenerates them
first and stops if they differ; it needs `LEAN_PATH` to hold the Mathlib library folders and the kernel build, for example
`export LEAN_PATH=$(for p in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible; do printf '%s:' "$MATHLIB_PACKAGES/$p/.lake/build/lib/lean"; done)$PWD/build2`. `kit/intervals/` holds the interval tables.

The four families take 57 module-hours in all (R5xN4 26.6 h, R5xN3F 23.7 h, R4X 3.3 h, R3Y 3.7 h, as measured when they were
first run; the longest single module took 26 minutes), one module per core, so the time scales down with parallel runs. Two
replay modules were rebuilt on 2026-11-29 from these sources with their family libraries on a shared machine: G2Num.R4X.Nat0
(133 s, 0.75 GB peak memory) and G2Num.R5xN4.Nat1 (46 s, 0.81 GB). Both gave .olean and .ilean files identical to the shipped ones
byte for byte. For the other 597 modules the pins identify the shipped objects, and `kit/replay_family.sh` reports for each module
whether its rebuild matches. To regenerate all shipped objects instead of trusting them, build the kernel part as above, then run
`bash kit/build_lib.sh F` and `bash kit/replay_family.sh F` for F = R5xN4, R5xN3F, R4X and R3Y (57 module-hours in all); the new
objects are written to `build_replay/`.

## Dependencies

Nothing from other projects is included. The build needs the Lean 4 toolchain v4.35.0-rc3 and Mathlib at commit c55e6e786f49471c72fbddbec5415808896aec1e, with its dependencies batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient and plausible (each under the Apache License 2.0) and Cli (MIT), which Mathlib's cache tool uses. The C code in kit/c includes lean/lean.h from the toolchain, which is not shipped.

## Licences

The code, the Lean files and the data are under the Apache License 2.0 (LICENSE). The texts (this README) are under CC BY 4.0 (LICENSE-TEXT).

## Files

- `src/`: all sources, including the interval data. All 11 top-level packages there (G2Kernel, StripIII, G2Num, G2NumX, G2S0,
  G2S1, G2S2, G2S3, G2S4a, G2SJ, G2SJ3) belong to this formalization; G2Kernel and StripIII are its base packages.
- `build/`: the 599 compiled replay modules (`.olean`, `.ilean`); `kit/pins_replay.tsv` gives their hashes.
- `kit/`: C sources, library and replay scripts, families, pins, interval tables.
- `order.txt`, `est.tsv`, `chain.txt`: build order and time estimates used for scheduling.
- `build.sh`, `build_release.py`, `check_release.py`: the entry point, the build and the check.
- `lean-toolchain`, `mathlib-env/`: the pins.
- `CITATION.cff`, `LICENSE`, `LICENSE-TEXT`: how to cite, and the licences.
- `SHA256SUMS`, `MANIFEST.tsv`: hashes, sizes and roles of every file.
