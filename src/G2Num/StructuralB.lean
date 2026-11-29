/-
G2Num.StructuralB (kernel-only): the structural fact zpos of G2Num.L7.Structural: 0 < ⟪L1, T^m L1⟫ for every valid pair, as the
partition function of a strip (G2S4a.partition_eq, G2Kernel.partition_pos).
-/
import G2Num.StructuralA

namespace G2Num.L7

open G2S4a G2Kernel
open scoped InnerProductSpace

theorem zpos_of {N : ℕ} (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (d : PairD) (hv : d.valid) :
    0 < ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ := by
  have hn : d.ncol = (d.ncol - 1) + 1 := by unfold PairD.ncol; omega
  rw [← partition_eq hN hJ d hv (d.ncol - 1) hn]
  exact partition_pos (by omega) _ _

end G2Num.L7
