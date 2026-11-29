/-
G2Num.StructuralC (kernel-only; L7): `structural_holds : G2Num.Link5c.stmt_structural` — the structural facts of the model at every
J > 0 for N = 3, 4: λ5 ≥ 0 and ‖φ3‖ = 1 (StructuralA), flip3 and a3h (G2S4a.Flip3: structural_flip3, structural_a3h;
src/G2S4a/Flip3.lean c992358a, MANIFEST_S4a_flip_v1 d70a8aba), zpos (StructuralB).
-/
import G2Num.StructuralB
import G2Num.LinkStmts5c
import G2S4a.Flip3

namespace G2Num.L7

open G2S4a G2Kernel

theorem structural_of {N : ℕ} (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Structural N J :=
  ⟨hN, hJ, lam5_nonneg hN hJ, norm_phi3 hN hJ, structural_flip3 hN hJ, structural_a3h hN hJ, zpos_of hN hJ⟩

theorem structural_holds : G2Num.Link5c.stmt_structural := by
  intro N hN J hJ
  exact structural_of (by rcases hN with rfl | rfl <;> norm_num) hJ

end G2Num.L7
