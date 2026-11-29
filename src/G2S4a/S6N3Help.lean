/-
G2S4a.S6N3Help (kernel-only; N = 3 port, hand-written): two facts the N = 3 S6 needs for stmt_betaV3
(G2Num.L5StmtsV3 d9de1b4b): the 3j side condition three0R ≠ 0 → adm (from RecD's three0R_ne_zero; the two three0R are the
same expression) and |⟨e_s, z⟩| = |⟨e'_s, z⟩| for the signed basis eS3 = ±eS 3 (stmt_betaV3 reads the unsigned basis).
-/
import G2S4a.RecD
import G2S4a.Link3
import G2Num.L5StmtsV3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a MeasureTheory
open scoped InnerProductSpace

theorem three0R_link_admN3 : ∀ x y z : ℕ, G2Num.Link.three0R x y z ≠ 0 → adm x y z := fun x y z h => by
  obtain ⟨h1, h2, h3, h4⟩ := G2S4a.three0R_ne_zero (x := x) (y := y) (z := z) h
  exact ⟨Nat.even_iff.mpr h1, h2, h3, h4⟩

theorem abs_inner_eS_eS3N3 (s : Fin 3 → ℕ) (z : Lp ℝ 2 (mu3 3)) : |⟪eS 3 s, z⟫_ℝ| = |⟪eS3 s, z⟫_ℝ| := by
  unfold eS3
  rw [real_inner_smul_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end G2S4a.Cert
