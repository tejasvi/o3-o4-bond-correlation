/-
G2Num.StructuralA (kernel-only): the first two structural facts of G2Num.L7.Structural, from eigen-data lemmas:
0 ≤ λ5 (dLam_nonneg, S0op_good) and ‖φ3‖ = 1 when λ3 > 0 (dPhi_unit_of_pos). The other three (flip3, a3h, zpos) follow in their
own module (flip symmetry of S0op, bvec and RKhalf 1; simplicity of λ3; positivity of the partition function).
-/
import G2Num.L7Stmts
import G2S4a.MinMax

namespace G2Num.L7

open G2S4a G2Kernel

theorem lam5_nonneg {N : ℕ} (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 ≤ lam N J 5 :=
  dLam_nonneg _ (S0op_good hN hJ) _

theorem norm_phi3 {N : ℕ} (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (h : 0 < lam N J 3) : ‖phi N J 3‖ = 1 :=
  dPhi_unit_of_pos _ (S0op_good hN hJ) _ h

end G2Num.L7
