/-
G2NumX.S10N3Base (kernel-only; hand-written): base facts of the S10 port at N = 3.
- W3 J l = k_l(J): the point family's label weight at model 3 (besselTab at model 3 stores W = k, stmt_bessel_J0_3), in
  place of the N = 4 weight W4 = (l + 1) k_l.
- inner_eS3_bvec3 (the S7 hand patch): the boundary vector in the signed basis at N = 3,
  ⟪e'_s, b(J)⟫ = √(W3_t W3_h W3_bb) k_t k_bb g(t, h, bb), g = gFac, the signed √((2t+1)(2h+1)(2bb+1)) (t h bb; 0 0 0) that the
  core's gSOf encloses at model 3 (gFacP_spec); from inner_eS_bvec (any N) and hTheta3_holds.
-/
import G2NumX.N3Rate
import G2S4a.Theta3
import G2S4a.Recoupling
import G2Num.L5CTc3
import G2S4a.S6N3Help
import G2NumX.CertS13N3
import G2NumX.CertStmts15b_3

set_option autoImplicit false

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c MeasureTheory
open scoped InnerProductSpace

/-- the point family's label weight at N = 3: W3 J l = k_l(J) -/
def W3 (J : ℝ) (l : ℕ) : ℝ := kConc 3 l J

theorem W3_pos {J : ℝ} (hJ : 0 < J) (l : ℕ) : 0 < W3 J l := kConc_pos (N := 3) (by norm_num) l hJ

/-- **the boundary vector at N = 3** in the signed basis e'_s = eS3 s (all s; both sides vanish off the admissible triples) -/
theorem inner_eS3_bvec3 {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) :
    ⟪eS3 s, bvec 3 J⟫_ℝ = Real.sqrt (W3 J (s 0) * W3 J (s 1) * W3 J (s 2)) * (kConc 3 (s 0) J * kConc 3 (s 2) J) *
      G2Num.SixJ.gFac (s 0) (s 1) (s 2) := by
  have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
  have hk : kS 3 J s = kConc 3 (s 0) J * kConc 3 (s 1) J * kConc 3 (s 2) J := by
    unfold kS; rw [Fin.prod_univ_three]
  have hq : (0 : ℝ) ≤ (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ) := by exact_mod_cast G2Num.SixJ.three0Sq_nonneg _ _ _
  have hsq : G2S4a.three0R (s 0) (s 1) (s 2) ^ 2 = (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ) := by
    unfold G2S4a.three0R
    rw [mul_pow, ← pow_mul, mul_comm ((s 0 + s 1 + s 2) / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul, Real.sq_sqrt hq]
  have hTh : Theta 3 s = (((2 * s 0 + 1) * (2 * s 1 + 1) * (2 * s 2 + 1) : ℚ) : ℝ) *
      ((G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℚ) : ℝ) := by
    rw [G2S4a.hTheta3_holds s, hsq]; push_cast; ring
  unfold eS3 W3 G2Num.SixJ.gFac
  rw [real_inner_smul_left, inner_eS_bvec (by norm_num) hJ s, hk, hTh]
  ring

/-- |⟪e_s, x⟫| = |⟪e'_s, x⟫| (e'_s = ± e_s): converts the core's coordinate bounds to the unsigned basis of stmt_betaV3 -/
theorem abs_inner_eS_eS3N3 (s : Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 3)) : |⟪eS 3 s, x⟫_ℝ| = |⟪eS3 s, x⟫_ℝ| := by
  unfold eS3
  rw [real_inner_smul_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end G2Num.L5
