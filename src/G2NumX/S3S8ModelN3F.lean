/-
G2NumX.S3S8ModelN3 (kernel-only; generated from G2NumX.S3S8ModelM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S8ModelM used by S10. Hand blocks
scripts/n3s10hand/S3S8ModelN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S8ModelM.
-/
import G2NumX.S3S8ModelM
import G2NumX.SixjLinkPropsN3
import G2NumX.S3S8ModelN3
import G2NumX.S3S8IterN3F
import G2NumX.N3QbF

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

















/-- **E0**: ⟨φS, x0⟩ > 0 and ‖X0 - x0‖/⟨φS, x0⟩ ≤ Qb ebs/(2^Q u0b) -/
theorem trunc_E0N3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) (htc : (tcC iv).ok = true)
    {s : ItSt} {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL3 iv 0 t - phiSN3 iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hu0b : 0 < u0bOfF iv) :
    0 < ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ ∧
      ‖MIt iv s q0 t 0 • bvec 3 (J0F iv + t) - xItN3 iv s q0 t 0‖ / ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ ≤
        ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hx0 : xItN3 iv s q0 t 0 = (qFn q0 t * Real.exp (-(kbR iv * t))) • PL 3 iv.L (bvec 3 (J0F iv + t)) :=
    embS_phiIt_zeroN3 hC s q0 hJ
  have hq := qpoly_pos hq0 ht
  have he := Real.exp_pos (-(kbR iv * t))
  have hM : 0 < MIt iv s q0 t 0 := mul_pos hq he
  have hcx := cxl_leN3 h0 hC2 hF (bvt_enclN3F iv hC) ht (phiSN3 iv t) hnear
  rw [embS_bFnN3 hC hJ, real_inner_smul_right] at hcx
  have hu0b' : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
  set w := ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ with hw
  have hlow : (u0bOfF iv : ℝ) / 2 ^ Q ≤ Real.exp (-(kbR iv * t)) * w := hcx
  have hw0 : 0 < w := by
    have : 0 < Real.exp (-(kbR iv * t)) * w := lt_of_lt_of_le (div_pos hu0b' hQ0) hlow
    exact pos_of_mul_pos_right this he.le
  have hu : ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ = MIt iv s q0 t 0 * w := by
    rw [hx0, real_inner_smul_right]; rfl
  refine ⟨by rw [hu]; positivity, ?_⟩
  have hD : MIt iv s q0 t 0 • bvec 3 (J0F iv + t) - xItN3 iv s q0 t 0 = MIt iv s q0 t 0 • QL 3 iv.L (bvec 3 (J0F iv + t)) := by
    rw [hx0, QL_applyN3, smul_sub]; rfl
  have hQb := Qb3_holds iv (cfOf iv) (hyp4_of_hypCN3 iv hC) htc (J0F iv + t) (ivl_of_abs iv (inI_absN3 iv hC ht))
  have hebs := ekb_le_ebs iv ht
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hM, hu]
  have hratio : MIt iv s q0 t 0 * ‖QL 3 iv.L (bvec 3 (J0F iv + t))‖ / (MIt iv s q0 t 0 * w) =
      ‖QL 3 iv.L (bvec 3 (J0F iv + t))‖ / w := by field_simp
  rw [hratio]
  have hQbn : ‖QL 3 iv.L (bvec 3 (J0F iv + t))‖ ≤ ((tcOf iv (cfOf iv)).Qb : ℝ) / 2 ^ Q := hQb
  have hQb0 : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) / 2 ^ Q := le_trans (norm_nonneg _) hQbn
  calc ‖QL 3 iv.L (bvec 3 (J0F iv + t))‖ / w ≤ ((tcC iv).Qb : ℝ) / 2 ^ Q / w := div_le_div_of_nonneg_right hQbn hw0.le
    _ ≤ ((tcC iv).Qb : ℝ) / 2 ^ Q / ((u0bOfF iv : ℝ) / 2 ^ Q / Real.exp (-(kbR iv * t))) := by
        apply div_le_div_of_nonneg_left hQb0 (div_pos (div_pos hu0b' hQ0) he)
        rw [div_le_iff₀ he]; linarith
    _ = ((tcC iv).Qb : ℝ) * (Real.exp (-(kbR iv * t)) * 2 ^ Q) / (2 ^ Q * u0bOfF iv) := by field_simp
    _ ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hebs
        have : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) := by have := mul_nonneg hQb0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
        exact this

end G2Num.Cert5c
