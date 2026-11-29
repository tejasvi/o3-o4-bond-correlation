/-
G2NumX.S3S10Vt3N3 (kernel-only; generated from G2NumX.S3S10Vt3M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt3M used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt3N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt3M.
-/
import G2NumX.S3S10Vt3M
import G2NumX.S3S10Vt2N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the pointwise facts at t used by the vertical classes: the eight of s3_iterFactsN3, λ_1's upper end (S5) and the vertical
leak (CertStmts14) -/
def s3PtN3 (iv : IvData) (t : ℝ) : Prop :=
  sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
  (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamSN3 iv t ∧
  ‖vhatL3 iv 0 t - ⟪phiS0N3 iv t, vhatL3 iv 0 t⟫_ℝ • phiS0N3 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q ∧
  ‖phiS0N3 iv t - ⟪phi 3 (J0F iv + t) 1, phiS0N3 iv t⟫_ℝ • phi 3 (J0F iv + t) 1‖ ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q ∧
  ‖vhatL3 iv 0 t - sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ∧
  (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0F iv + t) 1 ∧
  sR iv t * lam 3 (J0F iv + t) 2 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q ∧
  sR iv t * lam 3 (J0F iv + t) 1 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 3 iv.L ∘L (TX 3 (J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 3 iv.L ∘L (TY 3 (J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q

theorem s3_PL_norm_leN3 (L : ℕ) (z : Lp ℝ 2 (mu3 3)) : ‖PL 3 L z‖ ≤ ‖z‖ := by
  have h1 : ‖PL 3 L z‖ ^ 2 ≤ ‖z‖ * ‖PL 3 L z‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_map_sa _ (PL_isSelfAdjoint L), PL_PLN3]
    exact real_inner_le_norm _ _
  by_cases h0 : ‖PL 3 L z‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖PL 3 L z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- the core's ratio nst[i+1] at t is at most ⟨v̂_0, y⟩ / ⟨v̂_0, x⟩ (y the cut X~_S x) -/
theorem s3_nst_leN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {s : ItSt} {i : ℕ}
    (h2 : StepOK2 iv s i) {φ : ℝ → ℕ → ℝ} (hφ : VT.Encl (G2Num.L5.hQ iv) s.1[i]! (nSt iv) φ) {t : ℝ} (ht : InI iv t) :
    (TM.lower (ctxOf iv) s.2.2.1[i + 1]! : ℝ) ≤ ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) (fun t j =>
        if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil3 iv .S t ⟨j, h⟩ k * φ t k.val else 0) t)⟫_ℝ /
      ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ * 2 ^ Q := by
  obtain ⟨hnz, hnst⟩ := h2
  obtain ⟨hC, hL, hc⟩ := hC2
  have hres := h0 iv hC hL hc kinds4 s.1[i]! φ hφ 0 (by decide)
  have hres' : VT.Encl (G2Num.L5.hQ iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!) (nSt iv)
      (fun t j => if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil3 iv .S t ⟨j, h⟩ k * φ t k.val else 0) := hres
  have hphi := phi0_enclN3 h0 ⟨hC, hL, hc⟩ hF
  have hden := encl_vdot hphi hφ
  have hpd := encl_vdot hphi hres'
  have hinv := TM.encl_inv (hF_nonneg iv) hden (rangeNZ_spec hnz)
  have hm := TM.lower_le (TM.encl_mul hpd hinv) ht
  rw [hnst]
  refine le_trans hm (le_of_eq ?_)
  beta_reduce
  congr 1
  rw [s3_inner_vhat_vecN3, s3_inner_vhat_vecN3]
  have e : ∀ g : ℝ → ℕ → ℝ, ∑ j ∈ Finset.range (nSt iv),
      1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j * g t j =
      (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * g t j) / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) := by
    intro g
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e φ, e (fun t j => if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil3 iv .S t ⟨j, h⟩ k * φ t k.val else 0)]
  exact (div_eq_mul_one_div _ _).symm

theorem s3_vhat0_vecN3 (iv : IvData) (t : ℝ) :
    vhatL3 iv 0 t = embS3 (stE iv) (vecAt (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j) t) := by
  unfold vhatL3
  congr 1
  ext j
  show vFr iv 0 t j / normR (vFr iv 0 t) = 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j.val
  rw [show normR (vFr iv 0 t) = Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) from rfl, div_eq_mul_one_div, mul_comm]
  rfl

end G2Num.Cert5c
