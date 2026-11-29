/- generated from G2SJ3.S10HzTS fa3f5a47 -/
/- generated from S10HzT.lean 0c32414d; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzTS (S10HzT in the small-J world, s4h_Rfr over HypSJ): the two deviations of the common multiple
μ = ⟨ψ, x⟩/⟨ψ, T^p b⟩ (abstract: L¹ by the normalized deviation, Lᴱ through the rate-weighted difference), and the rate weight R
of a frame eigenvector φ ≈ v̂_m: ⟨φ, R_τ K^{1/2} w⟩ = ⟨R, K^{1/2} w⟩, ⟨φ, s4hRc x⟩ = ⟨R, x⟩ on P_L, ‖R‖ ≤ Rq.
-/
import G2NumX.S10HzSS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- ★ the deviations of the common multiple μ = ⟨ψ, x⟩/⟨ψ, T_b⟩ -/
theorem s4h_devs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ x Tb LE b : E}
    {M u κ tr Y dy RL rm RdY : ℝ} (hψ : ‖ψ‖ = 1) (hM : 0 < M) (hu : 0 < u) (htr : 0 ≤ tr) (hκ : tr < κ)
    (hKu : κ * u ≤ ⟪ψ, x⟫_ℝ) (hX : ‖M • Tb - x‖ ≤ tr * u) (hY : ‖x‖ ≤ Y * ⟪ψ, x⟫_ℝ) (hdev : ‖eT ψ Tb - eT ψ x‖ ≤ dy)
    (hRD : ‖M • LE - b‖ ≤ RL * u) (hb : ‖b‖ ≤ rm * ‖x‖) (hrm : 0 ≤ rm) (hRdY : (RL + rm * Y * tr) / (κ - tr) ≤ RdY) :
    0 < ⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ ∧ ⟪ψ, (⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • Tb⟫_ℝ = ⟪ψ, x⟫_ℝ ∧
      ‖(⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • Tb - x‖ ≤ dy * ⟪ψ, x⟫_ℝ ∧ ‖(⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • LE - b‖ ≤ RdY * ⟪ψ, x⟫_ℝ := by
  have hα : 0 < ⟪ψ, x⟫_ℝ := lt_of_lt_of_le (mul_pos (by linarith) hu) hKu
  obtain ⟨hps, -⟩ := s3_norm_dev hψ hu htr hκ hKu hX hY
  have hP0 : 0 < ⟪ψ, M • Tb⟫_ℝ := lt_of_lt_of_le (mul_pos (by linarith) hu) hps
  have hTb : 0 < ⟪ψ, Tb⟫_ℝ := by rw [real_inner_smul_right] at hP0; exact pos_of_mul_pos_right hP0 hM.le
  refine ⟨div_pos hα hTb, by rw [real_inner_smul_right, div_mul_cancel₀ _ hTb.ne'], ?_, ?_⟩
  · have e : (⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • Tb - x = ⟪ψ, x⟫_ℝ • (eT ψ Tb - eT ψ x) := by
      rw [eT_eq ψ Tb hTb.ne', eT_eq ψ x hα.ne', smul_sub, smul_sub, smul_sub, smul_smul, smul_smul,
        mul_inv_cancel₀ hα.ne', one_smul, div_eq_mul_inv]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_comm]
    exact mul_le_mul_of_nonneg_right hdev hα.le
  · have hμP : ⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ = ⟪ψ, x⟫_ℝ * M / ⟪ψ, M • Tb⟫_ℝ := by
      rw [real_inner_smul_right]; field_simp
    have h1 : ⟪ψ, x⟫_ℝ / ⟪ψ, M • Tb⟫_ℝ + (⟪ψ, M • Tb⟫_ℝ - ⟪ψ, x⟫_ℝ) / ⟪ψ, M • Tb⟫_ℝ = 1 := by
      rw [← add_div, add_sub_cancel, div_self hP0.ne']
    have e : (⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • LE - b = (⟪ψ, x⟫_ℝ / ⟪ψ, M • Tb⟫_ℝ) • (M • LE - b) -
        ((⟪ψ, M • Tb⟫_ℝ - ⟪ψ, x⟫_ℝ) / ⟪ψ, M • Tb⟫_ℝ) • b := by
      rw [smul_sub, smul_smul, sub_sub, ← add_smul, h1, one_smul, hμP, mul_div_right_comm]
    have hPx : |⟪ψ, M • Tb⟫_ℝ - ⟪ψ, x⟫_ℝ| ≤ tr * u := by
      have := abs_real_inner_le_norm ψ (M • Tb - x)
      rw [hψ, one_mul, inner_sub_right] at this
      exact this.trans hX
    have hRL : 0 ≤ RL := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hRD) hu
    have hY0 : 0 ≤ Y := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hY) hα
    rw [e]
    calc ‖(⟪ψ, x⟫_ℝ / ⟪ψ, M • Tb⟫_ℝ) • (M • LE - b) - ((⟪ψ, M • Tb⟫_ℝ - ⟪ψ, x⟫_ℝ) / ⟪ψ, M • Tb⟫_ℝ) • b‖
        ≤ ⟪ψ, x⟫_ℝ / ⟪ψ, M • Tb⟫_ℝ * (RL * u) + tr * u / ⟪ψ, M • Tb⟫_ℝ * (rm * (Y * ⟪ψ, x⟫_ℝ)) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hα hP0)]
            exact mul_le_mul_of_nonneg_left hRD (div_pos hα hP0).le
          · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hP0]
            exact mul_le_mul (div_le_div_of_nonneg_right hPx hP0.le) (hb.trans (mul_le_mul_of_nonneg_left hY hrm))
              (norm_nonneg _) (div_nonneg (mul_nonneg htr hu.le) hP0.le)
      _ = ⟪ψ, x⟫_ℝ * ((RL + rm * Y * tr) * u) / ⟪ψ, M • Tb⟫_ℝ := by ring
      _ ≤ ⟪ψ, x⟫_ℝ * ((RL + rm * Y * tr) * u) / ((κ - tr) * u) :=
          div_le_div_of_nonneg_left (mul_nonneg hα.le (mul_nonneg (add_nonneg hRL (mul_nonneg (mul_nonneg hrm hY0) htr))
            hu.le)) (mul_pos (by linarith) hu) hps
      _ = (RL + rm * Y * tr) / (κ - tr) * ⟪ψ, x⟫_ℝ := by field_simp
      _ ≤ RdY * ⟪ψ, x⟫_ℝ := mul_le_mul_of_nonneg_right hRdY hα.le

/-- ★ the rate weight of a frame eigenvector φ ≈ v̂_m -/
theorem s4h_Rfr {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {t : ℝ} (ht : InI iv t)
    (τ : Fin 3) {m : ℕ} (hm : m < 4) {φ : Lp ℝ 2 (mu3 3)} {lm : ℝ} (hl : 0 < lm) (hT : Top 3 (J0S3 iv + t) φ = lm • φ)
    (hφH : φ ∈ Hinv 3) (hφ1 : ‖φ‖ = 1) (hS6 : ‖vhatL iv m t - φ‖ ≤ Real.sqrt 2 * ((thetaOf iv m : ℝ) / 2 ^ Q))
    (hlo : (lloOf iv m : ℝ) / 2 ^ Q ≤ sR iv t * lm) (hllo : 0 < lloOf iv m) (hsR : 0 ≤ sR iv t)
    (hrm0 : (0 : ℝ) ≤ (rmaxOf iv : ℝ) / 2 ^ Q) (hrm : ∀ j, |rate 3 (stE iv j τ) (J0S3 iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q)
    (hθ : 0 ≤ (thetaOf iv m : ℝ))
    (hL1 : sR iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L
      PL 3 iv.L‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q))
    (hL2 : sR iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t)) ∘L
      QL 3 iv.L ∘L PH 3‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :
    ∃ R : Lp ℝ 2 (mu3 3), (∀ w, ⟪φ, RKhalf 3 (J0S3 iv + t) τ w⟫_ℝ = ⟪R, Khalf 3 (J0S3 iv + t) w⟫_ℝ) ∧
      (∀ x, PL 3 iv.L x = x → ⟪φ, s4hRc iv (J0S3 iv + t) τ x⟫_ℝ = ⟪R, x⟫_ℝ) ∧ ‖R‖ ≤ (RqOf iv : ℝ) / 2 ^ Q := by
  have hJ := S0b.InI_pos3 iv hH ht
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  obtain ⟨hpair, hPL⟩ := s4h_Rvec hH hJ τ hφH hl hT
  refine ⟨_, hpair, fun x hx => ?_, ?_⟩
  · rw [s4h_Rc_symm, ← hPL, sa_inner _ (PL_isSelfAdjoint iv.L), hx]
  have hl0 : (0 : ℝ) < (lloOf iv m : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hsl : 0 < sR iv t * lm := lt_of_lt_of_le hl0 hlo
  have hRc : ‖s4hRc iv (J0S3 iv + t) τ φ‖ ≤ (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[τ.val]! (vlnOf iv m)) : ℝ) / 2 ^ Q +
      (rmaxOf iv : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv m : ℝ) / 2 ^ Q)) := by
    have e : s4hRc iv (J0S3 iv + t) τ φ = s4hRc iv (J0S3 iv + t) τ (vhatL iv m t) -
        s4hRc iv (J0S3 iv + t) τ (vhatL iv m t - φ) := by rw [s4h_Rc_sub]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (s4h_Rc_vhat hH hF hm ht τ)
      ((s4h_norm_Rc hst hrm0 hrm _).trans (mul_le_mul_of_nonneg_left hS6 hrm0)))
  have hQR : ‖QL 3 iv.L (lm⁻¹ • RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) φ)))‖ ≤
      (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) / ((lloOf iv m : ℝ) / 2 ^ Q) := by
    have h := s4h_QRT hJ τ hsR hL1 hL2 φ hφH
    rw [hφ1, mul_one, ← mul_add] at h
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
    have hc0 : 0 ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) :=
      le_trans (mul_nonneg hsR (norm_nonneg _)) h
    calc lm⁻¹ * ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) φ)))‖
        = (sR iv t * ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) φ)))‖) /
          (sR iv t * lm) := by
          rw [mul_div_mul_left _ _ (pos_of_mul_pos_left hsl hl.le).ne', inv_mul_eq_div]
      _ ≤ _ / (sR iv t * lm) := div_le_div_of_nonneg_right h hsl.le
      _ ≤ _ := div_le_div_of_nonneg_left hc0 hl0 hlo
  have hRq := s4h_Rq_ge iv hm τ
  have hu1 : (rmaxOf iv : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv m : ℝ) / 2 ^ Q)) ≤
      (umul (umul (rmaxOf iv) sq2C) (thetaOf iv m) : ℝ) / 2 ^ Q := by
    rw [← mul_assoc]
    refine s4h_qq _ _ _ _ ?_ (div_nonneg hθ hQ0.le) le_rfl (mul_nonneg hrm0 (Real.sqrt_nonneg 2))
    exact le_trans (mul_le_mul_of_nonneg_left s3_sq2_ge' hrm0) (s3_umul_ge2 _ _)
  have hu2 : (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) / ((lloOf iv m : ℝ) / 2 ^ Q) ≤
      ((SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv m)).hi : ℝ) / 2 ^ Q :=
    le_hi_of_mem (SI.mem_div (SI.mem_mul (SI.mem_pt (rQmOf iv)) (SI.mem_add (SI.mem_pt (cQsOf iv))
      (SI.mem_pt (tausOf iv)))) (SI.mem_pt (lloOf iv m)) (Or.inl hllo))
  have hn : ‖lm⁻¹ • RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) φ))‖ ≤
      ‖PL 3 iv.L (lm⁻¹ • RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) φ)))‖ +
        ‖QL 3 iv.L (lm⁻¹ • RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) φ)))‖ := by
    rw [QL_apply]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [add_sub_cancel]
  rw [hPL] at hn
  have hRqR : ((RqOf iv : ℤ) : ℝ) / 2 ^ Q ≥ (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[τ.val]! (vlnOf iv m)) : ℝ) / 2 ^ Q +
      (umul (umul (rmaxOf iv) sq2C) (thetaOf iv m) : ℝ) / 2 ^ Q +
      ((SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv m)).hi : ℝ) / 2 ^ Q := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hRq) hQ0.le
  linarith [hn, hRc, hQR, hu1, hu2, hRqR]

end G2Num.CertSJ3Y.S10
