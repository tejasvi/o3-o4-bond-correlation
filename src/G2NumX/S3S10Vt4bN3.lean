/-
G2NumX.S3S10Vt4bN3 (kernel-only; generated from G2NumX.S3S10Vt4bM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt4bM used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt4bN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt4bM.
-/
import G2NumX.S3S10Vt4bM
import G2NumX.S3S10Vt3N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the vector algebra of a vertical class, with free vectors and scalars (the facts come from s3_vert_fuzzN3):
T1 = T^{i+1} b, TE = T_k T^i b, XM = M T^i b, x = x_i, x1 = x_{i+1}, xE = the cut LE, v = v̂_0, δ = √2 θ_0 -/
theorem s3_vcoreN3 {J : ℝ} (hJ : 0 < J) (L : ℕ) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (ψ v x XM T1 TE x1 xE : Lp ℝ 2 (mu3 3))
    {sR lam lhi δ D Yv bK cQ alo am d1 dE Ln eab Tq qq M nf dv1 dv2 : ℝ}
    (hTopN : ∀ z ∈ Hinv 3, ‖Top 3 J z‖ ≤ lam * ‖z‖) (hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam * ‖z‖)
    (hOpsa : ∀ f g, ⟪Op f, g⟫_ℝ = ⟪f, Op g⟫_ℝ) (hTψ : Top 3 J ψ = lam • ψ)
    (hleak : sR * ‖QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L‖ ≤ cQ)
    (hψ1 : ‖ψ‖ = 1) (hψH : ψ ∈ Hinv 3) (hvH : v ∈ Hinv 3) (hPv : PL 3 L v = v) (hψv : ‖ψ - v‖ ≤ δ)
    (hxH : x ∈ Hinv 3) (hPx : PL 3 L x = x) (hXH : XM ∈ Hinv 3)
    (hψx : 0 < ⟪ψ, x⟫_ℝ) (hψX : 0 < ⟪ψ, XM⟫_ℝ) (hdev : ‖eT ψ XM - eT ψ x‖ ≤ D) (hYx : ‖x‖ ≤ Yv * ⟪ψ, x⟫_ℝ)
    (halo : alo * ⟪ψ, x⟫_ℝ ≤ ⟪ψ, sR • PL 3 L (S0op 3 J x)⟫_ℝ)
    (hlx : sR * ‖S0op 3 J x - PL 3 L (S0op 3 J x)‖ ≤ bK * ⟪ψ, x⟫_ℝ)
    (hs0 : 0 < sR) (hSn : sR * lam ≤ lhi) (hlam : 0 ≤ lam) (hcQ0 : 0 ≤ cQ)
    (hd1 : lhi * D + bK ≤ d1) (hdE : lhi * D + 2 * cQ * Yv ≤ dE) (hLn : lhi * Yv ≤ Ln)
    (hTq : ‖sR • PL 3 L (Op v)‖ + lhi * δ ≤ Tq) (heab : Tq * Yv ≤ eab) (ham : am = alo - d1) (halo0 : 0 < alo)
    (ham0 : 0 < am) (hT1 : Top 3 J XM = M • T1) (hTE : Op XM = M • TE) (hM : 0 < M)
    (hx1 : x1 = qq • (sR • PL 3 L (S0op 3 J x))) (hxE : xE = qq • (sR • PL 3 L (Op x))) (hqq : 0 < qq)
    (hnf : dE / am + Ln * d1 / alo / am + dE * (Ln + d1) / am / am + eab * d1 / am / am +
      eab * Ln * d1 * (2 * alo + d1) / alo / alo / am / am ≤ nf)
    (hdv1 : (d1 + Ln * d1 / alo) / am ≤ dv1) (hdv2 : (dE + Ln * d1 / alo) / am ≤ dv2) :
    ‖uT ψ T1 TE - uT ψ x1 xE‖ ≤ nf ∧ 0 < ⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ ∧
      ‖(⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • T1 - x1‖ ≤ dv1 * ‖x1‖ ∧ ‖(⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • TE - xE‖ ≤ dv2 * ‖x1‖ := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hS0 : ∀ z ∈ Hinv 3, S0op 3 J z = Top 3 J z := fun z hz => by
    show Top 3 J (PH 3 z) = _; rw [PH_of_mem _ hz]
  have hlhi : 0 ≤ lhi := le_trans (mul_nonneg hs0.le hlam) hSn
  have hinψ : ∀ z : Lp ℝ 2 (mu3 3), |⟪ψ, z⟫_ℝ| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm ψ z; rwa [hψ1, one_mul] at this
  obtain ⟨Y, hYd⟩ : ∃ Y : Lp ℝ 2 (mu3 3), Y = (⟪ψ, XM⟫_ℝ)⁻¹ • XM := ⟨_, rfl⟩
  obtain ⟨y', hy'd⟩ : ∃ y' : Lp ℝ 2 (mu3 3), y' = (⟪ψ, x⟫_ℝ)⁻¹ • x := ⟨_, rfl⟩
  have hYH : Y ∈ Hinv 3 := by rw [hYd]; exact (Hinv 3).smul_mem _ hXH
  have hy'H : y' ∈ Hinv 3 := by rw [hy'd]; exact (Hinv 3).smul_mem _ hxH
  have hPy' : PL 3 L y' = y' := by rw [hy'd, map_smul, hPx]
  have hψY : ⟪ψ, Y⟫_ℝ = 1 := by rw [hYd, real_inner_smul_right, inv_mul_cancel₀ hψX.ne']
  have hYy : ‖Y - y'‖ ≤ D := by
    have e : eT ψ XM - eT ψ x = Y - y' := by
      rw [eT_eq ψ XM hψX.ne', eT_eq ψ x hψx.ne', hYd, hy'd, sub_sub_sub_cancel_right]
    rw [← e]; exact hdev
  have hy'n : ‖y'‖ ≤ Yv := by
    rw [hy'd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hψx, inv_mul_le_iff₀ hψx]
    linarith [hYx]
  have hYv0 : 0 ≤ Yv := le_trans (norm_nonneg _) hy'n
  obtain ⟨a, had⟩ : ∃ a : Lp ℝ 2 (mu3 3), a = sR • PL 3 L (S0op 3 J y') := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b : Lp ℝ 2 (mu3 3), b = sR • PL 3 L (Op y') := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : Lp ℝ 2 (mu3 3), A = sR • Top 3 J Y := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Lp ℝ 2 (mu3 3), B = sR • Op Y := ⟨_, rfl⟩
  have hxa : sR • PL 3 L (S0op 3 J x) = ⟪ψ, x⟫_ℝ • a := by
    rw [had, hy'd, map_smul, map_smul, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹, smul_smul, mul_inv_cancel₀ hψx.ne', one_smul]
  have hxb : sR • PL 3 L (Op x) = ⟪ψ, x⟫_ℝ • b := by
    rw [hbd, hy'd, map_smul, map_smul, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹, smul_smul, mul_inv_cancel₀ hψx.ne', one_smul]
  have hc'0 : 0 < sR * ((⟪ψ, XM⟫_ℝ)⁻¹ * M) := mul_pos hs0 (mul_pos (inv_pos.mpr hψX) hM)
  have hAL : A = (sR * ((⟪ψ, XM⟫_ℝ)⁻¹ * M)) • T1 := by
    rw [hAd, hYd, map_smul, hT1, smul_smul, smul_smul, mul_assoc]
  have hBL : B = (sR * ((⟪ψ, XM⟫_ℝ)⁻¹ * M)) • TE := by
    rw [hBd, hYd, map_smul, hTE, smul_smul, smul_smul, mul_assoc]
  have hu : alo ≤ ⟪ψ, a⟫_ℝ := by
    have h := halo
    rw [hxa, real_inner_smul_right, mul_comm alo] at h
    exact le_of_mul_le_mul_left h hψx
  have hUA : ⟪ψ, A⟫_ℝ = sR * lam := by
    rw [hAd, real_inner_smul_right, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left, hψY,
      mul_one]
  have hD1 : ‖A - a‖ ≤ d1 := by
    have e : A - a = sR • Top 3 J (Y - y') + (⟪ψ, x⟫_ℝ)⁻¹ • (sR • (S0op 3 J x - PL 3 L (S0op 3 J x))) := by
      rw [hAd, had, hy'd, map_sub, map_smul, map_smul, map_smul, hS0 x hxH, smul_sub, smul_sub, smul_sub,
        smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹]
      abel
    rw [e]
    have h1 : ‖sR • Top 3 J (Y - y')‖ ≤ lhi * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖Top 3 J (Y - y')‖ ≤ sR * (lam * ‖Y - y'‖) :=
            mul_le_mul_of_nonneg_left (hTopN _ ((Hinv 3).sub_mem hYH hy'H)) hs0.le
        _ = sR * lam * ‖Y - y'‖ := by ring
        _ ≤ lhi * D := mul_le_mul hSn hYy (norm_nonneg _) hlhi
    have h2 : ‖(⟪ψ, x⟫_ℝ)⁻¹ • (sR • (S0op 3 J x - PL 3 L (S0op 3 J x)))‖ ≤ bK := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hψx, abs_of_pos hs0]
      calc (⟪ψ, x⟫_ℝ)⁻¹ * (sR * ‖S0op 3 J x - PL 3 L (S0op 3 J x)‖) ≤ (⟪ψ, x⟫_ℝ)⁻¹ * (bK * ⟪ψ, x⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hlx (inv_nonneg.mpr hψx.le)
        _ = bK := by rw [mul_comm bK, ← mul_assoc, inv_mul_cancel₀ hψx.ne', one_mul]
    linarith [norm_add_le (sR • Top 3 J (Y - y')) ((⟪ψ, x⟫_ℝ)⁻¹ • (sR • (S0op 3 J x - PL 3 L (S0op 3 J x))))]
  have hU : am ≤ ⟪ψ, A⟫_ℝ := by
    have h1 : ⟪ψ, a⟫_ℝ - ⟪ψ, A⟫_ℝ ≤ ‖A - a‖ := by
      have h := hinψ (a - A)
      rw [inner_sub_right, norm_sub_rev] at h
      exact le_trans (le_abs_self _) h
    rw [ham]; linarith
  have hDE : ‖B - b‖ ≤ dE := by
    have hq : (QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) y' = Op y' - PL 3 L (Op y') := by
      show QL 3 L (Op (PH 3 (PL 3 L y'))) = _
      rw [hPy', PH_of_mem _ hy'H, QL_applyN3]
    have e : B - b = sR • Op (Y - y') + sR • ((QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) y') := by
      rw [hq, hBd, hbd, map_sub, smul_sub, smul_sub]; abel
    rw [e]
    have h1 : ‖sR • Op (Y - y')‖ ≤ lhi * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖Op (Y - y')‖ ≤ sR * (lam * ‖Y - y'‖) :=
            mul_le_mul_of_nonneg_left (hOpN _ ((Hinv 3).sub_mem hYH hy'H)) hs0.le
        _ = sR * lam * ‖Y - y'‖ := by ring
        _ ≤ lhi * D := mul_le_mul hSn hYy (norm_nonneg _) hlhi
    have h2 : ‖sR • ((QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) y')‖ ≤ 2 * cQ * Yv := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖(QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) y'‖ ≤ sR * (‖QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L‖ * ‖y'‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hs0.le
        _ = sR * ‖QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L‖ * ‖y'‖ := by ring
        _ ≤ cQ * Yv := mul_le_mul hleak hy'n (norm_nonneg _) hcQ0
        _ ≤ 2 * cQ * Yv := by linarith [mul_nonneg hcQ0 hYv0]
    linarith [norm_add_le (sR • Op (Y - y')) (sR • ((QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) y'))]
  have hL1n : ‖a‖ ≤ Ln := by
    rw [had, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR * ‖PL 3 L (S0op 3 J y')‖ ≤ sR * (lam * ‖y'‖) :=
          mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_leN3 _ _) (by rw [hS0 _ hy'H]; exact hTopN _ hy'H)) hs0.le
      _ = sR * lam * ‖y'‖ := by ring
      _ ≤ lhi * Yv := mul_le_mul hSn hy'n (norm_nonneg _) hlhi
      _ ≤ Ln := hLn
  have hLEn : ‖b‖ ≤ Ln := by
    rw [hbd, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR * ‖PL 3 L (Op y')‖ ≤ sR * (lam * ‖y'‖) :=
          mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_leN3 _ _) (hOpN _ hy'H)) hs0.le
      _ = sR * lam * ‖y'‖ := by ring
      _ ≤ lhi * Yv := mul_le_mul hSn hy'n (norm_nonneg _) hlhi
      _ ≤ Ln := hLn
  have hPψ : PL 3 L ψ = v + PL 3 L (ψ - v) := by rw [map_sub, hPv]; abel
  have hQb : sR * ‖PL 3 L (Op (PL 3 L ψ))‖ ≤ Tq := by
    rw [hPψ, map_add, map_add]
    have hm : PL 3 L (ψ - v) ∈ Hinv 3 := PL_mem L _ ((Hinv 3).sub_mem hψH hvH)
    have h1 : sR * ‖PL 3 L (Op (PL 3 L (ψ - v)))‖ ≤ lhi * δ := by
      calc sR * ‖PL 3 L (Op (PL 3 L (ψ - v)))‖ ≤ sR * (lam * ‖ψ - v‖) :=
            mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_leN3 _ _) (le_trans (hOpN _ hm)
              (mul_le_mul_of_nonneg_left (s3_PL_norm_leN3 _ _) hlam))) hs0.le
        _ = sR * lam * ‖ψ - v‖ := by ring
        _ ≤ lhi * δ := mul_le_mul hSn hψv (norm_nonneg _) hlhi
    have h2 : sR * ‖PL 3 L (Op v)‖ = ‖sR • PL 3 L (Op v)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le (PL 3 L (Op v)) (PL 3 L (Op (PL 3 L (ψ - v))))) hs0.le
    linarith
  have heab' : |⟪ψ, b⟫_ℝ| ≤ eab := by
    have h1 : ⟪ψ, PL 3 L (Op y')⟫_ℝ = ⟪PL 3 L (Op (PL 3 L ψ)), y'⟫_ℝ := by
      calc ⟪ψ, PL 3 L (Op y')⟫_ℝ = ⟪PL 3 L ψ, Op y'⟫_ℝ := (inner_map_sa _ (PL_isSelfAdjoint L) ψ (Op y')).symm
        _ = ⟪Op (PL 3 L ψ), y'⟫_ℝ := (hOpsa _ _).symm
        _ = ⟪Op (PL 3 L ψ), PL 3 L y'⟫_ℝ := by rw [hPy']
        _ = ⟪PL 3 L (Op (PL 3 L ψ)), y'⟫_ℝ := (inner_map_sa _ (PL_isSelfAdjoint L) _ _).symm
    have e : ⟪ψ, b⟫_ℝ = sR * ⟪PL 3 L (Op (PL 3 L ψ)), y'⟫_ℝ := by rw [hbd, real_inner_smul_right, h1]
    rw [e, abs_mul, abs_of_pos hs0]
    have hT0 : 0 ≤ Tq := le_trans (mul_nonneg hs0.le (norm_nonneg _)) hQb
    calc sR * |⟪PL 3 L (Op (PL 3 L ψ)), y'⟫_ℝ| ≤ sR * (‖PL 3 L (Op (PL 3 L ψ))‖ * ‖y'‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hs0.le
      _ = sR * ‖PL 3 L (Op (PL 3 L ψ))‖ * ‖y'‖ := by ring
      _ ≤ Tq * Yv := mul_le_mul hQb hy'n (norm_nonneg _) hT0
      _ ≤ eab := heab
  have hfive := s3_five ψ A B a b hψ1 halo0 ham0 hu hU hD1 hDE hL1n hLEn heab'
  have hU1 : uT ψ T1 TE = uT ψ A B := by rw [hAL, hBL, s3_uT_smul _ _ _ hc'0.ne']
  have hκ : 0 < qq * ⟪ψ, x⟫_ℝ := mul_pos hqq hψx
  have hx1' : x1 = (qq * ⟪ψ, x⟫_ℝ) • a := by rw [hx1, hxa, smul_smul]
  have hxE' : xE = (qq * ⟪ψ, x⟫_ℝ) • b := by rw [hxE, hxb, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [hU1, hx1', hxE', s3_uT_smul _ _ _ hκ.ne']
    exact le_trans hfive hnf
  · obtain ⟨hdv1', hdv2'⟩ := s3_dvv ψ A B a b hψ1 halo0 ham0 hu hU hD1 hDE hL1n hLEn
    have hua : 0 < ⟪ψ, a⟫_ℝ := lt_of_lt_of_le halo0 hu
    have hUA0 : 0 < ⟪ψ, A⟫_ℝ := lt_of_lt_of_le ham0 hU
    have hT1p : 0 < ⟪ψ, T1⟫_ℝ := by
      rw [hAL, real_inner_smul_right] at hUA0; exact pos_of_mul_pos_right hUA0 hc'0.le
    have hx1p : 0 < ⟪ψ, x1⟫_ℝ := by rw [hx1', real_inner_smul_right]; exact mul_pos hκ hua
    have hx1n : ⟪ψ, x1⟫_ℝ ≤ ‖x1‖ := le_trans (le_abs_self _) (hinψ _)
    have hnrm : ∀ (c : ℝ) (z w : Lp ℝ 2 (mu3 3)), c ≠ 0 → (⟪ψ, c • z⟫_ℝ)⁻¹ • (c • w) = (⟪ψ, z⟫_ℝ)⁻¹ • w := by
      intro c z w hc
      rw [real_inner_smul_right, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    refine ⟨div_pos hx1p hT1p, ?_, ?_⟩
    · have e : (⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • T1 - x1 = ⟪ψ, x1⟫_ℝ • ((⟪ψ, A⟫_ℝ)⁻¹ • A - (⟪ψ, a⟫_ℝ)⁻¹ • a) := by
        rw [hAL, hnrm _ _ _ hc'0.ne', ← hnrm _ a a hκ.ne', ← hx1', smul_sub, smul_smul, smul_smul,
          mul_inv_cancel₀ hx1p.ne', one_smul, div_eq_mul_inv]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hx1p, mul_comm]
      exact mul_le_mul (le_trans hdv1' hdv1) hx1n hx1p.le (le_trans (norm_nonneg _) (le_trans hdv1' hdv1))
    · have e : (⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • TE - xE = ⟪ψ, x1⟫_ℝ • ((⟪ψ, A⟫_ℝ)⁻¹ • B - (⟪ψ, a⟫_ℝ)⁻¹ • b) := by
        rw [hAL, hBL, hnrm _ _ _ hc'0.ne', ← hnrm _ a b hκ.ne', ← hx1', ← hxE', smul_sub, smul_smul, smul_smul,
          mul_inv_cancel₀ hx1p.ne', one_smul, div_eq_mul_inv]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hx1p, mul_comm]
      exact mul_le_mul (le_trans hdv2' hdv2) hx1n hx1p.le (le_trans (norm_nonneg _) (le_trans hdv2' hdv2))

end G2Num.Cert5c
