/-
G2Num.S3S10Vt4b (S10b, the vertical classes, part 4; core 5c, model 4; the revision of S3S10Vt4 d73f76db that
states the common multiple μ = ⟨ψ, x_{i+1}⟩ / ⟨ψ, T^{i+1} b⟩ explicitly, for the deep classes): the fuzz of a vertical class below II + 1
(UNIF 9.15-9.17; see S3S10Vt3's header for the argument). s3_vert_fuzz: for i ≤ II and the kind T_X (typ 3) or T_Y (typ 4),
‖uT(ψ, T^{i+1} b, T_k T^i b) - uT(ψ, x_{i+1}, xE)‖ ≤ nfzv, and the deviation pair dvv of a common positive multiple.
-/
import G2NumX.S3S10Vt3M

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem s3_geo2 {E R dn : ℝ} (hE : 0 ≤ E) (hR : 1 ≤ R) (hd0 : 0 < dn) (hd1 : dn ≤ 1) :
    2 * E ≤ 2 * (1 + E) * R * E / dn := by
  rw [le_div_iff₀ hd0]
  nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg zero_le_two hE),
    mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ 1 + E)) hE),
    mul_nonneg hE hE]

theorem s3_norm_vecAt (n : ℕ) (g : ℝ → ℕ → ℝ) (t : ℝ) :
    ‖vecAt n g t‖ = Real.sqrt (∑ i ∈ Finset.range n, g t i ^ 2) := norm_toLp_eq n (g t)

/-- the vector algebra of a vertical class, with free vectors and scalars (the facts come from s3_vert_fuzz):
T1 = T^{i+1} b, TE = T_k T^i b, XM = M T^i b, x = x_i, x1 = x_{i+1}, xE = the cut LE, v = v̂_0, δ = √2 θ_0 -/
theorem s3_vcore {J : ℝ} (hJ : 0 < J) (L : ℕ) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (ψ v x XM T1 TE x1 xE : Lp ℝ 2 (mu3 4))
    {sR lam lhi δ D Yv bK cQ alo am d1 dE Ln eab Tq qq M nf dv1 dv2 : ℝ}
    (hTopN : ∀ z ∈ Hinv 4, ‖Top 4 J z‖ ≤ lam * ‖z‖) (hOpN : ∀ z ∈ Hinv 4, ‖Op z‖ ≤ lam * ‖z‖)
    (hOpsa : ∀ f g, ⟪Op f, g⟫_ℝ = ⟪f, Op g⟫_ℝ) (hTψ : Top 4 J ψ = lam • ψ)
    (hleak : sR * ‖QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L‖ ≤ cQ)
    (hψ1 : ‖ψ‖ = 1) (hψH : ψ ∈ Hinv 4) (hvH : v ∈ Hinv 4) (hPv : PL 4 L v = v) (hψv : ‖ψ - v‖ ≤ δ)
    (hxH : x ∈ Hinv 4) (hPx : PL 4 L x = x) (hXH : XM ∈ Hinv 4)
    (hψx : 0 < ⟪ψ, x⟫_ℝ) (hψX : 0 < ⟪ψ, XM⟫_ℝ) (hdev : ‖eT ψ XM - eT ψ x‖ ≤ D) (hYx : ‖x‖ ≤ Yv * ⟪ψ, x⟫_ℝ)
    (halo : alo * ⟪ψ, x⟫_ℝ ≤ ⟪ψ, sR • PL 4 L (S0op 4 J x)⟫_ℝ)
    (hlx : sR * ‖S0op 4 J x - PL 4 L (S0op 4 J x)‖ ≤ bK * ⟪ψ, x⟫_ℝ)
    (hs0 : 0 < sR) (hSn : sR * lam ≤ lhi) (hlam : 0 ≤ lam) (hcQ0 : 0 ≤ cQ)
    (hd1 : lhi * D + bK ≤ d1) (hdE : lhi * D + 2 * cQ * Yv ≤ dE) (hLn : lhi * Yv ≤ Ln)
    (hTq : ‖sR • PL 4 L (Op v)‖ + lhi * δ ≤ Tq) (heab : Tq * Yv ≤ eab) (ham : am = alo - d1) (halo0 : 0 < alo)
    (ham0 : 0 < am) (hT1 : Top 4 J XM = M • T1) (hTE : Op XM = M • TE) (hM : 0 < M)
    (hx1 : x1 = qq • (sR • PL 4 L (S0op 4 J x))) (hxE : xE = qq • (sR • PL 4 L (Op x))) (hqq : 0 < qq)
    (hnf : dE / am + Ln * d1 / alo / am + dE * (Ln + d1) / am / am + eab * d1 / am / am +
      eab * Ln * d1 * (2 * alo + d1) / alo / alo / am / am ≤ nf)
    (hdv1 : (d1 + Ln * d1 / alo) / am ≤ dv1) (hdv2 : (dE + Ln * d1 / alo) / am ≤ dv2) :
    ‖uT ψ T1 TE - uT ψ x1 xE‖ ≤ nf ∧ 0 < ⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ ∧
      ‖(⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • T1 - x1‖ ≤ dv1 * ‖x1‖ ∧ ‖(⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • TE - xE‖ ≤ dv2 * ‖x1‖ := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hS0 : ∀ z ∈ Hinv 4, S0op 4 J z = Top 4 J z := fun z hz => by
    show Top 4 J (PH 4 z) = _; rw [PH_of_mem _ hz]
  have hlhi : 0 ≤ lhi := le_trans (mul_nonneg hs0.le hlam) hSn
  have hinψ : ∀ z : Lp ℝ 2 (mu3 4), |⟪ψ, z⟫_ℝ| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm ψ z; rwa [hψ1, one_mul] at this
  obtain ⟨Y, hYd⟩ : ∃ Y : Lp ℝ 2 (mu3 4), Y = (⟪ψ, XM⟫_ℝ)⁻¹ • XM := ⟨_, rfl⟩
  obtain ⟨y', hy'd⟩ : ∃ y' : Lp ℝ 2 (mu3 4), y' = (⟪ψ, x⟫_ℝ)⁻¹ • x := ⟨_, rfl⟩
  have hYH : Y ∈ Hinv 4 := by rw [hYd]; exact (Hinv 4).smul_mem _ hXH
  have hy'H : y' ∈ Hinv 4 := by rw [hy'd]; exact (Hinv 4).smul_mem _ hxH
  have hPy' : PL 4 L y' = y' := by rw [hy'd, map_smul, hPx]
  have hψY : ⟪ψ, Y⟫_ℝ = 1 := by rw [hYd, real_inner_smul_right, inv_mul_cancel₀ hψX.ne']
  have hYy : ‖Y - y'‖ ≤ D := by
    have e : eT ψ XM - eT ψ x = Y - y' := by
      rw [eT_eq ψ XM hψX.ne', eT_eq ψ x hψx.ne', hYd, hy'd, sub_sub_sub_cancel_right]
    rw [← e]; exact hdev
  have hy'n : ‖y'‖ ≤ Yv := by
    rw [hy'd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hψx, inv_mul_le_iff₀ hψx]
    linarith [hYx]
  have hYv0 : 0 ≤ Yv := le_trans (norm_nonneg _) hy'n
  obtain ⟨a, had⟩ : ∃ a : Lp ℝ 2 (mu3 4), a = sR • PL 4 L (S0op 4 J y') := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b : Lp ℝ 2 (mu3 4), b = sR • PL 4 L (Op y') := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : Lp ℝ 2 (mu3 4), A = sR • Top 4 J Y := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Lp ℝ 2 (mu3 4), B = sR • Op Y := ⟨_, rfl⟩
  have hxa : sR • PL 4 L (S0op 4 J x) = ⟪ψ, x⟫_ℝ • a := by
    rw [had, hy'd, map_smul, map_smul, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹, smul_smul, mul_inv_cancel₀ hψx.ne', one_smul]
  have hxb : sR • PL 4 L (Op x) = ⟪ψ, x⟫_ℝ • b := by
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
    have e : A - a = sR • Top 4 J (Y - y') + (⟪ψ, x⟫_ℝ)⁻¹ • (sR • (S0op 4 J x - PL 4 L (S0op 4 J x))) := by
      rw [hAd, had, hy'd, map_sub, map_smul, map_smul, map_smul, hS0 x hxH, smul_sub, smul_sub, smul_sub,
        smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹]
      abel
    rw [e]
    have h1 : ‖sR • Top 4 J (Y - y')‖ ≤ lhi * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖Top 4 J (Y - y')‖ ≤ sR * (lam * ‖Y - y'‖) :=
            mul_le_mul_of_nonneg_left (hTopN _ ((Hinv 4).sub_mem hYH hy'H)) hs0.le
        _ = sR * lam * ‖Y - y'‖ := by ring
        _ ≤ lhi * D := mul_le_mul hSn hYy (norm_nonneg _) hlhi
    have h2 : ‖(⟪ψ, x⟫_ℝ)⁻¹ • (sR • (S0op 4 J x - PL 4 L (S0op 4 J x)))‖ ≤ bK := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hψx, abs_of_pos hs0]
      calc (⟪ψ, x⟫_ℝ)⁻¹ * (sR * ‖S0op 4 J x - PL 4 L (S0op 4 J x)‖) ≤ (⟪ψ, x⟫_ℝ)⁻¹ * (bK * ⟪ψ, x⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hlx (inv_nonneg.mpr hψx.le)
        _ = bK := by rw [mul_comm bK, ← mul_assoc, inv_mul_cancel₀ hψx.ne', one_mul]
    linarith [norm_add_le (sR • Top 4 J (Y - y')) ((⟪ψ, x⟫_ℝ)⁻¹ • (sR • (S0op 4 J x - PL 4 L (S0op 4 J x))))]
  have hU : am ≤ ⟪ψ, A⟫_ℝ := by
    have h1 : ⟪ψ, a⟫_ℝ - ⟪ψ, A⟫_ℝ ≤ ‖A - a‖ := by
      have h := hinψ (a - A)
      rw [inner_sub_right, norm_sub_rev] at h
      exact le_trans (le_abs_self _) h
    rw [ham]; linarith
  have hDE : ‖B - b‖ ≤ dE := by
    have hq : (QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L) y' = Op y' - PL 4 L (Op y') := by
      show QL 4 L (Op (PH 4 (PL 4 L y'))) = _
      rw [hPy', PH_of_mem _ hy'H, QL_apply]
    have e : B - b = sR • Op (Y - y') + sR • ((QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L) y') := by
      rw [hq, hBd, hbd, map_sub, smul_sub, smul_sub]; abel
    rw [e]
    have h1 : ‖sR • Op (Y - y')‖ ≤ lhi * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖Op (Y - y')‖ ≤ sR * (lam * ‖Y - y'‖) :=
            mul_le_mul_of_nonneg_left (hOpN _ ((Hinv 4).sub_mem hYH hy'H)) hs0.le
        _ = sR * lam * ‖Y - y'‖ := by ring
        _ ≤ lhi * D := mul_le_mul hSn hYy (norm_nonneg _) hlhi
    have h2 : ‖sR • ((QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L) y')‖ ≤ 2 * cQ * Yv := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖(QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L) y'‖ ≤ sR * (‖QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L‖ * ‖y'‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hs0.le
        _ = sR * ‖QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L‖ * ‖y'‖ := by ring
        _ ≤ cQ * Yv := mul_le_mul hleak hy'n (norm_nonneg _) hcQ0
        _ ≤ 2 * cQ * Yv := by linarith [mul_nonneg hcQ0 hYv0]
    linarith [norm_add_le (sR • Op (Y - y')) (sR • ((QL 4 L ∘L (Op ∘L PH 4) ∘L PL 4 L) y'))]
  have hL1n : ‖a‖ ≤ Ln := by
    rw [had, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR * ‖PL 4 L (S0op 4 J y')‖ ≤ sR * (lam * ‖y'‖) :=
          mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_le _ _) (by rw [hS0 _ hy'H]; exact hTopN _ hy'H)) hs0.le
      _ = sR * lam * ‖y'‖ := by ring
      _ ≤ lhi * Yv := mul_le_mul hSn hy'n (norm_nonneg _) hlhi
      _ ≤ Ln := hLn
  have hLEn : ‖b‖ ≤ Ln := by
    rw [hbd, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR * ‖PL 4 L (Op y')‖ ≤ sR * (lam * ‖y'‖) :=
          mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_le _ _) (hOpN _ hy'H)) hs0.le
      _ = sR * lam * ‖y'‖ := by ring
      _ ≤ lhi * Yv := mul_le_mul hSn hy'n (norm_nonneg _) hlhi
      _ ≤ Ln := hLn
  have hPψ : PL 4 L ψ = v + PL 4 L (ψ - v) := by rw [map_sub, hPv]; abel
  have hQb : sR * ‖PL 4 L (Op (PL 4 L ψ))‖ ≤ Tq := by
    rw [hPψ, map_add, map_add]
    have hm : PL 4 L (ψ - v) ∈ Hinv 4 := PL_mem L _ ((Hinv 4).sub_mem hψH hvH)
    have h1 : sR * ‖PL 4 L (Op (PL 4 L (ψ - v)))‖ ≤ lhi * δ := by
      calc sR * ‖PL 4 L (Op (PL 4 L (ψ - v)))‖ ≤ sR * (lam * ‖ψ - v‖) :=
            mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_le _ _) (le_trans (hOpN _ hm)
              (mul_le_mul_of_nonneg_left (s3_PL_norm_le _ _) hlam))) hs0.le
        _ = sR * lam * ‖ψ - v‖ := by ring
        _ ≤ lhi * δ := mul_le_mul hSn hψv (norm_nonneg _) hlhi
    have h2 : sR * ‖PL 4 L (Op v)‖ = ‖sR • PL 4 L (Op v)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le (PL 4 L (Op v)) (PL 4 L (Op (PL 4 L (ψ - v))))) hs0.le
    linarith
  have heab' : |⟪ψ, b⟫_ℝ| ≤ eab := by
    have h1 : ⟪ψ, PL 4 L (Op y')⟫_ℝ = ⟪PL 4 L (Op (PL 4 L ψ)), y'⟫_ℝ := by
      calc ⟪ψ, PL 4 L (Op y')⟫_ℝ = ⟪PL 4 L ψ, Op y'⟫_ℝ := (inner_map_sa _ (PL_isSelfAdjoint L) ψ (Op y')).symm
        _ = ⟪Op (PL 4 L ψ), y'⟫_ℝ := (hOpsa _ _).symm
        _ = ⟪Op (PL 4 L ψ), PL 4 L y'⟫_ℝ := by rw [hPy']
        _ = ⟪PL 4 L (Op (PL 4 L ψ)), y'⟫_ℝ := (inner_map_sa _ (PL_isSelfAdjoint L) _ _).symm
    have e : ⟪ψ, b⟫_ℝ = sR * ⟪PL 4 L (Op (PL 4 L ψ)), y'⟫_ℝ := by rw [hbd, real_inner_smul_right, h1]
    rw [e, abs_mul, abs_of_pos hs0]
    have hT0 : 0 ≤ Tq := le_trans (mul_nonneg hs0.le (norm_nonneg _)) hQb
    calc sR * |⟪PL 4 L (Op (PL 4 L ψ)), y'⟫_ℝ| ≤ sR * (‖PL 4 L (Op (PL 4 L ψ))‖ * ‖y'‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hs0.le
      _ = sR * ‖PL 4 L (Op (PL 4 L ψ))‖ * ‖y'‖ := by ring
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
    have hnrm : ∀ (c : ℝ) (z w : Lp ℝ 2 (mu3 4)), c ≠ 0 → (⟪ψ, c • z⟫_ℝ)⁻¹ • (c • w) = (⟪ψ, z⟫_ℝ)⁻¹ • w := by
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

set_option maxHeartbeats 1000000 in
theorem s3_vert_fuzz (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOk iv s data0 = true) (hvn : vertNormOk iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) {i : ℕ} (hi : i ≤ II)
    (k : Kind) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hk : (k = Kind.TX ∧ Op = TX 4 (J0F iv + t)) ∨ (k = Kind.TY ∧ Op = TY 4 (J0F iv + t))) :
    ‖uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)))
        (Op ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))) -
      uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t (i + 1)) (embS 4 (stE iv) (vecAt (nSt iv)
        (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t))‖ ≤
        (nfzvOf iv s data0 : ℝ) / 2 ^ Q ∧
    ∀ a b : ℤ, dvvOf iv s data0 = (a, b) → 0 < (⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t (i + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t))⟫_ℝ) ∧
      ‖(⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t (i + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t))⟫_ℝ) • (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)) - xIt iv s q0 t (i + 1)‖ ≤
        (a : ℝ) / 2 ^ Q * ‖xIt iv s q0 t (i + 1)‖ ∧
      ‖(⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t (i + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t))⟫_ℝ) • Op ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) - embS 4 (stE iv) (vecAt (nSt iv)
        (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t)‖ ≤
        (b : ℝ) / 2 ^ Q * ‖xIt iv s q0 t (i + 1)‖ := by
  have hpt0 := hpt
  obtain ⟨h5c, h5t, h5l, hdk, htr, hS6, hl1, hl2, hlh0, hTX, hTY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tco htco
  obtain ⟨hdAl, ham, hal⟩ := s3_vn hvn
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, -⟩ := s3_vsetup h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨hux, hMx, hXx, hex⟩ := hit i (by omega)
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  obtain ⟨qj, hqj, -, f2, -⟩ := hok i (by omega)
  have h2i := itOf_spec2 hs i (by omega)
  -- the kind
  have hOp : (∀ y ∈ Hinv 4, Op y ∈ Hinv 4) ∧ (∀ f g, ⟪Op f, g⟫_ℝ = ⟪f, Op g⟫_ℝ) ∧
      (∀ f g, f ∈ Hinv 4 → g ∈ Hinv 4 → |⟪f, Op g⟫_ℝ| ≤ lam 4 (J0F iv + t) 1 * (‖f‖ * ‖g‖)) ∧
      (∀ i' j', MOp4 G2Num.Link.sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA k (J0F iv + t)) (wB k (J0F iv + t)) (stE iv) i' j' =
        ⟪eS 4 (stE iv i'), Op (eS 4 (stE iv j'))⟫_ℝ) ∧
      sR iv t * ‖QL 4 iv.L ∘L (Op ∘L PH 4) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      ∃ q < 2, (#[Kind.TX, Kind.TY])[q]! = k := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s3_TX_mem hJ, s3_TX_sa hJ, fun f g hf hg => (stmt_M1H_holds 4 hN _ hJ f g hf hg).2.1, s3_ent_TX hC hJ, hTX,
        0, by norm_num, rfl⟩
    · exact ⟨s3_TY_mem hJ, s3_TY_sa hJ, fun f g hf hg => (stmt_M1H_holds 4 hN _ hJ f g hf hg).2.2.1, s3_ent_TY hC hJ,
        hTY, 1, by norm_num, rfl⟩
  obtain ⟨hOpH, hOpsa, hOpM, hent, hleak, q, hq, hqk⟩ := hOp
  -- scalars
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by unfold thetaOf; push_cast; linarith
  have hθ0 : 0 ≤ thetaOf iv 0 := by exact_mod_cast hth0
  have hθ' : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := div_nonneg hth0 hQ0.le
  have htrel := s3_trel_nonneg hC2 htc s htl ht0 hu0b
  have hTr0 : (0 : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOf iv s < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  have hdy0' : (0 : ℝ) ≤ (dyOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdy0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYv0 : (0 : ℝ) ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (by linarith) hK0.le) hYv
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lam 4 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hla1 : 0 < lam 4 (J0F iv + t) 1 := lam1_pos hN hJ
  have hlhi0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q := le_trans hsl.le hlh0
  have hlh0i : 0 ≤ lhiOf iv 0 := s3_int_nonneg_of_div hlhi0
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  -- the unit vectors and the angles
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hsl0 : 0 < sR iv t * lamS iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamS iv t := pos_of_mul_pos_right hsl0 hsR0
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμS
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφS1 : ‖phiS iv t‖ = 1 := phiS_unit iv hJ hμS
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 4 (J0F iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hψ1 : ‖sigF iv 0 t • phi 4 (J0F iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  -- ve, dene: θ_0 < 1/2 and the condition of s3_nratio
  have hef : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOf iv s data := rfl
  have hef' : eps0fOf iv s data0 = eps0Of data0 + dyOf iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hvf : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl
  have hvf' : veOf iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hde : deneOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOf iv s data * veOf iv s data).lo := rfl
  have hde' : deneOf iv s data0 = (veOf iv s data0 * veOf iv s data0).lo := congrFun (congrFun (congrFun hde iv) s) data0
  have hE0 : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOf iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  have hdene' : 0 < deneOf iv s data0 := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  have hdene2 := hdene
  rw [hde'] at hdene2
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene2 hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hw : 0 < 1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hve) hQ0) (s3_lo_le_of_mem hm)
  have hsq : 1 / 2 < (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) ^ 2 := by
    have h' : ((veOf iv s data0 * veOf iv s data0).lo : ℝ) / 2 ^ Q ≤
        (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) *
          (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := s3_lo_le_of_mem (SI.mem_mul hm hm)
    rw [← hde'] at h'
    rw [sq]; linarith
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  have hcond := s3_cond hθ' hEp (show (eps0Of data0 : ℝ) / 2 ^ Q ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q by
    rw [hEf]; linarith) hw hsq
  -- the orientation of φS and its sine against ψ
  have horient : 0 ≤ ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ := s3_orient hψ1 hφS1 hθh hθ' hS6 hnear
  have hsga : |sgnS iv t| = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsθ : ‖phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF iv 0 t * (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * sigF iv 0 t =
        sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ := by
      linear_combination (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * hσ
    have e : phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1) =
        sgnS iv t • (phiS0 iv t - ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ • phi 4 (J0F iv + t) 1) := by
      show sgnS iv t • phiS0 iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, sgnS iv t • phiS0 iv t⟫_ℝ •
        (sigF iv 0 t • phi 4 (J0F iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- the iterate x_i: κ0, yv0, the normalized deviation, the normalization at v̂_0
  have hexE : ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    le_trans hex (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1))
  obtain ⟨hk1, hk2⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t i⟫_ℝ :=
    le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
  have hψx : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t i⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
  have hYx : ‖xIt iv s q0 t i‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t i⟫_ℝ := by
    calc ‖xIt iv s q0 t i‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := hk2
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t i⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx.le
  obtain ⟨hpos, hdev⟩ := s3_norm_dev hψ1 hux hTr0 (by linarith) hKu hXx hYx
  have hψX : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1,
      MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))⟫_ℝ :=
    lt_of_lt_of_le (mul_pos (by linarith) hux) hpos
  obtain ⟨hvx0, hN1⟩ := s3_nratio hφS1 hv1 hnear hux hexE hcond
  -- yvf ≥ 1 + 2 eps0 + √2 θ0
  have hr21 : 0 ≤ r21Of iv := s3_r21_nonneg hllo (s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0
    (dLam_nonneg _ (S0op_good hN hJ) 1)) hl2))
  have hR0 : (1 : ℝ) ≤ (r21POf iv 0 : ℝ) / 2 ^ Q := by
    have h := s3_r21P_ge iv (by exact_mod_cast hr21) 0
    rw [pow_zero, one_mul] at h
    rw [le_div_iff₀ hQ0, one_mul]; exact h
  have hgeo := s3_geo_ge hdene' 0
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  have hyvf : 1 + 2 * ((eps0Of data0 : ℝ) / 2 ^ Q) + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤
      (yvfOf iv s data0 : ℝ) / 2 ^ Q := by
    have hdp : (0 : ℝ) < (deneOf iv s data0 : ℝ) / 2 ^ Q := by linarith
    have hE' : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
    have h1 : 2 * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) ≤ 2 * (1 + (eps0fOf iv s data0 : ℝ) / 2 ^ Q) *
        ((r21POf iv 0 : ℝ) / 2 ^ Q) * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) / ((deneOf iv s data0 : ℝ) / 2 ^ Q) := by
      exact s3_geo2 hE' hR0 hdp hDe1
    have h2 : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q :=
      le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' hθ') (s3_umul_ge _ _)
    have h3 : (yvfOf iv s data0 : ℝ) / 2 ^ Q = 1 + (geoOf iv s data0 0 : ℝ) / 2 ^ Q +
        (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
      unfold yvfOf; push_cast; rw [add_div, add_div, SQ_cast, div_self hQ0.ne']
    have h4 : 0 ≤ (thtr0Of iv : ℝ) / 2 ^ Q := div_nonneg hthtr hQ0.le
    rw [h3]
    linarith [h1, hgeo, h2, h4, hEf, hdy0']
  have hyvf0 : 0 ≤ yvfOf iv s data0 := by
    have h0' : (0 : ℝ) ≤ 1 + 2 * ((eps0Of data0 : ℝ) / 2 ^ Q) + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by
      have := mul_nonneg (Real.sqrt_nonneg 2) hθ'
      linarith
    exact s3_int_nonneg_of_div (le_trans h0' hyvf)
  have hNb : ‖xIt iv s q0 t i‖ ≤ (yvfOf iv s data0 : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ :=
    le_trans hN1 (mul_le_mul_of_nonneg_right hyvf hvx0.le)
  -- the cut ratio at v̂_0 and at ψ
  have hy : embS 4 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0) t) =
      sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i)) :=
    s3_embS_kfun hC .S (S0op 4 (J0F iv + t)) (fun z _ => Top_mem hN hJ _ (PH_mem z))
      (fun i' j' => M4_eq_inner G2Num.Link.sixjSqR (hC.2.2.1 iv.L) hJ hst i' j') _
  have hyE : embS 4 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0) t) =
      sR iv t • PL 4 iv.L (Op (xIt iv s q0 t i)) := s3_embS_kfun hC k Op hOpH hent _
  have hnst := s3_nst_le h0 hC2 hF h2i (hφi i (by omega)) ht
  rw [hy] at hnst
  have hafr : (afrOf iv s : ℝ) ≤ (TM.lower (ctxOf iv) s.2.2.1[i + 1]! : ℝ) := by
    exact_mod_cast s3_afr_le iv s (j := i) (by omega)
  have hab : (afrOf iv s : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ ≤
      ⟪vhatL iv 0 t, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))⟫_ℝ := by
    have h1 := le_trans hafr hnst
    have h2 : (afrOf iv s : ℝ) / 2 ^ Q ≤ ⟪vhatL iv 0 t, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))⟫_ℝ /
        ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ := by rw [div_le_iff₀ hQ0]; exact h1
    calc (afrOf iv s : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ ≤
        ⟪vhatL iv 0 t, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))⟫_ℝ /
          ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ :=
        mul_le_mul_of_nonneg_right h2 hvx0.le
      _ = _ := div_mul_cancel₀ _ hvx0.ne'
  have hxH : xIt iv s q0 t i ∈ Hinv 4 := embS_mem_Hinv _ _
  have hPx : PL 4 iv.L (xIt iv s q0 t i) = xIt iv s q0 t i := PL_embS hst _
  have hTopN : ∀ z ∈ Hinv 4, ‖Top 4 (J0F iv + t) z‖ ≤ lam 4 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le _ z hz (Top_mem hN hJ z hz) (fun f g hf hg => (stmt_M1H_holds 4 hN _ hJ f g hf hg).1)
  have hOpN : ∀ z ∈ Hinv 4, ‖Op z‖ ≤ lam 4 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le Op z hz (hOpH z hz) hOpM
  have hS0x : ∀ z ∈ Hinv 4, S0op 4 (J0F iv + t) z = Top 4 (J0F iv + t) z := fun z hz => by
    show Top 4 (J0F iv + t) (PH 4 z) = _; rw [PH_of_mem _ hz]
  have hSn0 : 0 ≤ sR iv t * lam 4 (J0F iv + t) 1 := mul_nonneg hsR0 hla1.le
  have hyS : ‖sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))‖ ≤
      sR iv t * lam 4 (J0F iv + t) 1 * ‖xIt iv s q0 t i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_le _ _) (by rw [hS0x _ hxH]; exact hTopN _ hxH)) hs0.le
  have hAi : (aloOf iv s data0 : ℝ) / 2 ^ Q * (1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((yvfOf iv s data0 : ℝ) / 2 ^ Q))
      ≤ (afrOf iv s : ℝ) / 2 ^ Q - Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((lhiOf iv 0 : ℝ) / 2 ^ Q) *
        ((yvfOf iv s data0 : ℝ) / 2 ^ Q) := by
    have h1 := s3_alo_ge hdAl
    have h2 := s3_sq2u (thetaOf iv 0) (yvfOf iv s data0) hθ0 hyvf0
    have h3 := s3_sq2u3 (thetaOf iv 0) (lhiOf iv 0) (yvfOf iv s data0) hθ0 hlh0i hyvf0
    have hal' : (0 : ℝ) ≤ (aloOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hal.le) hQ0.le
    have h4 := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) *
      ((yvfOf iv s data0 : ℝ) / 2 ^ Q) ≤ 1 + (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data0) : ℝ) / 2 ^ Q by
        linarith) hal'
    linarith
  have hal0 : (0 : ℝ) < (aloOf iv s data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hal) hQ0
  have hcut := s3_alo (sigF iv 0 t • phi 4 (J0F iv + t) 1) (vhatL iv 0 t) (xIt iv s q0 t i)
    (sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))) (by rw [norm_sub_rev]; exact hS6) hvx0 hyS hab hNb
    hlh0 hSn0 hal0.le hAi
  -- the truncation leak of x_i
  obtain ⟨htb, hbx0⟩ := trunc_hb h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i (by omega)) (hbeta i (by omega)) ht hnear hs0
  have hbxm := s3_bxmax_ge iv s (j := i) (by omega)
  have hd1 := s3_d1_ge (iv := iv) (s := s) (data := data0) hk0
  have hdE := s3_dE_ge iv s data0
  -- the remaining facts for s3_vcore
  have hψH : sigF iv 0 t • phi 4 (J0F iv + t) 1 ∈ Hinv 4 := (Hinv 4).smul_mem _ (dPhi_mem hN hJ 0)
  have hvH : vhatL iv 0 t ∈ Hinv 4 := embS_mem_Hinv _ _
  have hPv : PL 4 iv.L (vhatL iv 0 t) = vhatL iv 0 t := PL_embS hst _
  have hXH : MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) ∈ Hinv 4 :=
    (Hinv 4).smul_mem _ (topPow_mem hJ i)
  have hTψ : Top 4 (J0F iv + t) (sigF iv 0 t • phi 4 (J0F iv + t) 1) =
      lam 4 (J0F iv + t) 1 • (sigF iv 0 t • phi 4 (J0F iv + t) 1) := by
    rw [map_smul, show phi 4 (J0F iv + t) 1 = dPhi (S0op 4 (J0F iv + t)) 0 from rfl, Top_dPhi hN hJ 0, smul_comm]; rfl
  have hlx : sR iv t * ‖S0op 4 (J0F iv + t) (xIt iv s q0 t i) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))‖ ≤
      (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
        ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t i⟫_ℝ := by
    have hb1 := mul_le_mul_of_nonneg_left htb hs0.le
    have e : sR iv t * ((bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) =
        (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := by
      rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hs0.ne']
    rw [e] at hb1
    have hb2 : (bxOf iv s i : ℝ) / 2 ^ Q ≤ (bxmaxOf iv s : ℝ) / 2 ^ Q :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbxm) hQ0.le
    have hbx' : (0 : ℝ) ≤ (bxOf iv s i : ℝ) / 2 ^ Q := div_nonneg hbx0 hQ0.le
    calc sR iv t * ‖S0op 4 (J0F iv + t) (xIt iv s q0 t i) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))‖ ≤
        (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := hb1
      _ ≤ (bxmaxOf iv s : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := mul_le_mul_of_nonneg_right hb2 hux.le
      _ = (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hK0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hKu (div_nonneg (le_trans hbx' hb2) hK0.le)
  have hvln : VT.Encl (G2Num.L5.hQ iv) (vlnOf iv 0) (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j) := phi0_encl h0 hC2 hF
  have hres := h0 iv hC hC2.2.1 hC2.2.2 #[Kind.TX, Kind.TY] (vlnOf iv 0) _ hvln q (lt_of_lt_of_eq hq rfl)
  rw [hqk] at hres
  have hvnm := vnorm_ge hres ht
  have hkv := s3_embS_kfun hC k Op hOpH hent
    (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j)
  rw [← s3_vhat0_vec iv t] at hkv
  have hPOv : ‖sR iv t • PL 4 iv.L (Op (vhatL iv 0 t))‖ ≤
      (vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! : ℝ) / 2 ^ Q := by
    rw [← hkv, norm_embS hst, s3_norm_vecAt, le_div_iff₀ hQ0]
    exact hvnm
  have htq := s3_tqa_ge iv hq
  have htq2 := s3_sq2u' (lhiOf iv 0) (thetaOf iv 0) hlh0i hθ0
  have hTq : ‖sR iv t • PL 4 iv.L (Op (vhatL iv 0 t))‖ +
      (lhiOf iv 0 : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) ≤ (TqaOf iv : ℝ) / 2 ^ Q := by
    have h4 := div_le_div_of_nonneg_right (show ((vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv)
      #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv 0) + 2 * cQsOf iv : ℤ) : ℝ) ≤
        (TqaOf iv : ℝ) by exact_mod_cast htq) hQ0.le
    push_cast at h4
    rw [add_div, add_div] at h4
    have h5 : (2 : ℝ) * (cQsOf iv : ℝ) / 2 ^ Q = 2 * ((cQsOf iv : ℝ) / 2 ^ Q) := by ring
    rw [h5] at h4
    linarith
  have ham' : (amOf iv s data0 : ℝ) / 2 ^ Q = (aloOf iv s data0 : ℝ) / 2 ^ Q - (d1Of iv s data0 : ℝ) / 2 ^ Q := by
    unfold amOf; push_cast; rw [sub_div]
  have ham0 : (0 : ℝ) < (amOf iv s data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast ham) hQ0
  have hqq : 0 < qFn s.2.1[i + 1]! t := by rw [f2]; exact qpoly_pos hqj ht
  have hT1 : Top 4 (J0F iv + t) (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) =
      MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)) := by rw [map_smul, pow_apply_succ]
  have hTE : Op (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) =
      MIt iv s q0 t i • Op ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) := map_smul Op _ _
  have hx1 : xIt iv s q0 t (i + 1) =
      qFn s.2.1[i + 1]! t • (sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))) := by
    rw [smul_smul]; exact embS_phiIt_succ hC s q0 i hJ
  have hxE : embS 4 (stE iv) (vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t) =
      qFn s.2.1[i + 1]! t • (sR iv t • PL 4 iv.L (Op (xIt iv s q0 t i))) := by
    have e : vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t =
        qFn s.2.1[i + 1]! t • vecAt (nSt iv) (fun t j => if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0) t := s3_vecAt_smul _ _ _ _
    rw [e, embS_smul, hyE]
  obtain ⟨a', b', hv', hv1', hv2'⟩ := s3_dvv_ge hal ham
  have hcore := s3_vcore hJ iv.L Op (sigF iv 0 t • phi 4 (J0F iv + t) 1) (vhatL iv 0 t) (xIt iv s q0 t i)
    (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))
    ((Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t))) (Op ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))))
    (xIt iv s q0 t (i + 1)) (embS 4 (stE iv) (vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t))
    hTopN hOpN hOpsa hTψ hleak hψ1 hψH hvH hPv (by rw [norm_sub_rev]; exact hS6) hxH hPx hXH hψx hψX
    (le_trans hdev hD) hYx hcut hlx hs0 hlh0 hla1.le hcQ0 hd1 hdE (s3_umul_ge _ _) hTq (s3_umul_ge _ _) ham' hal0 ham0
    hT1 hTE hMx hx1 hxE hqq (s3_nfzv_ge hal ham) hv1' hv2'
  refine ⟨hcore.1, fun a0 b0 hab0 => ?_⟩
  rw [hab0] at hv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  exact hcore.2

end G2Num.Cert5c
