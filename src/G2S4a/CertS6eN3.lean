/- N = 3 port of G2S4a.CertS6e generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6e (kernel-only; S6 of the cert chain for core 5c, model 4, part 5): the single-mode angles.
- thtr_abstractN3 (generic): for an eigenvector φ of S (S φ = λ φ, ‖Q S Q‖ ≤ τ < λ, ‖Q S P‖ ≤ c) and unit φS, v in ran P:
  ‖φ - ⟨φS, φ⟩ φS‖ ≤ (β0 + c dk + c B0)/(λ - τ) + B0 when ‖Q S v‖ ≤ β0, sin(φS, v) ≤ dk, ‖P φ - ⟨φS, P φ⟩ φS‖ ≤ B0;
- B_boundN3: Davis-Kahan in coordinates, shift s λ_l, gap of GapCondN3: B ≤ s c (c/(λ - τ))/(gap_l/2^Q);
- thTr_ptN3: ‖φS - ⟨φ, φS⟩ φ‖ ≤ thTr_l/2^Q; theta_ptN3 (sin_triangle) and sgn_ptN3 (the sign sigF3): angles3's two forms.
-/
import G2S4a.CertS6dN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- ★ the truncation angle of an eigenvector against a compressed unit vector (generic) -/
theorem thtr_abstractN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P S : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P)
    (φ φS v : E) (lam τ c B0 β0 dk : ℝ) (hφ : S φ = lam • φ) (hφ1 : ‖φ‖ = 1) (hφS1 : ‖φS‖ = 1) (hPφS : P φS = φS)
    (hv1 : ‖v‖ = 1) (hPv : P v = v)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hlt : τ < lam)
    (hc : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤ c)
    (hleak : ‖((1 : E →L[ℝ] E) - P) (S v)‖ ≤ β0) (hdk : ‖φS - ⟪v, φS⟫_ℝ • v‖ ≤ dk)
    (hB : ‖P φ - ⟪φS, P φ⟫_ℝ • φS‖ ≤ B0) :
    ‖φ - ⟪φS, φ⟫_ℝ • φS‖ ≤ (β0 + c * dk + c * B0) / (lam - τ) + B0 := by
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) hc
  have hD : 0 < lam - τ := sub_pos.mpr hlt
  have hin : ⟪φS, P φ⟫_ℝ = ⟪φS, φ⟫_ℝ := by
    rw [← inner_map_sa P hPsa, hPφS]
  have ha : |⟪φS, φ⟫_ℝ| ≤ 1 := by
    have := abs_real_inner_le_norm φS φ
    rwa [hφS1, hφ1, one_mul] at this
  -- the leak of φS
  have hβ : ‖((1 : E →L[ℝ] E) - P) (S φS)‖ ≤ β0 + c * dk := by
    have hPw : P (φS - ⟪v, φS⟫_ℝ • v) = φS - ⟪v, φS⟫_ℝ • v := by rw [map_sub, map_smul, hPφS, hPv]
    have e : ((1 : E →L[ℝ] E) - P) (S φS) = ⟪v, φS⟫_ℝ • ((1 : E →L[ℝ] E) - P) (S v) +
        (((1 : E →L[ℝ] E) - P) ∘L S ∘L P) (φS - ⟪v, φS⟫_ℝ • v) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPw]
      conv_lhs => rw [show φS = ⟪v, φS⟫_ℝ • v + (φS - ⟪v, φS⟫_ℝ • v) by abel]
      rw [map_add, map_smul, map_add, map_smul]
    rw [e]
    have hav : |⟪v, φS⟫_ℝ| ≤ 1 := by
      have := abs_real_inner_le_norm v φS
      rwa [hv1, hφS1, one_mul] at this
    have h1 : ‖⟪v, φS⟫_ℝ • ((1 : E →L[ℝ] E) - P) (S v)‖ ≤ β0 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hav) hleak
    have h2 : ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L P) (φS - ⟪v, φS⟫_ℝ • v)‖ ≤ c * dk :=
      le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul hc hdk (norm_nonneg _) hc0)
    exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
  -- the Q-part of φ
  have hsplit : P φ = ⟪φS, P φ⟫_ℝ • φS + (P φ - ⟪φS, P φ⟫_ℝ • φS) := by abel
  have hw : P (P φ - ⟪φS, P φ⟫_ℝ • φS) = P φ - ⟪φS, P φ⟫_ℝ • φS := by
    rw [map_sub, map_smul, hPφS, proj_idem P hPP]
  have hQ := norm_Qpart_split_le P S hPP φ lam τ hφ hτ hlt φS (P φ - ⟪φS, P φ⟫_ℝ • φS) ⟪φS, P φ⟫_ℝ hsplit hw
    (β0 + c * dk) c hβ hc
  have hβ0 : 0 ≤ β0 + c * dk := le_trans (norm_nonneg _) hβ
  have ha' : |⟪φS, P φ⟫_ℝ| ≤ 1 := by rw [hin]; exact ha
  have hnum : |⟪φS, P φ⟫_ℝ| * (β0 + c * dk) + c * ‖P φ - ⟪φS, P φ⟫_ℝ • φS‖ ≤ β0 + c * dk + c * B0 := by
    have := mul_le_of_le_one_left hβ0 ha'
    have := mul_le_mul_of_nonneg_left hB hc0
    linarith
  have hQ' : ‖((1 : E →L[ℝ] E) - P) φ‖ ≤ (β0 + c * dk + c * B0) / (lam - τ) :=
    le_trans hQ (div_le_div_of_nonneg_right hnum hD.le)
  -- the decomposition φ - ⟨φS, φ⟩ φS = Q φ + (P φ - ⟨φS, P φ⟩ φS)
  have hdec : φ - ⟪φS, φ⟫_ℝ • φS = ((1 : E →L[ℝ] E) - P) φ + (P φ - ⟪φS, P φ⟫_ℝ • φS) := by
    rw [hin, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    abel
  rw [hdec]
  exact le_trans (norm_add_le _ _) (add_le_add hQ' hB)

/-- the arithmetic of thTr: the generic bound in the certificate's numbers -/
theorem thtr_arithN3 (s lam C T0 Bv Dk G Lo Sc : ℝ) (hs : 0 < s) (hG : 0 < G) (hLo : T0 < Lo) (hΛ : Lo ≤ s * lam)
    (hC : 0 ≤ C) (hBv : 0 ≤ Bv) (hDk : 0 ≤ Dk) (hSc : C * C / (Lo - T0) / G ≤ Sc) :
    (Bv / s + C / s * Dk + C / s * (s * (C / s) * ((C / s) / (lam - T0 / s)) / G)) / (lam - T0 / s) +
        s * (C / s) * ((C / s) / (lam - T0 / s)) / G ≤ (Bv + C * (Dk + Sc)) / (Lo - T0) + Sc := by
  have hD : 0 < s * lam - T0 := by linarith
  have hL : 0 < Lo - T0 := by linarith
  have e1 : lam - T0 / s = (s * lam - T0) / s := by field_simp
  have eB : s * (C / s) * ((C / s) / (lam - T0 / s)) / G = C * C / (s * lam - T0) / G := by
    rw [e1]
    field_simp
  rw [eB]
  have hB0 : C * C / (s * lam - T0) / G ≤ Sc := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hG.le) hSc
    exact div_le_div_of_nonneg_left (mul_nonneg hC hC) hL (by linarith)
  have eT : (Bv / s + C / s * Dk + C / s * (C * C / (s * lam - T0) / G)) / (lam - T0 / s) =
      (Bv + C * Dk + C * (C * C / (s * lam - T0) / G)) / (s * lam - T0) := by
    rw [e1]
    field_simp
  rw [eT]
  have hB0n : 0 ≤ C * C / (s * lam - T0) / G := div_nonneg (div_nonneg (mul_nonneg hC hC) hD.le) hG.le
  have hN : Bv + C * Dk + C * (C * C / (s * lam - T0) / G) ≤ Bv + C * (Dk + Sc) := by
    have := mul_le_mul_of_nonneg_left hB0 hC
    nlinarith
  have hN0 : 0 ≤ Bv + C * (Dk + Sc) := by
    have : 0 ≤ Sc := le_trans hB0n hB0
    positivity
  have h1 : (Bv + C * Dk + C * (C * C / (s * lam - T0) / G)) / (s * lam - T0) ≤ (Bv + C * (Dk + Sc)) / (s * lam - T0) :=
    div_le_div_of_nonneg_right hN hD.le
  have h2 : (Bv + C * (Dk + Sc)) / (s * lam - T0) ≤ (Bv + C * (Dk + Sc)) / (Lo - T0) :=
    div_le_div_of_nonneg_left hN0 hL (by linarith)
  linarith

/-- ★ the Davis-Kahan part of thTr: the P-part of φ against φS, shift s λ_l, gap of GapCond -/
theorem B_boundN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) (hgc : GapCondN3 iv)
    {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) (c τ : ℝ)
    (hc : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ c)
    (hτ : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ τ)
    (hlt : τ < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) (hlpos : 0 < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) :
    ‖PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l) -
        ⟪dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l,
          PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)⟫_ℝ •
          dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l‖ ≤
      sFN3 iv t * c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l - τ)) / ((gapOf iv l : ℝ) / 2 ^ Q) := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hR := hC.2.2.1 iv.L
  obtain ⟨hμpos, hsim⟩ := mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl
  obtain ⟨hemb, hy1, hMy⟩ := phiS_coordN3 hC hJ l hμpos
  have hln : l < nSt iv := by
    by_contra hcn
    have := dLam_PSP_zeroN3 hC hJ l (not_lt.mp hcn)
    linarith
  have hX : Xtil3 iv .S t = sFN3 iv t • M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv) := by
    ext i j
    rw [Xs_entryN3, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hH : (Xtil3 iv Kind.S t).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact Xs_symmN3 hC t hJ j i
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have heig : ∀ j (hj : j < nSt iv), eigR (Xtil3 iv .S t) j = hT.eigenvalues hn ⟨j, hj⟩ := fun j hj => by
    unfold eigR
    rw [dif_pos ⟨hT, hj⟩]
  have hlink := eigR_XtilN3 hC ht hs
  have hTy : Matrix.toEuclideanLin (Xtil3 iv .S t)
      (coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l)) =
      hT.eigenvalues hn ⟨l, hln⟩ •
        coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l) := by
    rw [← heig l hln, hlink l, hX, map_smul, LinearMap.smul_apply, hMy, smul_smul]
  have hsim' : ∀ j : Fin (nSt iv), j ≠ ⟨l, hln⟩ → hT.eigenvalues hn j ≠ hT.eigenvalues hn ⟨l, hln⟩ := by
    intro j hj
    rw [← heig j j.isLt, ← heig l hln, hlink j, hlink l]
    intro he
    exact hsim j (fun h => hj (Fin.ext h)) (mul_left_cancel₀ hs.ne' he)
  obtain ⟨hgg, _, _⟩ := (checks_atN3 hgp hs1).1 l hl
  have hδ : (0 : ℝ) < (gapOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hgg) hQp
  have hgapT : ∀ j : Fin (nSt iv), j ≠ ⟨l, hln⟩ → (gapOf iv l : ℝ) / 2 ^ Q ≤
      |hT.eigenvalues hn j - sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l| := by
    intro j hj
    rw [← heig j j.isLt, hlink j]
    exact gap_trueN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep hgc ht hl j (fun h => hj (Fin.ext h))
  -- the true eigenvector in P_L H
  have hSφ := apply_dPhi _ hG l
  have hφH : dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l ∈ Hinv 3 := by
    have e : dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l =
        (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l)⁻¹ • S0op 3 (G2Num.Link5c.J0F iv + t)
          (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l) := by
      rw [hSφ, smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Top_mem (by norm_num) hJ _ (PH_mem _))
  have hPH : PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l) ∈ Hinv 3 := PL_mem iv.L _ hφH
  have hembx := embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R hR hst _ hPH (proj_idem _ hPP _)
  -- the coordinate residual
  have hres : ‖Matrix.toEuclideanLin (Xtil3 iv .S t) (coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))) -
      (sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) •
        coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))‖ ≤
      sFN3 iv t * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l - τ))) := by
    have he : Matrix.toEuclideanLin (Xtil3 iv .S t) = sFN3 iv t •
        Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv)) := by
      rw [hX, map_smul]
    rw [he, LinearMap.smul_apply, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    -- embS3 of the coordinate residual is the residual of P φ for P S0 P
    have h1 := PL_S0_embS3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst (coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)))
    rw [hembx] at h1
    have h2 : embS3 (stE iv) (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv))
        (coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))) -
        dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l • coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))) =
        PL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))) -
          dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l • PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l) := by
      rw [embS_sub'N3, embS_smul'N3, hembx, ← h1]
    rw [← norm_embSN3 hst, h2]
    have hc' : ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L ((1 : _ →L[ℝ] _) - PL 3 iv.L)‖ ≤ c := by
      rw [norm_PSQ_eqN3 _ _ hPsa hG.2.1]
      exact hc
    have hr := resid_Ppart_le (PL 3 iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hPP _ _ hSφ c hc'
    have hq := norm_Qpart_le (PL 3 iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hPP _ _ τ hSφ hτ hlt
    have hφ1 := dPhi_unit_of_pos _ hG l hlpos
    have hqs : ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)))‖ ≤ c := by
      have := ContinuousLinearMap.le_opNorm (QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L)
        (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)
      rw [hφ1, mul_one] at this
      exact le_trans this hc
    have hD : 0 < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l - τ := sub_pos.mpr hlt
    have hc0 : 0 ≤ c := le_trans (norm_nonneg _) hc
    refine le_trans hr (mul_le_mul_of_nonneg_left (le_trans hq (div_le_div_of_nonneg_right hqs hD.le)) hc0)
  have hdk := sin_eigvec_leN3 hn hT ⟨l, hln⟩ _ hy1 hTy hsim'
    (coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)))
    (sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) _ hδ hgapT
  -- back to L²
  have hinner : ⟪dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l,
      PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)⟫_ℝ =
      ⟪coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l),
        coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))⟫_ℝ := by
    conv_lhs => rw [← hemb, ← hembx]
    exact inner_embE_embE (orthonormal_eS_enumN3 hst) _ _
  have hdiff : PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l) -
      ⟪dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l,
        PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)⟫_ℝ •
        dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l =
      embS3 (stE iv) (coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l)) -
        ⟪coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l),
          coordS3 (stE iv) (PL 3 iv.L (dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l))⟫_ℝ •
          coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l)) := by
    rw [embS_sub'N3, embS_smul'N3, hemb, hembx, hinner]
  rw [hdiff, norm_embSN3 hst]
  refine le_trans hdk (div_le_div_of_nonneg_right ?_ hδ.le)
  calc _ ≤ _ := hres
    _ = sFN3 iv t * c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l - τ)) := by ring

end G2S4a.Cert

#check @G2S4a.Cert.thtr_abstractN3
#check @G2S4a.Cert.B_boundN3
