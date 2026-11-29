/- N = 3 port of G2S4a.CertS6a generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6a (kernel-only; S6 of the cert chain for core 5c, model 4, part 1): the facts the angle bounds share.
- memAt_subN3: a difference of Taylor models holds the difference of held values;
- sin_eigvec_leN3: Davis-Kahan for a unit eigenvector y of a simple eigenvalue (finite dimension):
  ‖x - ⟨y,x⟩ y‖ ≤ ‖T x - ρ x‖/δ when every other eigenvalue is at least δ away from ρ;
- at a t of a certified interval: s μ_k is held by lamT_k (k < 4); μ_0 > μ_1 > μ_2 > μ_3 > μ_4 (orderOkOf); μ_l (l < 4) is
  simple and positive (μ_k = dLam (P_L S0 P_L) k, s = sFN3 iv t);
- phiS_coordN3: the deflation eigenvector φS of P_L S0 P_L at a positive eigenvalue is embS3 of a unit eigenvector of M3.
-/
import G2S4a.CertS5bN3
import G2S4a.GenLA5

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-! ### generic facts -/

theorem memAt_subN3 {f g : TM} {t x y : ℝ} (hf : TMMemAt f t x) (hg : TMMemAt g t y) : TMMemAt (f - g) t (x - y) := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, hx⟩ := hf
  obtain ⟨β0, β1, β2, σ, k0, k1, k2, hσ, hy⟩ := hg
  refine ⟨α0 + -β0, α1 + -β1, α2 + -β2, ρ + -σ, SI.mem_add h0 (SI.mem_neg k0), SI.mem_add h1 (SI.mem_neg k1),
    SI.mem_add h2 (SI.mem_neg k2), SI.mem_add hρ (SI.mem_neg hσ), ?_⟩
  rw [hx, hy]
  ring

/-- ★ Davis-Kahan for a unit eigenvector of a simple eigenvalue -/
theorem sin_eigvec_leN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (l : Fin n) (y : E) (hy : ‖y‖ = 1)
    (hTy : T y = hT.eigenvalues hn l • y) (hsim : ∀ j, j ≠ l → hT.eigenvalues hn j ≠ hT.eigenvalues hn l)
    (x : E) (ρ δ : ℝ) (hδ : 0 < δ) (hgap : ∀ j, j ≠ l → δ ≤ |hT.eigenvalues hn j - ρ|) :
    ‖x - ⟪y, x⟫_ℝ • y‖ ≤ ‖T x - ρ • x‖ / δ := by
  have hyj : ∀ j, j ≠ l → ⟪hT.eigenvectorBasis hn j, y⟫_ℝ = 0 := by
    intro j hj
    have h1 : ⟪hT.eigenvectorBasis hn j, T y⟫_ℝ = hT.eigenvalues hn l * ⟪hT.eigenvectorBasis hn j, y⟫_ℝ := by
      rw [hTy, real_inner_smul_right]
    have h2 := inner_eig_apply hn hT y j
    have h3 : (hT.eigenvalues hn j - hT.eigenvalues hn l) * ⟪hT.eigenvectorBasis hn j, y⟫_ℝ = 0 := by
      rw [sub_mul]
      linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) (hsim j hj)
    · exact h
  have hyx : ⟪y, x⟫_ℝ = ⟪hT.eigenvectorBasis hn l, y⟫_ℝ * ⟪hT.eigenvectorBasis hn l, x⟫_ℝ := by
    rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner y x, Finset.sum_eq_single l]
    · rw [real_inner_comm]
    · intro j _ hj
      rw [real_inner_comm, hyj j hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hyl : ⟪hT.eigenvectorBasis hn l, y⟫_ℝ ^ 2 = 1 := by
    have h := norm_sq_eq_sum_eig hn hT y
    rw [hy, Finset.sum_eq_single l (fun j _ hj => by rw [hyj j hj]; ring)
      (fun h => absurd (Finset.mem_univ l) h)] at h
    linarith
  have hx2 := norm_sq_eq_sum_eig hn hT x
  have hsplit : ∑ i, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 =
      ⟪hT.eigenvectorBasis hn l, x⟫_ℝ ^ 2 + ∑ i ∈ ({l} : Finset (Fin n))ᶜ, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
    rw [← Finset.sum_add_sum_compl {l}, Finset.sum_singleton]
  have hdk := sin_theta_vec_set hn hT x ρ {l} hδ (fun i hi => hgap i (fun h => hi (Finset.mem_singleton.mpr h)))
  have hnorm : ‖x - ⟪y, x⟫_ℝ • y‖ ^ 2 = ‖x‖ ^ 2 - ⟪y, x⟫_ℝ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hy, real_inner_smul_right, real_inner_comm x y]
    rw [mul_one, sq_abs]
    ring
  have key : ‖x - ⟪y, x⟫_ℝ • y‖ ^ 2 ≤ (‖T x - ρ • x‖ / δ) ^ 2 := by
    rw [hnorm, hx2, hsplit, hyx, mul_pow, hyl, one_mul]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hδ.le) two_ne_zero).mp key

/-! ### the compressed eigenvalues at t -/

/-- the order of the four frames and the checks used by S6 at one t -/
theorem s6_baseN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    0 < sFN3 iv t := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  exact s_pos_of_orderN3 hcw (rho_orderN3 h1 hC2 hfr hgp hs1 hord ht 0 1 (by norm_num) (by norm_num))

/-- ★ s μ_k is held by lamT_k at t -/
theorem smu_memAtN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) {iv : IvData} (hC2 : HypC2_3 iv)
    (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    TMMemAt (lamTOf iv k) t
      (sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k) := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  have hρ := rho_orderN3 h1 hC2 hfr hgp hs1 hord ht
  have hm := (s3_coreN3 h1 h2 hC2 hfr hgp hsep ht hρ k hk).1
  rw [eigR_XtilN3 hC2.1 ht hs k] at hm
  obtain ⟨hck, _, _⟩ := checks_atN3 hgp hs1
  obtain ⟨hg, hd, hr⟩ := hck k hk
  have hrad := rad_boundN3 hg hd hr
  have htr0 := trR_nonnegN3 hr
  have hle : |sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k - rhoR3 iv k t| ≤
      (radTN3 iv k : ℝ) / 2 ^ Q := by
    have : ktRN3 iv k ≤ (radTN3 iv k : ℝ) / 2 ^ Q := by linarith
    exact le_trans hm this
  rw [lamTOf_eqN3]
  exact memAt_addballN3 (h1 iv hC2 hfr k hk).2.1 ht ((le_div_iff₀ hQp).mp hle)

/-- ★ the compressed eigenvalues: μ_0 > μ_1 > μ_2 > μ_3 > μ_4 -/
theorem mu_strictN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    (∀ k < 3, dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (k + 1) <
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k) ∧
    dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 4 <
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 3 := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  have hord' := hord
  simp only [orderOkOf, Bool.and_eq_true, decide_eq_true_eq] at hord'
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hord'
  have step : ∀ k : ℕ, k < 3 →
      (0 : ℤ) < TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv (k + 1)) →
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (k + 1) <
        dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k := by
    intro k hk hlow
    have hm := memAt_subN3 (smu_memAtN3 h1 h2 hC2 hfr hgp hs1 hord hsep ht (k := k) (by omega))
      (smu_memAtN3 h1 h2 hC2 hfr hgp hs1 hord hsep ht (k := k + 1) (by omega))
    have e : (TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv (k + 1)) : ℝ) ≤
        (sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k -
          sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (k + 1)) * 2 ^ Q :=
      lower_le_memAtN3 hm ht
    have h0 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv (k + 1)) : ℝ) := by exact_mod_cast hlow
    have h3 := (mul_pos_iff_of_pos_right hQp).mp (lt_of_lt_of_le h0 e)
    rw [← mul_sub] at h3
    have h4 := (mul_pos_iff_of_pos_left hs).mp h3
    linarith
  refine ⟨fun k hk => ?_, ?_⟩
  · interval_cases k
    · exact step 0 (by norm_num) o1
    · exact step 1 (by norm_num) o2
    · exact step 2 (by norm_num) o3
  · -- s μ_3 ≥ llo_3 > lam5full ≥ lam5 ≥ eig_4 = s μ_4
    have hllo := (S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht).2.2.2.2 3 (by norm_num)
    have h2t := h2 iv hC2 hfr t ht
    rw [eigR_XtilN3 hC2.1 ht hs 4] at h2t
    obtain ⟨_, hl5, _⟩ := checks_atN3 hgp hs1
    have hl := l5_genN3 (lam5Of iv) (tausOf iv) (cQ2Of iv) _ (cQ2_memN3 iv) hl5
    have hy0 : 0 ≤ ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q) := by
      have : ((tausOf iv : ℤ) : ℝ) < (lam5Of iv : ℝ) := by exact_mod_cast hl5
      exact div_nonneg (mul_self_nonneg _) (div_nonneg (by linarith) hQp.le)
    have hfull : (lam5Of iv : ℝ) / 2 ^ Q ≤ (lam5fullOf iv : ℝ) / 2 ^ Q := by
      rw [lam5fullOf_eqN3, Int.cast_max]
      exact le_trans (by linarith) (div_le_div_of_nonneg_right (le_max_left _ _) hQp.le)
    have ho4 : (lam5fullOf iv : ℝ) / 2 ^ Q < (lloOf iv 3 : ℝ) / 2 ^ Q :=
      div_lt_div_of_pos_right (by exact_mod_cast o4) hQp
    have h5 : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 4 <
        sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 3 := by linarith
    exact lt_of_mul_lt_mul_left h5 hs.le

/-- ★ μ_l (l < 4) is simple and positive -/
theorem mu_simple_posN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3)
    (hcq : G2Num.L5.stmt_cQ3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true)
    {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) :
    0 < dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l ∧
    ∀ j, j ≠ l → dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j ≠
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l := by
  have hJ := pos_of_InIN3 hC2.1 ht
  have hG := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t))
    (S0op_good (by norm_num) hJ)
  have hanti := dLam_antitone _ hG
  obtain ⟨hst, h43⟩ := mu_strictN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht
  have h01 := hst 0 (by norm_num)
  have h12 := hst 1 (by norm_num)
  have h23 := hst 2 (by norm_num)
  have h4nn := dLam_nonneg _ hG 4
  -- strict decrease up to index 4
  have hlt : ∀ a b : ℕ, a < b → a < 4 →
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) b <
        dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) a := by
    intro a b hab ha
    have hb4 : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) b ≤
        dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a + 1) := hanti (by omega)
    have ha1 : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a + 1) <
        dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) a := by
      interval_cases a
      · exact h01
      · exact h12
      · exact h23
      · exact h43
    linarith
  refine ⟨?_, fun j hj => ?_⟩
  · have : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 4 <
        dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l := hlt l 4 hl hl
    linarith
  · rcases lt_or_gt_of_ne hj with h | h
    · exact ne_of_gt (hlt j l h (by omega))
    · exact ne_of_lt (hlt l j h hl)

/-! ### the compressed eigenvector in coordinates -/

theorem embS_smul'N3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    embS3 st (c • y) = c • embS3 st y := embE_smul _ c y

/-- ★ φS = dPhi (P_L S0 P_L) l at a positive eigenvalue is embS of a unit eigenvector of M4 -/
theorem phiS_coordN3 {iv : IvData} (hC : HypC3 iv) {J : ℝ} (hJ : 0 < J) (l : ℕ)
    (hpos : 0 < dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l) :
    embS3 (stE iv) (coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l)) =
        dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l ∧
      ‖coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l)‖ = 1 ∧
      Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv))
          (coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l)) =
        dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l •
          coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l) := by
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hG := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 J) (S0op_good (by norm_num) hJ)
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hφ := apply_dPhi _ hG l
  have hunit := dPhi_unit_of_pos _ hG l hpos
  have hne : dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l ≠ 0 := hpos.ne'
  -- φS = μ⁻¹ • P S0 P φS lies in P_L H
  have hval : dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l =
      (dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l)⁻¹ •
        (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l) := by
    rw [hφ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hH : dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l ∈ Hinv 3 := by
    rw [hval]
    refine Submodule.smul_mem _ _ ?_
    show PL 3 iv.L (S0op 3 J (PL 3 iv.L (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l))) ∈ Hinv 3
    exact PL_mem iv.L _ (Top_mem (by norm_num) hJ _ (PH_mem _))
  have hPφ : PL 3 iv.L (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l) = dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l := by
    rw [hval, map_smul]
    congr 1
    show PL 3 iv.L (PL 3 iv.L (S0op 3 J (PL 3 iv.L _))) = PL 3 iv.L (S0op 3 J (PL 3 iv.L _))
    exact proj_idem _ hPP _
  have hemb := embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R hR hst _ hH hPφ
  refine ⟨hemb, ?_, ?_⟩
  · rw [← norm_embSN3 hst, hemb, hunit]
  · have h1 := PL_S0_embS3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst (coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l))
    rw [← PL_embSN3 hst (coordS3 (stE iv) _), hemb] at h1
    have h2 : (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l) =
        PL 3 iv.L (S0op 3 J (PL 3 iv.L (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l))) := rfl
    rw [← h2, hφ] at h1
    have h3 : embS3 (stE iv) (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv))
        (coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l))) =
        embS3 (stE iv) (dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l •
          coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) l)) := by
      rw [embS_smul'N3, hemb, ← h1]
    have h4 := congrArg (coordS3 (stE iv)) h3
    rwa [coordS_embSN3 hst, coordS_embSN3 hst] at h4

end G2S4a.Cert

#check @G2S4a.Cert.sin_eigvec_leN3
#check @G2S4a.Cert.mu_simple_posN3
#check @G2S4a.Cert.phiS_coordN3
