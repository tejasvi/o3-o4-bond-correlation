/- N = 3 port of G2S4a.CertS6d generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6d (kernel-only; S6 of the cert chain for core 5c, model 4, part 4): the truncation half thTr of the single-mode
angles. At a t of a certified interval and l < 4, with φ = phi (l+1) = dPhi S0 l and φS = dPhi (P_L S0 P_L) l:
‖φS - ⟨φ, φS⟩ φ‖ ≤ thTr_l/2^Q. The sine is at most ‖Q φ‖ + B, B = ‖P φ - ⟨φS, P φ⟩ φS‖.
- ‖Q φ‖ ≤ (|a| β + c B)/(λ - τ) (VecMode3), β bounding ‖Q S φS‖ ≤ ‖Q S v̂_l‖ + c thDK, s‖Q S v̂_l‖ ≤ bv_l (L5 stmt_betaV3
  with G2Num.Link.sixjR G2Num.Link.three0R facts, the frame's coordinate bounds absMax, the scale);
- B: Davis-Kahan in coordinates with shift s λ_l (simple eigenvalue s μ_l of X~), gap gapOf_l by the condition GapCondN3 of
  the gapCondOkOf (STOP 4), residual s‖P S Q φ‖ ≤ s c ‖Q φ‖ ≤ s c²/(λ - τ).
-/
import G2S4a.S6N3Help
import G2S4a.CertS6cN3
import G2Num.SixjLinkProps
import G2Num.L5StmtsV

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- the gap condition of STOP 4 (the gapCondOkOf, in the form it decides) -/
def GapCondN3 (iv : IvData) : Prop :=
  ∀ l < 4, (0 < l → gapOf iv l ≤ TM.lower (ctxOf iv) (lamTOf iv (l - 1) - lamTOf iv l)) ∧
    (l < 3 → gapOf iv l ≤ TM.lower (ctxOf iv) (lamTOf iv l - lamTOf iv (l + 1))) ∧
    (l = 3 → gapOf iv 3 ≤ lloOf iv 3 - lam5fullOf iv)

/-! ### generic facts -/

theorem norm_PSQ_eqN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P S : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hS : IsSelfAdjoint S) :
    ‖P ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ = ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ := by
  have hQ : IsSelfAdjoint ((1 : E →L[ℝ] E) - P) := by
    rw [IsSelfAdjoint, star_sub, star_one, hPsa.star_eq]
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (P ∘L S ∘L ((1 : E →L[ℝ] E) - P)),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hPsa.adjoint_eq, hS.adjoint_eq,
    hQ.adjoint_eq, ContinuousLinearMap.comp_assoc]

theorem sin_symmN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : ‖u - ⟪v, u⟫_ℝ • v‖ = ‖v - ⟪u, v⟫_ℝ • u‖ := by
  have h1 : ‖u - ⟪v, u⟫_ℝ • v‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, hu, real_inner_smul_right, real_inner_comm v u]
    rw [mul_one, sq_abs]
    ring
  have h2 : ‖v - ⟪u, v⟫_ℝ • u‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, hu, real_inner_smul_right]
    rw [mul_one, sq_abs]
    rw [real_inner_comm u v]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)

theorem mem_absMax'N3 {a : IVec} {n : ℕ} {x : ℕ → ℝ} (ha : a.Mem n x) {i : ℕ} (hi : i < n) :
    |x i| * 2 ^ P ≤ ((IVec.absMax a)[i]! : ℝ) := by
  obtain ⟨hlo, _, hb⟩ := ha
  obtain ⟨h1, h2⟩ := hb i hi
  have hP : (0 : ℝ) < 2 ^ P := pow_pos (by norm_num) P
  unfold IVec.absMax
  rw [zipI_get _ _ _ (by rw [hlo]; exact hi), Int.cast_natCast, Nat.cast_max, natAbs_cast_realN3, natAbs_cast_realN3]
  rw [← abs_of_pos hP, ← abs_mul]
  rcases abs_cases (x i * 2 ^ P) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact le_trans (le_abs_self _) (le_trans (abs_le_abs h2 (by linarith)) (le_max_right _ _))
  · rw [h]
    have : -(x i * 2 ^ P) ≤ |(a.lo[i]! : ℝ)| := by
      rw [abs_of_neg (lt_of_le_of_lt h1 (by linarith))]
      linarith
    exact le_trans this (le_max_left _ _)

/-! ### the states of the CT grid -/

theorem stEnum_stOf'N3 {iv : IvData} (hm : iv.model = 3) : StEnum (stOf iv) (stE iv) := by
  have hst : stOf iv = statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) := by
    unfold stOf
    rw [if_pos (by simp [hm])]
  have ht : (stOf iv).t = (G2Num.StripS.buildStruct iv.L 0).ts := by
    rw [hst, show (statesOf3 (G2Num.StripS3.buildStruct3 iv.L P)).t = (G2Num.StripS3.buildStruct3 iv.L P).ts from rfl,
      G2S4a.L53V.buildStruct3_ts, G2S4a.L53.buildStruct_ts]
  have hh : (stOf iv).h = (G2Num.StripS.buildStruct iv.L 0).hs := by
    rw [hst, show (statesOf3 (G2Num.StripS3.buildStruct3 iv.L P)).h = (G2Num.StripS3.buildStruct3 iv.L P).hs from rfl,
      G2S4a.L53V.buildStruct3_hs, G2S4a.L53.buildStruct_hs]
  have hb : (stOf iv).b = (G2Num.StripS.buildStruct iv.L 0).bs := by
    rw [hst, show (statesOf3 (G2Num.StripS3.buildStruct3 iv.L P)).b = (G2Num.StripS3.buildStruct3 iv.L P).bs from rfl,
      G2S4a.L53V.buildStruct3_bs, G2S4a.L53.buildStruct_bs]
  have hlen : ∀ (A : Array ℕ) (f : ℕ × ℕ × ℕ → ℕ), A.toList = (G2S4a.L53.admTriples iv.L).map f →
      A.size = nSt iv := by
    intro A f hA
    have h1 := congrArg List.length hA
    have h2 := congrArg List.length (G2S4a.L53.ts_toList iv.L 0)
    rw [Array.length_toList, List.length_map] at h1 h2
    rw [h1, ← h2]
    rfl
  intro j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht, hlen _ _ (G2S4a.L53.ts_toList iv.L 0)]
    exact j.isLt
  · rw [hh, hlen _ _ (G2S4a.L53.hs_toList iv.L 0)]
    exact j.isLt
  · rw [hb, hlen _ _ (G2S4a.L53.bs_toList iv.L 0)]
    exact j.isLt
  · rw [ht, hh, hb]
    rfl

theorem ctOf_eqN3 (iv : IvData) : ctOf iv = ctOfL iv (cfOf iv) (stOf iv) := by
  have e1 : ctOf iv = mkCT iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv) := rfl
  rw [e1, tcC_eqN3]
  rfl

/-! ### the certificate quantities of the angle -/

theorem bvOf_defN3 : bvOf = fun iv l => umul (beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax) (scOf iv) := rfl
theorem schurOf_defN3 : schurOf = fun iv k =>
    (cQ2Of iv / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) / SI.pt (gapOf iv k)).hi := rfl
theorem thTrOf_defN3 : thTrOf = fun iv k =>
    ((SI.pt (bvOf iv k) + SI.pt (cQsOf iv) * (SI.pt (thDKOf iv k) + SI.pt (schurOf iv k))) /
      (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) + SI.pt (schurOf iv k)).hi := rfl

theorem schur_genN3 (c2 : SI) (y : ℝ) (hc2 : c2.Mem y) (ll ta g : ℤ) (hlt : ta < ll) (hg : 0 < g) :
    y / (((ll : ℝ) - ta) / 2 ^ Q) / ((g : ℝ) / 2 ^ Q) ≤ ((c2 / (SI.pt ll - SI.pt ta) / SI.pt g).hi : ℝ) / 2 ^ Q := by
  have h4 := SI.mem_sub (SI.mem_pt ll) (SI.mem_pt ta)
  have h5 := SI.mem_div hc2 h4 (Or.inl (by show (0 : ℤ) < ll - ta; omega))
  have h6 := SI.mem_div h5 (SI.mem_pt g) (Or.inl (by rw [pt_loN3]; exact hg))
  have h7 := divQ_le_of_memN3 h6
  rw [← sub_div] at h7
  exact h7

theorem thtr_genN3 (bv cq dk sc ll ta : ℤ) (hlt : ta < ll) :
    ((bv : ℝ) / 2 ^ Q + (cq : ℝ) / 2 ^ Q * ((dk : ℝ) / 2 ^ Q + (sc : ℝ) / 2 ^ Q)) / (((ll : ℝ) - ta) / 2 ^ Q) +
        (sc : ℝ) / 2 ^ Q ≤
      (((SI.pt bv + SI.pt cq * (SI.pt dk + SI.pt sc)) / (SI.pt ll - SI.pt ta) + SI.pt sc).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_add (SI.mem_pt dk) (SI.mem_pt sc)
  have h2 := SI.mem_mul (SI.mem_pt cq) h1
  have h3 := SI.mem_add (SI.mem_pt bv) h2
  have h4 := SI.mem_sub (SI.mem_pt ll) (SI.mem_pt ta)
  have h5 := SI.mem_div h3 h4 (Or.inl (by show (0 : ℤ) < ll - ta; omega))
  have h6 := SI.mem_add h5 (SI.mem_pt sc)
  have h7 := divQ_le_of_memN3 h6
  rw [← sub_div] at h7
  exact h7

/-! ### the leak of the normalized frame -/

theorem norm_vhatLN3 {iv : IvData} {l : ℕ} {t : ℝ} (hv : 0 < ‖vEN3 iv l t‖) : ‖vhatL3 iv l t‖ = 1 := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [show vhatL3 iv l t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv l t)) from rfl, norm_embSN3 hst, xhat_eqN3, norm_smul,
    norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']

/-- ★ the scaled leak of the normalized frame: s ‖Q_L S0 v̂_l‖ ≤ bv_l/2^Q -/
theorem leak_vhatN3 (h1 : stmt_S1_frame2_3) (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv)
    (hfr : frameOk iv = true) (htr : truncOk iv = true) (hgrid : iv.grid.signed = false) {l : ℕ} (hl : l < 4)
    (hbeta : beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG) {t : ℝ} (ht : InI iv t) :
    sFN3 iv t * ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (vhatL3 iv l t))‖ ≤ (bvOf iv l : ℝ) / 2 ^ Q := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hh : 0 ≤ G2Num.L5.hQ iv := by
    unfold G2Num.L5.hQ
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hs0 : 0 ≤ sFN3 iv t := mul_nonneg (pow_nonneg hcw 5) (Real.exp_pos _).le
  have hvl : (vlnOf iv l).Encl (G2Num.L5.hQ iv) (nSt iv)
      (fun τ i => 1 / Real.sqrt (dotR (vFr iv l τ) (vFr iv l τ)) * G2Num.S3L.vFn iv l τ i) :=
    encl_vsmul (TM.encl_invsqrt hh (h1 iv hC2 hfr l hl).1 (G2Num.S3L.frameOk_margin iv hfr l hl))
      (G2S4a.Cert.frame_enclN3 iv hC l hl)
  have hxaB : ∀ j : Fin (nSt iv), |⟪eS3 (stE iv j), vhatL3 iv l t⟫_ℝ| * 2 ^ P ≤
      (((vrange (ctxOf iv) (vlnOf iv l)).absMax)[j.val]! : ℝ) := by
    intro j
    have hb := mem_absMax'N3 (mem_vrange hvl ht) j.isLt
    have hv : ⟪eS3 (stE iv j), vhatL3 iv l t⟫_ℝ =
        1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) * G2Num.S3L.vFn iv l t j := by
      rw [show vhatL3 iv l t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv l t)) from rfl, inner_eS_embSN3 hst]
      show vhat iv l t j = _
      unfold vhat normR
      rw [div_eq_inv_mul, one_div]
      rfl
    rw [hv]
    exact hb
  simp only [truncOk, Bool.and_eq_true] at htr
  have htc : (tcOf iv (cfOf iv)).ok = true := by rw [← tcC_eqN3]; exact htr.1
  have hβ := hbV (fun L => hC.2.2.1 L) three0R_link_admN3 iv (cfOf iv)
    (stOf iv) (stE iv) (hyp4_ofN3 hC) htc hgrid hst (stEnum_stOf'N3 hC.1) _ (mem_Ivl_of_InIN3 hC ht) (vhatL3 iv l t)
    (embS_mem_HinvN3 _ _) (PL_embSN3 hst _) _ (fun j => by rw [abs_inner_eS_eS3N3]; exact hxaB j) (by rw [← ctOf_eqN3]; exact hbeta)
  rw [← ctOf_eqN3] at hβ
  have e : bvOf iv l = umul (beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax) (scOf iv) :=
    congrFun (congrFun bvOf_defN3 iv) l
  rw [e]
  exact umul_scaleN3 _ _ _ _ hs0 (s_le_scN3 hC2 ht) (norm_nonneg _) hβ

/-! ### the gap of the Schur rotation -/

/-- ★ GapCond: every compressed eigenvalue other than μ_l is gap_l/2^Q away from the true s λ_l -/
theorem gap_trueN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) (hgc : GapCondN3 iv)
    {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) (j : ℕ) (hj : j ≠ l) :
    (gapOf iv l : ℝ) / 2 ^ Q ≤ |sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j -
      sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l| := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC2.1 ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  obtain ⟨hmemT, h5, _, _, _⟩ := S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht
  have hG := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t))
    (S0op_good (by norm_num) hJ)
  have hanti := dLam_antitone _ hG
  obtain ⟨g1, g2, g3⟩ := hgc l hl
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · -- j < l: s μ_j ≥ s μ_{l-1} and lamT_{l-1} - lamT_l bounds s μ_{l-1} - s λ_l
    have hl1 : 0 < l := by omega
    have hm := memAt_subN3 (smu_memAtN3 h1 h2 hC2 hfr hgp hs1 hord hsep ht (k := l - 1) (by omega)) (hmemT l hl)
    have e : (TM.lower (ctxOf iv) (lamTOf iv (l - 1) - lamTOf iv l) : ℝ) ≤
        (sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (l - 1) -
          sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) * 2 ^ Q := lower_le_memAtN3 hm ht
    have hg : (gapOf iv l : ℝ) ≤ (TM.lower (ctxOf iv) (lamTOf iv (l - 1) - lamTOf iv l) : ℝ) := by
      exact_mod_cast g1 hl1
    have hmono : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (l - 1) ≤
        sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j :=
      mul_le_mul_of_nonneg_left (hanti (by omega)) hs.le
    rw [div_le_iff₀ hQp]
    refine le_trans (le_trans hg e) ?_
    refine mul_le_mul_of_nonneg_right ?_ hQp.le
    exact le_trans (by linarith) (le_abs_self _)
  · by_cases hl3 : l < 3
    · -- j > l, l < 3: s μ_j ≤ s μ_{l+1} and lamT_l - lamT_{l+1} bounds s λ_l - s μ_{l+1}
      have hm := memAt_subN3 (hmemT l hl) (smu_memAtN3 h1 h2 hC2 hfr hgp hs1 hord hsep ht (k := l + 1) (by omega))
      have e : (TM.lower (ctxOf iv) (lamTOf iv l - lamTOf iv (l + 1)) : ℝ) ≤
          (sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l -
            sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (l + 1)) * 2 ^ Q :=
        lower_le_memAtN3 hm ht
      have hg : (gapOf iv l : ℝ) ≤ (TM.lower (ctxOf iv) (lamTOf iv l - lamTOf iv (l + 1)) : ℝ) := by
        exact_mod_cast g2 hl3
      have hmono : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j ≤
          sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (l + 1) :=
        mul_le_mul_of_nonneg_left (hanti (by omega)) hs.le
      rw [div_le_iff₀ hQp]
      refine le_trans (le_trans hg e) ?_
      refine mul_le_mul_of_nonneg_right ?_ hQp.le
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · -- l = 3, j ≥ 4: s λ_3 ≥ llo_3 and s μ_j ≤ s μ_4 ≤ s λ_4 ≤ lam5full
      have hl3' : l = 3 := by omega
      subst hl3'
      have hllo : (lloOf iv 3 : ℝ) ≤ sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 * 2 ^ Q := by
        rw [lloOf_eqN3]
        exact lower_le_memAtN3 (hmemT 3 (by norm_num)) ht
      have hg : (gapOf iv 3 : ℝ) ≤ (lloOf iv 3 : ℝ) - (lam5fullOf iv : ℝ) := by
        have := g3 rfl
        exact_mod_cast this
      have hj4 : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j ≤
          sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 4 := by
        refine mul_le_mul_of_nonneg_left ?_ hs.le
        exact le_trans (hanti (by omega)) (dLam_PL_le (by norm_num) hJ iv.L 4)
      have h5' : sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 4 * 2 ^ Q ≤ (lam5fullOf iv : ℝ) := by
        rw [← le_div_iff₀ hQp]
        exact h5
      rw [div_le_iff₀ hQp, abs_sub_comm]
      have h6 : (gapOf iv 3 : ℝ) ≤ (sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 -
          sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j) * 2 ^ Q := by
        have := mul_le_mul_of_nonneg_right hj4 hQp.le
        rw [sub_mul]
        linarith
      exact le_trans h6 (mul_le_mul_of_nonneg_right (le_abs_self _) hQp.le)

end G2S4a.Cert

#check @G2S4a.Cert.leak_vhatN3
#check @G2S4a.Cert.gap_trueN3
