/- N = 3 port of G2S4a.CertS6f generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6f (kernel-only; S6 of the cert chain for core 5c, model 4, part 6): the single-mode angle bounds at a t of a
certified interval and l < 4: thTr_ptN3 (‖φS - ⟨φ, φS⟩ φ‖ ≤ thTr_l), theta_ptN3 (the sine form ‖v̂_l - ⟨φ, v̂_l⟩ φ‖ ≤ θ_l, by
sin_triangle through φS) and sgn_ptN3 (‖v̂_l - sigF3 φ‖ ≤ √2 θ_l), with φ = phi (l+1), φS = dPhi (P_L S0 P_L) l.
-/
import G2S4a.CertS6eN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- the three unit vectors of the angle at t -/
theorem s6_unitsN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true)
    {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) :
    ‖vhatL3 iv l t‖ = 1 ∧ ‖dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l‖ = 1 ∧
      ‖phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ = 1 ∧
      (tausOf iv : ℝ) / 2 ^ Q < sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l ∧
      (lloOf iv l : ℝ) / 2 ^ Q ≤ sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l ∧
      0 < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  obtain ⟨hmemT, _, _, _, _⟩ := S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hGc := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  obtain ⟨hck, _, htau0⟩ := checks_atN3 hgp hs1
  obtain ⟨_, hdd, _⟩ := hck l hl
  -- the frame norm
  have hnorm : (denloOf iv l : ℝ) / 2 ^ Q ≤ ‖vEN3 iv l t‖ ^ 2 := by
    rw [normsq_vEN3, div_le_iff₀ hQp]
    exact TM.lower_le (h1 iv hC2 hfr l hl).1 ht
  have hdposR : (0 : ℝ) < (denloOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdd) hQp
  have hvpos : 0 < ‖vEN3 iv l t‖ := by
    have h0 := hdposR.trans_le hnorm
    refine lt_of_le_of_ne (norm_nonneg _) (fun h => ?_)
    rw [← h] at h0
    norm_num at h0
  -- the true eigenvalue
  have hllo : tausOf iv < lloOf iv l :=
    of_decide_eq_true (List.all_eq_true.mp hs2 l (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  have hlam_lo : (lloOf iv l : ℝ) ≤ sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l * 2 ^ Q := by
    rw [lloOf_eqN3]
    exact lower_le_memAtN3 (hmemT l hl) ht
  have hlo' : (lloOf iv l : ℝ) / 2 ^ Q ≤ sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l := by
    rw [div_le_iff₀ hQp]
    exact hlam_lo
  have htl : (tausOf iv : ℝ) / 2 ^ Q < sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l := by
    have : ((tausOf iv : ℤ) : ℝ) < (lloOf iv l : ℝ) := by exact_mod_cast hllo
    exact lt_of_lt_of_le (div_lt_div_of_pos_right this hQp) hlo'
  have htau0R : (0 : ℝ) ≤ (tausOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htau0) hQp.le
  have hlpos : 0 < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l :=
    (mul_pos_iff_of_pos_left hs).mp (lt_of_le_of_lt htau0R htl)
  obtain ⟨hμpos, _⟩ := mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl
  have hφeq : phi 3 (G2Num.Link5c.J0F iv + t) (l + 1) = dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l := by
    unfold phi
    rw [Nat.add_sub_cancel]
  refine ⟨norm_vhatLN3 hvpos, dPhi_unit_of_pos _ hGc l hμpos, ?_, htl, hlo', hlpos⟩
  rw [hφeq]
  exact dPhi_unit_of_pos _ hG l hlpos

/-- ★ the truncation half thTr of the single-mode angle -/
theorem thTr_ptN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) (hgrid : iv.grid.signed = false) (hgc : GapCondN3 iv) {l : ℕ} (hl : l < 4)
    (hbeta : beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG) {t : ℝ} (ht : InI iv t) :
    ‖dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l -
        ⟪phi 3 (G2Num.Link5c.J0F iv + t) (l + 1), dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l⟫_ℝ •
          phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤ (thTrOf iv l : ℝ) / 2 ^ Q := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  obtain ⟨_, _, hCQ, hTau, _⟩ := S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht
  obtain ⟨hv1, hφS1, hφ1, htl, hlo', hlpos⟩ := s6_unitsN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hs2 hord hsep ht hl
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hck, _, _⟩ := checks_atN3 hgp hs1
  obtain ⟨hgg, _, _⟩ := hck l hl
  have hllo : tausOf iv < lloOf iv l :=
    of_decide_eq_true (List.all_eq_true.mp hs2 l (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  obtain ⟨hμpos, _⟩ := mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl
  obtain ⟨hemb, _, _⟩ := phiS_coordN3 hC hJ l hμpos
  have hPφS : PL 3 iv.L (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l) =
      dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l := by
    rw [← hemb]
    exact PL_embSN3 hst _
  have hPv : PL 3 iv.L (vhatL3 iv l t) = vhatL3 iv l t := PL_embSN3 hst _
  have hφeq : phi 3 (G2Num.Link5c.J0F iv + t) (l + 1) = dPhi (S0op 3 (G2Num.Link5c.J0F iv + t)) l := by
    unfold phi
    rw [Nat.add_sub_cancel]
  rw [hφeq] at hφ1 ⊢
  rw [sin_symmN3 _ _ hφS1 hφ1]
  have hSφ := apply_dPhi _ hG l
  -- the scaled constants
  have hc : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ ((cQsOf iv : ℝ) / 2 ^ Q) / sFN3 iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hCQ
  have hτ : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ ((tausOf iv : ℝ) / 2 ^ Q) / sFN3 iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hTau
  have hlt : ((tausOf iv : ℝ) / 2 ^ Q) / sFN3 iv t < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l := by
    rw [div_lt_iff₀ hs, mul_comm]
    exact htl
  have hlk := leak_vhatN3 h1 hbV hC2 hfr htr hgrid hl hbeta ht
  have hleak : ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (vhatL3 iv l t))‖ ≤ ((bvOf iv l : ℝ) / 2 ^ Q) / sFN3 iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hlk
  have hdkp := thDK_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl
  have hdk : ‖dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l -
      ⟪vhatL3 iv l t, dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l⟫_ℝ • vhatL3 iv l t‖ ≤
      (thDKOf iv l : ℝ) / 2 ^ Q := by
    rw [sin_symmN3 _ _ hφS1 hv1]
    exact hdkp
  have hB := B_boundN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep hgc ht hl _ _ hc hτ hlt hlpos
  have key := thtr_abstractN3 (PL 3 iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hPsa hPP _ _ (vhatL3 iv l t)
    (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) _ _ _ _ _ hSφ hφ1 hφS1 hPφS hv1 hPv hτ hlt hc hleak hdk hB
  -- the certificate's numbers
  have hC0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hs.le (norm_nonneg _)) hCQ
  have hBv0 : (0 : ℝ) ≤ (bvOf iv l : ℝ) / 2 ^ Q := le_trans (mul_nonneg hs.le (norm_nonneg _)) hlk
  have hDk0 : (0 : ℝ) ≤ (thDKOf iv l : ℝ) / 2 ^ Q := le_trans (norm_nonneg _) hdkp
  have hG0 : (0 : ℝ) < (gapOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hgg) hQp
  have hLo : (tausOf iv : ℝ) / 2 ^ Q < (lloOf iv l : ℝ) / 2 ^ Q :=
    div_lt_div_of_pos_right (by exact_mod_cast hllo) hQp
  have hsch : (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) / ((lloOf iv l : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) /
      ((gapOf iv l : ℝ) / 2 ^ Q) ≤ (schurOf iv l : ℝ) / 2 ^ Q := by
    have e : schurOf iv l = (cQ2Of iv / (SI.pt (lloOf iv l) - SI.pt (tausOf iv)) / SI.pt (gapOf iv l)).hi :=
      congrFun (congrFun schurOf_defN3 iv) l
    rw [e, ← sub_div]
    exact schur_genN3 (cQ2Of iv) _ (cQ2_memN3 iv) (lloOf iv l) (tausOf iv) (gapOf iv l) hllo hgg
  have arith := thtr_arithN3 (sFN3 iv t) (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) l) ((cQsOf iv : ℝ) / 2 ^ Q)
    ((tausOf iv : ℝ) / 2 ^ Q) ((bvOf iv l : ℝ) / 2 ^ Q) ((thDKOf iv l : ℝ) / 2 ^ Q) ((gapOf iv l : ℝ) / 2 ^ Q)
    ((lloOf iv l : ℝ) / 2 ^ Q) ((schurOf iv l : ℝ) / 2 ^ Q) hs hG0 hLo hlo' hC0 hBv0 hDk0 hsch
  have hfin : ((bvOf iv l : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q * ((thDKOf iv l : ℝ) / 2 ^ Q + (schurOf iv l : ℝ) / 2 ^ Q)) /
        ((lloOf iv l : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) + (schurOf iv l : ℝ) / 2 ^ Q ≤ (thTrOf iv l : ℝ) / 2 ^ Q := by
    have e : thTrOf iv l = ((SI.pt (bvOf iv l) + SI.pt (cQsOf iv) * (SI.pt (thDKOf iv l) + SI.pt (schurOf iv l))) /
        (SI.pt (lloOf iv l) - SI.pt (tausOf iv)) + SI.pt (schurOf iv l)).hi := congrFun (congrFun thTrOf_defN3 iv) l
    rw [e, ← sub_div]
    exact thtr_genN3 (bvOf iv l) (cQsOf iv) (thDKOf iv l) (schurOf iv l) (lloOf iv l) (tausOf iv) hllo
  exact le_trans key (le_trans arith hfin)

/-- ★ the sine form of the single-mode angle: ‖v̂_l - ⟨φ, v̂_l⟩ φ‖ ≤ θ_l/2^Q -/
theorem theta_ptN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) (hgrid : iv.grid.signed = false) (hgc : GapCondN3 iv) {l : ℕ} (hl : l < 4)
    (hbeta : beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG) {t : ℝ} (ht : InI iv t) :
    ‖vhatL3 iv l t - ⟪phi 3 (G2Num.Link5c.J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q := by
  obtain ⟨hv1, hφS1, hφ1, _, _, _⟩ := s6_unitsN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hs2 hord hsep ht hl
  have hdk := thDK_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl
  have htr' := thTr_ptN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl hbeta ht
  have htri := sin_triangle (vhatL3 iv l t) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l)
    (phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)) hv1 hφS1 hφ1
  have e : (thetaOf iv l : ℝ) / 2 ^ Q = (thDKOf iv l : ℝ) / 2 ^ Q + (thTrOf iv l : ℝ) / 2 ^ Q := by
    rw [← add_div]
    unfold thetaOf
    push_cast
    rfl
  rw [e]
  exact le_trans htri (add_le_add hdk htr')

/-- ★ the sign form: ‖v̂_l - sigF φ‖ ≤ √2 θ_l/2^Q -/
theorem sgn_ptN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) (hgrid : iv.grid.signed = false) (hgc : GapCondN3 iv) {l : ℕ} (hl : l < 4)
    (hbeta : beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG) {t : ℝ} (ht : InI iv t) :
    ‖vhatL3 iv l t - sigF3 iv l t • phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q) := by
  obtain ⟨hv1, _, hφ1, _, _, _⟩ := s6_unitsN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hs2 hord hsep ht hl
  have hth := theta_ptN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl hbeta ht
  unfold sigF3 sgnR
  exact le_trans (norm_sub_sgn_smul_le _ _ hv1 hφ1) (mul_le_mul_of_nonneg_left hth (Real.sqrt_nonneg 2))

end G2S4a.Cert

#check @G2S4a.Cert.thTr_ptN3
#check @G2S4a.Cert.theta_ptN3
#check @G2S4a.Cert.sgn_ptN3
