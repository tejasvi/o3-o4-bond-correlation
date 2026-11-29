/- N = 3 port of G2S4a.CertS6n generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6n (kernel-only; S6 of the cert chain, part 14): the block conjunct of stmt_S6_angles4 and the S6 core.
Block: with U = span{φ_2, φ_3, φ_4} (true), V = span{φS_1, φS_2, φS_3} (compression P_L S0 P_L) and W = span{v̂_1, v̂_2, v̂_3},
true_blockN3 (CertS6m) puts U within thBtr of V, frames_blockN3 (CertS6i) puts V within thBDK of W, and GenLA5
subspace_gap_trans adds the two (thBOf = thBDKOf + thBtrOf, CertMirror5cb); thBDK ≥ 0 comes from frames_blockN3 at the unit
vector φS_1. S6_coreN3: the whole body of stmt_S6_angles4 at one iv and t, with the core's extra hypotheses (sepOkOf, grid
unsigned, GapCondN3, beta below BIG at the four frames) explicit; the angles5 wrapper reads them off XOK.
-/
import G2S4a.CertS6mN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem thBOf_defN3 : thBOf = fun iv => thBDKOf iv + thBtrOf iv := rfl

theorem thBOf_realN3 (iv : IvData) :
    (thBOf iv : ℝ) / 2 ^ Q = (thBtrOf iv : ℝ) / 2 ^ Q + (thBDKOf iv : ℝ) / 2 ^ Q := by
  rw [show thBOf iv = thBDKOf iv + thBtrOf iv from congrFun thBOf_defN3 iv, Int.cast_add, add_div]
  exact add_comm _ _

/-- ★ the block conjunct of stmt_S6_angles4 at one t -/
theorem block_ptN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) (hang : angleOk iv = true) (hgrid : iv.grid.signed = false)
    (hbeta : ∀ k, 1 ≤ k → k < 4 → beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv k)).absMax < SI.BIG) {t : ℝ}
    (ht : InI iv t) :
    ∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (G2Num.Link5c.J0F iv + t) 2, phi 3 (G2Num.Link5c.J0F iv + t) 3,
        phi 3 (G2Num.Link5c.J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL3 iv 1 t, vhatL3 iv 2 t, vhatL3 iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖ := by
  have hC := hC2.1
  have hJ := pos_of_InIN3 hC ht
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hGc := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  have eU : ![phi 3 (G2Num.Link5c.J0F iv + t) 2, phi 3 (G2Num.Link5c.J0F iv + t) 3, phi 3 (G2Num.Link5c.J0F iv + t) 4] =
      phiBN3 iv t := by
    funext a
    fin_cases a <;> rfl
  have eW : ![vhatL3 iv 1 t, vhatL3 iv 2 t, vhatL3 iv 3 t] = fun a : Fin 3 => vhatL3 iv (a.val + 1) t := by
    funext a
    fin_cases a <;> rfl
  rw [eU, eW]
  set V := Submodule.span ℝ (Set.range (fun a : Fin 3 =>
    dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a.val + 1))) with hV
  set W := Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL3 iv (a.val + 1) t)) with hW
  haveI hVfd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hVop : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  haveI hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hTB := true_blockN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hang hgrid hbeta ht
  have hFB := frames_blockN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep hang ht
  have hab : ∀ y ∈ Submodule.span ℝ (Set.range (phiBN3 iv t)),
      ‖y - V.starProjection y‖ ≤ (thBtrOf iv : ℝ) / 2 ^ Q * ‖y‖ := by
    intro y hy
    rw [← infDist_eq_norm_sub_proj V y]
    exact hTB y hy
  have hbc : ∀ z ∈ V, ‖z - W.starProjection z‖ ≤ (thBDKOf iv : ℝ) / 2 ^ Q * ‖z‖ := by
    intro z hz
    rw [← infDist_eq_norm_sub_proj W z]
    exact hFB z hz
  have hb : 0 ≤ (thBDKOf iv : ℝ) / 2 ^ Q := by
    have hz : dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 1 ∈ V :=
      Submodule.subset_span ⟨⟨0, by norm_num⟩, rfl⟩
    have hu : ‖dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 1‖ = 1 :=
      dPhi_unit_of_pos _ hGc _
        (mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := 1) (by norm_num)).1
    have h0 := hbc _ hz
    rw [hu, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  intro y hy
  rw [infDist_eq_norm_sub_proj W y, thBOf_realN3]
  exact subspace_gap_trans _ V W hab hbc hb y hy

/-- ★ S6 core: the body of stmt_S6_angles4 at one iv and t, with the core's extra hypotheses explicit -/
theorem S6_coreN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hsep : sepOkOf iv = true) (hgrid : iv.grid.signed = false)
    (hgc : GapCondN3 iv) (hbeta : ∀ l < 4, beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG)
    (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true)
    (hs2 : schurOk2 iv = true) (hang : angleOk iv = true) (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL3 iv l t - sigF3 iv l t • phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤
      Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (G2Num.Link5c.J0F iv + t) 2, phi 3 (G2Num.Link5c.J0F iv + t) 3,
        phi 3 (G2Num.Link5c.J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL3 iv 1 t, vhatL3 iv 2 t, vhatL3 iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    (∀ l < 4, ‖vhatL3 iv l t - ⟪phi 3 (G2Num.Link5c.J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ •
        phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤ (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      let φS := dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l
      ‖vhatL3 iv l t - ⟪φS, vhatL3 iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 3 (G2Num.Link5c.J0F iv + t) (l + 1), φS⟫_ℝ • phi 3 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤
          (thTrOf iv l : ℝ) / 2 ^ Q := by
  refine ⟨gram_ptN3 h1 hC2 hfr ht,
    fun l hl => sgn_ptN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl (hbeta l hl) ht,
    block_ptN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hang hgrid (fun k _ hk => hbeta k hk) ht,
    fun l hl => theta_ptN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl (hbeta l hl) ht, ?_⟩
  intro l hl φS
  exact ⟨thDK_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl,
    thTr_ptN3 h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl (hbeta l hl) ht⟩

end G2S4a.Cert

#check @G2S4a.Cert.block_ptN3
#check @G2S4a.Cert.S6_coreN3
