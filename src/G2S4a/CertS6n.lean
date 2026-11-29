/-
G2S4a.CertS6n (kernel-only; S6 of the cert chain, part 14): the block conjunct of stmt_S6_angles4 and the S6 core.
Block: with U = span{φ_2, φ_3, φ_4} (true), V = span{φS_1, φS_2, φS_3} (compression P_L S0 P_L) and W = span{v̂_1, v̂_2, v̂_3},
true_block (CertS6m) puts U within thBtr of V, frames_block (CertS6i) puts V within thBDK of W, and GenLA5
subspace_gap_trans adds the two (thBOf = thBDKOf + thBtrOf, CertMirror5cb); thBDK ≥ 0 comes from frames_block at the unit
vector φS_1. S6_core: the whole body of stmt_S6_angles4 at one iv and t, with the core's extra hypotheses (sepOkOf, grid
unsigned, GapCond, beta below BIG at the four frames) explicit; the angles5 wrapper reads them off XOK.
-/
import G2S4a.CertS6m

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem thBOf_def : thBOf = fun iv => thBDKOf iv + thBtrOf iv := rfl

theorem thBOf_real (iv : IvData) :
    (thBOf iv : ℝ) / 2 ^ Q = (thBtrOf iv : ℝ) / 2 ^ Q + (thBDKOf iv : ℝ) / 2 ^ Q := by
  rw [show thBOf iv = thBDKOf iv + thBtrOf iv from congrFun thBOf_def iv, Int.cast_add, add_div]
  exact add_comm _ _

/-- ★ the block conjunct of stmt_S6_angles4 at one t -/
theorem block_pt (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf) (hcq : G2Num.L5.stmt_cQ)
    (hbV : stmt_betaV) {iv : IvData} (hC2 : HypC2 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) (hang : angleOk iv = true) (hgrid : iv.grid.signed = false)
    (hbeta : ∀ k, 1 ≤ k → k < 4 → beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv k)).absMax < SI.BIG) {t : ℝ}
    (ht : InI iv t) :
    ∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (G2Num.Link5c.J0F iv + t) 2, phi 4 (G2Num.Link5c.J0F iv + t) 3,
        phi 4 (G2Num.Link5c.J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖ := by
  have hC := hC2.1
  have hJ := pos_of_InI hC ht
  have hG := S0op_good (N := 4) (by norm_num) hJ
  have hGc := good_compress (PL 4 iv.L) (PL_isSelfAdjoint iv.L) (S0op 4 (G2Num.Link5c.J0F iv + t)) hG
  have eU : ![phi 4 (G2Num.Link5c.J0F iv + t) 2, phi 4 (G2Num.Link5c.J0F iv + t) 3, phi 4 (G2Num.Link5c.J0F iv + t) 4] =
      phiB iv t := by
    funext a
    fin_cases a <;> rfl
  have eW : ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t] = fun a : Fin 3 => vhatL iv (a.val + 1) t := by
    funext a
    fin_cases a <;> rfl
  rw [eU, eW]
  set V := Submodule.span ℝ (Set.range (fun a : Fin 3 =>
    dPhi (PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L) (a.val + 1))) with hV
  set W := Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL iv (a.val + 1) t)) with hW
  haveI hVfd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hVop : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  haveI hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hTB := true_block h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hang hgrid hbeta ht
  have hFB := frames_block h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep hang ht
  have hab : ∀ y ∈ Submodule.span ℝ (Set.range (phiB iv t)),
      ‖y - V.starProjection y‖ ≤ (thBtrOf iv : ℝ) / 2 ^ Q * ‖y‖ := by
    intro y hy
    rw [← infDist_eq_norm_sub_proj V y]
    exact hTB y hy
  have hbc : ∀ z ∈ V, ‖z - W.starProjection z‖ ≤ (thBDKOf iv : ℝ) / 2 ^ Q * ‖z‖ := by
    intro z hz
    rw [← infDist_eq_norm_sub_proj W z]
    exact hFB z hz
  have hb : 0 ≤ (thBDKOf iv : ℝ) / 2 ^ Q := by
    have hz : dPhi (PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L) 1 ∈ V :=
      Submodule.subset_span ⟨⟨0, by norm_num⟩, rfl⟩
    have hu : ‖dPhi (PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L) 1‖ = 1 :=
      dPhi_unit_of_pos _ hGc _
        (mu_simple_pos h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := 1) (by norm_num)).1
    have h0 := hbc _ hz
    rw [hu, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  intro y hy
  rw [infDist_eq_norm_sub_proj W y, thBOf_real]
  exact subspace_gap_trans _ V W hab hbc hb y hy

/-- ★ S6 core: the body of stmt_S6_angles4 at one iv and t, with the core's extra hypotheses explicit -/
theorem S6_core (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf) (hcq : G2Num.L5.stmt_cQ)
    (hbV : stmt_betaV) {iv : IvData} (hC2 : HypC2 iv) (hsep : sepOkOf iv = true) (hgrid : iv.grid.signed = false)
    (hgc : GapCond iv) (hbeta : ∀ l < 4, beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG)
    (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true)
    (hs2 : schurOk2 iv = true) (hang : angleOk iv = true) (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q ∧
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 4 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤
      Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ y ∈ Submodule.span ℝ (Set.range ![phi 4 (G2Num.Link5c.J0F iv + t) 2, phi 4 (G2Num.Link5c.J0F iv + t) 3,
        phi 4 (G2Num.Link5c.J0F iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 4))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖) ∧
    (∀ l < 4, ‖vhatL iv l t - ⟪phi 4 (G2Num.Link5c.J0F iv + t) (l + 1), vhatL iv l t⟫_ℝ •
        phi 4 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤ (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      let φS := dPhi (PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L) l
      ‖vhatL iv l t - ⟪φS, vhatL iv l t⟫_ℝ • φS‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖φS - ⟪phi 4 (G2Num.Link5c.J0F iv + t) (l + 1), φS⟫_ℝ • phi 4 (G2Num.Link5c.J0F iv + t) (l + 1)‖ ≤
          (thTrOf iv l : ℝ) / 2 ^ Q := by
  refine ⟨gram_pt h1 hC2 hfr ht,
    fun l hl => sgn_pt h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl (hbeta l hl) ht,
    block_pt h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hang hgrid (fun k _ hk => hbeta k hk) ht,
    fun l hl => theta_pt h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl (hbeta l hl) ht, ?_⟩
  intro l hl φS
  exact ⟨thDK_pt h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl,
    thTr_pt h1 h2 htau hcq hbV hC2 hfr hgp htr hs1 hs2 hord hsep hgrid hgc hl (hbeta l hl) ht⟩

/-- check: S6_core's conclusion is the body of stmt_S6_angles4 (CertStmts11), hypothesis order included -/
theorem S6_core_matches_angles4 (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf)
    (hcq : G2Num.L5.stmt_cQ) (hbV : stmt_betaV)
    (hx : ∀ iv : IvData, HypC2 iv → sepOkOf iv = true ∧ iv.grid.signed = false ∧ GapCond iv ∧
      ∀ l < 4, beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG) : stmt_S6_angles4 := by
  intro iv hC2 hfr hgp htr hs1 hs2 hang hord t ht
  obtain ⟨hsep, hgrid, hgc, hbeta⟩ := hx iv hC2
  exact S6_core h1 h2 htau hcq hbV hC2 hsep hgrid hgc hbeta hfr hgp htr hs1 hs2 hang hord ht

end G2S4a.Cert

#check @G2S4a.Cert.block_pt
#check @G2S4a.Cert.S6_core
