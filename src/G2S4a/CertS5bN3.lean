/- N = 3 port of G2S4a.CertS5b generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS5b (kernel-only; S5 of the cert chain for core 5c, model 4, part 2 of 2): the Schur transfer at a certified
interval. With s = c⁵ e^{-κ t}, μ_k = λ_k(P_L S0 P_L) and λ_k = λ_k(S0) (0-based deflation eigenvalues):
- s‖Q_L S0 Q_L‖ ≤ τ_s (TriMode, L5 τ∞, the scale); s‖Q_L S0 P_L‖ ≤ cQs, both branches of the min (TriMode and L5 c; and
  ‖Q S P‖ ≤ (‖P S P‖ ‖Q S Q‖)^{1/2} with s‖P S P‖ = s μ_0 ≤ lam1Sup);
- s μ_k = eig_k(X~) lies within ktR_k of ρ_k(t) (the S3 core; the frame order comes from orderOkOf and schurOk1);
- μ_k ≤ λ_k (compression) and λ_k ≤ m + c²/(m - τ) for m = (ρ_k + ktR_k)/s (monotone Schur bound), so
  |s λ_k - ρ_k(t)| ≤ ktR_k + trR_k ≤ radT_k/2^Q and lamT_k = addball(frRho_k, radT_k) holds s λ_k at t;
- s λ_5 ≤ lam5full (S2 and the Schur bound), llo_k ≤ s μ_k (the lower end of lamT).
-/
import G2S4a.CertS5aN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- ★ S5 at one t of a certified interval -/
theorem S5_ptN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    (∀ k < 4, TMMemAt (lamTOf iv k) t (sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) k)) ∧
    sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 4 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q ∧
    sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
    sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
    ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤
      sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < G2Num.Link5c.J0F iv + t := pos_of_InIN3 hC ht
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hρ := rho_orderN3 h1 hC2 hfr hgp hs1 hord ht
  have hs : 0 < sFN3 iv t := s_pos_of_orderN3 hcw (hρ 0 1 (by norm_num) (by norm_num))
  have hsc := s_le_scN3 hC2 ht
  obtain ⟨hck, hl5, _⟩ := checks_atN3 hgp hs1
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hGc := good_compress (PL 3 iv.L) hPsa (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  have hlink := eigR_XtilN3 hC ht hs
  have hM3 : ∀ k < 4, |eigR (Xtil3 iv .S t) k - rhoR3 iv k t| ≤ ktRN3 iv k := fun k hk =>
    (s3_coreN3 h1 h2 hC2 hfr hgp hsep ht hρ k hk).1
  have hS1 : ∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR3 iv k) := fun k hk => (h1 iv hC2 hfr k hk).2.1
  have hrlo : ∀ k < 4, (rloOf iv k : ℝ) ≤ rhoR3 iv k t * 2 ^ Q := fun k hk => by
    rw [rloOf_eqN3]
    exact TM.lower_le (hS1 k hk) ht
  -- the truncation norms (TriMode and L5)
  simp only [truncOk, Bool.and_eq_true] at htr
  have htc : (G2Num.L5.tcOf iv (cfOf iv)).ok = true := by rw [← tcC_eqN3]; exact htr.1
  have hH4 := hyp4_ofN3 hC
  have hJI := mem_Ivl_of_InIN3 hC ht
  have hA := hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hC.2.2.1
  have hD : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ ((tcC iv).tauInf : ℝ) / 2 ^ Q := by
    rw [tcC_eqN3]
    exact (norm_QL_S0_QL_le_tri (by norm_num) hJ hA iv.L).trans (htau iv (cfOf iv) hH4 htc _ hJI)
  have hB1 : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ ((tcC iv).cQ : ℝ) / 2 ^ Q := by
    rw [tcC_eqN3]
    exact (norm_QL_S0_PL_le_tri (by norm_num) hJ hA iv.L).trans (hcq iv (cfOf iv) hH4 htc _ hJI)
  -- τ_s
  have hTau : sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤
      (tausOf iv : ℝ) / 2 ^ Q := by
    rw [tausOf_eqN3]
    exact umul_scaleN3 _ _ _ _ hs.le hsc (norm_nonneg _) hD
  -- cQs, first branch
  have hCQ1 : sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
      (umul (tcC iv).cQ (scOf iv) : ℝ) / 2 ^ Q :=
    umul_scaleN3 _ _ _ _ hs.le hsc (norm_nonneg _) hB1
  -- cQs, second branch
  have hP0 : sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
      (lam1SupOf iv : ℝ) / 2 ^ Q := by
    rw [← dLam_zero_eq_norm _ hGc, ← hlink 0]
    obtain ⟨hg0, hd0, _⟩ := hck 0 (by norm_num)
    have hm := (abs_le.mp (hM3 0 (by norm_num))).2
    have hup : rhoR3 iv 0 t * 2 ^ Q ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) :=
      TM.le_upper (hS1 0 (by norm_num)) ht
    have hup' : rhoR3 iv 0 t ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQp]
      exact hup
    rw [lam1SupOf_eqN3]
    have hl1 := l1_genN3 (TM.upper (ctxOf iv) (frRho iv 0)) (frRk iv 0) (gapOf iv 0) (denloOf iv 0) hg0 hd0
    unfold ktRN3 at hm
    linarith
  have hCQ2 : sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
      ((SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi : ℝ) / 2 ^ Q := by
    have hsq : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
        Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) :=
      norm_compl_comp_le_sqrt (PL 3 iv.L) hPsa hPP _ hG
    have e : sFN3 iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) =
        Real.sqrt ((sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) *
          (sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖)) := by
      rw [show (sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) *
          (sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) =
          (sFN3 iv t * sFN3 iv t) * (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
            ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le]
    calc sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖
        ≤ sFN3 iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) := mul_le_mul_of_nonneg_left hsq hs.le
      _ = _ := e
      _ ≤ _ := sq_genN3 _ _ _ _ (mul_nonneg hs.le (norm_nonneg _)) (mul_nonneg hs.le (norm_nonneg _)) hP0 hTau
  have hCQ : sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q := by
    rw [cQsOf_eqN3, Int.cast_min, le_div_iff₀ hQp]
    exact le_min ((le_div_iff₀ hQp).mp hCQ1) ((le_div_iff₀ hQp).mp hCQ2)
  -- the Schur hypotheses scaled by 1/s
  have hc : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ ((cQsOf iv : ℝ) / 2 ^ Q) / sFN3 iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hCQ
  have hτ : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ ((tausOf iv : ℝ) / 2 ^ Q) / sFN3 iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hTau
  -- frame k: |s λ_k - ρ_k| ≤ radT_k / 2^Q
  have hk_all : ∀ k < 4, |sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) k - rhoR3 iv k t| ≤
      (radTN3 iv k : ℝ) / 2 ^ Q := by
    intro k hk
    obtain ⟨hg, hd, hr⟩ := hck k hk
    have hkt0 := ktR_nonnegN3 hg hd
    have htr0 := trR_nonnegN3 hr
    have hrad := rad_boundN3 hg hd hr
    have hm := abs_le.mp (hM3 k hk)
    rw [hlink k] at hm
    have hlow : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k ≤
        dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) k := dLam_PL_le (by norm_num) hJ iv.L k
    have hρlo : (rloOf iv k : ℝ) / 2 ^ Q ≤ rhoR3 iv k t := by
      rw [div_le_iff₀ hQp]
      exact hrlo k hk
    have hT0 : ((tausOf iv : ℤ) : ℝ) < (rloOf iv k : ℝ) := by exact_mod_cast hr
    have hmu : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k ≤
        (rhoR3 iv k t + ktRN3 iv k) / sFN3 iv t := by
      rw [le_div_iff₀ hs, mul_comm]
      linarith [hm.2]
    have hTM : (tausOf iv : ℝ) / 2 ^ Q < rhoR3 iv k t + ktRN3 iv k := by
      have : (tausOf iv : ℝ) / 2 ^ Q < (rloOf iv k : ℝ) / 2 ^ Q := div_lt_div_of_pos_right hT0 hQp
      linarith
    have hmτ : ((tausOf iv : ℝ) / 2 ^ Q) / sFN3 iv t < (rhoR3 iv k t + ktRN3 iv k) / sFN3 iv t :=
      div_lt_div_of_pos_right hTM hs
    have hup := dLam_le_schur_of_le (PL 3 iv.L) hPsa hPP _ hG k _ _ _ hc hτ hmu hmτ
    have hup2 := mul_le_mul_of_nonneg_left hup hs.le
    rw [schur_scaleN3 _ _ _ _ hs hTM] at hup2
    have hden : ((rloOf iv k : ℝ) - tausOf iv) / 2 ^ Q ≤ rhoR3 iv k t + ktRN3 iv k - (tausOf iv : ℝ) / 2 ^ Q := by
      rw [sub_div]
      linarith
    have hden0 : 0 < ((rloOf iv k : ℝ) - tausOf iv) / 2 ^ Q := div_pos (by linarith) hQp
    have hshift : ((cQsOf iv : ℝ) / 2 ^ Q) ^ 2 / (rhoR3 iv k t + ktRN3 iv k - (tausOf iv : ℝ) / 2 ^ Q) ≤
        trRN3 iv k := by
      unfold trRN3
      rw [← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden
    rw [abs_le]
    constructor
    · have : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k ≤
          sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) k := mul_le_mul_of_nonneg_left hlow hs.le
      linarith [hm.1]
    · linarith
  refine ⟨fun k hk => ?_, ?_, hCQ, hTau, fun k hk => ?_⟩
  · -- lamT_k holds s λ_k at t
    rw [lamTOf_eqN3]
    exact memAt_addballN3 (hS1 k hk) ht ((le_div_iff₀ hQp).mp (hk_all k hk))
  · -- s λ_5 ≤ lam5full
    have h2t := h2 iv hC2 hfr t ht
    rw [hlink 4] at h2t
    have hT5 : ((tausOf iv : ℤ) : ℝ) < (lam5Of iv : ℝ) := by exact_mod_cast hl5
    have hTM : (tausOf iv : ℝ) / 2 ^ Q < (lam5Of iv : ℝ) / 2 ^ Q := div_lt_div_of_pos_right hT5 hQp
    have hmu : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 4 ≤
        ((lam5Of iv : ℝ) / 2 ^ Q) / sFN3 iv t := by
      rw [le_div_iff₀ hs, mul_comm]
      exact h2t
    have hmτ : ((tausOf iv : ℝ) / 2 ^ Q) / sFN3 iv t < ((lam5Of iv : ℝ) / 2 ^ Q) / sFN3 iv t :=
      div_lt_div_of_pos_right hTM hs
    have hup := dLam_le_schur_of_le (PL 3 iv.L) hPsa hPP _ hG 4 _ _ _ hc hτ hmu hmτ
    have hup2 := mul_le_mul_of_nonneg_left hup hs.le
    rw [schur_scaleN3 _ _ _ _ hs hTM] at hup2
    have hl := l5_genN3 (lam5Of iv) (tausOf iv) (cQ2Of iv) _ (cQ2_memN3 iv) hl5
    have e : ((cQsOf iv : ℝ) / 2 ^ Q) ^ 2 / ((lam5Of iv : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) =
        ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q) := by
      rw [sq, sub_div]
    rw [e] at hup2
    rw [lam5fullOf_eqN3, Int.cast_max]
    calc sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 4 ≤ _ := hup2
      _ ≤ _ := hl
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hQp.le
  · -- llo_k ≤ s μ_k
    obtain ⟨hg, hd, hr⟩ := hck k hk
    have hrad := rad_boundN3 hg hd hr
    have htr0 := trR_nonnegN3 hr
    have hr0 := radT_nonnegN3 hg hd hr
    have hm := abs_le.mp (hM3 k hk)
    rw [hlink k] at hm
    have hr0' : (0 : ℝ) ≤ (radTN3 iv k : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hr0) hQp.le
    have hmem : TMMemAt (lamTOf iv k) t (rhoR3 iv k t - (radTN3 iv k : ℝ) / 2 ^ Q) := by
      rw [lamTOf_eqN3]
      refine memAt_addballN3 (hS1 k hk) ht ?_
      rw [show rhoR3 iv k t - (radTN3 iv k : ℝ) / 2 ^ Q - rhoR3 iv k t = -((radTN3 iv k : ℝ) / 2 ^ Q) by ring, abs_neg,
        abs_of_nonneg hr0', div_mul_cancel₀ _ hQp.ne']
    have hlo := lower_le_memAtN3 hmem ht
    have hle : rhoR3 iv k t - (radTN3 iv k : ℝ) / 2 ^ Q ≤
        sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k := by
      linarith [hm.1]
    rw [lloOf_eqN3, div_le_iff₀ hQp]
    calc (TM.lower (ctxOf iv) (lamTOf iv k) : ℝ) ≤ (rhoR3 iv k t - (radTN3 iv k : ℝ) / 2 ^ Q) * 2 ^ Q := hlo
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hQp.le

/-- ★ S5 at a certified interval: the conclusion of stmt_S5_schur4 (CertStmts12), under its checks and sepOkOf -/
theorem S5_atN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) :
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (G2Num.Link5c.J0F iv + t) (k + 1))) ∧
    (∀ t, InI iv t →
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (G2Num.Link5c.J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
          (cQsOf iv : ℝ) / 2 ^ Q ∧
        cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤
          (tausOf iv : ℝ) / 2 ^ Q ∧
        ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤
          cR iv ^ 5 * Real.exp (-(kapR iv * t)) * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k := by
  refine ⟨fun k hk t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := (S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht).1 k hk
    have e : lam 3 (G2Num.Link5c.J0F iv + t) (k + 1) = dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) k := by
      unfold lam
      rw [Nat.add_sub_cancel]
    rw [e]
    exact h
  · exact (S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht).2.1
  · exact (S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht).2.2

end G2S4a.Cert

#check @G2S4a.Cert.S5_ptN3
#check @G2S4a.Cert.S5_atN3
