/- generated from G2SJ3.S8OpRS 4000f512 -/
/-
G2SJ3.S8OpRS (small-J S10 port, stage S8 part 3, new): the record bounds of the op-mode S8 and the two spectral
consequences used by the truncation recursion and the contraction.
- stage 5 at symbolic arguments: lam5full and orderOk (as CertS5H lam5full_rec), so epsVs < llo_3 (orderOk: llo_3 >
  lam5full ≥ lam5 + epsVs, lam5 > τ ≥ 0);
- epsVs ≤ lhi_1: lamT_1 = addball(frRho_1, r_1) holds ρ_1(0) + r_1 (S1), ρ_1(0) ≥ rlo_1 > τ ≥ 0, r_1 ≥ epsVs;
- eigR(X~, k) ≤ lhi_k: stmt_S3_gaps puts eigR(X~, k) within kt of ρ_k(t), and r_k ≥ kt;
- ν := max(eigR(X~, 1), s tailK) bounds |eigR(X~, k)| for k ≥ 1 (the lowest eigenvalue is ≥ -s tailK, S8OpS), ν ≤ eigR(X~, 0) and
  ν ≤ lhi_1; the contraction ratio rS = ν/eigR(X~, 0) ∈ [0, 1] is at most r21;
- ρ of stage 10 (op form) and ‖S0‖ ≤ ρ λS (the monotone Schur bound at m = (eigR(X~, 0) + epsVs)/s ≥ λ_0(P_L S0 P_L)).
-/
import G2SJ.S8OpS3y
import G2Num.SJ3Y.S3S10SignH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

/-! ### stage 5 at symbolic arguments -/

theorem s3_lam5full_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).lam5full = max (SI.pt lam5 + SI.pt (schurS r f lam5 g tc).epsVs +
      (schurS r f lam5 g tc).cQ2 / (SI.pt lam5 - SI.pt (schurS r f lam5 g tc).taus)).hi (schurS r f lam5 g tc).taus := by
  unfold schurS
  rfl

theorem s3_orderOk_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).orderOk =
      (decide (TM.lower r.c ((schurS r f lam5 g tc).lamT[0]! - (schurS r f lam5 g tc).lamT[1]!) > 0) &&
        decide (TM.lower r.c ((schurS r f lam5 g tc).lamT[1]! - (schurS r f lam5 g tc).lamT[2]!) > 0) &&
        decide (TM.lower r.c ((schurS r f lam5 g tc).lamT[2]! - (schurS r f lam5 g tc).lamT[3]!) > 0) &&
        decide ((schurS r f lam5 g tc).llo[3]! > (schurS r f lam5 g tc).lam5full)) := by
  unfold schurS
  rfl

theorem s3_llo3_gt {iv : IvData} (hord : orderOkOf iv = true) : (s5Of iv).lam5full < (s5Of iv).llo[3]! := by
  have h : (s5Of iv).orderOk = true := hord
  unfold s5Of at h ⊢
  rw [s3_orderOk_rec] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem s3_lam5_gt {iv : IvData} (hs1 : schurOk1 iv = true) : (s5Of iv).taus < lam5Of iv := by
  unfold schurOk1 schurOk1R at hs1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
  exact hs1.1.2

/-- **epsVs < llo_3** (orderOk, schurOk1) -/
theorem s3_eps_lt_llo3 {iv : IvData} (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) :
    (s5Of iv).epsVs < (s5Of iv).llo[3]! := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl5 := s3_lam5_gt hs1
  obtain ⟨ht0, -⟩ := IR.s3_schur1 hs1
  have hgt := s3_llo3_gt hord
  have e : (s5Of iv).lam5full = max (SI.pt (lam5Of iv) + SI.pt (s5Of iv).epsVs +
      (s5Of iv).cQ2 / (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi (s5Of iv).taus :=
    s3_lam5full_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)
  have hq : 0 ≤ ((s5Of iv).cQ2 / (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi := by
    rw [IR.s3_cQ2 iv]
    have hm := (SI.mem_div (SI.mem_mul (SI.mem_pt (s5Of iv).cQs) (SI.mem_pt (s5Of iv).cQs))
      (SI.mem_sub (SI.mem_pt (lam5Of iv)) (SI.mem_pt (s5Of iv).taus))
      (Or.inl (show (0 : ℤ) < (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus).lo by
        show (0 : ℤ) < lam5Of iv - (s5Of iv).taus; omega))).2
    have hd : (0 : ℝ) < (lam5Of iv : ℝ) / 2 ^ Q - ((s5Of iv).taus : ℝ) / 2 ^ Q := by
      rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < lam5Of iv - (s5Of iv).taus by omega)) hQ0
    have hv := div_nonneg (mul_self_nonneg (((s5Of iv).cQs : ℝ) / 2 ^ Q)) hd.le
    exact_mod_cast le_trans (mul_nonneg hv hQ0.le) hm
  have hsum : (SI.pt (lam5Of iv) + SI.pt (s5Of iv).epsVs +
      (s5Of iv).cQ2 / (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi =
      lam5Of iv + (s5Of iv).epsVs + ((s5Of iv).cQ2 / (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi := rfl
  have h1 : lam5Of iv + (s5Of iv).epsVs ≤ (s5Of iv).lam5full := by
    rw [e]; exact le_trans (by rw [hsum]; omega) (le_max_left _ _)
  omega

/-! ### the lamT radius -/

/-- the vertical constant of stage 5 and r21 of stage 6 as interval functions (mirror-style getters) -/
def epsVsOf (iv : IvData) : Int := (s5Of iv).epsVs
def r21Of (iv : IvData) : Int := (s6Of iv).r21

/-- the radius r_k of lamT_k (s3_lamT_get) -/
def radT (iv : IvData) (k : ℕ) : Int :=
  (SI.pt (s1Of iv).rkh[k]! * SI.pt (s1Of iv).rkh[k]! / SI.pt (s3Of iv).gaps[k]! / SI.pt (s3Of iv).denlo[k]! +
    (SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus))).hi

/-- the radius covers the S3 bound kt plus epsVs: kt 2^Q + epsVs ≤ r_k -/
theorem s3_radT_ge {iv : IvData} (hG : gapsOk iv = true) (hO1 : schurOk1 iv = true) (he : 0 ≤ epsVsOf iv)
    {k : ℕ} (hk : k < 4) :
    ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) * 2 ^ Q +
      (epsVsOf iv : ℝ) ≤ (radT iv k : ℝ) ∧
    0 ≤ ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hdl, hgp⟩ := IR.s3_gaps hG
  obtain ⟨-, hrl⟩ := IR.s3_schur1 hO1
  have hd1 := hdl k hk
  have hg1 := hgp k hk
  have hr1 := hrl k hk
  have hm := (SI.mem_add (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt (s1Of iv).rkh[k]!) (SI.mem_pt (s1Of iv).rkh[k]!))
      (SI.mem_pt (s3Of iv).gaps[k]!) (Or.inl (show (0 : ℤ) < (SI.pt (s3Of iv).gaps[k]!).lo from hg1)))
      (SI.mem_pt (s3Of iv).denlo[k]!) (Or.inl (show (0 : ℤ) < (SI.pt (s3Of iv).denlo[k]!).lo from hd1)))
    (SI.mem_add (SI.mem_pt (s5Of iv).epsVs) (SI.mem_div (SI.mem_mul (SI.mem_pt (s5Of iv).cQs) (SI.mem_pt (s5Of iv).cQs))
      (SI.mem_sub (SI.mem_pt (s5Of iv).rlo[k]!) (SI.mem_pt (s5Of iv).taus))
      (Or.inl (show (0 : ℤ) < (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus).lo by
        show (0 : ℤ) < (s5Of iv).rlo[k]! - (s5Of iv).taus; omega))))).2
  have hR : radT iv k = (SI.pt (s1Of iv).rkh[k]! * SI.pt (s1Of iv).rkh[k]! / SI.pt (s3Of iv).gaps[k]! /
      SI.pt (s3Of iv).denlo[k]! + (SI.pt (s5Of iv).epsVs + SI.pt (s5Of iv).cQs * SI.pt (s5Of iv).cQs /
        (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus))).hi := by
    unfold radT; rw [IR.s3_cQ2 iv]
  set a := (frRk iv k : ℝ) / 2 ^ Q with ha
  set g := (gapOf iv k : ℝ) / 2 ^ Q with hg
  set d := (denloOf iv k : ℝ) / 2 ^ Q with hd
  set e := (epsVsOf iv : ℝ) / 2 ^ Q with hev
  set c := (cQsOf iv : ℝ) / 2 ^ Q with hc
  set r := ((s5Of iv).rlo[k]! : ℝ) / 2 ^ Q with hr
  set ta := (tausOf iv : ℝ) / 2 ^ Q with hta
  have hg' : 0 < g := div_pos (by exact_mod_cast hg1) hQ0
  have hd' : 0 < d := div_pos (by exact_mod_cast hd1) hQ0
  have hr' : 0 < r - ta := by
    rw [hr, hta, ← sub_div]
    exact div_pos (by exact_mod_cast (show (0 : ℤ) < (s5Of iv).rlo[k]! - (s5Of iv).taus by omega)) hQ0
  have hm' : (a * a / g / d + (e + c * c / (r - ta))) * 2 ^ Q ≤ (radT iv k : ℝ) := by rw [hR]; exact hm
  have hkt : 0 ≤ a ^ 2 / (g * d) := div_nonneg (sq_nonneg _) (mul_pos hg' hd').le
  have hq : 0 ≤ c * c / (r - ta) := div_nonneg (mul_self_nonneg _) hr'.le
  have e1 : a * a / g / d = a ^ 2 / (g * d) := by rw [sq, div_div]
  have e2 : e * 2 ^ Q = (epsVsOf iv : ℝ) := by rw [hev]; field_simp
  refine ⟨?_, hkt⟩
  rw [e1] at hm'
  nlinarith [mul_nonneg hq hQ0.le]

theorem s3_radT_eps {iv : IvData} (hG : gapsOk iv = true) (hO1 : schurOk1 iv = true) (he : 0 ≤ epsVsOf iv) {k : ℕ}
    (hk : k < 4) : epsVsOf iv ≤ radT iv k := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨h1, h2⟩ := s3_radT_ge hG hO1 he hk
  have : (epsVsOf iv : ℝ) ≤ (radT iv k : ℝ) := by nlinarith [mul_nonneg h2 hQ0.le]
  exact_mod_cast this

/-- **eigR(X~, k) ≤ lhi_k** (stmt_S3_gaps, S1) -/
theorem s3_eig_le_lhi (h3 : stmt_S3_gaps) {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true)
    (hpt : pointOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true)
    (hord : orderOkOf iv = true) (he : 0 ≤ epsVsOf iv) {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    eigR (Xtil iv .S t) k ≤ (lhiOf iv k : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨-, h3k⟩ := h3 iv hH hX hfr hpt hgp htr hs1 hord
  have hb := (h3k k hk t ht).1
  obtain ⟨-, hrho, -⟩ := T3.S1_frame_full iv hH hfr k hk
  have hm := IR.s3_memAt_of_encl hrho ht
  obtain ⟨hR, -⟩ := s3_radT_ge hgp hs1 he hk
  have he' : (0 : ℝ) ≤ (epsVsOf iv : ℝ) := by exact_mod_cast he
  have hc : |eigR (Xtil iv .S t) k - rhoR iv k t| * 2 ^ Q ≤ (radT iv k : ℝ) := by
    have := mul_le_mul_of_nonneg_right hb hQ0.le
    linarith
  have hm2 := memAt_addball hm hc
  rw [add_sub_cancel] at hm2
  have e : TM.addball (frRho iv k) (radT iv k) = (s5Of iv).lamT[k]! := (IR.s3_lamT_get iv hk).symm
  rw [e] at hm2
  have h := IR.s3_le_upper_at hm2 ht
  rw [← (llo_eq iv hk).2] at h
  exact h

/-- **epsVs ≤ lhi_1** (S1: lamT_1 holds ρ_1(0) + r_1, ρ_1(0) ≥ rlo_1 > τ ≥ 0, r_1 ≥ epsVs) -/
theorem s3_eps_le_lhi1 {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (hs1 : schurOk1 iv = true) (he : 0 ≤ epsVsOf iv) : epsVsOf iv ≤ lhiOf iv 1 := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h0 := IR.s3_inI_zero iv
  obtain ⟨-, hrho, -⟩ := T3.S1_frame_full iv hH hfr 1 (by norm_num)
  have hm := IR.s3_memAt_of_encl hrho h0
  have hRe := s3_radT_eps hgp hs1 he (k := 1) (by norm_num)
  have hR0 : (0 : ℤ) ≤ radT iv 1 := le_trans he hRe
  have hc : |(radT iv 1 : ℝ) / 2 ^ Q| * 2 ^ Q ≤ (radT iv 1 : ℝ) := by
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hR0) hQ0.le), div_mul_cancel₀ _ hQ0.ne']
  have hm2 := memAt_addball hm hc
  have e : TM.addball (frRho iv 1) (radT iv 1) = (s5Of iv).lamT[1]! := (IR.s3_lamT_get iv (k := 1) (by norm_num)).symm
  rw [e] at hm2
  have hup := IR.s3_le_upper_at hm2 h0
  rw [← (llo_eq iv (k := 1) (by norm_num)).2] at hup
  have hlo := IR.s3_lower_le_at hm h0
  rw [← IR.s3_rlo_get iv (k := 1) (by norm_num)] at hlo
  obtain ⟨ht0, hrl⟩ := IR.s3_schur1 hs1
  have hr1 : (0 : ℝ) ≤ ((s5Of iv).rlo[1]! : ℝ) / 2 ^ Q :=
    div_nonneg (by exact_mod_cast (ht0.trans (hrl 1 (by norm_num)).le)) hQ0.le
  have h5 : (radT iv 1 : ℝ) / 2 ^ Q ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q := by
    have hup' : rhoR iv 1 0 + (radT iv 1 : ℝ) / 2 ^ Q ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q := hup
    linarith
  have h6 : (radT iv 1 : ℝ) ≤ (lhiOf iv 1 : ℝ) := (div_le_div_iff_of_pos_right hQ0).mp h5
  have h7 : radT iv 1 ≤ lhiOf iv 1 := by exact_mod_cast h6
  exact le_trans hRe h7

/-! ### the contraction ratio -/

/-- ν = max(eigR(X~, 1), s tailK) and the contraction ratio rS = ν/eigR(X~, 0) -/
def nuS (iv : IvData) (t : ℝ) : ℝ := max (eigR (Xtil iv .S t) 1) (sR iv t * tailK .S (J0S3 iv + t) iv.L)
def rS (iv : IvData) (t : ℝ) : ℝ := nuS iv t / eigR (Xtil iv .S t) 0

theorem s3_tailK_nonneg {J : ℝ} (hJ : 0 < J) (A : ℕ) : 0 ≤ tailK .S J A :=
  (norm_nonneg _).trans (norm_kOp_sub_le hJ A .S)

theorem s3_nu_bound {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) :
    ∀ k, 0 < k → k < nSt iv → |eigR (Xtil iv .S t) k| ≤ nuS iv t := by
  intro k hk0 hk
  have hA := s3_Xsymm iv hH t
  have h1 : eigR (Xtil iv .S t) k ≤ eigR (Xtil iv .S t) 1 := s3_eigR_anti hA hk0 hk
  have h2 := s3_eig_ge hH hJ hk
  rw [abs_le]
  constructor
  · have := le_max_right (eigR (Xtil iv .S t) 1) (sR iv t * tailK .S (J0S3 iv + t) iv.L)
    unfold nuS; linarith
  · exact le_trans h1 (le_max_left _ _)

theorem s3_nu_nonneg (iv : IvData) {t : ℝ} (hJ : 0 < J0S3 iv + t) : 0 ≤ nuS iv t :=
  le_trans (mul_nonneg (s3_sR_nonneg iv t) (s3_tailK_nonneg hJ iv.L)) (le_max_right _ _)

/-- ν ≤ eigR(X~, 0) and ν ≤ lhi_1, from llo_3 ≤ eigR(X~, 3), eigR(X~, 1) ≤ lhi_1, s tailK ≤ epsVs ≤ lhi_1, epsVs < llo_3 -/
theorem s3_nu_le {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hs1 : schurOk1 iv = true)
    (hord : orderOkOf iv = true) (hl3 : (lloOf iv 3 : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) 3)
    (hu1 : eigR (Xtil iv .S t) 1 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q)
    (htl : sR iv t * tailK .S (J0S3 iv + t) iv.L ≤ (epsVsOf iv : ℝ) / 2 ^ Q)
    (hel : epsVsOf iv ≤ lhiOf iv 1) :
    nuS iv t ≤ eigR (Xtil iv .S t) 0 ∧ nuS iv t ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hA := s3_Xsymm iv hH t
  obtain ⟨ht0, -⟩ := IR.s3_schur1 hs1
  have h3 : epsVsOf iv < lloOf iv 3 := s3_eps_lt_llo3 hs1 hord
  have hl3p : 0 < lloOf iv 3 := by
    have hl5 := s3_lam5_gt hs1
    have hgt := s3_llo3_gt hord
    have := lam5full_ge iv
    show 0 < (s5Of iv).llo[3]!
    omega
  have hl3' : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hl3p) hQ0
  have hn3 : 3 < nSt iv := by
    by_contra hc
    have e : eigR (Xtil iv .S t) 3 = 0 := by
      unfold eigR; rw [dif_neg (fun h => hc h.2)]
    rw [e] at hl3; linarith
  have h30 : eigR (Xtil iv .S t) 3 ≤ eigR (Xtil iv .S t) 0 := s3_eigR_anti hA (by norm_num) hn3
  have h10 : eigR (Xtil iv .S t) 1 ≤ eigR (Xtil iv .S t) 0 := s3_eigR_anti hA (by norm_num) (by omega)
  have he3 : (epsVsOf iv : ℝ) / 2 ^ Q ≤ (lloOf iv 3 : ℝ) / 2 ^ Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast h3.le) hQ0.le
  have hel' : (epsVsOf iv : ℝ) / 2 ^ Q ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hel) hQ0.le
  unfold nuS
  exact ⟨max_le h10 (by linarith), max_le hu1 (by linarith)⟩

theorem s3_rS_props {iv : IvData} {t : ℝ} (hJ : 0 < J0S3 iv + t)
    (hl0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q) (hll : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) 0)
    (hν : nuS iv t ≤ eigR (Xtil iv .S t) 0 ∧ nuS iv t ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q) :
    0 ≤ rS iv t ∧ rS iv t ≤ 1 ∧ rS iv t ≤ (r21Of iv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hpos : 0 < eigR (Xtil iv .S t) 0 := lt_of_lt_of_le hl0 hll
  have hn0 := s3_nu_nonneg iv hJ
  refine ⟨div_nonneg hn0 hpos.le, (div_le_one hpos).mpr hν.1, ?_⟩
  have hl0' : 0 < (s5Of iv).llo[0]! := by
    have h := mul_pos hl0 hQ0
    rw [div_mul_cancel₀ _ hQ0.ne'] at h
    exact_mod_cast h
  calc rS iv t = nuS iv t / eigR (Xtil iv .S t) 0 := rfl
    _ ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q / eigR (Xtil iv .S t) 0 := div_le_div_of_nonneg_right hν.2 hpos.le
    _ ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_left (le_trans hn0 hν.2) hl0 hll
    _ ≤ _ := IR.s3_r21_ge (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) hl0'

/-! ### ρ and ‖S0‖ ≤ ρ λS -/

/-- ρ of stage 10 (op form): (1 + (epsVs + cQ²/(llo_0 - τ))/llo_0).hi -/
def rhoOf (iv : IvData) : Int := IR.s3_rhoC (s5Of iv)

theorem rho_ge {iv : IvData} (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    (1 + ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q)) / ((lloOf iv 0 : ℝ) / 2 ^ Q)) * 2 ^ Q ≤ (rhoOf iv : ℝ) := by
  have hl0 : (0 : ℤ) < (s5Of iv).llo[0]! - (s5Of iv).taus := by
    show (0 : ℤ) < lloOf iv 0 - tausOf iv; omega
  have hl1 : (0 : ℤ) < (s5Of iv).llo[0]! := by
    show (0 : ℤ) < lloOf iv 0; omega
  unfold rhoOf IR.s3_rhoC
  rw [IR.s3_cQ2 iv]
  exact (SI.mem_add mem_one' (SI.mem_div (SI.mem_add (SI.mem_pt (s5Of iv).epsVs) (SI.mem_div
    (SI.mem_mul (SI.mem_pt (s5Of iv).cQs) (SI.mem_pt (s5Of iv).cQs)) (SI.mem_sub (SI.mem_pt (s5Of iv).llo[0]!)
      (SI.mem_pt (s5Of iv).taus)) (Or.inl (show (0 : ℤ) < (SI.pt (s5Of iv).llo[0]! - SI.pt (s5Of iv).taus).lo from hl0))))
    (SI.mem_pt (s5Of iv).llo[0]!) (Or.inl (show (0 : ℤ) < (SI.pt (s5Of iv).llo[0]!).lo from hl1)))).2

theorem rho_ge_one {iv : IvData} (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (he : 0 ≤ epsVsOf iv) :
    1 ≤ (rhoOf iv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := rho_ge htl ht0
  have hlo : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 by omega)) hQ0
  have hd : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 - tausOf iv by omega)) hQ0
  have hnn : 0 ≤ ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q)) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
    div_nonneg (add_nonneg (div_nonneg (by exact_mod_cast he) hQ0.le) (div_nonneg (mul_self_nonneg _) hd.le)) hlo.le
  rw [le_div_iff₀ hQ0, one_mul]
  exact le_trans (le_mul_of_one_le_left hQ0.le (by linarith)) h

/-- **‖S0‖ ≤ ρ λS** (op mode): the monotone Schur bound at m = (eigR(X~, 0) + epsVs)/s, Weyl at the top (S8OpS) -/
theorem lamT_le_rho {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (hn : 0 < nSt iv) (hs0 : 0 < sR iv t)
    (h5c : sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q)
    (h5t : sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q)
    (h5l : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) 0)
    (htl5 : sR iv t * tailK .S (J0S3 iv + t) iv.L ≤ (epsVsOf iv : ℝ) / 2 ^ Q)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (he : 0 ≤ epsVsOf iv) :
    ‖S0op 3 (J0S3 iv + t)‖ ≤ (rhoOf iv : ℝ) / 2 ^ Q * lamS iv t := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  set c := ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ with hc
  set τ := ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ with hτ
  set lz := eigR (Xtil iv .S t) 0 with hlz
  set e := (epsVsOf iv : ℝ) / 2 ^ Q with he'
  set lo := (lloOf iv 0 : ℝ) / 2 ^ Q with hlo
  set ta := (tausOf iv : ℝ) / 2 ^ Q with hta
  set cq := (cQsOf iv : ℝ) / 2 ^ Q with hcq
  set s := sR iv t with hsdef
  have he0 : 0 ≤ e := div_nonneg (by exact_mod_cast he) hQ0.le
  have hta0 : 0 ≤ ta := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hlt : ta < lo := div_lt_div_of_pos_right (by exact_mod_cast htl) hQ0
  have hlo0 : 0 < lo := lt_of_le_of_lt hta0 hlt
  have hc0 : 0 ≤ c := norm_nonneg _
  have hlzp : 0 < lz := lt_of_lt_of_le hlo0 h5l
  set mm := (lz + e) / s with hmm
  have hW := s3_dLam_PSP_le hH hJ hn
  have hm : dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) 0 ≤ mm := by
    rw [hmm, le_div_iff₀ hs0]; linarith
  have hsm : s * mm = lz + e := by rw [hmm]; field_simp
  have hτm : τ < mm := by
    have h1 : s * τ < s * mm := by rw [hsm]; linarith
    exact lt_of_mul_lt_mul_left h1 hs0.le
  have hsch := dLam_le_schur_of_le (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (PL_idem (by norm_num) iv.L)
    (S0op 3 (J0S3 iv + t)) (S0op_good (by norm_num) hJ) 0 c τ mm le_rfl le_rfl hm hτm
  rw [dLam_zero_eq_norm _ (S0op_good (by norm_num) hJ)] at hsch
  have hr := rho_ge htl ht0
  have hden : lo - ta ≤ s * mm - s * τ := by rw [hsm]; linarith
  have hpos1 : 0 < lo - ta := by linarith
  have hnum : (s * c) ^ 2 ≤ cq ^ 2 := pow_le_pow_left₀ (mul_nonneg hs0.le hc0) h5c 2
  have hq : (s * c) ^ 2 / (s * mm - s * τ) ≤ cq ^ 2 / (lo - ta) := div_le_div₀ (sq_nonneg _) hnum hpos1 hden
  have hmτ : 0 < mm - τ := by linarith
  have e1 : s * (mm + c ^ 2 / (mm - τ)) = lz + e + (s * c) ^ 2 / (s * mm - s * τ) := by
    rw [← hsm, show s * mm - s * τ = s * (mm - τ) by ring]
    field_simp
  have hS : s * ‖S0op 3 (J0S3 iv + t)‖ ≤ lz + e + cq ^ 2 / (lo - ta) := by
    calc s * ‖S0op 3 (J0S3 iv + t)‖ ≤ s * (mm + c ^ 2 / (mm - τ)) := mul_le_mul_of_nonneg_left hsch hs0.le
      _ = lz + e + (s * c) ^ 2 / (s * mm - s * τ) := e1
      _ ≤ lz + e + cq ^ 2 / (lo - ta) := by linarith
  have hq0 : 0 ≤ cq ^ 2 / (lo - ta) := div_nonneg (sq_nonneg _) hpos1.le
  have hρ' : lz + e + cq ^ 2 / (lo - ta) ≤ (1 + (e + cq * cq / (lo - ta)) / lo) * lz := by
    have hq' : 0 ≤ e + cq * cq / (lo - ta) := add_nonneg he0 (div_nonneg (mul_self_nonneg _) hpos1.le)
    have h1 : e + cq * cq / (lo - ta) ≤ (e + cq * cq / (lo - ta)) * (lz / lo) :=
      le_mul_of_one_le_right hq' ((one_le_div hlo0).mpr h5l)
    calc lz + e + cq ^ 2 / (lo - ta) = lz + (e + cq * cq / (lo - ta)) := by rw [sq]; ring
      _ ≤ lz + (e + cq * cq / (lo - ta)) * (lz / lo) := by linarith
      _ = (1 + (e + cq * cq / (lo - ta)) / lo) * lz := by field_simp
  have hρ'' : (1 + (e + cq * cq / (lo - ta)) / lo) * lz ≤ (rhoOf iv : ℝ) / 2 ^ Q * lz := by
    apply mul_le_mul_of_nonneg_right _ hlzp.le
    rw [le_div_iff₀ hQ0]; exact hr
  have hfin : s * ‖S0op 3 (J0S3 iv + t)‖ ≤ (rhoOf iv : ℝ) / 2 ^ Q * lz := le_trans hS (le_trans hρ' hρ'')
  unfold lamS
  rw [← hlz, ← hsdef, mul_div_assoc', le_div_iff₀ hs0]
  linarith

end G2Num.CertSJ3Y.S10
