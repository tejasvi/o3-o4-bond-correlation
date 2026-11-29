/- patched from CertS1xI.lean 66722111 with (3 replacements) -/
/- generated from G2Num.SJ4.CertS1xI 0278fe9b (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated from CertS11cH.lean 50779842, CertS13H.lean 2f2f66ec, CertS14H.lean fbe18262 -/
/-
G2Num.SJ4.CertS1xI (route (A)): the consumers of S5 and S6 over G2SJ.Spec4i. The bodies of P14.s5_at3,
S11_holds, S13_holds and S14_holds read only conjuncts 1-2 of S5 and conjunct 2 of S6, which stmt_S5_schur4i and
stmt_S6_angles4i keep unchanged; these copies take the new statements (names with suffix i or _i).
-/
import G2SJ.Spec3yi
import G2Num.SJ3Y.CertS13H

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

theorem s5_at3i (hS5 : stmt_S5_schur4i) {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hv : verdictOfB iv = true) {t : ℝ}
    (hI : InI iv t) :
    0 < cP iv ^ 5 * Real.exp (-(kapR iv * t)) ∧
    (∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ∧
       cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q) ∧
    cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q ∧
    (∀ k < 4, 0 < lloOf iv k) ∧ 0 ≤ lam5fullOf iv := by
  obtain ⟨hfr, hpt, hgp, htr, hs1, hs2, _, hord, -⟩ := verdict_parts hv
  obtain ⟨hlamT, hl5, -⟩ := hS5 iv hH hX hfr hpt hgp htr hs1 hs2 hord
  have hQp := twoQ_pos
  have hte : tausOf iv = (s5Of iv).taus := congrFun tausOf_fn iv
  have hle : ∀ k, lloOf iv k = (s5Of iv).llo[k]! := fun k => congrFun (congrFun lloOf_fn iv) k
  have hhe : ∀ k, lhiOf iv k = (s5Of iv).lhi[k]! := fun k => congrFun (congrFun lhiOf_fn iv) k
  have hTe : ∀ k, lamTOf iv k = (s5Of iv).lamT[k]! := fun k => congrFun (congrFun lamTOf_fn iv) k
  have h5e : lam5fullOf iv = (s5Of iv).lam5full := congrFun lam5fullOf_fn iv
  have htaus : 0 ≤ tausOf iv := by
    rw [hte]
    unfold schurOk1 schurOk1R at hs1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
    exact hs1.2
  have hllo : ∀ k < 4, tausOf iv < lloOf iv k := by
    intro k hk
    rw [hte, hle]
    unfold schurOk2 schurOk2R at hs2
    rw [Array.all_eq_true] at hs2
    have hsz : k < (s5Of iv).llo.size := by rw [llo_size]; exact hk
    have h := hs2 k hsz
    rw [← getElem!_pos (s5Of iv).llo k hsz] at h
    exact of_decide_eq_true h
  have hb : ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q := by
    intro k hk
    have hm := hlamT k hk t hI
    rw [hTe] at hm
    rw [hle, hhe, (llo_eq iv hk).1, (llo_eq iv hk).2]
    exact ⟨lower_div_le_at hm hI, le_upper_div_at hm hI⟩
  have hl5n : 0 ≤ lam5fullOf iv := by
    rw [h5e]
    rw [hte] at htaus
    exact htaus.trans (lam5full_ge iv)
  refine ⟨?_, hb, hl5 t hI, fun k hk => htaus.trans_lt (hllo k hk), hl5n⟩
  have hcw : 0 ≤ cP iv := le_max_right _ _
  rcases eq_or_lt_of_le hcw with h0 | h0
  · exfalso
    have h := (hb 0 (by norm_num)).1
    rw [← h0] at h
    have hz : (0 : ℝ) ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (0 + 1) = 0 := by ring
    rw [hz] at h
    have hpos : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q :=
      div_pos (by exact_mod_cast htaus.trans_lt (hllo 0 (by norm_num))) hQp
    linarith
  · positivity

theorem S11_holds_i (hS5 : stmt_S5_schur4i) : stmt_S11_pairs4 := by
  intro iv hH hX hv s hs data0 h0 etav av amv hd hCF hBF J hJ
  have hI : InI iv (J - J0S3 iv) := inI_of_mem hH hJ
  have hJt : J0S3 iv + (J - J0S3 iv) = J := by ring
  obtain ⟨hok2, hok3, hok4, hwF0, hwpp, hwsame, hm0, -, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hc5, hlam, hl5, hllo, hl5n⟩ := s5_at3i hS5 hH hX hv hI
  rw [hJt] at hlam hl5
  have hQp := twoQ_pos
  have hcov := cover h0 etav av amv
  have hmem : ∀ ty i, XCof iv (dataFOf iv s data0 etav av amv) ty i ∈ dataFOf iv s data0 etav av amv :=
    fun ty i => (hcov ty i).1
  have htyp : ∀ ty i, (XCof iv (dataFOf iv s data0 etav av amv) ty i).typ = typOf ty := fun ty i => (hcov ty i).2.1
  have hrec : ∀ d : PairD, recd (PRof iv s (dataFOf iv s data0 etav av amv) d)
      (pairLoopOf iv s (dataFOf iv s data0 etav av amv)) := by
    intro d
    obtain ⟨iX, hiX, hxX⟩ := idx_of_mem (hmem d.tyL d.iL)
    obtain ⟨iY, hiY, hxY⟩ := idx_of_mem (hmem d.tyR d.iR)
    have h := pairLoop_rec iv s (dataFOf iv s data0 etav av amv) hiX hiY
    rw [hxX, hxY] at h
    exact h
  have hopp : ∀ d : PairD, d.topBottom →
      sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyL d.iL).typ *
        sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyR d.iR).typ < 0 := by
    intro d htb; rw [htyp, htyp]; exact (tb_iff d).mp htb
  have hsame : ∀ d : PairD, ¬ d.topBottom →
      ¬ (sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyL d.iL).typ *
        sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyR d.iR).typ < 0) := by
    intro d htb; rw [htyp, htyp]; exact fun h => htb ((tb_iff d).mpr h)
  have hm1 : ∀ d : PairD, (PRof iv s (dataFOf iv s data0 etav av amv) d).m ≤ 1 := fun d => (hrec d).2.2.trans hm0
  refine ⟨
    { d12 := 0, d23 := 0, d34 := 0, d45 := 0, conv := 0, x22 := 0, par := 0,
      s2 := (s2Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF iv 0 (J - J0S3 iv) * sigF iv 1 (J - J0S3 iv)),
      s3 := (s3sOf iv (dataFOf iv s data0 etav av amv) : ℝ) * (sigF iv 0 (J - J0S3 iv) * sigF iv 2 (J - J0S3 iv)),
      s4 := (s4Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF iv 0 (J - J0S3 iv) * sigF iv 3 (J - J0S3 iv)),
      a2 := fun ty i => (TM.lower (ctxOf iv) (TM.smulN (s2Of (dataFOf iv s data0 etav av amv))
        (XCof iv (dataFOf iv s data0 etav av amv) ty i).al[0]!) : ℝ) / 2 ^ Q,
      a4 := fun ty i => (TM.lower (ctxOf iv) (TM.smulN (s4Of (dataFOf iv s data0 etav av amv))
        (XCof iv (dataFOf iv s data0 etav av amv) ty i).al[2]!) : ℝ) / 2 ^ Q,
      a3 := fun ty i => if ty = EType.h then 0 else (TM.lower (ctxOf iv) (TM.smulN
        (s3sOf iv (dataFOf iv s data0 etav av amv) * sideOf (typOf ty))
        (XCof iv (dataFOf iv s data0 etav av amv) ty i).al[1]!) : ℝ) / 2 ^ Q,
      pp := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q,
      f0 := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q,
      base := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q,
      q55 := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q,
      aa := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q,
      ra := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) / 2 ^ Q,
      rb := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) / 2 ^ Q,
      mth := fun d => (PRof iv s (dataFOf iv s data0 etav av amv) d).m,
      det := fun _ => 0, c7 := fun _ _ => 0 },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (C3) coefficient bounds
  · intro ty i
    refine (lower_div_le_at (memAt_smulN _ (cf_at2 hCF hI ty i).1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    refine (lower_div_le_at (memAt_smulN _ (cf_at2 hCF hI ty i).2.2.1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    by_cases hh : ty = EType.h
    · subst hh; simp [side]
    · show (if ty = EType.h then 0 else _) ≤ _
      rw [if_neg hh]
      refine (lower_div_le_at (memAt_smulN _ (cf_at2 hCF hI ty i).2.1) hI).trans (le_of_eq ?_)
      rw [hJt]; push_cast; rw [side_eq]; ring
  -- (C4) pair bounds
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, -, e4⟩ := pair_at hCF hI d
    have h := lower_div_le_at (memAt_sub e2 e4 hI) hI
    rw [hJt] at h
    exact h
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, e3, e4⟩ := pair_at hCF hI d
    have hA := lower_div_le_at (memAt_add (memAt_add e2 e4 hI) e3 hI) hI
    have hB := hBF (J - J0S3 iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
    rw [hJt] at hA hB
    show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
    unfold F0C
    rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
    exact ⟨hA, hB⟩
  · intro d _
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    obtain ⟨e2, e3, e4⟩ := pair_at hCF hI d
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), bsum, if_pos htb]
      have hA := lower_div_le_at (memAt_add (memAt_add e2 e4 hI) e3 hI) hI
      have hB := hBF (J - J0S3 iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
      rw [hJt] at hA hB
      show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
      unfold F0C
      rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
      exact ⟨hA, hB⟩
    · rw [pairOf_same (hsame d htb), bsum, if_neg htb]
      have h := lower_div_le_at (memAt_add e2 e4 hI) hI
      rw [hJt] at h
      exact h
  -- (C5) tail factors and ratios
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).1]
    have h := q55_bound2 hCF hI d
    rw [hJt] at h
    exact h
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).2.1]
    have h := AA_bound2 hCF hI d
    rw [hJt] at h
    exact h
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) / 2 ^ Q
    unfold PRof ratA
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), if_pos htb]
      exact ratio_le hc5 (hllo 2 (by norm_num)) hl5n hl5 (hlam 2 (by norm_num)).1
    · rw [pairOf_same (hsame d htb), if_neg htb]
      exact ratio_le hc5 (hllo 3 (by norm_num)) hl5n hl5 (hlam 3 (by norm_num)).1
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) / 2 ^ Q
    unfold PRof ratB
    have h2lo : 0 < cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J 2 :=
      (div_pos (by exact_mod_cast hllo 1 (by norm_num)) hQp).trans_le (hlam 1 (by norm_num)).1
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), if_pos htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 2 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 2 (by norm_num)).1
    · rw [pairOf_same (hsame d htb), if_neg htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 3 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 3 (by norm_num)).1
  -- signs (sigF iv 0 absorbed)
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pm _ _ _) (sigF_pm _ _ _))
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pm _ _ _) (sigF_pm _ _ _))
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pm _ _ _) (sigF_pm _ _ _))
  -- positivity
  · intro ty i
    have h := all_mem (by unfold ok2Of at hok2; exact hok2) (hmem ty i)
    simp only [decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h) hQp
  · intro ty i
    have h := all_mem (by unfold ok4Of at hok4; exact hok4) (hmem ty i)
    simp only [decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h) hQp
  · intro ty i hh
    show 0 < (if ty = EType.h then 0 else _)
    rw [if_neg hh]
    have h := all_mem (by unfold ok3Of at hok3; exact hok3) (hmem ty i)
    have hs0 : (sideOf (XCof iv (dataFOf iv s data0 etav av amv) ty i).typ == 0) = false := by
      rw [htyp]; cases ty <;> simp_all [sideOf, typOf]
    rw [hs0, Bool.false_or, decide_eq_true_eq, htyp] at h
    exact div_pos (by exact_mod_cast h) hQp
  · intro d htb
    show 0 < ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q
    have ho : (PRof iv s (dataFOf iv s data0 etav av amv) d).opp = true := by
      unfold PRof; rw [pairOf_opp (hopp d htb)]
    exact div_pos (by exact_mod_cast hwpp.trans_le ((hrec d).1 ho).2) hQp
  · intro d htb
    show 0 < ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q
    have ho : (PRof iv s (dataFOf iv s data0 etav av amv) d).opp = true := by
      unfold PRof; rw [pairOf_opp (hopp d htb)]
    exact div_pos (by exact_mod_cast hwF0.trans_le ((hrec d).1 ho).1) hQp
  -- dominance
  · intro d _
    have hq := q55_nonneg2 hCF hI d
    have hA := AA_nonneg2 hCF hI d
    have hfl := pairOf_fields iv s (dataFOf iv s data0 etav av amv) (XCof iv (dataFOf iv s data0 etav av amv) d.tyL d.iL)
      (XCof iv (dataFOf iv s data0 etav av amv) d.tyR d.iR)
    have hra : (0 : ℝ) ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) := by
      unfold PRof
      by_cases htb : d.topBottom
      · rw [pairOf_opp (hopp d htb)]
        have h := (div_nonneg (div_nonneg (by exact_mod_cast hl5n) hQp.le)
          (div_pos (by exact_mod_cast hllo 2 (by norm_num)) hQp).le).trans (SI_div_ge (hllo 2 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
      · rw [pairOf_same (hsame d htb)]
        have h := (div_nonneg (div_nonneg (by exact_mod_cast hl5n) hQp.le)
          (div_pos (by exact_mod_cast hllo 3 (by norm_num)) hQp).le).trans (SI_div_ge (hllo 3 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
    have hrb : (0 : ℝ) ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) := by
      unfold PRof
      have hp0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo 0 (by norm_num)) hQp
      by_cases htb : d.topBottom
      · rw [pairOf_opp (hopp d htb)]
        have hp2 : (0 : ℝ) < (lloOf iv 2 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo 2 (by norm_num)) hQp
        have h := (div_nonneg (div_nonneg (mul_self_nonneg ((lhiOf iv 1 : ℝ) / 2 ^ Q)) hp0.le) hp2.le).trans
          (SI_div2_ge (a := lhiOf iv 1) (hllo 0 (by norm_num)) (hllo 2 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
      · rw [pairOf_same (hsame d htb)]
        have hp3 : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo 3 (by norm_num)) hQp
        have h := (div_nonneg (div_nonneg (mul_self_nonneg ((lhiOf iv 1 : ℝ) / 2 ^ Q)) hp0.le) hp3.le).trans
          (SI_div2_ge (a := lhiOf iv 1) (hllo 0 (by norm_num)) (hllo 3 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q *
        (((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) / 2 ^ Q) ^ (PRof iv s (dataFOf iv s data0 etav av amv) d).m +
      ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q *
        (((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) / 2 ^ Q) ^ (PRof iv s (dataFOf iv s data0 etav av amv) d).m <
      ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q
    have hm1' := hm1 d
    unfold PRof at hra hrb hm1' ⊢
    obtain ⟨hq55e, hAAe, hme⟩ := hfl
    rw [hq55e, hAAe] at hme
    rw [hq55e, hAAe]
    exact dom_of_loop hme.symm (by omega) hq hA hra hrb
  · intro d _; exact hm1 d
  · intro d; rfl

theorem S13_holds_i (hK : KindNormFacts3) (hrad : stmt_iter_rad) (hEnum : stmt_stE_isEnum3)
    (hS0 : stmt_S0_vtmv) (hS4 : stmt_S4_L5) (hS5 : stmt_S5_schur4i) (hS10 : stmt_S10_classes3) : stmt_S13_c7 := by
  intro iv hH hX hv J hJ i i'
  obtain ⟨s, data0, etav, av, amv, hs, h0, hd⟩ := verdict_some hv
  obtain ⟨-, -, -, hIt⟩ := hS10 iv hH hX hv s hs data0 h0 etav av amv hd
  obtain ⟨-, -, -, -, -, -, -, hneg, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hdy, hed⟩ := hrad iv hH hv s hs data0 h0
  obtain ⟨-, -, -, htr, -, -, -, -, -⟩ := verdict_parts hv
  have hI : InI iv (J - J0S3 iv) := inI_of_mem hH hJ
  have hJt : J0S3 iv + (J - J0S3 iv) = J := by ring
  have hJp : 0 < J := J_pos hH hJ
  have hE : IsEnum iv.L (stE iv) := stE_isEnum hEnum iv
  have hQp := twoQ_pos
  have hII : (s0Of iv).II = iv.II := rfl
  obtain ⟨hc5, hlam, -, hllo, -⟩ := s5_at3i hS5 hH hX hv hI
  rw [hJt] at hlam
  have hcR : 0 < cR iv := by
    by_contra hn
    push_neg at hn
    have h0' : cP iv = 0 := max_eq_right hn
    rw [h0'] at hc5
    simp at hc5
  have hlhe : lhiOf iv 0 = (s5Of iv).lhi[0]! := congrFun (congrFun lhiOf_fn iv) 0
  have hlh0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q :=
    (div_pos (by exact_mod_cast hllo 0 (by norm_num)) hQp).le.trans ((hlam 0 (by norm_num)).1.trans (hlam 0 (by norm_num)).2)
  obtain ⟨μL, φL, hμL, hL, hdL⟩ := hIt (J - J0S3 iv) hI i
  obtain ⟨μR, φR, hμR, hR, hdR⟩ := hIt (J - J0S3 iv) hI i'
  rw [hJt] at hdL hdR
  have nL : ‖embS3 (stE iv) (vecAt (nSt iv) φL (J - J0S3 iv))‖ ≤
      (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]! : ℝ) / 2 ^ Q := norm_emb_le (hH.2.1 iv.L) hE hL hI
  have nR : ‖embS3 (stE iv) (vecAt (nSt iv) φR (J - J0S3 iv))‖ ≤
      (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]! : ℝ) / 2 ^ Q := norm_emb_le (hH.2.1 iv.L) hE hR hI
  have dev : ∀ (j : ℕ) {μ : ℝ} {φ : ℝ → ℕ → ℝ},
      ‖embS3 (stE iv) (vecAt (nSt iv) φ (J - J0S3 iv))‖ ≤ (vnorm (s0Of iv).c s.1[min j (iv.II + 1)]! : ℝ) / 2 ^ Q →
      ‖μ • (Top 3 J ^ j) (bvec 3 J) - embS3 (stE iv) (vecAt (nSt iv) φ (J - J0S3 iv))‖ ≤
        (((s10Of iv s data0).dy + (if iv.II + 1 ≤ j then (s10Of iv s data0).ed else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ (J - J0S3 iv)‖ →
      ‖μ • (Top 3 J ^ j) (bvec 3 J) - embS3 (stE iv) (vecAt (nSt iv) φ (J - J0S3 iv))‖ ≤
        (umul ((s10Of iv s data0).dy +
            (if (min j (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
          (vnorm (s0Of iv).c s.1[min j (iv.II + 1)]!) : ℝ) / 2 ^ Q := by
    intro j μ φ hv h
    rw [ite_min iv]
    rw [norm_embS3 sixjR three0R (hH.2.1 iv.L) hE] at hv
    have hδ : (0 : ℝ) ≤ (((s10Of iv s data0).dy + (if iv.II + 1 ≤ j then (s10Of iv s data0).ed else 0) : ℤ) : ℝ) := by
      exact_mod_cast (by split <;> omega :
        0 ≤ (s10Of iv s data0).dy + (if iv.II + 1 ≤ j then (s10Of iv s data0).ed else 0))
    exact h.trans ((mul_le_mul_of_nonneg_left hv (div_nonneg hδ hQp.le)).trans (umul_ge _ _))
  have dL' := dev i nL hdL
  have dR' := dev i' nR hdR
  have hkL : min i (iv.II + 1) < (s0Of iv).II + 2 := by rw [hII]; omega
  have hkR : min i' (iv.II + 1) < (s0Of iv).II + 2 := by rw [hII]; omega
  have hnr0 : (0 : ℝ) ≤ (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]! : ℝ) / 2 ^ Q := (norm_nonneg _).trans nR
  have hshift : ∀ k < 4, ‖kOp kinds4[k]! J‖ ≤ lam 3 J 1 →
      TMMemAt (TM.addball (vdot (s0Of iv).c s.1[min i (iv.II + 1)]! ((s.2.2.2[min i' (iv.II + 1)]!)[k]!))
        (eC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1)) +
          umul (umul (vtlC iv)[k]! (nlC iv s)[min i (iv.II + 1)]!) (nlC iv s)[min i' (iv.II + 1)]!)) (J - J0S3 iv)
        (cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) *
          ⟪μL • (Top 3 J ^ i) (bvec 3 J), kOp kinds4[k]! J (μR • (Top 3 J ^ i') (bvec 3 J))⟫_ℝ) := by
    intro k hk hKk
    have kv := kind_val hH hE hS0 hL hR hI (by rw [hJt]; exact hJp) hk
    rw [← iter_MV hs (min_le_right i' (iv.II + 1)), hJt] at kv
    have hr := kind_rad hc5.le dL' nL dR' nR ((mul_le_mul_of_nonneg_left hKk hc5.le).trans (hlam 0 (by norm_num)).2)
    rw [hlhe] at hr
    have htv := tail_vtl hS4 hH htr hcR hI hk
    rw [hJt] at htv
    have htl := tail_dev hc5.le (norm_kOp_sub_le hJp iv.L kinds4[k]!) htv nL nR
    have hrad1 := le_trans hr (show _ ≤ (eC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1)) : ℝ) / 2 ^ Q from by
      unfold eC
      simp only [nl_get iv s hkL, nl_get iv s hkR]
      rw [hlhe] at hlh0
      refine (mul_le_mul_of_nonneg_left ?_ hlh0).trans (umul_ge _ _)
      have k1 := umul_ge (umul ((s10Of iv s data0).dy +
          (if (min i (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
        (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!)) (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]! +
        umul ((s10Of iv s data0).dy +
          (if (min i' (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
          (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]!))
      have k2 := umul_ge (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!)
        (umul ((s10Of iv s data0).dy +
          (if (min i' (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
          (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]!))
      push_cast at k1 k2 ⊢
      rw [add_div] at k1 ⊢
      linarith)
    have htl' := le_trans htl (show _ ≤ (umul (umul (vtlC iv)[k]! (nlC iv s)[min i (iv.II + 1)]!)
        (nlC iv s)[min i' (iv.II + 1)]! : ℝ) / 2 ^ Q from by
      rw [nl_get iv s hkL, nl_get iv s hkR]
      have u1 := umul_ge (vtlC iv)[k]! (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!)
      have u2 := umul_ge (umul (vtlC iv)[k]! (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!))
        (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]!)
      exact (mul_le_mul_of_nonneg_right u1 hnr0).trans u2)
    exact memAt_shift2 kv hrad1 htl'
  have m0 := hshift 0 (by norm_num) (hK J hJp).1
  have m1 := hshift 1 (by norm_num) (hK J hJp).2.1
  have m2 := hshift 2 (by norm_num) (hK J hJp).2.2.1
  have m3 := hshift 3 (by norm_num) (hK J hJp).2.2.2
  have hle := lower_div_le_at (f := cvC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1)))
    (memAt_sub (memAt_mul m3 m0 hI) (memAt_mul m1 m2 hI) hI) hI
  have hneg' := negc_spec hneg hkL hkR
  have hpos : (0 : ℝ) < (TM.lower (ctxOf iv) (cvC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1))) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast hneg') hQp
  rw [show kOp kinds4[0]! J = Top 3 J from rfl, show kOp kinds4[1]! J = TX 3 J from rfl,
    show kOp kinds4[2]! J = TY 3 J from rfl, show kOp kinds4[3]! J = TXY 3 J from rfl] at hle
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
  have key : 0 < (cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * μL * μR) ^ 2 * c7det 3 J i i' := by
    unfold c7det; exact lt_of_lt_of_le hpos (hle.trans (le_of_eq (by ring)))
  exact pos_of_mul_pos_right key (by positivity)

theorem S14_holds_i [T3Iso] (hS1 : stmt_S1_frame) (hS6 : stmt_S6_angles4i) (hEnum : stmt_stE_isEnum3) :
    stmt_S14_parity := by
  intro iv hH hX hFl hv J hJ
  obtain ⟨hfr, hpt, hgp, htr, hs1, hs2, han, hord, hpar⟩ := verdict_parts hv
  have hI : InI iv (J - J0S3 iv) := inI_of_mem hH hJ
  have h6 := angle2_at (hS6 iv hH hX hfr hpt hgp htr hs1 hs2 hord han (J - J0S3 iv) hI).2.1
  exact ⟨parity_bound iv hH hfr (hS1 iv hH hfr 2 (by norm_num)).1 hFl (stE_isEnum hEnum iv) hI h6,
    parity_margin hpar (theta2_nonneg h6 (norm_nonneg _))⟩

end G2Num.CertSJ3Y.P14
