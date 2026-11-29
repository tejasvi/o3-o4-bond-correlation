/-
G2S4a.CertW1 (kernel-only): the cascade wrappers over G2NumX.CertStmts13 (final bundle XOK iv := extraOkOf iv = true).
- xok_parts reads the six components off XOK; betaFr_of and gapCond_of decode betaFrOkOf and gapCondOkOf (gapCondOkOf is
  G2S4a.Cert.GapCond as a Bool).
- stmt_S5_schur5_holds: S5_at (CertS5b) with sepOkOf from XOK.
- stmt_S5_eigs3_holds: S5_at at the verdict's checks, then the proof text of CertS5E2's stmt_S5_eigs2_of_concl at one iv.
- stmt_S6_angles5_holds: S6_core (CertS6n) with sepOkOf, grid unsigned, GapCond and the frame betas from XOK.
-/
import G2S4a.CertS6n
import G2S4a.CertS5E2
import G2NumX.CertStmts13

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.Cert5c MeasureTheory

/-! ### Reading the bundle -/

theorem xok_parts {iv : IvData} (hX : XOK iv) :
    sepOkOf iv = true ∧ scaleOkOf iv = true ∧ betaItOkOf iv = true ∧ betaFrOkOf iv = true ∧
      iv.grid.signed = false ∧ gapCondOkOf iv = true := by
  unfold XOK extraOkOf at hX
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hX
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hX
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  revert h5
  cases iv.grid.signed <;> simp

theorem betaFr_of {iv : IvData} (h : betaFrOkOf iv = true) :
    ∀ l < 4, beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax < SI.BIG := by
  intro l hl
  unfold betaFrOkOf at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h l (List.mem_range.mpr hl))

theorem bimp {p q : Prop} [Decidable p] [Decidable q] (h : (!decide p || decide q) = true) (hp : p) : q := by
  rw [decide_eq_true hp] at h
  exact of_decide_eq_true h

theorem gapCond_of {iv : IvData} (h : gapCondOkOf iv = true) : GapCond iv := by
  intro l hl
  unfold gapCondOkOf at h
  rw [List.all_eq_true] at h
  have hl' := h l (List.mem_range.mpr hl)
  rw [Bool.and_eq_true, Bool.and_eq_true] at hl'
  exact ⟨bimp hl'.1.1, bimp hl'.1.2, bimp hl'.2⟩

/-! ### The wrappers -/

/-- ★ stmt_S5_schur5 -/
theorem stmt_S5_schur5_holds (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf)
    (hcq : G2Num.L5.stmt_cQ) : stmt_S5_schur5 := by
  intro iv hC2 hX hfr hgp htr hs1 _hs2 hord
  exact S5_at h1 h2 htau hcq hC2 hfr hgp htr hs1 hord (xok_parts hX).1

/-- ★ stmt_S6_angles5 -/
theorem stmt_S6_angles5_holds (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf)
    (hcq : G2Num.L5.stmt_cQ) (hbV : G2Num.L5.stmt_betaV) : stmt_S6_angles5 := by
  intro iv hC2 hX hfr hgp htr hs1 hs2 hang hord t ht
  obtain ⟨hsep, _, _, hbf, hgrid, hgc⟩ := xok_parts hX
  exact S6_core h1 h2 htau hcq hbV hC2 hsep hgrid (gapCond_of hgc) (betaFr_of hbf) hfr hgp htr hs1 hs2 hang hord ht

/-- ★ stmt_S5_eigs3: S5_at at the verdict's checks, then CertS5E2's stmt_S5_eigs2_of_concl proof text at this iv -/
theorem stmt_S5_eigs3_holds (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf)
    (hcq : G2Num.L5.stmt_cQ) : stmt_S5_eigs3 := by
  intro iv hC2 hX hv
  have hS5 : S5Concl3 iv := by
    have hv' := hv
    unfold verdictOf at hv'
    simp only [Bool.and_eq_true] at hv'
    obtain ⟨⟨⟨⟨⟨⟨⟨_, hf⟩, hg⟩, ht⟩, hs1⟩, _⟩, _⟩, _⟩ := hv'
    have hS := S5_at h1 h2 htau hcq hC2 hf hg ht hs1 (verdict_parts hv).2.2.2.1 (xok_parts hX).1
    exact ⟨hS.1, hS.2.1⟩
  intro J hJ
  have hC : HypC iv := hC2.1
  obtain ⟨hs, h1, h2, ho, hcv, hx⟩ := verdict_parts hv
  obtain ⟨hT, h5f⟩ := hS5
  have hDS : DataSize iv := hC.2.1.1
  have hj : iv.j0Exp ≤ Q := hDS.1
  have hh : iv.hExp ≤ Q := hDS.2.1
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hIt := inI_of_mem hh hJ
  have hJt : G2Num.Link5c.J0F iv + (J - G2Num.Link5c.J0F iv) = J := by ring
  have hJ0 := J_pos hs hj hh hJ
  have hlam : ∀ k, 0 ≤ lam 4 J k := fun k => dLam_nonneg _ (S0op_good (by norm_num) hJ0) _
  -- the checks
  simp only [orderOkOf, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ho
  simp only [schurOk1, Bool.and_eq_true, decide_eq_true_eq] at h1
  have htau : 0 ≤ tausOf iv := h1.2
  have hllo : ∀ k < 4, tausOf iv < lloOf iv k := fun k hk =>
    of_decide_eq_true (List.all_eq_true.mp h2 k (List.mem_range'_1.mpr ⟨Nat.zero_le k, by omega⟩))
  -- the enclosures at t = J - J0
  have hlo : ∀ k < 4, (lloOf iv k : ℝ) ≤
      cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (k + 1) * 2 ^ Q := by
    intro k hk
    obtain ⟨φ, hφ, hφt⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT k hk _ hIt)
    have e := TM.lower_le hφ hIt
    rw [hφt] at e
    simp only [hJt] at e
    exact e
  have hhi : ∀ k < 4, cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (k + 1) * 2 ^ Q ≤
      (lhiOf iv k : ℝ) := by
    intro k hk
    obtain ⟨φ, hφ, hφt⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT k hk _ hIt)
    have e := TM.le_upper hφ hIt
    rw [hφt] at e
    simp only [hJt] at e
    exact e
  have hdiff : ∀ k, k + 1 < 4 → (TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv (k + 1)) : ℝ) ≤
      (cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (k + 1) -
        cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (k + 1 + 1)) * 2 ^ Q := by
    intro k hk
    obtain ⟨φa, hφa, hφat⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT k (by omega) _ hIt)
    obtain ⟨φb, hφb, hφbt⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT (k + 1) hk _ hIt)
    have e := TM.lower_le (TM.encl_sub hφa hφb) hIt
    simp only [hφat, hφbt] at e
    simp only [hJt] at e
    exact e
  have hconv : (convLoOf iv : ℝ) ≤
      (cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (1 + 1) +
        cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (3 + 1) -
        ((2 : ℤ) : ℝ) * (cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) * lam 4 J (2 + 1))) * 2 ^ Q := by
    obtain ⟨φ1, hφ1, hφ1t⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT 1 (by norm_num) _ hIt)
    obtain ⟨φ2, hφ2, hφ2t⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT 2 (by norm_num) _ hIt)
    obtain ⟨φ3, hφ3, hφ3t⟩ := encl_of_memAt (h := G2Num.L5.hQ iv) (hT 3 (by norm_num) _ hIt)
    have e := TM.lower_le (TM.encl_sub (TM.encl_add hφ1 hφ3) (TM.encl_smulN 2 hφ2)) hIt
    simp only [hφ1t, hφ2t, hφ3t] at e
    simp only [hJt] at e
    exact e
  have hl5 := h5f (J - G2Num.Link5c.J0F iv) hIt
  rw [hJt] at hl5
  -- abbreviations
  generalize hsc : cR iv ^ 5 * Real.exp (-(kapR iv * (J - G2Num.Link5c.J0F iv))) = sc at hlo hhi hdiff hconv hl5
  have l0 : (lloOf iv 0 : ℝ) ≤ sc * lam 4 J 1 * 2 ^ Q := hlo 0 (by norm_num)
  have l3 : (lloOf iv 3 : ℝ) ≤ sc * lam 4 J 4 * 2 ^ Q := hlo 3 (by norm_num)
  have u1 : sc * lam 4 J 2 * 2 ^ Q ≤ (lhiOf iv 1 : ℝ) := hhi 1 (by norm_num)
  have d0 : (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) ≤ (sc * lam 4 J 1 - sc * lam 4 J 2) * 2 ^ Q :=
    hdiff 0 (by norm_num)
  have d1 : (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) : ℝ) ≤ (sc * lam 4 J 2 - sc * lam 4 J 3) * 2 ^ Q :=
    hdiff 1 (by norm_num)
  have d2 : (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) : ℝ) ≤ (sc * lam 4 J 3 - sc * lam 4 J 4) * 2 ^ Q :=
    hdiff 2 (by norm_num)
  have dc : (convLoOf iv : ℝ) ≤ (sc * lam 4 J 2 + sc * lam 4 J 4 - ((2 : ℤ) : ℝ) * (sc * lam 4 J 3)) * 2 ^ Q := hconv
  have c0 : (tausOf iv : ℝ) < (lloOf iv 0 : ℝ) := Int.cast_lt.mpr (hllo 0 (by norm_num))
  have c3 : (tausOf iv : ℝ) < (lloOf iv 3 : ℝ) := Int.cast_lt.mpr (hllo 3 (by norm_num))
  have ct : (0 : ℝ) ≤ (tausOf iv : ℝ) := by exact_mod_cast htau
  have co1 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) := Int.cast_pos.mpr o1
  have co2 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) : ℝ) := Int.cast_pos.mpr o2
  have co3 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) : ℝ) := Int.cast_pos.mpr o3
  have co4 : (lam5fullOf iv : ℝ) < (lloOf iv 3 : ℝ) := Int.cast_lt.mpr o4
  have ccv : (0 : ℝ) < (convLoOf iv : ℝ) := Int.cast_pos.mpr hcv
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at dc
  -- the scale is positive
  have p1 : 0 < sc * lam 4 J 1 := (mul_pos_iff_of_pos_right hQp).mp (by linarith)
  have p4 : 0 < sc * lam 4 J 4 := (mul_pos_iff_of_pos_right hQp).mp (by linarith)
  have hsc0 : 0 < sc := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg (hlam 1)
    linarith
  have q12 : 0 < lam 4 J 1 - lam 4 J 2 := by
    have : 0 < sc * (lam 4 J 1 - lam 4 J 2) := by
      have := (mul_pos_iff_of_pos_right hQp).mp (lt_of_lt_of_le co1 d0)
      linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have q23 : 0 < lam 4 J 2 - lam 4 J 3 := by
    have : 0 < sc * (lam 4 J 2 - lam 4 J 3) := by
      have := (mul_pos_iff_of_pos_right hQp).mp (lt_of_lt_of_le co2 d1)
      linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have q34 : 0 < lam 4 J 3 - lam 4 J 4 := by
    have : 0 < sc * (lam 4 J 3 - lam 4 J 4) := by
      have := (mul_pos_iff_of_pos_right hQp).mp (lt_of_lt_of_le co3 d2)
      linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have q45 : 0 < lam 4 J 4 - lam 4 J 5 := by
    have h45 : sc * lam 4 J 5 * 2 ^ Q ≤ (lam5fullOf iv : ℝ) := by
      have := mul_le_mul_of_nonneg_right hl5 hQp.le
      rwa [div_mul_cancel₀ _ hQp.ne'] at this
    have : 0 < sc * (lam 4 J 4 - lam 4 J 5) := by
      have h6 : 0 < (sc * lam 4 J 4 - sc * lam 4 J 5) * 2 ^ Q := by linarith
      have := (mul_pos_iff_of_pos_right hQp).mp h6
      linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have qcv : 0 < lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3 := by
    have : 0 < sc * (lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3) := by
      have := (mul_pos_iff_of_pos_right hQp).mp (lt_of_lt_of_le ccv dc)
      linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  -- λ2² < λ1 λ4 from x22_4 < SQ
  have hl1p : 0 < lam 4 J 1 := (mul_pos_iff_of_pos_left hsc0).mp p1
  have hl4p : 0 < lam 4 J 4 := (mul_pos_iff_of_pos_left hsc0).mp p4
  have hB : (0 : ℝ) < (lloOf iv 0 : ℝ) := lt_of_le_of_lt ct c0
  have hC0 : (0 : ℝ) < (lloOf iv 3 : ℝ) := lt_of_le_of_lt ct c3
  have hBi : 0 < lloOf iv 0 := Int.cast_pos.mp hB
  have hCi : 0 < lloOf iv 3 := Int.cast_pos.mp hC0
  have hxv : ((lhiOf iv 1 : ℝ) / 2 ^ Q * ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) /
      ((lloOf iv 3 : ℝ) / 2 ^ Q)) * 2 ^ Q ≤ (x22_4Of iv : ℝ) := by
    have m1 := SI.mem_pt (lhiOf iv 1)
    have m3 := SI.mem_div (SI.mem_mul m1 m1) (SI.mem_pt (lloOf iv 0)) (Or.inl (by rw [pt_lo]; exact hBi))
    have m4 := SI.mem_div m3 (SI.mem_pt (lloOf iv 3)) (Or.inl (by rw [pt_lo]; exact hCi))
    show _ ≤ (((SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 3)).hi : ℤ) : ℝ)
    exact m4.2
  have hxl : (x22_4Of iv : ℝ) < 2 ^ Q := by
    have : (x22_4Of iv : ℝ) < (SQ : ℝ) := Int.cast_lt.mpr hx
    rwa [SQ_cast] at this
  have hBq : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos hB hQp
  have hCq : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q := div_pos hC0 hQp
  have hval : (lhiOf iv 1 : ℝ) / 2 ^ Q * ((lhiOf iv 1 : ℝ) / 2 ^ Q) <
      ((lloOf iv 0 : ℝ) / 2 ^ Q) * ((lloOf iv 3 : ℝ) / 2 ^ Q) := by
    have hv1 : (lhiOf iv 1 : ℝ) / 2 ^ Q * ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) /
        ((lloOf iv 3 : ℝ) / 2 ^ Q) < 1 := by
      have h3 := lt_of_le_of_lt hxv hxl
      have h4 : ((lhiOf iv 1 : ℝ) / 2 ^ Q * ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) /
          ((lloOf iv 3 : ℝ) / 2 ^ Q)) * 2 ^ Q < 1 * 2 ^ Q := by rwa [one_mul]
      exact lt_of_mul_lt_mul_right h4 hQp.le
    rw [div_div, div_lt_one (mul_pos hBq hCq)] at hv1
    exact hv1
  have a1 : sc * lam 4 J 2 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQp]
    exact u1
  have b0 : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sc * lam 4 J 1 := by
    rw [div_le_iff₀ hQp]
    exact l0
  have b3 : (lloOf iv 3 : ℝ) / 2 ^ Q ≤ sc * lam 4 J 4 := by
    rw [div_le_iff₀ hQp]
    exact l3
  have a0 : 0 ≤ sc * lam 4 J 2 := mul_nonneg hsc0.le (hlam 2)
  have key : (sc * lam 4 J 2) * (sc * lam 4 J 2) < (sc * lam 4 J 1) * (sc * lam 4 J 4) := by
    have s1 : (sc * lam 4 J 2) * (sc * lam 4 J 2) ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q * ((lhiOf iv 1 : ℝ) / 2 ^ Q) :=
      mul_le_mul a1 a1 a0 (le_trans a0 a1)
    have s2 : ((lloOf iv 0 : ℝ) / 2 ^ Q) * ((lloOf iv 3 : ℝ) / 2 ^ Q) ≤ (sc * lam 4 J 1) * (sc * lam 4 J 4) :=
      mul_le_mul b0 b3 hCq.le p1.le
    linarith
  have hx22 : lam 4 J 2 ^ 2 / (lam 4 J 1 * lam 4 J 4) < 1 := by
    rw [div_lt_one (mul_pos hl1p hl4p)]
    have hsc2 : 0 < sc * sc := mul_pos hsc0 hsc0
    have hk : sc * sc * lam 4 J 2 ^ 2 < sc * sc * (lam 4 J 1 * lam 4 J 4) := by
      calc sc * sc * lam 4 J 2 ^ 2 = (sc * lam 4 J 2) * (sc * lam 4 J 2) := by ring
        _ < (sc * lam 4 J 1) * (sc * lam 4 J 4) := key
        _ = sc * sc * (lam 4 J 1 * lam 4 J 4) := by ring
    exact lt_of_mul_lt_mul_left hk hsc2.le
  exact ⟨lam 4 J 1 - lam 4 J 2, lam 4 J 2 - lam 4 J 3, lam 4 J 3 - lam 4 J 4, lam 4 J 4 - lam 4 J 5,
    lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3, lam 4 J 2 ^ 2 / (lam 4 J 1 * lam 4 J 4), le_refl _, le_refl _, le_refl _,
    le_refl _, le_refl _, le_refl _, q12, q23, q34, q45, qcv, hx22⟩

end G2S4a.Cert

#check @G2S4a.Cert.stmt_S5_schur5_holds
#check @G2S4a.Cert.stmt_S5_eigs3_holds
#check @G2S4a.Cert.stmt_S6_angles5_holds
#print axioms G2S4a.Cert.stmt_S5_schur5_holds
#print axioms G2S4a.Cert.stmt_S5_eigs3_holds
#print axioms G2S4a.Cert.stmt_S6_angles5_holds
