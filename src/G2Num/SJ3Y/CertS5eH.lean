/- patched from CertS5eH.lean d0f81bf4 with (3 replacements) -/
/- generated from G2Num.SJ4.CertS5eH fe1ee130 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS5eH (the small-J cert chain, N = 4, over G2SJ.Spec4i): stmt_S5_eigs, the eigenvalue reals of the
certificate. Port of G2S4a.CertS5E2 (core 5c) to the staged small-J core: at t = J - J0, with s = c₊⁵ e^{-κ t},
lamT_k holds s λ_{k+1} and s λ_5 ≤ lam5full (S5_main); the existentials are the exact quantities λ1 - λ2, ..., and their
positivity comes from the verdict's checks orderOk, convLo > 0 and x22_4 < SQ (and schurOk1/2) through the Taylor models;
s > 0 from λ ≥ 0 (S0op_good). The stage records enter through convLo_rec and x22_rec at symbolic arguments.
-/
import G2Num.SJ3Y.CertS5iH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P5

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

theorem convLo_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).convLo = TM.lower r.c ((schurS r f lam5 g tc).lamT[1]! + (schurS r f lam5 g tc).lamT[3]! -
      TM.smulN 2 (schurS r f lam5 g tc).lamT[2]!) := by
  unfold schurS
  rfl

theorem x22_rec (r : R0) (f : R1) (g : R3) (s : R5) :
    (anglesS r f g s).x22_4 = (SI.pt s.lhi[1]! * SI.pt s.lhi[1]! / SI.pt s.llo[0]! / SI.pt s.llo[3]!).hi := by
  unfold anglesS
  rfl

theorem convLo_eq (iv : IvData) : (s5Of iv).convLo =
    TM.lower (ctxOf iv) (lamTOf iv 1 + lamTOf iv 3 - TM.smulN 2 (lamTOf iv 2)) :=
  convLo_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)

theorem x22_eq (iv : IvData) : (s6Of iv).x22_4 =
    (SI.pt (s5Of iv).lhi[1]! * SI.pt (s5Of iv).lhi[1]! / SI.pt (s5Of iv).llo[0]! / SI.pt (s5Of iv).llo[3]!).hi :=
  x22_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)

/-- the verdict's eigenvalue checks: the order of lamT, the convexity convLo > 0, and x22_4 < SQ -/
theorem verdict_eig {iv : IvData} (h : verdictOfB iv = true) :
    orderOkOf iv = true ∧ 0 < (s5Of iv).convLo ∧ (s6Of iv).x22_4 < SQ := by
  unfold verdictOfB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := h
  split at hm
  · exact absurd hm Bool.false_ne_true
  · split at hm
    · exact absurd hm Bool.false_ne_true
    · simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · simp only [Bool.and_eq_true] at hm
        obtain ⟨_, hm⟩ := hm
        split at hm
        · exact absurd hm Bool.false_ne_true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          exact ⟨hm.1.1.1.1.1.1.1.1.1.1, hm.1.1.1.1.1.1.1.1.1.2, hm.1.1.2⟩

/-- ★ **S5'** (stmt_S5_eigs) for the small-J core c -/
theorem S5_eigs_holds (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5) :
    stmt_S5_eigs := by
  intro iv hH hX hv J hJ
  obtain ⟨hfr, hpt, hgp, htr, hs1, hs2, -, hord, -⟩ := P14.verdict_parts hv
  obtain ⟨-, hcv, hx⟩ := verdict_eig hv
  obtain ⟨hT, h5f, -⟩ := S5_main h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hIt : InI iv (J - J0S3 iv) := P14.inI_of_mem hH hJ
  have hJt : J0S3 iv + (J - J0S3 iv) = J := by ring
  have hJ0 : 0 < J := P14.J_pos hH hJ
  have hlam : ∀ k, 0 ≤ lam 3 J k := fun k => dLam_nonneg _ (S0op_good (by norm_num) hJ0) _
  -- the checks
  have ho : (s5Of iv).orderOk = true := hord
  unfold s5Of at ho
  rw [P3.orderOk_rec] at ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ho
  obtain ⟨htau, -⟩ := IR.s3_schur1 hs1
  have hllo := IR.s3_schur2 hs2
  -- the enclosures at t = J - J0
  have hm : ∀ k < 4, TMMemAt (lamTOf iv k) (J - J0S3 iv)
      (cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (k + 1)) := fun k hk => by
    have h := hT k hk _ hIt
    rw [hJt] at h
    exact h
  have hlo : ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (k + 1) :=
    fun k hk => by
      rw [llo_get iv hk]
      exact IR.s3_lower_le_at (hm k hk) hIt
  have u1 : cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J 2 ≤ (((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q := by
    rw [(P14.llo_eq iv (k := 1) (by norm_num)).2]
    exact IR.s3_le_upper_at (hm 1 (by norm_num)) hIt
  have hdiff : ∀ k, k + 1 < 4 → (TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv (k + 1)) : ℝ) / 2 ^ Q ≤
      cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (k + 1) -
        cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (k + 1 + 1) := fun k hk =>
    IR.s3_lower_le_at (P14.memAt_sub (hm k (by omega)) (hm (k + 1) hk) hIt) hIt
  have hconv : ((s5Of iv).convLo : ℝ) / 2 ^ Q ≤
      cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (1 + 1) +
        cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (3 + 1) -
        ((2 : ℤ) : ℝ) * (cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J (2 + 1)) := by
    rw [convLo_eq]
    exact IR.s3_lower_le_at (P14.memAt_sub (P14.memAt_add (hm 1 (by norm_num)) (hm 3 (by norm_num)) hIt)
      (P14.memAt_smulN 2 (hm 2 (by norm_num))) hIt) hIt
  have hl5 := h5f (J - J0S3 iv) hIt
  rw [hJt] at hl5
  -- abbreviations
  generalize hsc : cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) = sc at hlo u1 hdiff hconv hl5
  have l0 : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sc * lam 3 J 1 := hlo 0 (by norm_num)
  have l3 : (lloOf iv 3 : ℝ) / 2 ^ Q ≤ sc * lam 3 J 4 := hlo 3 (by norm_num)
  have d0 : (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) / 2 ^ Q ≤ sc * lam 3 J 1 - sc * lam 3 J 2 :=
    hdiff 0 (by norm_num)
  have d1 : (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) : ℝ) / 2 ^ Q ≤ sc * lam 3 J 2 - sc * lam 3 J 3 :=
    hdiff 1 (by norm_num)
  have d2 : (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) : ℝ) / 2 ^ Q ≤ sc * lam 3 J 3 - sc * lam 3 J 4 :=
    hdiff 2 (by norm_num)
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  have dc : ((s5Of iv).convLo : ℝ) / 2 ^ Q ≤ sc * lam 3 J 2 + sc * lam 3 J 4 - 2 * (sc * lam 3 J 3) := by
    have h := hconv
    rw [e2] at h
    exact h
  have co1 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast o1) hQp
  have co2 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast o2) hQp
  have co3 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast o3) hQp
  have co4 : (lam5fullOf iv : ℝ) / 2 ^ Q < (lloOf iv 3 : ℝ) / 2 ^ Q :=
    div_lt_div_of_pos_right (by exact_mod_cast o4) hQp
  have ccv : (0 : ℝ) < ((s5Of iv).convLo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hcv) hQp
  have hB : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast htau.trans_lt (hllo 0 (by norm_num))) hQp
  have hC0 : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast htau.trans_lt (hllo 3 (by norm_num))) hQp
  -- the scale is positive
  have p1 : 0 < sc * lam 3 J 1 := lt_of_lt_of_le hB l0
  have p4 : 0 < sc * lam 3 J 4 := lt_of_lt_of_le hC0 l3
  have hsc0 : 0 < sc := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg (hlam 1)
    linarith
  have q12 : 0 < lam 3 J 1 - lam 3 J 2 := by
    have : 0 < sc * (lam 3 J 1 - lam 3 J 2) := by linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have q23 : 0 < lam 3 J 2 - lam 3 J 3 := by
    have : 0 < sc * (lam 3 J 2 - lam 3 J 3) := by linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have q34 : 0 < lam 3 J 3 - lam 3 J 4 := by
    have : 0 < sc * (lam 3 J 3 - lam 3 J 4) := by linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have q45 : 0 < lam 3 J 4 - lam 3 J 5 := by
    have : 0 < sc * (lam 3 J 4 - lam 3 J 5) := by linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  have qcv : 0 < lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3 := by
    have : 0 < sc * (lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3) := by linarith
    exact (mul_pos_iff_of_pos_left hsc0).mp this
  -- λ2² < λ1 λ4 from x22_4 < SQ
  have hl1p : 0 < lam 3 J 1 := (mul_pos_iff_of_pos_left hsc0).mp p1
  have hl4p : 0 < lam 3 J 4 := (mul_pos_iff_of_pos_left hsc0).mp p4
  have hBi : 0 < (s5Of iv).llo[0]! := by
    have := htau.trans_lt (hllo 0 (by norm_num))
    exact this
  have hCi : 0 < (s5Of iv).llo[3]! := htau.trans_lt (hllo 3 (by norm_num))
  have hxv : (((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q * ((((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) /
      ((((s5Of iv).llo[0]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) / ((((s5Of iv).llo[3]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) ≤
      (((s6Of iv).x22_4 : ℤ) : ℝ) / 2 ^ Q := by
    have m1 := SI.mem_pt (s5Of iv).lhi[1]!
    have m3 := SI.mem_div (SI.mem_mul m1 m1) (SI.mem_pt (s5Of iv).llo[0]!)
      (Or.inl (show (0 : ℤ) < (SI.pt (s5Of iv).llo[0]!).lo from hBi))
    have m4 := SI.mem_div m3 (SI.mem_pt (s5Of iv).llo[3]!)
      (Or.inl (show (0 : ℤ) < (SI.pt (s5Of iv).llo[3]!).lo from hCi))
    rw [x22_eq]
    exact divQ_le_of_mem m4
  have hxl : (((s6Of iv).x22_4 : ℤ) : ℝ) / 2 ^ Q < 1 := by
    have : (((s6Of iv).x22_4 : ℤ) : ℝ) < ((SQ : ℤ) : ℝ) := by exact_mod_cast hx
    rw [SQ_cast] at this
    rwa [div_lt_one hQp]
  have hB' : (0 : ℝ) < (((s5Of iv).llo[0]! : ℤ) : ℝ) / (2 : ℝ) ^ Q := hB
  have hC' : (0 : ℝ) < (((s5Of iv).llo[3]! : ℤ) : ℝ) / (2 : ℝ) ^ Q := hC0
  have hval : (((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q * ((((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) <
      ((((s5Of iv).llo[0]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) * ((((s5Of iv).llo[3]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) := by
    have hv1 := lt_of_le_of_lt hxv hxl
    rw [div_div] at hv1
    exact (div_lt_one (mul_pos hB' hC')).mp hv1
  have l0' : (((s5Of iv).llo[0]! : ℤ) : ℝ) / (2 : ℝ) ^ Q ≤ sc * lam 3 J 1 := l0
  have l3' : (((s5Of iv).llo[3]! : ℤ) : ℝ) / (2 : ℝ) ^ Q ≤ sc * lam 3 J 4 := l3
  have a0 : 0 ≤ sc * lam 3 J 2 := mul_nonneg hsc0.le (hlam 2)
  have key : (sc * lam 3 J 2) * (sc * lam 3 J 2) < (sc * lam 3 J 1) * (sc * lam 3 J 4) := by
    have s1 : (sc * lam 3 J 2) * (sc * lam 3 J 2) ≤
        (((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q * ((((s5Of iv).lhi[1]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) :=
      mul_le_mul u1 u1 a0 (le_trans a0 u1)
    have s2 : ((((s5Of iv).llo[0]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) * ((((s5Of iv).llo[3]! : ℤ) : ℝ) / (2 : ℝ) ^ Q) ≤
        (sc * lam 3 J 1) * (sc * lam 3 J 4) :=
      mul_le_mul l0' l3' hC'.le p1.le
    linarith
  have hx22 : lam 3 J 2 ^ 2 / (lam 3 J 1 * lam 3 J 4) < 1 := by
    rw [div_lt_one (mul_pos hl1p hl4p)]
    have hsc2 : 0 < sc * sc := mul_pos hsc0 hsc0
    have hk : sc * sc * lam 3 J 2 ^ 2 < sc * sc * (lam 3 J 1 * lam 3 J 4) := by
      calc sc * sc * lam 3 J 2 ^ 2 = (sc * lam 3 J 2) * (sc * lam 3 J 2) := by ring
        _ < (sc * lam 3 J 1) * (sc * lam 3 J 4) := key
        _ = sc * sc * (lam 3 J 1 * lam 3 J 4) := by ring
    exact lt_of_mul_lt_mul_left hk hsc2.le
  exact ⟨lam 3 J 1 - lam 3 J 2, lam 3 J 2 - lam 3 J 3, lam 3 J 3 - lam 3 J 4, lam 3 J 4 - lam 3 J 5,
    lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3, lam 3 J 2 ^ 2 / (lam 3 J 1 * lam 3 J 4), le_refl _, le_refl _, le_refl _,
    le_refl _, le_refl _, le_refl _, q12, q23, q34, q45, qcv, hx22⟩

/-- ★ **S5'**, closed -/
theorem S5_eigs_of (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S5_eigs :=
  S5_eigs_holds h0b h1 (CL3.S2_of h0b h0c h1) h4

end G2Num.CertSJ3Y.P5

#print axioms G2Num.CertSJ3Y.P5.S5_eigs_of
