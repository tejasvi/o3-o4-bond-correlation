/-
G2Num.L7Generic (kernel-only): the generic L7 theorem `crit_of_cert : stmt_crit_of_cert` of G2Num.L7Stmts. From the reals a
verdict certifies (CertR), their faithfulness and the verdict's inequalities (Checklist), together with the structural facts of
the model, to G2S4a.Crit N J m0, once for both cores and N = 3, 4. (C5) by monotonicity in m (the true ratios lie in [0, 1]);
(C6) below the pair's threshold by the certified determinant, from the threshold on by G2Kernel.criterion_core through
G2S4a.modeData_identity.
-/
import G2Num.L7Stmts

namespace G2Num.L7

open G2S4a G2Kernel
open scoped InnerProductSpace

variable {N : ℕ} {J : ℝ} {c : CertR} {m0 : ℕ}

theorem order (hF : Faithful N J c) (hC : Checklist c m0) :
    lam N J 2 < lam N J 1 ∧ lam N J 3 < lam N J 2 ∧ lam N J 4 < lam N J 3 ∧ lam N J 5 < lam N J 4 :=
  ⟨by linarith [hF.l12, hC.d12], by linarith [hF.l23, hC.d23], by linarith [hF.l34, hC.d34],
    by linarith [hF.l45, hC.d45]⟩

theorem lam_pos (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) :
    0 < lam N J 1 ∧ 0 < lam N J 2 ∧ 0 < lam N J 3 ∧ 0 < lam N J 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := order hF hC
  have := hS.lam5
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem c1_of (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) : C1 N J := by
  obtain ⟨h21, h32, h43, h54⟩ := order hF hC
  refine ⟨h21, h32, h43, h54, ?_⟩
  rcases hS.flip3 h43 h32 with h | h
  · exfalso
    have hp := hF.par
    rw [h, real_inner_self_eq_norm_sq, hS.norm3 (lam_pos hS hF hC).2.2.1] at hp
    have := hC.par
    norm_num at hp
    linarith
  · exact h

theorem c2_of (hF : Faithful N J c) (hC : Checklist c m0) : C2 N J := by
  show 0 < lam N J 2 + lam N J 4 - 2 * lam N J 3
  linarith [hF.lconv, hC.conv]

theorem c3_of (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) (h1 : C1 N J) : C3 N J := by
  refine ⟨c.s2, c.s3, c.s4, hC.s2, hC.s3, hC.s4, fun ty i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact lt_of_lt_of_le (hC.a2 ty i) (hF.a2 ty i)
  · exact lt_of_lt_of_le (hC.a4 ty i) (hF.a4 ty i)
  · intro htop
    have hne : ty ≠ EType.h := by
      rintro rfl
      exact absurd htop (by simp [EType.isTop])
    have k := lt_of_lt_of_le (hC.a3 ty i hne) (hF.a3 ty i)
    have hs : side ty = 1 := by
      cases ty
      · rfl
      · exact absurd htop (by simp [EType.isTop])
      · exact absurd htop (by simp [EType.isTop])
      · rfl
      · exact absurd htop (by simp [EType.isTop])
    rw [hs, one_mul] at k
    exact k
  · intro hbot
    have hne : ty ≠ EType.h := by
      rintro rfl
      exact absurd hbot (by simp [EType.isBot])
    have k := lt_of_lt_of_le (hC.a3 ty i hne) (hF.a3 ty i)
    have hs : side ty = -1 := by
      cases ty
      · exact absurd hbot (by simp [EType.isBot])
      · exact absurd hbot (by simp [EType.isBot])
      · rfl
      · exact absurd hbot (by simp [EType.isBot])
      · rfl
    rw [hs] at k
    linarith
  · rintro rfl
    exact hS.a3h h1.2.2.2.2 i

theorem c4_of (hF : Faithful N J c) (hC : Checklist c m0) : C4 N J := by
  intro d htb
  exact ⟨by linarith [hF.pp d htb, hC.pp d htb], lt_of_lt_of_le (hC.f0 d htb) (hF.f0 d htb)⟩

theorem c7_of (hF : Faithful N J c) (hC : Checklist c m0) : C7 N J := by
  intro i i'
  exact lt_of_lt_of_le (hC.c7 i i') (hF.c7 i i')

theorem ratA_mem (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) (d : PairD) :
    0 ≤ ratA N J d ∧ ratA N J d ≤ 1 := by
  obtain ⟨p1, p2, p3, p4⟩ := lam_pos hS hF hC
  obtain ⟨-, -, h43, h54⟩ := order hF hC
  have h5 := hS.lam5
  unfold ratA
  split_ifs
  · refine ⟨div_nonneg h5 p3.le, ?_⟩
    rw [div_le_iff₀ p3]
    linarith
  · refine ⟨div_nonneg h5 p4.le, ?_⟩
    rw [div_le_iff₀ p4]
    linarith

theorem ratB_mem (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) (d : PairD) :
    0 ≤ ratB N J d ∧ ratB N J d ≤ 1 := by
  obtain ⟨p1, p2, p3, p4⟩ := lam_pos hS hF hC
  obtain ⟨-, -, h43, -⟩ := order hF hC
  have key : lam N J 2 ^ 2 / (lam N J 1 * lam N J 4) < 1 := lt_of_le_of_lt hF.lx22 hC.x22
  unfold ratB
  split_ifs
  · refine ⟨by positivity, ?_⟩
    have hle : lam N J 2 ^ 2 / (lam N J 1 * lam N J 3) ≤ lam N J 2 ^ 2 / (lam N J 1 * lam N J 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h43.le p1.le)
    linarith
  · exact ⟨by positivity, key.le⟩

/-- the dominance of (C5) at every separation from the pair's threshold on -/
theorem tail_lt_Bm (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) (d : PairD) (hv : d.valid)
    (hm : c.mth d ≤ d.m) : tailB N J d < Bm N J d := by
  obtain ⟨p1, p2, p3, p4⟩ := lam_pos hS hF hC
  have p1' := p1.ne'
  have p3' := p3.ne'
  have p4' := p4.ne'
  obtain ⟨hA0, hA1⟩ := ratA_mem hS hF hC d
  obtain ⟨hB0, hB1⟩ := ratB_mem hS hF hC d
  have hQ := hF.q55 d hv
  have hAA := hF.aa d hv
  have hra := hF.ra d hv
  have hrb := hF.rb d hv
  have hdom := hC.dom d hv
  have hbase := hF.base d hv
  have hQ0 : 0 ≤ ‖Q5 N J (uTil N J d.tyL d.iL)‖ * ‖Q5 N J (uTil N J d.tyR d.iR)‖ := by positivity
  have hAn0 : 0 ≤ ‖uTil N J d.tyL d.iL‖ * ‖epsL N J d.tyL d.iL‖ * ‖uTil N J d.tyR d.iR‖ * ‖epsL N J d.tyR d.iR‖ := by
    positivity
  have e1 : ratA N J d ^ d.m ≤ c.ra d ^ c.mth d :=
    le_trans (pow_le_pow_of_le_one hA0 hA1 hm) (pow_le_pow_left₀ hA0 hra _)
  have e2 : ratB N J d ^ d.m ≤ c.rb d ^ c.mth d :=
    le_trans (pow_le_pow_of_le_one hB0 hB1 hm) (pow_le_pow_left₀ hB0 hrb _)
  have k1 : ‖Q5 N J (uTil N J d.tyL d.iL)‖ * ‖Q5 N J (uTil N J d.tyR d.iR)‖ * ratA N J d ^ d.m ≤
      c.q55 d * c.ra d ^ c.mth d := mul_le_mul hQ e1 (pow_nonneg hA0 _) (le_trans hQ0 hQ)
  have k2 : ‖uTil N J d.tyL d.iL‖ * ‖epsL N J d.tyL d.iL‖ * ‖uTil N J d.tyR d.iR‖ * ‖epsL N J d.tyR d.iR‖ *
      ratB N J d ^ d.m ≤ c.aa d * c.rb d ^ c.mth d := mul_le_mul hAA e2 (pow_nonneg hB0 _) (le_trans hAn0 hAA)
  have hbr := lt_of_le_of_lt (add_le_add k1 k2) (lt_of_lt_of_le hdom hbase)
  unfold tailB Bm
  by_cases htb : d.topBottom
  · simp only [ratA, ratB, bsum, if_pos htb] at hbr
    rw [if_pos htb]
    have f1 : (lam N J 5 / lam N J 1) ^ d.m = (lam N J 3 / lam N J 1) ^ d.m * (lam N J 5 / lam N J 3) ^ d.m := by
      rw [← mul_pow]
      congr 1
      field_simp
    have f2 : (lam N J 2 / lam N J 1) ^ (2 * d.m) =
        (lam N J 3 / lam N J 1) ^ d.m * (lam N J 2 ^ 2 / (lam N J 1 * lam N J 3)) ^ d.m := by
      rw [pow_mul, ← mul_pow]
      congr 1
      field_simp
    rw [f1, f2]
    have hpos : 0 < (lam N J 3 / lam N J 1) ^ d.m := by positivity
    have := mul_lt_mul_of_pos_left hbr hpos
    linarith
  · simp only [ratA, ratB, bsum, if_neg htb] at hbr
    rw [if_neg htb]
    have f1 : (lam N J 5 / lam N J 1) ^ d.m = (lam N J 4 / lam N J 1) ^ d.m * (lam N J 5 / lam N J 4) ^ d.m := by
      rw [← mul_pow]
      congr 1
      field_simp
    have f2 : (lam N J 2 / lam N J 1) ^ (2 * d.m) =
        (lam N J 4 / lam N J 1) ^ d.m * (lam N J 2 ^ 2 / (lam N J 1 * lam N J 4)) ^ d.m := by
      rw [pow_mul, ← mul_pow]
      congr 1
      field_simp
    rw [f1, f2]
    have hpos : 0 < (lam N J 4 / lam N J 1) ^ d.m := by positivity
    have := mul_lt_mul_of_pos_left hbr hpos
    linarith

theorem c5_of (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) : C5 N J m0 := by
  intro d hv hm
  exact tail_lt_Bm hS hF hC d hv (le_trans (hC.mth d hv) hm)

/-- the dominance of (C5) at a pair gives a positive determinant there (G2Kernel.criterion_core) -/
theorem pDet_pos_of_dom (hS : Structural N J) (h1 : C1 N J) (h2 : C2 N J) (h3 : C3 N J) (h4 : C4 N J) (d : PairD)
    (hv : d.valid) (h5 : tailB N J d < Bm N J d) : 0 < pDet N J d := by
  have hZ := hS.zpos d hv
  have hZ2 : 0 < ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 := by positivity
  have hcov : pDet N J d / ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 *
      ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 = pDet N J d := div_mul_cancel₀ _ hZ2.ne'
  have hid := modeData_identity hS.hN hS.hJ d _ hZ hcov
  obtain ⟨s2, s3, s4, hs2, hs3, hs4, hC3⟩ := h3
  have hp2 : 0 < pl N J d 2 := by
    rw [pl, pl_eq_signed s2 hs2]; exact mul_pos (hC3 _ _).1 (hC3 _ _).1
  have hp4 : 0 < pl N J d 4 := by
    rw [pl, pl_eq_signed s4 hs4]; exact mul_pos (hC3 _ _).2.1 (hC3 _ _).2.1
  have hcr : (modeData N J d (pDet N J d / ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2)).criterion := by
    refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2, ?_⟩
    by_cases htb : d.topBottom
    · right
      have h4' := h4 d htb
      refine ⟨hp2, hp4, h4'.1, ?_⟩
      simp only [Bm, if_pos htb] at h5
      exact h5
    · left
      have hp3 : 0 ≤ pl N J d 3 := by
        rw [pl, pl_eq_signed s3 hs3]
        rcases EType_cases_tb d.tyL with hL | hL | hL <;> rcases EType_cases_tb d.tyR with hR | hR | hR
        · exact (mul_pos ((hC3 _ _).2.2.1 hL) ((hC3 _ _).2.2.1 hR)).le
        · exact absurd (Or.inl ⟨hL, hR⟩) htb
        · rw [(hC3 _ _).2.2.2.2 hR]; simp
        · exact absurd (Or.inr ⟨hL, hR⟩) htb
        · exact (mul_pos_of_neg_of_neg ((hC3 _ _).2.2.2.1 hL) ((hC3 _ _).2.2.2.1 hR)).le
        · rw [(hC3 _ _).2.2.2.2 hR]; simp
        · rw [(hC3 _ _).2.2.2.2 hL]; simp
        · rw [(hC3 _ _).2.2.2.2 hL]; simp
        · rw [(hC3 _ _).2.2.2.2 hL]; simp
      refine ⟨hp2, hp4, hp3, ?_⟩
      simp only [Bm, if_neg htb] at h5
      exact h5
  have h0 := criterion_core _ hid hcr
  have h0' : 0 < pDet N J d / ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 *
      (modeData N J d (pDet N J d / ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2)).Ncal ^ 2 := h0
  have hc : 0 < pDet N J d / ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg (modeData N J d (pDet N J d /
      ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2)).Ncal]
  rw [← hcov]
  exact mul_pos hc hZ2

theorem c6_of (hS : Structural N J) (hF : Faithful N J c) (hC : Checklist c m0) (h1 : C1 N J) (h2 : C2 N J)
    (h3 : C3 N J) (h4 : C4 N J) : C6 N J m0 := by
  intro d hv _
  by_cases hlt : d.m < c.mth d
  · exact lt_of_lt_of_le (hC.det d hv hlt) (hF.det d hv hlt)
  · push_neg at hlt
    exact pDet_pos_of_dom hS h1 h2 h3 h4 d hv (tail_lt_Bm hS hF hC d hv hlt)

/-- **the generic L7 theorem** -/
theorem crit_of_cert : stmt_crit_of_cert := by
  intro N J c m0 hS hF hC
  have h1 := c1_of hS hF hC
  have h2 := c2_of hF hC
  have h3 := c3_of hS hF hC h1
  have h4 := c4_of hF hC
  exact ⟨h1, h2, h3, h4, c5_of hS hF hC, c6_of hS hF hC h1 h2 h3 h4, c7_of hF hC⟩

end G2Num.L7
