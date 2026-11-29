/- patched from CertS12bH.lean 908d2b8f with (1 replacements) -/
/- generated from G2Num.SJ4.CertS12bH e7ef9a95 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS12b.lean cff5b979 -/
/- patched from CertS12b.lean 1d4a602f with (7 replacements) -/
/- generated (mode s8b2sj4b) from CertS12b.lean d93fc92d -/
/-
G2NumX.CertS12b (kernel-only): the assembly of stage 12 (see G2NumX.CertS12):
  S12_c62_of : stmt_stRep_isEnum → stmt_S12_c62.
-/
import G2Num.SJ3Y.CertS12H

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

theorem typ_hor (ty1 ty2 : EType) (h : typOf ty1 = typOf ty2) (h2 : typOf ty1 ≤ 2) : ty1 = ty2 ∧ ty1.isHor = true := by
  cases ty1 <;> cases ty2 <;> simp_all [typOf, EType.isHor]

theorem pDet_zero (J : ℝ) (d : PairD) (hm : d.m = 0) :
    pDet 3 J d = ⟪LE 3 J d.tyL d.iL, LE 3 J d.tyR d.iR⟫_ℝ * ⟪L1 3 J d.tyL d.iL, L1 3 J d.tyR d.iR⟫_ℝ -
      ⟪LE 3 J d.tyL d.iL, L1 3 J d.tyR d.iR⟫_ℝ * ⟪L1 3 J d.tyL d.iL, LE 3 J d.tyR d.iR⟫_ℝ := by
  unfold pDet
  rw [hm, pow_zero]
  simp only [ContinuousLinearMap.one_apply]

/-- **S12** (C6) for the small-J core c at the core's thresholds, from the enumeration of the cut states (ClassVecFacts is
in the statement) -/
theorem S12_holds (hEnum : stmt_stE_isEnum3) : stmt_S12_c6 := by
  intro iv hH hv s hs data0 h0 etav av amv hd hCVF J hJ
  refine ⟨fun d => pDet 3 J d, fun d _ _ => le_refl _, ?_⟩
  intro d hvalid hlt
  have hI : InI iv (J - J0S3 iv) := inI_of_mem hH hJ
  have hJt : J0S3 iv + (J - J0S3 iv) = J := by ring
  have hE : IsEnum iv.L (stE iv) := stE_isEnum hEnum iv
  obtain ⟨-, -, -, -, -, -, hm0, -, c6ok, hc6, hc6ok⟩ := verdict_inner hv hs h0 hd
  have hcov := cover h0 etav av amv
  obtain ⟨iX, hiX, hxX⟩ := idx_of_mem (hcov d.tyL d.iL).1
  obtain ⟨iY, hiY, hxY⟩ := idx_of_mem (hcov d.tyR d.iR).1
  have hrec := pairLoop_rec iv s (dataFOf iv s data0 etav av amv) hiX hiY
  have hne := pairLoop_need iv s (dataFOf iv s data0 etav av amv) hiX hiY
  have hmth : mthC iv s (dataFOf iv s data0 etav av amv) d =
      (pairOf iv s (dataFOf iv s data0 etav av amv) (dataFOf iv s data0 etav av amv)[iX]!
        (dataFOf iv s data0 etav av amv)[iY]!).m := by
    rw [hxX, hxY]; rfl
  rw [hmth] at hlt
  have hle := hrec.2.2
  have hdm : d.m = 0 := by omega
  have hpm : (pairOf iv s (dataFOf iv s data0 etav av amv) (dataFOf iv s data0 etav av amv)[iX]!
      (dataFOf iv s data0 etav av amv)[iY]!).m = 1 := by omega
  have hc6t : c6ok = true := hc6ok.resolve_left (by omega)
  subst hc6t
  have hentry := hne (by omega)
  -- c6Of = some true: the entry has mXY ≤ 4 and its count stays 0
  have hsz : ¬ ((pairLoopOf iv s (dataFOf iv s data0 etav av amv)).2.2.2.2.size = 0) := by
    intro h
    rw [Array.size_eq_zero_iff] at h
    rw [h] at hentry
    simp at hentry
  unfold c6Of c6S at hc6
  rw [if_neg hsz] at hc6
  split at hc6
  · exact absurd hc6 (by simp)
  · rename_i hany
    have h4 : ¬ ((if (pairOf iv s (dataFOf iv s data0 etav av amv) (dataFOf iv s data0 etav av amv)[iX]!
        (dataFOf iv s data0 etav av amv)[iY]!).base > 0 then
          (pairOf iv s (dataFOf iv s data0 etav av amv) (dataFOf iv s data0 etav av amv)[iX]!
            (dataFOf iv s data0 etav av amv)[iY]!).m else 99) > 4) := by
      intro hgt
      apply hany
      exact Array.any_eq_true'.mpr ⟨_, hentry, by simp only [decide_eq_true_eq]; exact hgt⟩
    have hb : (pairOf iv s (dataFOf iv s data0 etav av amv) (dataFOf iv s data0 etav av amv)[iX]!
        (dataFOf iv s data0 etav av amv)[iY]!).base > 0 := by
      by_contra hb
      rw [if_neg hb] at h4
      omega
    rw [if_pos hb, hpm] at hentry
    simp only at hc6
    split at hc6
    · exact absurd hc6 (by simp)
    · rename_i neg6 htot
      simp only [Option.some.injEq, beq_iff_eq] at hc6
      subst hc6
      obtain ⟨-, hz⟩ := foldlM_zero _ _ (by
          intro e _ n n' hF
          obtain ⟨jX, jY, mXY⟩ := e
          simp only at hF
          split at hF
          · exact absurd hF (by simp)
          · rename_i stt hstt
            simp only [Option.some.injEq] at hF
            subst hF
            exact foldlM_c6_mono _ _ _ hstt) 0 htot
      have hF := hz _ (Array.mem_toList_iff.mpr hentry)
      simp only [List.range'_one, List.foldlM_cons, List.foldlM_nil] at hF
      split at hF
      · exact absurd hF (by simp)
      · rename_i stt hstt
        simp only [bind_pure, Option.some.injEq] at hstt hF
        -- the count of the one step is 0, so the minor is positive
        have hty : ¬ ((dataFOf iv s data0 etav av amv)[iX]!.typ = (dataFOf iv s data0 etav av amv)[iY]!.typ ∧
            (dataFOf iv s data0 etav av amv)[iX]!.typ ≤ 2) := by
          rintro ⟨h1, h2⟩
          rw [hxX, hxY, (hcov d.tyL d.iL).2.1, (hcov d.tyR d.iR).2.1] at h1
          rw [hxX, (hcov d.tyL d.iL).2.1] at h2
          obtain ⟨he, hh⟩ := typ_hor _ _ h1 h2
          exact hvalid ⟨hdm, he, hh⟩
        have hmn := c6Step0_pos hstt hF hty
        -- the class vectors
        obtain ⟨μX, φ1X, φEX, hμX, hX1, hXE, dU1, dUE⟩ := hCVF (J - J0S3 iv) hI iX hiX d.tyL d.iL
          (by rw [hxX]; exact (hcov d.tyL d.iL).2.1.symm) (by rw [hxX]; exact (hcov d.tyL d.iL).2.2.symm)
        obtain ⟨μY, φ1Y, φEY, hμY, hY1, hYE, dV1, dVE⟩ := hCVF (J - J0S3 iv) hI iY hiY d.tyR d.iR
          (by rw [hxY]; exact (hcov d.tyR d.iR).2.1.symm) (by rw [hxY]; exact (hcov d.tyR d.iR).2.2.symm)
        have hle2 := mnC_le (hH.2.1 iv.L) hE hI rfl rfl hX1 hXE hY1 hYE dU1 dUE dV1 dVE
        rw [hJt] at hle2
        simp only [real_inner_smul_left, real_inner_smul_right] at hle2
        have hpos : 0 < μX ^ 2 * μY ^ 2 * pDet 3 J d := by
          rw [pDet_zero J d hdm]
          have h0' : (0 : ℝ) < (mnC iv (dataFOf iv s data0 etav av amv) iX iY
              (devS (s0Of iv) (s5Of iv) (s10Of iv s data0) (dataFOf iv s data0 etav av amv) av amv iX).1
              (devS (s0Of iv) (s5Of iv) (s10Of iv s data0) (dataFOf iv s data0 etav av amv) av amv iX).2
              (dataFOf iv s data0 etav av amv)[iY]!.L1 (dataFOf iv s data0 etav av amv)[iY]!.LE
              (vnorm (ctxOf iv) (dataFOf iv s data0 etav av amv)[iY]!.L1)
              (vnorm (ctxOf iv) (dataFOf iv s data0 etav av amv)[iY]!.LE)
              (devS (s0Of iv) (s5Of iv) (s10Of iv s data0) (dataFOf iv s data0 etav av amv) av amv iY).1
              (devS (s0Of iv) (s5Of iv) (s10Of iv s data0) (dataFOf iv s data0 etav av amv) av amv iY).2 : ℝ) / 2 ^ Q :=
            div_pos (by exact_mod_cast hmn) twoQ_pos
          nlinarith [h0', hle2]
        have hμ : 0 < μX ^ 2 * μY ^ 2 := by positivity
        exact pos_of_mul_pos_right hpos hμ.le

end G2Num.CertSJ3Y.P14

#check @G2Num.CertSJ3Y.P14.S12_holds
#print axioms G2Num.CertSJ3Y.P14.S12_holds
