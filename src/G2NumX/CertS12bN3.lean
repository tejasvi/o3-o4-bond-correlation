/-
G2NumX.CertS12bN3 (kernel-only; generated from G2NumX.CertS12b with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertS12b in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertS12bN3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertS12b.
-/
import G2NumX.CertS12b
import G2NumX.CertS12N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
theorem pDet_zeroN3 (J : ℝ) (d : PairD) (hm : d.m = 0) :
    pDet 3 J d = ⟪LE 3 J d.tyL d.iL, LE 3 J d.tyR d.iR⟫_ℝ * ⟪L1 3 J d.tyL d.iL, L1 3 J d.tyR d.iR⟫_ℝ -
      ⟪LE 3 J d.tyL d.iL, L1 3 J d.tyR d.iR⟫_ℝ * ⟪L1 3 J d.tyL d.iL, LE 3 J d.tyR d.iR⟫_ℝ := by
  unfold pDet
  rw [hm, pow_zero]
  simp only [ContinuousLinearMap.one_apply]

/-- **S12'** (C6) at the core's thresholds, from the enumeration of the cut states (ClassVecFacts3 is in the statement) -/
theorem S12_c62_3_of (hEnum : G2Num.Link.stmt_stRep_isEnum) : stmt_S12_c62_3 := by
  intro iv hC hv s hs data0 h0 etav av amv hd hCVF J hJ
  refine ⟨fun d => pDet 3 J d, fun d _ _ => le_refl _, ?_⟩
  intro d hvalid hlt
  have hI : InI iv (J - J0F iv) := inI_of_memN3 hC hJ
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  have hE : IsEnum iv.L (stE iv) := hEnum iv.L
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
  unfold c6Of at hc6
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
        obtain ⟨μX, φ1X, φEX, hμX, hX1, hXE, dU1, dUE⟩ := hCVF (J - J0F iv) hI iX hiX d.tyL d.iL
          (by rw [hxX]; exact (hcov d.tyL d.iL).2.1.symm) (by rw [hxX]; exact (hcov d.tyL d.iL).2.2.symm)
        obtain ⟨μY, φ1Y, φEY, hμY, hY1, hYE, dV1, dVE⟩ := hCVF (J - J0F iv) hI iY hiY d.tyR d.iR
          (by rw [hxY]; exact (hcov d.tyR d.iR).2.1.symm) (by rw [hxY]; exact (hcov d.tyR d.iR).2.2.symm)
        have hle2 := mnC_leN3 hE hI rfl rfl hX1 hXE hY1 hYE dU1 dUE dV1 dVE
        rw [hJt] at hle2
        simp only [real_inner_smul_left, real_inner_smul_right] at hle2
        have hpos : 0 < μX ^ 2 * μY ^ 2 * pDet 3 J d := by
          rw [pDet_zeroN3 J d hdm]
          have h0' : (0 : ℝ) < (mnC iv (dataFOf iv s data0 etav av amv) iX iY
              (devOf iv s data0 (dataFOf iv s data0 etav av amv) etav av amv iX).1
              (devOf iv s data0 (dataFOf iv s data0 etav av amv) etav av amv iX).2
              (dataFOf iv s data0 etav av amv)[iY]!.L1 (dataFOf iv s data0 etav av amv)[iY]!.LE
              (vnorm (ctxOf iv) (dataFOf iv s data0 etav av amv)[iY]!.L1)
              (vnorm (ctxOf iv) (dataFOf iv s data0 etav av amv)[iY]!.LE)
              (devOf iv s data0 (dataFOf iv s data0 etav av amv) etav av amv iY).1
              (devOf iv s data0 (dataFOf iv s data0 etav av amv) etav av amv iY).2 : ℝ) / 2 ^ Q :=
            div_pos (by exact_mod_cast hmn) twoQ_pos
          nlinarith [h0', hle2]
        have hμ : 0 < μX ^ 2 * μY ^ 2 := by positivity
        exact pos_of_mul_pos_right hpos hμ.le

end G2Num.Cert5c
