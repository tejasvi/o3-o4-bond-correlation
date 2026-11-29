/-
G2NumX.S3S7BvecN3 (kernel-only; generated from G2Num.S3S7Bvec with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.S3S7Bvec used by S10. Hand blocks
scripts/n3s10hand/S3S7BvecN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.S3S7Bvec.
-/
import G2Num.S3S7Bvec
import G2NumX.S3S7RateN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5
open scoped InnerProductSpace
/-- hand block (N = 3): the boundary vector in the signed basis carries the factor gFac(t, h, bb) (S10N3Base.inner_eS3_bvec3);
at N = 4 the factor is 1 on admissible states (Theta4_eq) -/
theorem inner_eS_bvec4N3 {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) (_ha : adm (s 0) (s 1) (s 2)) :
    ⟪eS3 s, bvec 3 J⟫_ℝ = Real.sqrt (W3 J (s 0) * W3 J (s 1) * W3 J (s 2)) * (kConc 3 (s 0) J * kConc 3 (s 2) J) *
      G2Num.SixJ.gFac (s 0) (s 1) (s 2) :=
  inner_eS3_bvec3 hJ s

/-- F = e^{-kb t} √(W_a W_b W_c)(J0 + t) k_a k_c (J0 + t) -/
def bFN3 (J0 kb : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(kb * t)) * Real.sqrt (W3 (J0 + t) a * W3 (J0 + t) b * W3 (J0 + t) c) *
    (kConc 3 a (J0 + t) * kConc 3 c (J0 + t))

/-- ρ = (3 r_a + r_b + 3 r_c)/2 - kb at J0 + t -/
def bR0N3 (J0 kb : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * rate 3 a (J0 + t) + rate 3 b (J0 + t) + 3 * rate 3 c (J0 + t)) / 2 - kb

/-- ρ' -/
def bR1N3 (J0 : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * deriv (rate 3 a) (J0 + t) + deriv (rate 3 b) (J0 + t) + 3 * deriv (rate 3 c) (J0 + t)) / 2

/-- ρ'' -/
def bR2N3 (J0 : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * deriv (deriv (rate 3 a)) (J0 + t) + deriv (deriv (rate 3 b)) (J0 + t) +
    3 * deriv (deriv (rate 3 c)) (J0 + t)) / 2

theorem hasDerivAt_kshiftN3 (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => kConc 3 l (J0 + t)) (kConc 3 l (J0 + y) * rate 3 l (J0 + y)) y := by
  have h := hasDerivAt_shift (hasDerivAt_kConc3 l (J0 + y))
  have hk := (G2Kernel.kConc_pos (N := 3) (by norm_num) l hy).ne'
  have e : deriv (kConc 3 l) (J0 + y) = kConc 3 l (J0 + y) * rate 3 l (J0 + y) := by
    unfold rate; field_simp
  rwa [e] at h

theorem rate_hasDerivAtN3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (rate 3 l) (deriv (rate 3 l) J) J :=
  (((rate_contDiffOnN3 l).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hJ)).hasDerivAt

theorem drate_contDiffOnN3 (l : ℕ) : ContDiffOn ℝ 2 (deriv (rate 3 l)) (Set.Ioi 0) :=
  (rate_contDiffOnN3 l).deriv_of_isOpen isOpen_Ioi (by norm_num)

theorem drate_hasDerivAtN3 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (rate 3 l)) (deriv (deriv (rate 3 l)) J) J :=
  (((drate_contDiffOnN3 l).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hJ)).hasDerivAt

theorem hasDerivAt_bR0N3 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (bR0N3 J0 kb a b c) (bR1N3 J0 a b c y) y := by
  have ha := hasDerivAt_shift (rate_hasDerivAtN3 a hy)
  have hb := hasDerivAt_shift (rate_hasDerivAtN3 b hy)
  have hc := hasDerivAt_shift (rate_hasDerivAtN3 c hy)
  have h := ((((ha.const_mul 3).add hb).add (hc.const_mul 3)).div_const 2).sub_const kb
  unfold bR0N3 bR1N3
  exact h

theorem hasDerivAt_bR1N3 (J0 : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (bR1N3 J0 a b c) (bR2N3 J0 a b c y) y := by
  have ha := hasDerivAt_shift (drate_hasDerivAtN3 a hy)
  have hb := hasDerivAt_shift (drate_hasDerivAtN3 b hy)
  have hc := hasDerivAt_shift (drate_hasDerivAtN3 c hy)
  have h := (((ha.const_mul 3).add hb).add (hc.const_mul 3)).div_const 2
  unfold bR1N3 bR2N3
  exact h

theorem hasDerivAt_bFN3 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (bFN3 J0 kb a b c) (bFN3 J0 kb a b c y * bR0N3 J0 kb a b c y) y := by
  have hPa := W4_posN3 hy a
  have hPb := W4_posN3 hy b
  have hPc := W4_posN3 hy c
  have hP : HasDerivAt (fun t => W3 (J0 + t) a * W3 (J0 + t) b * W3 (J0 + t) c)
      (W3 (J0 + y) a * W3 (J0 + y) b * W3 (J0 + y) c * (rate 3 a (J0 + y) + rate 3 b (J0 + y) + rate 3 c (J0 + y))) y := by
    have h := ((hasDerivAt_W4N3 a hy).mul (hasDerivAt_W4N3 b hy)).mul (hasDerivAt_W4N3 c hy)
    convert h using 1; simp only [Pi.mul_apply]; ring
  have hPpos : 0 < W3 (J0 + y) a * W3 (J0 + y) b * W3 (J0 + y) c := by positivity
  have hS := hP.sqrt hPpos.ne'
  have hE : HasDerivAt (fun t => Real.exp (-(kb * t))) (Real.exp (-(kb * y)) * -kb) y := by
    have h := ((hasDerivAt_id y).const_mul kb).neg.exp
    simpa using h
  have hF := (hE.mul hS).mul ((hasDerivAt_kshiftN3 a hy).mul (hasDerivAt_kshiftN3 c hy))
  have hs0 : Real.sqrt (W3 (J0 + y) a * W3 (J0 + y) b * W3 (J0 + y) c) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
  have e : bFN3 J0 kb a b c = fun t => Real.exp (-(kb * t)) * Real.sqrt (W3 (J0 + t) a * W3 (J0 + t) b * W3 (J0 + t) c) *
      (kConc 3 a (J0 + t) * kConc 3 c (J0 + t)) := rfl
  rw [e]
  convert hF using 1
  simp only [Pi.mul_apply, bR0N3]
  exact (alg_bF _ _ _ _ _ _ _ _ _ hs0 (Real.mul_self_sqrt hPpos.le)).symm

theorem hasDerivAt_bG1N3 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun z => bFN3 J0 kb a b c z * bR0N3 J0 kb a b c z)
      (bFN3 J0 kb a b c y * (bR0N3 J0 kb a b c y ^ 2 + bR1N3 J0 a b c y)) y := by
  have h := (hasDerivAt_bFN3 J0 kb a b c hy).mul (hasDerivAt_bR0N3 J0 kb a b c hy)
  convert h using 1; ring

theorem hasDerivAt_bG2N3 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun z => bFN3 J0 kb a b c z * (bR0N3 J0 kb a b c z ^ 2 + bR1N3 J0 a b c z))
      (bFN3 J0 kb a b c y * (bR0N3 J0 kb a b c y ^ 3 + 3 * bR0N3 J0 kb a b c y * bR1N3 J0 a b c y + bR2N3 J0 a b c y)) y := by
  have h := (hasDerivAt_bFN3 J0 kb a b c hy).mul (((hasDerivAt_bR0N3 J0 kb a b c hy).pow 2).add (hasDerivAt_bR1N3 J0 a b c hy))
  convert h using 1; simp only [Pi.add_apply, Pi.pow_apply]; norm_num; ring

/-- hand block (N = 3): as the generated block, with W3 = k (no factor (l + 1)) in hW -/
theorem bF_contDiffOnN3 (J0 kb : ℝ) (a b c : ℕ) : ContDiffOn ℝ 3 (bFN3 J0 kb a b c) {y | 0 < J0 + y} := by
  have hW : ∀ l, ContDiff ℝ 3 (fun t => W3 (J0 + t) l) := fun l => by
    unfold W3; exact contDiff_shift (contDiff_kConc4N3 l 3) J0
  have hP : ContDiffOn ℝ 3 (fun t => Real.sqrt (W3 (J0 + t) a * W3 (J0 + t) b * W3 (J0 + t) c)) {y | 0 < J0 + y} :=
    (((hW a).mul (hW b)).mul (hW c)).contDiffOn.sqrt (fun y hy => by
      have := W4_posN3 hy a; have := W4_posN3 hy b; have := W4_posN3 hy c; positivity)
  have hE : ContDiff ℝ 3 (fun t => Real.exp (-(kb * t))) := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  exact (hE.contDiffOn.mul hP).mul ((contDiff_shift (contDiff_kConc4N3 a 3) J0).contDiffOn.mul
    (contDiff_shift (contDiff_kConc4N3 c 3) J0).contDiffOn)

theorem bF_posN3 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) : 0 < bFN3 J0 kb a b c y := by
  have := W4_posN3 hy a; have := W4_posN3 hy b; have := W4_posN3 hy c
  have := G2Kernel.kConc_pos (N := 3) (by norm_num) a hy
  have := G2Kernel.kConc_pos (N := 3) (by norm_num) c hy
  have hs : 0 < Real.sqrt (W3 (J0 + y) a * W3 (J0 + y) b * W3 (J0 + y) c) := Real.sqrt_pos.mpr (by positivity)
  unfold bFN3; positivity

/-- Taylor of order 2 for F, with F''' = F (ρ³ + 3 ρ ρ' + ρ'') at a point τ of [0, t] -/
theorem bF_taylorN3 (J0 kb : ℝ) (a b c : ℕ) {t : ℝ} (hsub : Set.uIcc 0 t ⊆ {y | 0 < J0 + y}) :
    ∃ τ ∈ Set.uIcc 0 t, bFN3 J0 kb a b c t = bFN3 J0 kb a b c 0 + bFN3 J0 kb a b c 0 * bR0N3 J0 kb a b c 0 * t +
      bFN3 J0 kb a b c 0 * (bR0N3 J0 kb a b c 0 ^ 2 + bR1N3 J0 a b c 0) / 2 * t ^ 2 +
      bFN3 J0 kb a b c τ * (bR0N3 J0 kb a b c τ ^ 3 + 3 * bR0N3 J0 kb a b c τ * bR1N3 J0 a b c τ + bR2N3 J0 a b c τ) / 6 * t ^ 3 := by
  have hUo : IsOpen {y : ℝ | 0 < J0 + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have h0U : (0 : ℝ) ∈ {y : ℝ | 0 < J0 + y} := hsub Set.left_mem_uIcc
  obtain ⟨τ, hτ, e⟩ := taylor3 hUo (bF_contDiffOnN3 J0 kb a b c) hsub
  have hτU : τ ∈ {y : ℝ | 0 < J0 + y} := hsub hτ
  have d1 : ∀ y ∈ {y : ℝ | 0 < J0 + y}, deriv (bFN3 J0 kb a b c) y = bFN3 J0 kb a b c y * bR0N3 J0 kb a b c y :=
    fun y hy => (hasDerivAt_bFN3 J0 kb a b c hy).deriv
  have d2 : ∀ y ∈ {y : ℝ | 0 < J0 + y}, deriv (deriv (bFN3 J0 kb a b c)) y =
      bFN3 J0 kb a b c y * (bR0N3 J0 kb a b c y ^ 2 + bR1N3 J0 a b c y) := fun y hy => by
    have hev : deriv (bFN3 J0 kb a b c) =ᶠ[nhds y] (fun z => bFN3 J0 kb a b c z * bR0N3 J0 kb a b c z) :=
      Filter.eventually_of_mem (hUo.mem_nhds hy) d1
    rw [hev.deriv_eq]
    exact (hasDerivAt_bG1N3 J0 kb a b c hy).deriv
  have d3 : deriv (deriv (deriv (bFN3 J0 kb a b c))) τ =
      bFN3 J0 kb a b c τ * (bR0N3 J0 kb a b c τ ^ 3 + 3 * bR0N3 J0 kb a b c τ * bR1N3 J0 a b c τ + bR2N3 J0 a b c τ) := by
    have hev : deriv (deriv (bFN3 J0 kb a b c)) =ᶠ[nhds τ]
        (fun z => bFN3 J0 kb a b c z * (bR0N3 J0 kb a b c z ^ 2 + bR1N3 J0 a b c z)) :=
      Filter.eventually_of_mem (hUo.mem_nhds hτU) d2
    rw [hev.deriv_eq]
    exact (hasDerivAt_bG2N3 J0 kb a b c hτU).deriv
  refine ⟨τ, hτ, ?_⟩
  have i2 : iteratedDeriv 2 (bFN3 J0 kb a b c) 0 = deriv (deriv (bFN3 J0 kb a b c)) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : iteratedDeriv 3 (bFN3 J0 kb a b c) τ = deriv (deriv (deriv (bFN3 J0 kb a b c))) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [e, iteratedDeriv_one, i2, i3, d1 0 h0U, d2 0 h0U, d3]


/-- e^{-kb t} ⟨e_s, b(J0 + t)⟩ at the cut state j (0 off the states) -/
def bFnN3 (iv : IvData) (t : ℝ) (j : ℕ) : ℝ :=
  if h : j < nSt iv then Real.exp (-(kbR iv * t)) * ⟪eS3 (stE iv ⟨j, h⟩), bvec 3 (J0F iv + t)⟫_ℝ else 0

theorem lab_leN3 (iv : IvData) (hC : HypC3 iv) {j : ℕ} (hj : j < nSt iv) (τ : Fin 3) : (labA iv τ)[j]! ≤ iv.L := by
  rw [labA_getN3 iv hC.1 τ hj]; exact stE_le iv hj τ

/-- F on the interval lies in F(0) e^{±eh}: the core's bIt -/
theorem mem_bItN3 (iv : IvData) (hC : HypC3 iv) (a b c : ℕ) (b0 rrI : SI) (hb0 : b0.Mem (bFN3 (J0F iv) (kbR iv) a b c 0))
    (hrr : ∀ y, |y| ≤ G2Num.Link5c.hF iv → rrI.Mem (bR0N3 (J0F iv) (kbR iv) a b c y)) {τ : ℝ} (hτ : InI iv τ) :
    (⟨(SI.pt b0.lo * expPt (-(cdQ (G2Num.L5.hQ iv * SI.mag rrI)))).lo,
      (SI.pt b0.hi * expPt (cdQ (G2Num.L5.hQ iv * SI.mag rrI))).hi⟩ : SI).Mem (bFN3 (J0F iv) (kbR iv) a b c τ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have htF := inI_absN3 iv hC hτ
  obtain ⟨θ, hθ, eF⟩ := mv_exp (F := bFN3 (J0F iv) (kbR iv) a b c) (ρ := bR0N3 (J0F iv) (kbR iv) a b c)
    (h := G2Num.Link5c.hF iv) (C := (SI.mag rrI : ℝ) / 2 ^ Q)
    (fun y hy => hasDerivAt_bFN3 _ _ a b c (pos_of_absN3 iv hC hy))
    (fun y hy => bF_posN3 _ _ a b c (pos_of_absN3 iv hC hy))
    (fun y hy => abs_le_mag_div (hrr y hy)) htF
  set eh : ℤ := cdQ (G2Num.L5.hQ iv * SI.mag rrI) with heh
  have hθe : |θ| ≤ (eh : ℝ) / 2 ^ Q := by
    have hm : (0 : ℝ) ≤ (SI.mag rrI : ℝ) := by unfold SI.mag; positivity
    have hc := le_cdQ (G2Num.L5.hQ iv * SI.mag rrI)
    push_cast at hc
    have hτq : |τ| ≤ (G2Num.L5.hQ iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hτ
    calc |θ| ≤ (SI.mag rrI : ℝ) / 2 ^ Q * |τ| := hθ
      _ ≤ (SI.mag rrI : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) := by gcongr
      _ = ((G2Num.L5.hQ iv : ℝ) * (SI.mag rrI : ℝ) / 2 ^ Q) / 2 ^ Q := by ring
      _ ≤ (eh : ℝ) / 2 ^ Q := by gcongr
  have hF0 : 0 < bFN3 (J0F iv) (kbR iv) a b c 0 :=
    bF_posN3 _ _ a b c (pos_of_absN3 iv hC (by rw [abs_zero]; exact le_trans (abs_nonneg τ) htF))
  have hlo := (SI.mem_mul (SI.mem_pt b0.lo) (mem_expPt (-eh))).1
  have hhi := (SI.mem_mul (SI.mem_pt b0.hi) (mem_expPt eh)).2
  push_cast at hlo hhi
  have hb1 := hb0.1
  have hb2 := hb0.2
  have hexp1 : Real.exp (-(eh : ℝ) / 2 ^ Q) ≤ Real.exp θ := by
    apply Real.exp_le_exp.mpr
    have := neg_abs_le θ
    have : -(eh : ℝ) / 2 ^ Q = -((eh : ℝ) / 2 ^ Q) := by ring
    linarith
  have hexp2 : Real.exp θ ≤ Real.exp ((eh : ℝ) / 2 ^ Q) := Real.exp_le_exp.mpr (le_trans (le_abs_self θ) hθe)
  have hepos : 0 < Real.exp θ := Real.exp_pos θ
  refine ⟨?_, ?_⟩
  · show ((SI.pt b0.lo * expPt (-eh)).lo : ℝ) ≤ bFN3 (J0F iv) (kbR iv) a b c τ * 2 ^ Q
    refine le_trans hlo ?_
    rw [eF]
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    rcases le_or_gt (b0.lo : ℝ) 0 with h0 | h0
    · have : (b0.lo : ℝ) / 2 ^ Q * Real.exp (-(eh : ℝ) / 2 ^ Q) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h0 hQ0.le) (Real.exp_pos _).le
      have : 0 < bFN3 (J0F iv) (kbR iv) a b c 0 * Real.exp θ := mul_pos hF0 hepos
      linarith
    · have h1 : (b0.lo : ℝ) / 2 ^ Q ≤ bFN3 (J0F iv) (kbR iv) a b c 0 := by rw [div_le_iff₀ hQ0]; exact hb1
      exact mul_le_mul h1 hexp1 (Real.exp_pos _).le hF0.le
  · show bFN3 (J0F iv) (kbR iv) a b c τ * 2 ^ Q ≤ ((SI.pt b0.hi * expPt eh).hi : ℝ)
    refine le_trans ?_ hhi
    rw [eF]
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    have h1 : bFN3 (J0F iv) (kbR iv) a b c 0 ≤ (b0.hi : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hb2
    exact mul_le_mul h1 hexp2 hepos.le (le_trans hF0.le h1)

theorem swl_memN3 (iv : IvData) (hC : HypC3 iv) {l : ℕ} (hl : l ≤ iv.L) :
    ((swlOf iv)[l]!).Mem (Real.sqrt (W3 (J0F iv) l)) := by
  have H4 := hyp4_of_hypCN3 iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [cfOf_m4N3 iv hC.1]
  unfold swlOf
  rw [get_range_map _ (by unfold Cfg.LL; omega)]
  exact mem_sqrt' (bessel_J0_3_holds iv (cfOf iv) H4 l (by unfold Cfg.LV; omega)).2.1

end G2Num.Cert5c
