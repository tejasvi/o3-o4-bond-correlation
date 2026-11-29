/-
G2S4a.ZonalSum: summability facts for the zonal expansions of K^{1/2} and R K^{1/2} (Section 6.3), and the derivative
of display (3): (x·y) e^{J x·y} = Σ_ℓ k_ℓ'(J) Π_ℓ(x, y) for J > 0 (the horizontal insertion, R = Σ_c r_c Π_c).
Tools: 2^{ke} k_e(J) ≤ k_e(2^k J) (power series with nonnegative coefficients vanishing below e), √x ≤ (a x + 1/a)/2,
and k_ℓ' = (ℓ/J) k_ℓ + k_{ℓ+1} ∈ [0, (ℓ/J + 1) k_ℓ] (S2's derivative identity and k_{ℓ+1} < k_ℓ).
-/
import G2S1.Zonal
import G2S2.Ratio
import G2S4a.StripEdges

noncomputable section
open MeasureTheory Filter Topology Set

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem kConc_nonneg' (hN : 2 ≤ N) (e : ℕ) {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ kConc N e J :=
  (hasSum_cK hN e J).nonneg fun n => mul_nonneg (cK_nonneg hN e n) (pow_nonneg hJ n)

/-- 2^{k e} k_e(J) ≤ k_e(2^k J) for J ≥ 0 -/
theorem kConc_scale_le (hN : 2 ≤ N) (e k : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    (2 : ℝ) ^ (k * e) * kConc N e J ≤ kConc N e (2 ^ k * J) := by
  have h1 := (hasSum_cK hN e J).mul_left ((2 : ℝ) ^ (k * e))
  have h2 := hasSum_cK hN e (2 ^ k * J)
  refine hasSum_le (fun n => ?_) h1 h2
  by_cases hn : n < e
  · rw [cK_of_lt hn]; simp
  · push Not at hn
    rw [mul_pow, ← pow_mul]
    have hc := cK_nonneg hN e n
    have hJn := pow_nonneg hJ n
    have h2le : (2 : ℝ) ^ (k * e) ≤ 2 ^ (k * n) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k hn)
    calc (2 : ℝ) ^ (k * e) * (cK N e n * J ^ n) = cK N e n * (2 ^ (k * e) * J ^ n) := by ring
      _ ≤ cK N e n * (2 ^ (k * n) * J ^ n) := by gcongr
      _ = cK N e n * (2 ^ (k * n) * J ^ n) := rfl

/-- k_e is nondecreasing on [0, ∞) -/
theorem kConc_mono (hN : 2 ≤ N) (e : ℕ) {J J' : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ J') : kConc N e J ≤ kConc N e J' :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ hJJ n) (cK_nonneg hN e n))
    (hasSum_cK hN e J) (hasSum_cK hN e J')

theorem summable_scale_kConc_dConc (hN : 2 ≤ N) (k : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    Summable fun e => (2 : ℝ) ^ (k * e) * kConc N e J * dConc N e := by
  refine Summable.of_nonneg_of_le (fun e => mul_nonneg (mul_nonneg (by positivity) (kConc_nonneg' hN e hJ))
    (dConc_pos_S1 hN e).le) (fun e => ?_) (summable_kConc_dConc hN (2 ^ k * J))
  rw [abs_of_nonneg (kConc_nonneg' hN e (by positivity))]
  exact mul_le_mul_of_nonneg_right (kConc_scale_le hN e k hJ) (dConc_pos_S1 hN e).le

theorem summable_geom_dConc (hN : 2 ≤ N) (k : ℕ) : Summable fun e : ℕ => ((2 : ℝ) ^ ((k + 1) * e))⁻¹ * dConc N e := by
  have hg : Summable fun e : ℕ => ((e : ℝ) + 1) ^ N * (1 / 2 : ℝ) ^ e := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N (r := (1 / 2 : ℝ)) (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    refine (h'.mul_left 2).congr fun e => ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  refine Summable.of_nonneg_of_le (fun e => mul_nonneg (by positivity) (dConc_pos_S1 hN e).le) (fun e => ?_) hg
  have hd := dConc_le_pow hN e
  have h2 : ((2 : ℝ) ^ ((k + 1) * e))⁻¹ ≤ (1 / 2 : ℝ) ^ e := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  calc ((2 : ℝ) ^ ((k + 1) * e))⁻¹ * dConc N e ≤ (1 / 2 : ℝ) ^ e * ((e : ℝ) + 1) ^ N :=
        mul_le_mul h2 hd (dConc_pos_S1 hN e).le (by positivity)
    _ = ((e : ℝ) + 1) ^ N * (1 / 2 : ℝ) ^ e := by ring

/-- √x ≤ (a x + 1/a)/2 for a > 0 -/
theorem sqrt_le_amgm {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) : Real.sqrt x ≤ (a * x + a⁻¹) / 2 := by
  have hy : 0 ≤ (a * x + a⁻¹) / 2 := by positivity
  have hsq : x ≤ ((a * x + a⁻¹) / 2) ^ 2 := by
    have h1 : ((a * x + a⁻¹) / 2) ^ 2 - x = ((a * x - a⁻¹) / 2) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg ((a * x - a⁻¹) / 2)]
  calc Real.sqrt x ≤ Real.sqrt (((a * x + a⁻¹) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (a * x + a⁻¹) / 2 := Real.sqrt_sq hy

/-- Σ 2^{ke} √k_e(J) d_e < ∞ for J ≥ 0 -/
theorem summable_scale_sqrt_kConc (hN : 2 ≤ N) (k : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    Summable fun e => (2 : ℝ) ^ (k * e) * Real.sqrt (kConc N e J) * dConc N e := by
  have hs := ((summable_scale_kConc_dConc hN (3 * k + 1) hJ).add (summable_geom_dConc (N := N) hN k)).div_const 2
  refine Summable.of_nonneg_of_le (fun e => mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (dConc_pos_S1 hN e).le) (fun e => ?_) hs
  have ha : (0 : ℝ) < 2 ^ ((2 * k + 1) * e) := by positivity
  have hb := sqrt_le_amgm (kConc_nonneg' hN e hJ) ha
  have hd := (dConc_pos_S1 hN e).le
  have e1 : (2 : ℝ) ^ (k * e) * 2 ^ ((2 * k + 1) * e) = 2 ^ ((3 * k + 1) * e) := by
    rw [← pow_add]; congr 1; ring
  have e2 : (2 : ℝ) ^ (k * e) * (2 ^ ((2 * k + 1) * e))⁻¹ = (2 ^ ((k + 1) * e))⁻¹ := by
    rw [show (2 * k + 1) * e = k * e + (k + 1) * e by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  calc (2 : ℝ) ^ (k * e) * Real.sqrt (kConc N e J) * dConc N e
      ≤ (2 : ℝ) ^ (k * e) * ((2 ^ ((2 * k + 1) * e) * kConc N e J + (2 ^ ((2 * k + 1) * e))⁻¹) / 2) * dConc N e := by
        gcongr
    _ = ((2 : ℝ) ^ ((3 * k + 1) * e) * kConc N e J * dConc N e + (2 ^ ((k + 1) * e))⁻¹ * dConc N e) / 2 := by
        rw [← e1, ← e2]; ring

/-- 0 ≤ k_ℓ'(J) ≤ (ℓ/J + 1) k_ℓ(J) for J > 0 -/
theorem deriv_kConc_bound (hN : 2 ≤ N) (e : ℕ) {J : ℝ} (hJ : 0 < J) :
    0 ≤ deriv (kConc N e) J ∧ deriv (kConc N e) J ≤ ((e : ℝ) / J + 1) * kConc N e J := by
  have h := kConc_deriv_mul N hN e J
  have hlt := kConc_succ_lt N hN e hJ
  have h0 := kConc_nonneg' hN (e + 1) hJ.le
  have hk := kConc_nonneg' hN e hJ.le
  have hd : deriv (kConc N e) J = (e : ℝ) / J * kConc N e J + kConc N (e + 1) J := by
    field_simp
    linarith
  rw [hd]
  constructor
  · have : 0 ≤ (e : ℝ) / J := by positivity
    positivity
  · nlinarith

/-- r_ℓ(J) = ∂_J log k_ℓ(J) -/
def rate (N l : ℕ) (J : ℝ) : ℝ := deriv (kConc N l) J / kConc N l J

theorem rate_sqrt_bound (hN : 2 ≤ N) (e : ℕ) {J : ℝ} (hJ : 0 < J) :
    0 ≤ rate N e J * Real.sqrt (kConc N e J) ∧
      rate N e J * Real.sqrt (kConc N e J) ≤ ((e : ℝ) / J + 1) * Real.sqrt (kConc N e J) := by
  have hk := kConc_pos hN e hJ
  obtain ⟨h0, h1⟩ := deriv_kConc_bound hN e hJ
  unfold rate
  have hs := Real.sqrt_pos.mpr hk
  constructor
  · positivity
  · have hsq : Real.sqrt (kConc N e J) * Real.sqrt (kConc N e J) = kConc N e J := Real.mul_self_sqrt hk.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    calc deriv (kConc N e) J * Real.sqrt (kConc N e J) ≤ (((e : ℝ) / J + 1) * kConc N e J) * Real.sqrt (kConc N e J) :=
          mul_le_mul_of_nonneg_right h1 hs.le
      _ = ((e : ℝ) / J + 1) * Real.sqrt (kConc N e J) * kConc N e J := by ring

theorem summable_rate_sqrt (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    Summable fun e => |rate N e J * Real.sqrt (kConc N e J)| * dConc N e := by
  have hs := (summable_scale_sqrt_kConc hN 1 hJ.le).mul_left (1 / J + 1)
  refine Summable.of_nonneg_of_le (fun e => mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN e).le) (fun e => ?_) hs
  obtain ⟨h0, h1⟩ := rate_sqrt_bound hN e hJ
  rw [abs_of_nonneg h0]
  have hd := (dConc_pos_S1 hN e).le
  have he : (e : ℝ) / J + 1 ≤ (1 / J + 1) * 2 ^ (1 * e) := by
    have h2 : (e : ℝ) + 1 ≤ 2 ^ e := by
      have := Nat.lt_two_pow_self (n := e)
      exact_mod_cast this
    have hJ1 : 0 < 1 / J := by positivity
    rw [one_mul]
    have : (e : ℝ) / J = (1 / J) * e := by ring
    rw [this]
    nlinarith [pow_pos (two_pos (α := ℝ)) e]
  calc rate N e J * Real.sqrt (kConc N e J) * dConc N e ≤ ((e : ℝ) / J + 1) * Real.sqrt (kConc N e J) * dConc N e :=
        mul_le_mul_of_nonneg_right h1 hd
    _ ≤ (1 / J + 1) * 2 ^ (1 * e) * Real.sqrt (kConc N e J) * dConc N e := by gcongr
    _ = (1 / J + 1) * ((2 : ℝ) ^ (1 * e) * Real.sqrt (kConc N e J) * dConc N e) := by ring

/-- **the derivative of display (3)**: (x·y) e^{J x·y} = Σ_ℓ k_ℓ'(J) Π_ℓ(x, y) for J > 0 -/
theorem deriv_exp_hasSum (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Sph N) :
    HasSum (fun e => deriv (kConc N e) J * zonal N e x y) (dot x y * Real.exp (J * dot x y)) := by
  set t := dot x y
  let u : ℕ → ℝ := fun e => (2 / J + 1) * ((2 : ℝ) ^ (1 * e) * kConc N e (2 * J) * dConc N e)
  have hu : Summable u := (summable_scale_kConc_dConc hN 1 (by linarith : (0 : ℝ) ≤ 2 * J)).mul_left _
  have hdiff : ∀ e, Differentiable ℝ (kConc N e) := fun e =>
    ((hKReg_kConc N hN).2.1 e).differentiable (by norm_num)
  have hbound : ∀ e (J' : ℝ), J' ∈ Ioo (J / 2) (2 * J) → ‖deriv (kConc N e) J' * zonal N e x y‖ ≤ u e := by
    intro e J' hJ'
    obtain ⟨h1, h2⟩ := hJ'
    have hJ'0 : 0 < J' := by linarith
    obtain ⟨d0, d1⟩ := deriv_kConc_bound hN e hJ'0
    have hz := abs_zonal_le hN e x y
    have hmono := kConc_mono hN e hJ'0.le h2.le
    have hk0 := kConc_nonneg' hN e hJ'0.le
    have hd := (dConc_pos_S1 hN e).le
    have hcoef : (e : ℝ) / J' + 1 ≤ (2 / J + 1) * 2 ^ (1 * e) := by
      have h2e : (e : ℝ) + 1 ≤ 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self (n := e)
      have hJJ : (e : ℝ) / J' ≤ 2 / J * e := by
        rw [div_le_iff₀ hJ'0]
        have : 2 / J * e * J' = e * (2 * J' / J) := by ring
        rw [this]
        have : 1 ≤ 2 * J' / J := by rw [le_div_iff₀ hJ]; linarith
        nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
      rw [one_mul]
      have hJ2 : 0 < 2 / J := by positivity
      nlinarith [pow_pos (two_pos (α := ℝ)) e]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0]
    calc deriv (kConc N e) J' * |zonal N e x y| ≤ (((e : ℝ) / J' + 1) * kConc N e J') * dConc N e :=
          mul_le_mul d1 hz (abs_nonneg _) (by positivity)
      _ ≤ ((2 / J + 1) * 2 ^ (1 * e) * kConc N e (2 * J)) * dConc N e := by gcongr
      _ = u e := by simp only [u]; ring
  have hderiv : ∀ e (J' : ℝ), J' ∈ Ioo (J / 2) (2 * J) →
      HasDerivAt (fun z => kConc N e z * zonal N e x y) (deriv (kConc N e) J' * zonal N e x y) J' :=
    fun e J' _ => ((hdiff e J').hasDerivAt).mul_const _
  have hJmem : J ∈ Ioo (J / 2) (2 * J) := ⟨by linarith, by linarith⟩
  have hsum0 : Summable fun e => kConc N e J * zonal N e x y := (exp_dot_hasSum hN J x y).summable
  have hD := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbound hJmem hsum0 hJmem
  have hfun : (fun z => ∑' e, kConc N e z * zonal N e x y) = fun z => Real.exp (z * t) := by
    funext z
    exact (exp_dot_hasSum hN z x y).tsum_eq
  rw [hfun] at hD
  have hE : HasDerivAt (fun z => Real.exp (z * t)) (t * Real.exp (J * t)) J := by
    have := ((hasDerivAt_id J).mul_const t).exp
    simpa [mul_comm] using this
  have heq := hD.unique hE
  have hsum1 : Summable fun e => deriv (kConc N e) J * zonal N e x y :=
    Summable.of_norm_bounded hu fun e => hbound e J hJmem
  rw [← heq]
  exact hsum1.hasSum

end G2S4a
