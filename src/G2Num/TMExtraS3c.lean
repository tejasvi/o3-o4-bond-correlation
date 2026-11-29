/- generated from G2Num.TMExtraS4c (34feb6cf..., unchanged up to the renames S4c -> S3c of the core module, the
namespace and the module names; 7 renames). Its own header follows. -/
/- generated from G2Num.TMExtraS4 (0c43c8f7..., unchanged up to the namespace and, in TMExtra, the margin steps) -/
/- generated from G2Num.TMExtra5b (ce0cf770..., unchanged): namespace G2Num.PilotS3c, import chain S4 -/
/-
G2Num.TMExtraS3c (kernel-only; L4.1-L4.2 for the small-J core, G2Num.PilotSmallJ3c, unchanged): SI.div / SI.inv without a sign hypothesis
(the wide branch holds every value of size ≤ 2^1536), and the soundness of TM.sqrt (rangePos), TM.inv and TM.invsqrt (range margin:
lower end ≥ 2^128 at scale 2^Q, i.e. values of size ≥ 2^-384), all through TM.encl_compose (G2Num.TMSoundS3cb).
The margin is needed (G2Num.ProbeInvMargin (the small-J core; same TM.inv code)): below it the computed divisor g²g² (g³√g) can round to an interval holding 0.
-/
import G2Num.SIExtraS3c
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace G2Num.PilotS3c

namespace SI

theorem Q3_eq : (2 : ℝ) ^ Q * 2 ^ Q * 2 ^ Q = 2 ^ 1536 := by
  rw [← pow_add, ← pow_add]; norm_num [Q]

theorem BIG_cast : ((BIG : ℤ) : ℝ) = 2 ^ Q * 2 ^ Q * 2 ^ Q * 2 ^ Q := by
  unfold BIG; push_cast; rw [SQ_cast]

theorem mem_wide {z : ℝ} (hz : |z| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q) : SI.wide.Mem z := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp hz
  have m1 := mul_le_mul_of_nonneg_right h1 hQ.le
  have m2 := mul_le_mul_of_nonneg_right h2 hQ.le
  constructor
  · show (((-BIG : ℤ)) : ℝ) ≤ z * 2 ^ Q
    rw [Int.cast_neg, BIG_cast]; linarith
  · show z * 2 ^ Q ≤ ((BIG : ℤ) : ℝ)
    rw [BIG_cast]; linarith

theorem mem_div_gen {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hq : |x / y| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q) :
    (SI.div a b).Mem (x / y) := by
  by_cases hs : 0 < b.lo ∨ b.hi < 0
  · exact mem_div ha hb hs
  · push_neg at hs
    have e : SI.div a b = SI.wide := by
      unfold SI.div
      rw [if_neg (not_lt.mpr hs.1), if_neg (not_lt.mpr hs.2)]
    rw [e]; exact mem_wide hq

theorem mem_inv_gen {b : SI} {y : ℝ} (hb : b.Mem y) (hq : |1 / y| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q) : (SI.inv b).Mem (1 / y) := by
  have h1 : SI.one.Mem 1 := by
    have := mem_ofInt 1; simpa [SI.one] using this
  show (SI.div SI.one b).Mem (1 / y)
  exact mem_div_gen h1 hb hq

/-- |1/u| ≤ 2^1536 from 1 ≤ 2^1536 |u| -/
theorem inv_bound {u : ℝ} (hu : 1 ≤ 2 ^ 1536 * |u|) : |1 / u| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q := by
  rw [Q3_eq]
  have hu0 : 0 < |u| := by
    rcases (abs_nonneg u).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hu; norm_num at hu
  rw [abs_div, abs_one, div_le_iff₀ hu0]
  linarith

/-- 0 < s, 1 ≤ 2^e s, e k ≤ 1536 ⟹ 1 ≤ 2^1536 s^k -/
theorem pow_margin {s : ℝ} (hs : 0 < s) {e : ℕ} (ha : 1 ≤ 2 ^ e * s) (k : ℕ) (hk : e * k ≤ 1536) :
    1 ≤ 2 ^ 1536 * s ^ k := by
  have h1 : (1 : ℝ) ≤ (2 ^ e * s) ^ k := one_le_pow₀ ha
  have h2 : (2 : ℝ) ^ (e * k) ≤ 2 ^ 1536 := pow_le_pow_right₀ (by norm_num) hk
  calc (1 : ℝ) ≤ (2 ^ e * s) ^ k := h1
    _ = 2 ^ (e * k) * s ^ k := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ 1536 * s ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- the divisor bound used by every TM.inv / sqrt / invsqrt coefficient: |u| = s^k with s ≥ 2^-e -/
theorem inv_bound_pow {s : ℝ} (hs : 0 < s) {e : ℕ} (ha : 1 ≤ 2 ^ e * s) (k : ℕ) (hk : e * k ≤ 1536) {u : ℝ}
    (hu : |u| = s ^ k) : |1 / u| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q :=
  inv_bound (by rw [hu]; exact pow_margin hs ha k hk)

/-- a member of an interval with lower end ≥ 2^m (m ≤ Q) is ≥ 2^-(Q - m) -/
theorem margin_lo {g : SI} {ξ : ℝ} (hg : g.Mem ξ) {m : ℕ} (hm : (2 : ℤ) ^ m ≤ g.lo) (hmQ : m ≤ Q) :
    1 ≤ 2 ^ (Q - m) * ξ := by
  have h1 := hg.1
  have hm' : (2 : ℝ) ^ m ≤ (g.lo : ℝ) := by exact_mod_cast hm
  have hQ : (2 : ℝ) ^ Q = 2 ^ m * 2 ^ (Q - m) := by rw [← pow_add]; congr 1; omega
  have hc : (0 : ℝ) < 2 ^ m := by positivity
  have : (2 : ℝ) ^ m * 1 ≤ 2 ^ m * (2 ^ (Q - m) * ξ) := by
    calc (2 : ℝ) ^ m * 1 = 2 ^ m := mul_one _
      _ ≤ g.lo := hm'
      _ ≤ ξ * 2 ^ Q := h1
      _ = 2 ^ m * (2 ^ (Q - m) * ξ) := by rw [hQ]; ring
  exact le_of_mul_le_mul_left this hc

/-- a member of an interval with upper end ≤ -2^m (m ≤ Q) is ≤ -2^-(Q - m) -/
theorem margin_hi {g : SI} {ξ : ℝ} (hg : g.Mem ξ) {m : ℕ} (hm : g.hi ≤ -(2 : ℤ) ^ m) (hmQ : m ≤ Q) :
    1 ≤ 2 ^ (Q - m) * (-ξ) := by
  have h2 := hg.2
  have hm' : (g.hi : ℝ) ≤ -(2 : ℝ) ^ m := by exact_mod_cast hm
  have hQ : (2 : ℝ) ^ Q = 2 ^ m * 2 ^ (Q - m) := by rw [← pow_add]; congr 1; omega
  have hc : (0 : ℝ) < 2 ^ m := by positivity
  have h3 : ξ * (2 ^ m * 2 ^ (Q - m)) ≤ -(2 : ℝ) ^ m := by rw [← hQ]; exact le_trans h2 hm'
  have : (2 : ℝ) ^ m * 1 ≤ 2 ^ m * (2 ^ (Q - m) * (-ξ)) := by linarith
  exact le_of_mul_le_mul_left this hc

/-- √ of a value ≥ 2^-2e is ≥ 2^-e -/
theorem sqrt_margin {ξ : ℝ} (hξ : 0 < ξ) {e : ℕ} (h1 : 1 ≤ 2 ^ (2 * e) * ξ) : 1 ≤ 2 ^ e * Real.sqrt ξ := by
  have hsq : (2 ^ e * Real.sqrt ξ) ^ 2 = 2 ^ (2 * e) * ξ := by
    rw [mul_pow, Real.sq_sqrt hξ.le, ← pow_mul, mul_comm e 2]
  have ha0 : 0 ≤ (2 : ℝ) ^ e * Real.sqrt ξ := by positivity
  by_contra hc; push_neg at hc
  have : (2 ^ e * Real.sqrt ξ) ^ 2 < 1 := by nlinarith
  linarith

end SI

namespace TM

theorem a0_mem_range {h : ℤ} (hh : 0 ≤ h) {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {y : ℝ} (hy : f.a0.Mem y) :
    (TM.range (mkCtx h) f).Mem y := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  have hz : |(0 : ℝ)| * 2 ^ Q ≤ h := by rw [abs_zero, zero_mul]; exact_mod_cast hh
  obtain ⟨ρ, hρ, _⟩ := hr 0 hz
  have hm := SI.mem_add (mem_prange (h := h) hy h1 h2 hz) (SI.mem_mul hρ (mem_T3 hz))
  have e : y + α1 * 0 + α2 * 0 ^ 2 + ρ * 0 ^ 3 = y := by ring
  rw [e] at hm
  exact hm

/-- positive members of an interval with lower end ≥ 2^m, as squares s² with 1 ≤ 2^((Q - m)/2) s -/
theorem sq_margin {g : SI} {ξ : ℝ} (hg : g.Mem ξ) {m e : ℕ} (hm : (2 : ℤ) ^ m ≤ g.lo) (hmQ : m ≤ Q) (he : Q - m = 2 * e) :
    ∃ s : ℝ, 0 < s ∧ ξ = s ^ 2 ∧ 1 ≤ 2 ^ e * s := by
  have h1 := SI.margin_lo hg hm hmQ
  rw [he] at h1
  have hξ0 : 0 < ξ := by
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ (2 * e))
    linarith
  exact ⟨Real.sqrt ξ, Real.sqrt_pos.mpr hξ0, (Real.sq_sqrt hξ0.le).symm, SI.sqrt_margin hξ0 h1⟩

theorem encl_sqrt {h : ℤ} (hh : 0 ≤ h) {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) (hpos : 0 < (TM.range (mkCtx h) f).lo) :
    (TM.sqrt (mkCtx h) f).Encl h (fun t => Real.sqrt (φ t)) := by
  have hval : ∀ ξ, (TM.range (mkCtx h) f).Mem ξ → ∃ s : ℝ, 0 < s ∧ ξ = s ^ 2 ∧ 1 ≤ 2 ^ 256 * s := by
    intro ξ hξ
    have hm1 : (2 : ℤ) ^ 0 ≤ (TM.range (mkCtx h) f).lo := by rw [pow_zero]; omega
    exact sq_margin hξ hm1 (Nat.zero_le _) (by norm_num [Q])
  have hc : ¬ ((TM.range (mkCtx h) f).lo ≤ 0) := by omega
  unfold TM.sqrt
  dsimp only
  rw [if_neg hc]
  refine encl_compose hh hf (F := Real.sqrt) (F1 := fun y => 1 / Real.sqrt y / ((2 : ℤ) : ℝ))
    (F2 := fun y => -(1 / (y * Real.sqrt y) / ((4 : ℤ) : ℝ)))
    (F3 := fun y => ((3 : ℤ) : ℝ) * (1 / (y * y * Real.sqrt y)) / ((8 : ℤ) : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨s, hs, rfl, -⟩ := hval y hy
    beta_reduce
    have hs' : s ≠ 0 := hs.ne'
    refine (Real.hasDerivAt_sqrt (by positivity)).congr_deriv ?_
    rw [Real.sqrt_sq hs.le]; push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨s, hs, rfl, -⟩ := hval y hy
    beta_reduce
    have hs' : s ≠ 0 := hs.ne'
    have hq : Real.sqrt (s ^ 2) ≠ 0 := by rw [Real.sqrt_sq hs.le]; exact hs'
    refine (((hasDerivAt_const (s ^ 2) (1 : ℝ)).div (Real.hasDerivAt_sqrt (by positivity)) hq).div_const
      ((2 : ℤ) : ℝ)).congr_deriv ?_
    rw [Real.sqrt_sq hs.le]; push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨s, hs, rfl, -⟩ := hval y hy
    beta_reduce
    have hs' : s ≠ 0 := hs.ne'
    have hq : s ^ 2 * Real.sqrt (s ^ 2) ≠ 0 := by rw [Real.sqrt_sq hs.le]; positivity
    refine ((((hasDerivAt_const (s ^ 2) (1 : ℝ)).div ((hasDerivAt_id' (s ^ 2)).mul
      (Real.hasDerivAt_sqrt (by positivity))) hq).div_const ((4 : ℤ) : ℝ)).neg).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [Real.sqrt_sq hs.le]; push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨s, hs, e, -⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_sqrt hy (by rw [e]; positivity)
  · intro y hy
    obtain ⟨s, hs, rfl, hm⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_divN 2 (by norm_num) (SI.mem_inv_gen (SI.mem_sqrt hy (by positivity))
      (SI.inv_bound_pow hs hm 1 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos hs]; ring)))
  · intro y hy
    obtain ⟨s, hs, rfl, hm⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_neg (SI.mem_divN 4 (by norm_num) (SI.mem_inv_gen (SI.mem_mul hy (SI.mem_sqrt hy (by positivity)))
      (SI.inv_bound_pow hs hm 3 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos (by positivity)]; ring))))
  · intro y hy
    obtain ⟨s, hs, rfl, hm⟩ := hval y hy
    beta_reduce
    exact SI.mem_divN 8 (by norm_num) (SI.mem_smulN 3 (SI.mem_inv_gen
      (SI.mem_mul (SI.mem_mul hy hy) (SI.mem_sqrt hy (by positivity)))
      (SI.inv_bound_pow hs hm 5 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos (by positivity)]; ring))))

theorem encl_inv {h : ℤ} (hh : 0 ≤ h) {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ)
    (hm : (2 : ℤ) ^ 128 ≤ (TM.range (mkCtx h) f).lo ∨ (TM.range (mkCtx h) f).hi ≤ -(2 : ℤ) ^ 128) :
    (TM.inv (mkCtx h) f).Encl h (fun t => 1 / φ t) := by
  have hval : ∀ ξ, (TM.range (mkCtx h) f).Mem ξ → 0 < |ξ| ∧ 1 ≤ 2 ^ 384 * |ξ| := by
    intro ξ hξ
    have e : Q - 128 = 384 := by norm_num [Q]
    have h1 : 1 ≤ 2 ^ 384 * |ξ| := by
      rcases hm with hm | hm
      · have := SI.margin_lo hξ hm (by norm_num [Q]); rw [e] at this
        exact le_trans this (mul_le_mul_of_nonneg_left (le_abs_self ξ) (by positivity))
      · have := SI.margin_hi hξ hm (by norm_num [Q]); rw [e] at this
        exact le_trans this (mul_le_mul_of_nonneg_left (neg_le_abs ξ) (by positivity))
    refine ⟨?_, h1⟩
    rcases (abs_nonneg ξ).lt_or_eq with hp | hp
    · exact hp
    · rw [← hp, mul_zero] at h1; norm_num at h1
  have hc : ¬ ((TM.range (mkCtx h) f).lo < MARGIN ∧ -MARGIN < (TM.range (mkCtx h) f).hi) := by
    unfold MARGIN
    rintro ⟨h1, h2⟩; rcases hm with hm | hm <;> omega
  unfold TM.inv
  dsimp only
  split_ifs with hsplit
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsplit
    exact hc hsplit
  refine encl_compose hh hf (F := fun y => 1 / y) (F1 := fun y => -(1 / y * (1 / y)))
    (F2 := fun y => ((2 : ℤ) : ℝ) * (1 / y * (1 / y) * (1 / y)))
    (F3 := fun y => ((-6 : ℤ) : ℝ) * (1 / (y * y * (y * y)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    beta_reduce
    have hy0 : y ≠ 0 := abs_pos.mp (hval y hy).1
    refine ((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) hy0).congr_deriv ?_
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    beta_reduce
    have hy0 : y ≠ 0 := abs_pos.mp (hval y hy).1
    have d0 := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) hy0
    refine ((d0.mul d0).neg).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    beta_reduce
    have hy0 : y ≠ 0 := abs_pos.mp (hval y hy).1
    have d0 := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) hy0
    refine (((d0.mul d0).mul d0).const_mul ((2 : ℤ) : ℝ)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨hp, hm1⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_inv_gen hy (SI.inv_bound_pow hp hm1 1 (by norm_num) (by rw [pow_one]))
  · intro y hy
    obtain ⟨hp, hm1⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    have e0 := SI.mem_inv_gen hy (SI.inv_bound_pow hp hm1 1 (by norm_num) (by rw [pow_one]))
    exact SI.mem_neg (SI.mem_mul e0 e0)
  · intro y hy
    obtain ⟨hp, hm1⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    have e0 := SI.mem_inv_gen hy (SI.inv_bound_pow hp hm1 1 (by norm_num) (by rw [pow_one]))
    exact SI.mem_smulN 2 (SI.mem_mul (SI.mem_mul e0 e0) e0)
  · intro y hy
    obtain ⟨hp, hm1⟩ := hval y hy
    beta_reduce
    exact SI.mem_smulN (-6) (SI.mem_inv_gen (SI.mem_mul (SI.mem_mul hy hy) (SI.mem_mul hy hy))
      (SI.inv_bound_pow hp hm1 4 (by norm_num) (by simp only [abs_mul]; ring)))

theorem encl_invsqrt {h : ℤ} (hh : 0 ≤ h) {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ)
    (hm : (2 : ℤ) ^ 128 ≤ (TM.range (mkCtx h) f).lo) :
    (TM.invsqrt (mkCtx h) f).Encl h (fun t => 1 / Real.sqrt (φ t)) := by
  have hval : ∀ ξ, (TM.range (mkCtx h) f).Mem ξ → ∃ s : ℝ, 0 < s ∧ ξ = s ^ 2 ∧ 1 ≤ 2 ^ 192 * s :=
    fun ξ hξ => sq_margin hξ hm (by norm_num [Q]) (by norm_num [Q])
  have hc : ¬ ((TM.range (mkCtx h) f).lo < MARGIN) := by
    unfold MARGIN
    omega
  unfold TM.invsqrt
  dsimp only
  rw [if_neg hc]
  refine encl_compose hh hf (F := fun y => 1 / Real.sqrt y)
    (F1 := fun y => -(1 / (y * Real.sqrt y) / ((2 : ℤ) : ℝ)))
    (F2 := fun y => ((3 : ℤ) : ℝ) * (1 / (y * y * Real.sqrt y)) / ((4 : ℤ) : ℝ))
    (F3 := fun y => ((-15 : ℤ) : ℝ) * (1 / (y * y * y * Real.sqrt y)) / ((8 : ℤ) : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨s, hs, rfl, -⟩ := hval y hy
    beta_reduce
    have hs' : s ≠ 0 := hs.ne'
    have hq : Real.sqrt (s ^ 2) ≠ 0 := by rw [Real.sqrt_sq hs.le]; exact hs'
    refine ((hasDerivAt_const (s ^ 2) (1 : ℝ)).div (Real.hasDerivAt_sqrt (by positivity)) hq).congr_deriv ?_
    rw [Real.sqrt_sq hs.le]; push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨s, hs, rfl, -⟩ := hval y hy
    beta_reduce
    have hs' : s ≠ 0 := hs.ne'
    have hq : s ^ 2 * Real.sqrt (s ^ 2) ≠ 0 := by rw [Real.sqrt_sq hs.le]; positivity
    refine ((((hasDerivAt_const (s ^ 2) (1 : ℝ)).div ((hasDerivAt_id' (s ^ 2)).mul
      (Real.hasDerivAt_sqrt (by positivity))) hq).div_const ((2 : ℤ) : ℝ)).neg).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [Real.sqrt_sq hs.le]; push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨s, hs, rfl, -⟩ := hval y hy
    beta_reduce
    have hs' : s ≠ 0 := hs.ne'
    have hq : s ^ 2 * s ^ 2 * Real.sqrt (s ^ 2) ≠ 0 := by rw [Real.sqrt_sq hs.le]; positivity
    refine ((((hasDerivAt_const (s ^ 2) (1 : ℝ)).div (((hasDerivAt_id' (s ^ 2)).mul (hasDerivAt_id' (s ^ 2))).mul
      (Real.hasDerivAt_sqrt (by positivity))) hq).const_mul ((3 : ℤ) : ℝ)).div_const ((4 : ℤ) : ℝ)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [Real.sqrt_sq hs.le]; push_cast
    first | (ring; done) | (field_simp; ring; done) | (field_simp; done)
  · intro y hy
    obtain ⟨s, hs, rfl, hm1⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_inv_gen (SI.mem_sqrt hy (by positivity))
      (SI.inv_bound_pow hs hm1 1 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos hs]; ring))
  · intro y hy
    obtain ⟨s, hs, rfl, hm1⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_neg (SI.mem_divN 2 (by norm_num) (SI.mem_inv_gen (SI.mem_mul hy (SI.mem_sqrt hy (by positivity)))
      (SI.inv_bound_pow hs hm1 3 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos (by positivity)]; ring))))
  · intro y hy
    obtain ⟨s, hs, rfl, hm1⟩ := hval y (a0_mem_range hh hf hy)
    beta_reduce
    exact SI.mem_divN 4 (by norm_num) (SI.mem_smulN 3 (SI.mem_inv_gen
      (SI.mem_mul (SI.mem_mul hy hy) (SI.mem_sqrt hy (by positivity)))
      (SI.inv_bound_pow hs hm1 5 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos (by positivity)]; ring))))
  · intro y hy
    obtain ⟨s, hs, rfl, hm1⟩ := hval y hy
    beta_reduce
    exact SI.mem_divN 8 (by norm_num) (SI.mem_smulN (-15) (SI.mem_inv_gen
      (SI.mem_mul (SI.mem_mul (SI.mem_mul hy hy) hy) (SI.mem_sqrt hy (by positivity)))
      (SI.inv_bound_pow hs hm1 7 (by norm_num) (by rw [Real.sqrt_sq hs.le, abs_of_pos (by positivity)]; ring))))

end TM

end G2Num.PilotS3c
