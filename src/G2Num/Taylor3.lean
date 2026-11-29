/-
G2Num.Taylor3 (library L4, part a; kernel-only): Taylor's formula of order 2 with the Lagrange remainder, from a chain of
derivatives, and the form used by the order-2 Taylor models of the strip cover (certint6.vt_mv): for every t with |t| ≤ h,
f(J0 + t) = f(J0) + t f'(J0) + t²/2 f''(J0) + t³/6 f'''(ξ) with ξ in [J0 - h, J0 + h], so the remainder coefficient lies in any
enclosure of f''' over that interval. Applied entrywise, this is the operator Taylor model S(J0 + t) = S0 + t S1 + t²/2 S2 +
t³/6 S3(I) of the replay.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace G2Num.Taylor

open Set

/-- the derivative of g(t) = f t + f1 t (x - t) + f2 t (x - t)²/2 is f3 t (x - t)²/2 -/
theorem hasDerivAt_g {f f1 f2 f3 : ℝ → ℝ} (x t : ℝ) (a : HasDerivAt f (f1 t) t) (b : HasDerivAt f1 (f2 t) t)
    (c : HasDerivAt f2 (f3 t) t) :
    HasDerivAt (fun s => f s + f1 s * (x - s) + f2 s * (x - s) ^ 2 / 2) (f3 t * (x - t) ^ 2 / 2) t := by
  have hd : HasDerivAt (fun s => x - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub x
  have hd2 : HasDerivAt (fun s => (x - s) ^ 2) (2 * (x - t) * (-1)) t := by
    have := hd.pow 2
    convert this using 1
    simp
  have e := (a.add (b.mul hd)).add ((c.mul hd2).div_const 2)
  convert e using 1
  ring

theorem hasDerivAt_k (x t : ℝ) : HasDerivAt (fun s => (x - s) ^ 3) (-(3 * (x - t) ^ 2)) t := by
  have hd : HasDerivAt (fun s => x - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub x
  have := hd.pow 3
  convert this using 1
  simp

/-- the Lagrange form on an interval [x0, x] (x0 < x), from Cauchy's mean value theorem -/
theorem taylor3_lt {f f1 f2 f3 : ℝ → ℝ} {x0 x : ℝ} (hlt : x0 < x)
    (h0 : ∀ y ∈ Icc x0 x, HasDerivAt f (f1 y) y) (h1 : ∀ y ∈ Icc x0 x, HasDerivAt f1 (f2 y) y)
    (h2 : ∀ y ∈ Icc x0 x, HasDerivAt f2 (f3 y) y) :
    ∃ ξ ∈ Ioo x0 x, f x = f x0 + f1 x0 * (x - x0) + f2 x0 * (x - x0) ^ 2 / 2 + f3 ξ * (x - x0) ^ 3 / 6 := by
  set g : ℝ → ℝ := fun s => f s + f1 s * (x - s) + f2 s * (x - s) ^ 2 / 2
  set k : ℝ → ℝ := fun s => (x - s) ^ 3
  have hg : ∀ t ∈ Icc x0 x, HasDerivAt g (f3 t * (x - t) ^ 2 / 2) t :=
    fun t ht => hasDerivAt_g x t (h0 t ht) (h1 t ht) (h2 t ht)
  have hk : ∀ t ∈ Icc x0 x, HasDerivAt k (-(3 * (x - t) ^ 2)) t := fun t _ => hasDerivAt_k x t
  have gc : ContinuousOn g (Icc x0 x) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have kc : ContinuousOn k (Icc x0 x) := fun t ht => (hk t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope k (fun t => -(3 * (x - t) ^ 2)) hlt kc
    (fun t ht => hk t (Ioo_subset_Icc_self ht)) g (fun t => f3 t * (x - t) ^ 2 / 2) gc
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  refine ⟨ξ, hξ, ?_⟩
  have hpos : 0 < (x - ξ) ^ 2 := by have := hξ.2; positivity
  have hgx : g x = f x := by simp [g]
  have hkx : k x = 0 := by simp [k]
  rw [hgx, hkx] at heq
  simp only [k, g] at heq
  -- heq : (f x - g x0) * (-(3 (x - ξ)²)) = (0 - (x - x0)³) * (f3 ξ (x - ξ)²/2)
  have h3 : (f x - (f x0 + f1 x0 * (x - x0) + f2 x0 * (x - x0) ^ 2 / 2)) * 3 = (x - x0) ^ 3 * (f3 ξ / 2) := by
    have := heq
    have e : (f x - (f x0 + f1 x0 * (x - x0) + f2 x0 * (x - x0) ^ 2 / 2)) * 3 * (x - ξ) ^ 2 =
        (x - x0) ^ 3 * (f3 ξ / 2) * (x - ξ) ^ 2 := by linarith
    exact mul_right_cancel₀ (ne_of_gt hpos) e
  linarith

/-- the Lagrange form for x < x0 (Cauchy's theorem on [x, x0]) -/
theorem taylor3_gt {f f1 f2 f3 : ℝ → ℝ} {x0 x : ℝ} (hlt : x < x0)
    (h0 : ∀ y ∈ Icc x x0, HasDerivAt f (f1 y) y) (h1 : ∀ y ∈ Icc x x0, HasDerivAt f1 (f2 y) y)
    (h2 : ∀ y ∈ Icc x x0, HasDerivAt f2 (f3 y) y) :
    ∃ ξ ∈ Ioo x x0, f x = f x0 + f1 x0 * (x - x0) + f2 x0 * (x - x0) ^ 2 / 2 + f3 ξ * (x - x0) ^ 3 / 6 := by
  set g : ℝ → ℝ := fun s => f s + f1 s * (x - s) + f2 s * (x - s) ^ 2 / 2
  set k : ℝ → ℝ := fun s => (x - s) ^ 3
  have hg : ∀ t ∈ Icc x x0, HasDerivAt g (f3 t * (x - t) ^ 2 / 2) t :=
    fun t ht => hasDerivAt_g x t (h0 t ht) (h1 t ht) (h2 t ht)
  have hk : ∀ t ∈ Icc x x0, HasDerivAt k (-(3 * (x - t) ^ 2)) t := fun t _ => hasDerivAt_k x t
  have gc : ContinuousOn g (Icc x x0) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have kc : ContinuousOn k (Icc x x0) := fun t ht => (hk t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope k (fun t => -(3 * (x - t) ^ 2)) hlt kc
    (fun t ht => hk t (Ioo_subset_Icc_self ht)) g (fun t => f3 t * (x - t) ^ 2 / 2) gc
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  refine ⟨ξ, hξ, ?_⟩
  have hpos : 0 < (x - ξ) ^ 2 := by
    have h := hξ.1
    have : x - ξ ≠ 0 := by linarith
    positivity
  have hgx : g x = f x := by simp [g]
  have hkx : k x = 0 := by simp [k]
  rw [hgx, hkx] at heq
  simp only [k, g] at heq
  -- heq : (g x0 - f x) * (-(3 (x - ξ)²)) = ((x - x0)³ - 0) * (f3 ξ (x - ξ)²/2)
  have h3 : (f x - (f x0 + f1 x0 * (x - x0) + f2 x0 * (x - x0) ^ 2 / 2)) * 3 = (x - x0) ^ 3 * (f3 ξ / 2) := by
    have e : (f x - (f x0 + f1 x0 * (x - x0) + f2 x0 * (x - x0) ^ 2 / 2)) * 3 * (x - ξ) ^ 2 =
        (x - x0) ^ 3 * (f3 ξ / 2) * (x - ξ) ^ 2 := by linarith
    exact mul_right_cancel₀ (ne_of_gt hpos) e
  linarith

/-- the Taylor-model form: for |t| ≤ h, f(x0 + t) - f(x0) - t f'(x0) - t²/2 f''(x0) = t³/6 c with c in [m, M] whenever
f''' ∈ [m, M] on [x0 - h, x0 + h] -/
theorem taylor3_model {f f1 f2 f3 : ℝ → ℝ} {x0 h : ℝ}
    (h0 : ∀ y ∈ Icc (x0 - h) (x0 + h), HasDerivAt f (f1 y) y) (h1 : ∀ y ∈ Icc (x0 - h) (x0 + h), HasDerivAt f1 (f2 y) y)
    (h2 : ∀ y ∈ Icc (x0 - h) (x0 + h), HasDerivAt f2 (f3 y) y) {m M : ℝ}
    (hb : ∀ y ∈ Icc (x0 - h) (x0 + h), m ≤ f3 y ∧ f3 y ≤ M) {t : ℝ} (ht : |t| ≤ h) :
    ∃ c, m ≤ c ∧ c ≤ M ∧ f (x0 + t) = f x0 + f1 x0 * t + f2 x0 * t ^ 2 / 2 + c * t ^ 3 / 6 := by
  rcases lt_trichotomy t 0 with htn | ht0 | htp
  · have hsub : Icc (x0 + t) x0 ⊆ Icc (x0 - h) (x0 + h) := by
      intro y hy; constructor <;> [linarith [hy.1, (abs_le.mp ht).1]; linarith [hy.2, abs_nonneg t]]
    obtain ⟨ξ, hξ, heq⟩ := taylor3_gt (f := f) (f1 := f1) (f2 := f2) (f3 := f3) (x0 := x0) (x := x0 + t) (by linarith)
      (fun y hy => h0 y (hsub hy)) (fun y hy => h1 y (hsub hy)) (fun y hy => h2 y (hsub hy))
    obtain ⟨hm, hM⟩ := hb ξ (hsub (Ioo_subset_Icc_self hξ))
    exact ⟨f3 ξ, hm, hM, by rw [heq]; ring⟩
  · obtain ⟨hm, hM⟩ := hb x0 ⟨by linarith [abs_nonneg t, ht], by linarith [abs_nonneg t, ht]⟩
    exact ⟨f3 x0, hm, hM, by rw [ht0]; ring⟩
  · have hsub : Icc x0 (x0 + t) ⊆ Icc (x0 - h) (x0 + h) := by
      intro y hy; constructor <;> [linarith [hy.1, abs_nonneg t, ht]; linarith [hy.2, (abs_le.mp ht).2]]
    obtain ⟨ξ, hξ, heq⟩ := taylor3_lt (f := f) (f1 := f1) (f2 := f2) (f3 := f3) (x0 := x0) (x := x0 + t) (by linarith)
      (fun y hy => h0 y (hsub hy)) (fun y hy => h1 y (hsub hy)) (fun y hy => h2 y (hsub hy))
    obtain ⟨hm, hM⟩ := hb ξ (hsub (Ioo_subset_Icc_self hξ))
    exact ⟨f3 ξ, hm, hM, by rw [heq]; ring⟩

end G2Num.Taylor
