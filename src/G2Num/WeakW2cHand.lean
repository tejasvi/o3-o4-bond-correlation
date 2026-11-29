/-
G2Num.WeakW2cHand (kernel-only): the hand steps behind the W2c boxes of Appendix A, Lemma A.2(c), as used by
records/weak_coupling/enclosures.py: the arctan step for ε (2ε = arctan(J t), t = tan(2ε)/J) and the ranges of sin ε/J,
(cos ε - 1)/J² and (ν - 1)/J², ν = (1 - ψ²)^{1/2}, which enter the delta boxes of G2Num.WeakW2cN4/N3 as input intervals.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

namespace G2Num.WeakW2c

open Real

theorem arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ arctan x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => arctan y - y + y ^ 3 / 3) (y ^ 4 / (1 + y ^ 2)) y := by
    intro y
    have h1 := hasDerivAt_arctan y
    have h3 := (hasDerivAt_pow 3 y).div_const 3
    have h := (h1.sub (hasDerivAt_id y)).add h3
    have hy : (1 + y ^ 2) ≠ 0 := by positivity
    convert h using 1
    · rfl
    · norm_num
      field_simp
      ring
  have hmono : Monotone (fun y => arctan y - y + y ^ 3 / 3) :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) (fun y => by rw [(hd y).deriv]; positivity)
  have h := hmono hx
  simp only [arctan_zero] at h
  linarith

theorem eps_range {J t tl th : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (htl : 0 ≤ tl) (ht1 : tl ≤ t) (ht2 : t ≤ th)
    (hth : th ≤ 1) :
    tl / 2 * (1 - (th / 100) ^ 2 / 3) ≤ arctan (J * t) / (2 * J) ∧ arctan (J * t) / (2 * J) ≤ th / 2 := by
  have ht0 : 0 ≤ t := le_trans htl ht1
  have hx : 0 ≤ J * t := mul_nonneg h0.le ht0
  have hJ2 : 0 < 2 * J := by positivity
  have hJt : J * t ≤ th / 100 := by nlinarith
  have hsq : (J * t) ^ 2 ≤ (th / 100) ^ 2 := pow_le_pow_left₀ hx hJt 2
  have hth0 : 0 ≤ th := le_trans ht0 ht2
  constructor
  · rw [le_div_iff₀ hJ2]
    have hl := arctan_ge_sub_cube hx
    have a2 : 0 ≤ 1 - (J * t) ^ 2 / 3 := by nlinarith
    have key : J * tl * (1 - (th / 100) ^ 2 / 3) ≤ J * t - (J * t) ^ 3 / 3 := by
      have e : J * t - (J * t) ^ 3 / 3 = J * t * (1 - (J * t) ^ 2 / 3) := by ring
      rw [e]
      calc J * tl * (1 - (th / 100) ^ 2 / 3) ≤ J * tl * (1 - (J * t) ^ 2 / 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0.le htl)
        _ ≤ J * t * (1 - (J * t) ^ 2 / 3) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 h0.le) a2
    have e2 : tl / 2 * (1 - (th / 100) ^ 2 / 3) * (2 * J) = J * tl * (1 - (th / 100) ^ 2 / 3) := by ring
    rw [e2]
    linarith
  · rw [div_le_iff₀ hJ2]
    have := arctan_le_self hx
    nlinarith

theorem sin_range {J e el eh : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hel : 0 ≤ el) (he1 : el ≤ e / J) (he2 : e / J ≤ eh)
    (heh : eh ≤ 1) : el * (1 - (eh / 100) ^ 2 / 6) ≤ sin e / J ∧ sin e / J ≤ eh := by
  have hx : e = J * (e / J) := by field_simp
  have hq0 : 0 ≤ e / J := le_trans hel he1
  have he0 : 0 ≤ e := by rw [hx]; exact mul_nonneg h0.le hq0
  have heh0 : 0 ≤ eh := le_trans hq0 he2
  constructor
  · have hs := sin_ge_sub_cube he0
    have hq2 : (e / J) ^ 2 ≤ eh ^ 2 := pow_le_pow_left₀ hq0 he2 2
    have hJ2 : J ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    have he2' : e ^ 2 ≤ (eh / 100) ^ 2 := by
      have : e ^ 2 = J ^ 2 * (e / J) ^ 2 := by rw [hx]; ring_nf; field_simp
      rw [this]
      calc J ^ 2 * (e / J) ^ 2 ≤ (1 / 100) ^ 2 * eh ^ 2 := mul_le_mul hJ2 hq2 (sq_nonneg _) (by positivity)
        _ = (eh / 100) ^ 2 := by ring
    rw [le_div_iff₀ h0]
    have k : e - e ^ 3 / 6 = J * (e / J) * (1 - e ^ 2 / 6) := by rw [← hx]; ring
    have a1 : 0 ≤ 1 - (eh / 100) ^ 2 / 6 := by nlinarith
    calc el * (1 - (eh / 100) ^ 2 / 6) * J = J * el * (1 - (eh / 100) ^ 2 / 6) := by ring
      _ ≤ J * (e / J) * (1 - e ^ 2 / 6) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left he1 h0.le) (by linarith) a1 (mul_nonneg h0.le hq0)
      _ = e - e ^ 3 / 6 := k.symm
      _ ≤ sin e := hs
  · have hs := sin_le he0
    rw [div_le_iff₀ h0]
    have : e ≤ eh * J := by rw [hx]; nlinarith
    linarith

theorem cos_range {J e eh : ℝ} (h0 : 0 < J) (he : |e / J| ≤ eh) :
    -(eh ^ 2) / 2 ≤ (cos e - 1) / J ^ 2 ∧ (cos e - 1) / J ^ 2 ≤ 0 := by
  have hJ2 : 0 < J ^ 2 := by positivity
  constructor
  · have hc := one_sub_sq_div_two_le_cos (x := e)
    have hq : (e / J) ^ 2 ≤ eh ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) he 2
      rwa [sq_abs] at this
    have e1 : e ^ 2 = J ^ 2 * (e / J) ^ 2 := by field_simp
    rw [le_div_iff₀ hJ2]
    nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [cos_le_one e]) hJ2.le

theorem nu_range {J ψ c : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hψ : |ψ| ≤ c * J ^ 2) :
    -(c ^ 2) / 10000 ≤ (Real.sqrt (1 - ψ ^ 2) - 1) / J ^ 2 ∧ (Real.sqrt (1 - ψ ^ 2) - 1) / J ^ 2 ≤ 0 := by
  have hJ2 : 0 < J ^ 2 := by positivity
  have hJ2le : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hψ2 : ψ ^ 2 ≤ c ^ 2 * J ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hψ 2
    rw [sq_abs] at this; nlinarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hJ4 : J ^ 4 ≤ J ^ 2 / 10000 := by nlinarith
  have hy0 : 0 ≤ 1 - ψ ^ 2 := by nlinarith
  have hy1 : 1 - ψ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ψ]
  have hs1 : Real.sqrt (1 - ψ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hy1
  have hs2 : 1 - ψ ^ 2 ≤ Real.sqrt (1 - ψ ^ 2) := by
    have e : 1 - ψ ^ 2 = Real.sqrt ((1 - ψ ^ 2) ^ 2) := (Real.sqrt_sq hy0).symm
    calc 1 - ψ ^ 2 = Real.sqrt ((1 - ψ ^ 2) ^ 2) := e
      _ ≤ Real.sqrt (1 - ψ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  constructor
  · rw [le_div_iff₀ hJ2]
    nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hJ2.le

theorem nu_lower {J ψ c K : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hK : 0 < K)
    (hcK : c ^ 2 * K ≤ 199 / 100) (hψ : |ψ| ≤ c * J ^ 2) :
    1 - J ^ 4 / K ≤ Real.sqrt (1 - ψ ^ 2) ∧ Real.sqrt (1 - ψ ^ 2) ≤ 1 := by
  have hJ2le : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hψ2 : ψ ^ 2 ≤ c ^ 2 * J ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hψ 2
    rw [sq_abs] at this; nlinarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hJ4s : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hy0 : 0 ≤ 1 - ψ ^ 2 := by nlinarith
  have hy1 : 1 - ψ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ψ]
  set ν := Real.sqrt (1 - ψ ^ 2) with hν
  have hs1 : ν ≤ 1 := Real.sqrt_le_one.mpr hy1
  have hν2 : ν ^ 2 = 1 - ψ ^ 2 := Real.sq_sqrt hy0
  have hs2 : 1 - ψ ^ 2 ≤ ν := by
    have e : 1 - ψ ^ 2 = Real.sqrt ((1 - ψ ^ 2) ^ 2) := (Real.sqrt_sq hy0).symm
    calc 1 - ψ ^ 2 = Real.sqrt ((1 - ψ ^ 2) ^ 2) := e
      _ ≤ ν := Real.sqrt_le_sqrt (by nlinarith)
  have hν99 : 199 / 200 ≤ ν := by nlinarith
  refine ⟨?_, hs1⟩
  have hkey : (1 - ν) * (1 + ν) = ψ ^ 2 := by nlinarith
  have h1n : 0 ≤ 1 - ν := by linarith
  have hmain : (1 - ν) * (199 / 100) ≤ c ^ 2 * J ^ 4 := by nlinarith
  have h2 : (1 - ν) * K ≤ J ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hmain hK.le, mul_le_mul_of_nonneg_right hcK hJ4]
  have h3 : 1 - ν ≤ J ^ 4 / K := by rw [le_div_iff₀ hK]; exact h2
  linarith

end G2Num.WeakW2c
