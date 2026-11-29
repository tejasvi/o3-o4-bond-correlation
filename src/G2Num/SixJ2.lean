/-
G2Num.SixJ2 (kernel-only): the N = 3 evaluator of the shared 6j module (G2Num.SixJCore2, agrees with v1's exact
definitions: the Nat.sqrt enclosures, (x y z; 0 0 0)², the signed 6j for integer spins and g(x, y, z) at scale 2^P.
-/
import G2Num.SixJ
import G2Num.SixJCore2

namespace G2Num.SixJ

open Nat

/-- y ≤ x² with x ≥ 0 gives √y ≤ x, and x² ≤ y gives x ≤ √y -/
theorem sqrt_le_of_le_sq {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ x ^ 2) : Real.sqrt y ≤ x := by
  calc Real.sqrt y ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt h
    _ = x := Real.sqrt_sq hx

theorem le_sqrt_of_sq_le' {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt y := Real.sqrt_le_sqrt h

theorem sqrt_div_mul_pow (n d P : ℕ) : Real.sqrt ((n : ℝ) / d) * 2 ^ P = Real.sqrt ((n : ℝ) * 4 ^ P / d) := by
  have e : ((n : ℝ) * 4 ^ P / d) = ((n : ℝ) / d) * ((2 : ℝ) ^ P) ^ 2 := by
    rw [← pow_mul, mul_comm P 2, pow_mul]; norm_num; ring
  rw [e, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]

theorem sqrtFloorQ_spec (n d P : ℕ) (hd : 0 < d) : (sqrtFloorQ n d P : ℝ) ≤ Real.sqrt (n / d) * 2 ^ P := by
  unfold sqrtFloorQ
  rw [sqrt_div_mul_pow]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Nat.sqrt (n * 4 ^ P / d) * Nat.sqrt (n * 4 ^ P / d) ≤ n * 4 ^ P / d := Nat.sqrt_le _
  have h2 : ((n * 4 ^ P / d : ℕ) : ℝ) ≤ (n : ℝ) * 4 ^ P / d := by
    rw [le_div_iff₀ hd']
    have := Nat.div_mul_le_self (n * 4 ^ P) d
    exact_mod_cast this
  apply le_sqrt_of_sq_le' (by positivity)
  have h1' : ((Nat.sqrt (n * 4 ^ P / d) : ℕ) : ℝ) ^ 2 ≤ ((n * 4 ^ P / d : ℕ) : ℝ) := by
    rw [sq]; exact_mod_cast h1
  linarith

theorem sqrtCeilQ_spec (n d P : ℕ) (hd : 0 < d) : Real.sqrt (n / d) * 2 ^ P ≤ (sqrtCeilQ n d P : ℝ) := by
  unfold sqrtCeilQ
  rw [sqrt_div_mul_pow]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set m := (n * 4 ^ P + d - 1) / d with hm
  have hmle : (n : ℝ) * 4 ^ P / d ≤ (m : ℝ) := by
    rw [div_le_iff₀ hd']
    have h3 : n * 4 ^ P ≤ m * d := by
      rw [hm]
      have := Nat.lt_div_mul_add (a := n * 4 ^ P + d - 1) hd
      omega
    exact_mod_cast h3
  dsimp only
  split_ifs with h
  · apply sqrt_le_of_le_sq (by positivity)
    have h4 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
    have h4' : (m : ℝ) ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h4.le
    linarith
  · apply sqrt_le_of_le_sq (by positivity)
    have h4 : m ≤ Nat.sqrt m * Nat.sqrt m := by omega
    have h4' : (m : ℝ) ≤ (Nat.sqrt m : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h4
    linarith

theorem three0SqQ_spec (m x y z : ℕ) (hm : x + y + z + 1 ≤ m) :
    let r := three0SqQ (factTable m) x y z
    0 < r.2 ∧ (r.1 : ℚ) / r.2 = three0Sq x y z := by
  intro r
  have FT : ∀ i, i ≤ m → (factTable m)[i]! = i ! := fun i hi => factTable_get hi
  unfold r three0SqQ
  by_cases hc : (x + y + z) % 2 = 0 ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y
  · have hb : ((x + y + z) % 2 == 0 && decide (x ≤ y + z) && decide (y ≤ x + z) && decide (z ≤ x + y)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2⟩
    rw [if_pos hb]
    simp only
    rw [FT _ (by omega), FT _ (by omega), FT _ (by omega), FT _ (by omega), FT _ (by omega), FT _ (by omega), FT _ (by omega),
      FT _ (by omega)]
    refine ⟨by positivity, ?_⟩
    unfold three0Sq
    rw [if_pos hc]
    have h1 : ((x + y + z + 1)! : ℚ) ≠ 0 := by positivity
    have h2 : (((x + y + z) / 2 - x)! : ℚ) ≠ 0 := by positivity
    have h3 : (((x + y + z) / 2 - y)! : ℚ) ≠ 0 := by positivity
    have h4 : (((x + y + z) / 2 - z)! : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hb : ((x + y + z) % 2 == 0 && decide (x ≤ y + z) && decide (y ≤ x + z) && decide (z ≤ x + y)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not]
      by_contra hn
      push_neg at hn
      exact hc ⟨by omega, by omega, by omega, by omega⟩
    rw [if_neg (by simp [hb])]
    unfold three0Sq
    rw [if_neg hc]
    simp

/-- the enclosure property of signedSqrtP: for v = (-1)^neg √(n/d) -/
theorem signedSqrtP_spec (neg : Bool) (n d P : ℕ) (hd : 0 < d) (v : ℝ)
    (hv : v = (if neg then -1 else 1) * Real.sqrt ((n : ℝ) / d)) :
    ((signedSqrtP neg n d P).1 : ℝ) ≤ v * 2 ^ P ∧ v * 2 ^ P ≤ ((signedSqrtP neg n d P).2 : ℝ) := by
  have hf := sqrtFloorQ_spec n d P hd
  have hc := sqrtCeilQ_spec n d P hd
  unfold signedSqrtP
  cases neg <;> simp only [hv, if_true, if_false, Bool.false_eq_true] <;> push_cast <;> constructor <;> nlinarith

theorem gFacP_spec (m P x y z : ℕ) (hm : x + y + z + 1 ≤ m) :
    let r := gFacP (factTable m) P x y z
    (r.1 : ℝ) ≤ gFac x y z * 2 ^ P ∧ gFac x y z * 2 ^ P ≤ (r.2 : ℝ) := by
  intro r
  obtain ⟨hpos, heq⟩ := three0SqQ_spec m x y z hm
  set q := three0SqQ (factTable m) x y z with hq
  apply signedSqrtP_spec _ _ _ P hpos
  unfold gFac
  have hcast : (((2 * x + 1) * (2 * y + 1) * (2 * z + 1) * q.1 : ℕ) : ℝ) / (q.2 : ℝ) =
      ((((2 * x + 1) * (2 * y + 1) * (2 * z + 1) : ℚ) : ℝ) * ((three0Sq x y z : ℚ) : ℝ)) := by
    rw [← heq]; push_cast; ring
  rw [hcast]
  congr 1
  rcases Nat.even_or_odd ((x + y + z) / 2) with he | ho
  · rw [he.neg_one_pow]
    have : ((x + y + z) / 2 % 2 == 1) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; rw [Nat.even_iff] at he; omega
    simp [this]
  · rw [ho.neg_one_pow]
    have : ((x + y + z) / 2 % 2 == 1) = true := by
      simp only [beq_iff_eq]; rw [Nat.odd_iff] at ho; exact ho
    simp [this]

theorem sixjIntP_spec (m P j1 j2 j3 j4 j5 j6 : ℕ) (hm : 2 * (j1 + j2 + j3 + j4 + j5 + j6) + 2 ≤ m) :
    let r := sixjIntP (factTable m) P j1 j2 j3 j4 j5 j6
    (r.1 : ℝ) ≤ sixjInt j1 j2 j3 j4 j5 j6 * 2 ^ P ∧ sixjInt j1 j2 j3 j4 j5 j6 * 2 ^ P ≤ (r.2 : ℝ) := by
  intro r
  have hm' : 2 * j1 + 2 * j2 + 2 * j3 + 2 * j4 + 2 * j5 + 2 * j6 + 2 ≤ m := by omega
  obtain ⟨hpos, heq⟩ := sixjSqQ_spec m _ _ _ _ _ _ hm'
  obtain ⟨hK, hS⟩ := racahInt_spec m _ _ _ _ _ _ hm'
  set q := sixjSqQ (factTable m) (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) with hq
  set RI := racahInt (factTable m) (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) with hRI
  apply signedSqrtP_spec _ _ _ P hpos
  -- |sixjInt| = √(sixjSq) and the sign of sixjInt is the sign of the Racah sum
  have hsq := sixjInt_sq j1 j2 j3 j4 j5 j6
  have habs : |sixjInt j1 j2 j3 j4 j5 j6| = Real.sqrt ((q.1 : ℝ) / q.2) := by
    have e : ((q.1 : ℝ) / q.2) = ((sixjSq (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℚ) : ℝ) := by
      rw [← heq]; push_cast; ring
    rw [e, ← hsq, Real.sqrt_sq_eq_abs]
  have hK' : (0 : ℚ) < (RI.2 : ℚ) := by exact_mod_cast hK
  have hsign : (RI.1 < 0 → sixjInt j1 j2 j3 j4 j5 j6 ≤ 0) ∧ (¬ RI.1 < 0 → 0 ≤ sixjInt j1 j2 j3 j4 j5 j6) := by
    have hR : ∀ (t : ℚ), (RI.1 : ℚ) = RI.2 * t → (RI.1 < 0 ↔ t < 0) := by
      intro t ht
      constructor
      · intro h
        have h1 : (RI.1 : ℚ) < 0 := by exact_mod_cast h
        rw [ht] at h1
        by_contra h'
        have := mul_nonneg hK'.le (not_lt.mp h')
        linarith
      · intro h; have : (RI.2 : ℚ) * t < 0 := mul_neg_of_pos_of_neg hK' h
        rw [← ht] at this; exact_mod_cast this
    have key := hR _ hS
    unfold sixjInt
    split_ifs with htri
    · constructor
      · intro h
        have ht : racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) < 0 := key.mp h
        have ht' : ((racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℚ) : ℝ) < 0 := by exact_mod_cast ht
        exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ht'.le
      · intro h
        have ht : ¬ racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) < 0 := fun h' => h (key.mpr h')
        have ht' : (0 : ℝ) ≤ ((racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℚ) : ℝ) := by
          exact_mod_cast (not_lt.mp ht)
        exact mul_nonneg (Real.sqrt_nonneg _) ht'
    · exact ⟨fun _ => le_refl 0, fun _ => le_refl 0⟩
  by_cases hneg : RI.1 < 0
  · have hle := hsign.1 hneg
    have : decide (RI.1 < 0) = true := by simp [hneg]
    rw [this]
    rw [abs_of_nonpos hle] at habs
    simp only [if_true]
    linarith
  · have hge := hsign.2 hneg
    have : decide (RI.1 < 0) = false := by simp [hneg]
    rw [this]
    rw [abs_of_nonneg hge] at habs
    simp only [Bool.false_eq_true, if_false]
    linarith

end G2Num.SixJ
