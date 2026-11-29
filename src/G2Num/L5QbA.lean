/-
G2Num.L5QbA (kernel-only; L5.4 for core 5c, Qb and RQb, part A): generic series facts. e3 : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ and the sum of a
product of three nonnegative summable sequences over the triples (hasSum_prod3); the geometric tail bound beyond an index where the
ratio is at most q < 1 (geom_tail); the region identity (X1+X2)(Y1+Y2)(Z1+Z2) - X1 Y1 Z1 = X2 (Y1+Y2)(Z1+Z2) + X1 Y2 (Z1+Z2) + X1 Y1 Z2
and its monotonicity.
-/
import Mathlib

namespace G2Num.L5

open Finset

/-- the triples as maps Fin 3 → ℕ -/
def e3 : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ where
  toFun s := (s 0, s 1, s 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem hasSum_prod3 {a b c : ℕ → ℝ} (ha : Summable a) (hb : Summable b) (hc : Summable c) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hc0 : 0 ≤ c) :
    HasSum (fun s : Fin 3 → ℕ => a (s 0) * b (s 1) * c (s 2)) ((∑' i, a i) * (∑' i, b i) * (∑' i, c i)) := by
  have hbc : HasSum (fun q : ℕ × ℕ => b q.1 * c q.2) ((∑' i, b i) * (∑' i, c i)) :=
    hb.hasSum.mul hc.hasSum (hb.mul_of_nonneg hc hb0 hc0)
  have habc : HasSum (fun p : ℕ × (ℕ × ℕ) => a p.1 * (b p.2.1 * c p.2.2)) ((∑' i, a i) * ((∑' i, b i) * (∑' i, c i))) :=
    ha.hasSum.mul hbc (ha.mul_of_nonneg hbc.summable ha0 (fun q => mul_nonneg (hb0 _) (hc0 _)))
  have h3 := (e3.hasSum_iff).mpr habc
  rw [← mul_assoc] at h3
  refine h3.congr_fun (fun s => ?_)
  change a (s 0) * b (s 1) * c (s 2) = a (s 0) * (b (s 1) * c (s 2))
  ring

/-- the geometric tail beyond A -/
theorem geom_tail {a : ℕ → ℝ} {A : ℕ} {q : ℝ} (ha : ∀ l, 0 ≤ a l) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ l, A ≤ l → a (l + 1) ≤ q * a l) :
    Summable (fun n => a (A + 1 + n)) ∧ ∑' n, a (A + 1 + n) ≤ a A * (q / (1 - q)) := by
  have hpow : ∀ n, a (A + n) ≤ q ^ n * a A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc a (A + (n + 1)) = a (A + n + 1) := by rw [Nat.add_succ]
        _ ≤ q * a (A + n) := hr (A + n) (by omega)
        _ ≤ q * (q ^ n * a A) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * a A := by ring
  have hb : ∀ n, a (A + 1 + n) ≤ a A * q * q ^ n := by
    intro n
    have := hpow (n + 1)
    rw [show A + (n + 1) = A + 1 + n by omega] at this
    calc a (A + 1 + n) ≤ q ^ (n + 1) * a A := this
      _ = a A * q * q ^ n := by ring
  have hg : Summable (fun n : ℕ => a A * q * q ^ n) := (summable_geometric_of_lt_one hq0 hq1).mul_left (a A * q)
  have hs : Summable (fun n => a (A + 1 + n)) := Summable.of_nonneg_of_le (fun n => ha _) hb hg
  refine ⟨hs, ?_⟩
  calc ∑' n, a (A + 1 + n) ≤ ∑' n : ℕ, a A * q * q ^ n := hs.tsum_le_tsum hb hg
    _ = a A * q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = a A * (q / (1 - q)) := by rw [div_eq_mul_inv]; ring

/-- the region value of the core: the part of the product of three sums with some index beyond the cut -/
def regionR (X1 X2 Y1 Y2 Z1 Z2 : ℝ) : ℝ := X2 * (Y1 + Y2) * (Z1 + Z2) + X1 * Y2 * (Z1 + Z2) + X1 * Y1 * Z2

theorem regionR_eq (X1 X2 Y1 Y2 Z1 Z2 : ℝ) :
    regionR X1 X2 Y1 Y2 Z1 Z2 = (X1 + X2) * (Y1 + Y2) * (Z1 + Z2) - X1 * Y1 * Z1 := by
  unfold regionR; ring

theorem regionR_swap (X1 X2 Y1 Y2 Z1 Z2 : ℝ) : regionR X1 X2 Y1 Y2 Z1 Z2 = regionR Z1 Z2 Y1 Y2 X1 X2 := by
  rw [regionR_eq, regionR_eq]; ring

theorem regionR_mono {X1 X2 Y1 Y2 Z1 Z2 X1' X2' Y1' Y2' Z1' Z2' : ℝ} (h1 : 0 ≤ X1) (h2 : 0 ≤ X2) (h3 : 0 ≤ Y1) (h4 : 0 ≤ Y2)
    (h5 : 0 ≤ Z1) (h6 : 0 ≤ Z2) (k1 : X1 ≤ X1') (k2 : X2 ≤ X2') (k3 : Y1 ≤ Y1') (k4 : Y2 ≤ Y2') (k5 : Z1 ≤ Z1')
    (k6 : Z2 ≤ Z2') : regionR X1 X2 Y1 Y2 Z1 Z2 ≤ regionR X1' X2' Y1' Y2' Z1' Z2' := by
  unfold regionR
  have hY : Y1 + Y2 ≤ Y1' + Y2' := add_le_add k3 k4
  have hZ : Z1 + Z2 ≤ Z1' + Z2' := add_le_add k5 k6
  have p1 : X2 * (Y1 + Y2) * (Z1 + Z2) ≤ X2' * (Y1' + Y2') * (Z1' + Z2') :=
    mul_le_mul (mul_le_mul k2 hY (by positivity) (le_trans h2 k2)) hZ (by positivity) (by nlinarith)
  have p2 : X1 * Y2 * (Z1 + Z2) ≤ X1' * Y2' * (Z1' + Z2') :=
    mul_le_mul (mul_le_mul k1 k4 h4 (le_trans h1 k1)) hZ (by positivity) (by nlinarith)
  have p3 : X1 * Y1 * Z2 ≤ X1' * Y1' * Z2' :=
    mul_le_mul (mul_le_mul k1 k3 h3 (le_trans h1 k1)) k6 h6 (by nlinarith)
  linarith

end G2Num.L5
