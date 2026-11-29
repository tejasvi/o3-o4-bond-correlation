/-
G2Num.Series: enclosures of power series with nonnegative coefficients (proved once, `series_encl`), the even moments of
a coordinate of the uniform point of S^{N-1} (`mom`), the coefficient families `cf N s t p = mom N (p+s) / (2p+t)!` of the
weak-coupling series of the paper's Appendix A (§A.2, "Scalar and level bounds"), and the enclosure `ser_encl` whose only
computational input is one rational inequality, checked by `decide +kernel`.

Paper (release source v4.41, tex l.2759-2761): "The coordinate X has density proportional to (1-x²)^{(N-3)/2}, so
E X^{2p} = C_p/4^p at N = 4, with C_p the Catalan numbers, and 1/(2p+1) at N = 3. Therefore k0 - 1, k1/J, m2, m3/J and
k2/J² are power series in J² with nonnegative coefficients". Here E X^{2p} enters through the recursion
E X^{2p+2} = E X^{2p} (2p+1)/(2p+N) (`mom`); `mom_three` checks the N = 3 closed form. The identification of `mom N p` with
the moments of the uniform measure on the sphere is an interface to stage S1 (not proved here).
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace G2Num

open Finset

/-! ### The enclosure lemma -/

/-- A power series with nonnegative coefficients a_p, whose consecutive terms at w0 satisfy a_{p+1} w0 ≤ a_p / 2 from the
index n on, is summable on [0, w0] and lies there between a_0 and Σ_{p ≤ n} a_p w0^p + a_n w0^n. -/
theorem series_encl (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) {w0 : ℝ} (hw0 : 0 ≤ w0) (n : ℕ)
    (hr : ∀ p, n ≤ p → a (p + 1) * w0 ≤ a p / 2) {w : ℝ} (hw : 0 ≤ w) (hww : w ≤ w0) :
    Summable (fun p => a p * w ^ p) ∧ a 0 ≤ ∑' p, a p * w ^ p ∧
      ∑' p, a p * w ^ p ≤ (∑ p ∈ range (n + 1), a p * w0 ^ p) + a n * w0 ^ n := by
  have hdom : ∀ k, a (n + k) * w0 ^ (n + k) ≤ a n * w0 ^ n * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hr (n + k) (Nat.le_add_right n k)
      have hp : 0 ≤ w0 ^ (n + k) := pow_nonneg hw0 _
      calc a (n + (k + 1)) * w0 ^ (n + (k + 1)) = (a (n + k + 1) * w0) * w0 ^ (n + k) := by
            rw [← add_assoc, pow_succ]; ring
        _ ≤ (a (n + k) / 2) * w0 ^ (n + k) := mul_le_mul_of_nonneg_right h1 hp
        _ = (a (n + k) * w0 ^ (n + k)) / 2 := by ring
        _ ≤ (a n * w0 ^ n * (1 / 2) ^ k) / 2 := by linarith
        _ = a n * w0 ^ n * (1 / 2) ^ (k + 1) := by ring
  have hnn0 : ∀ p, 0 ≤ a p * w0 ^ p := fun p => mul_nonneg (ha p) (pow_nonneg hw0 p)
  have hgeo : Summable (fun k : ℕ => a n * w0 ^ n * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum0 : Summable (fun p => a p * w0 ^ p) := by
    rw [← summable_nat_add_iff n]
    refine Summable.of_nonneg_of_le (fun k => hnn0 (k + n)) (fun k => ?_) hgeo
    rw [add_comm k n]
    exact hdom k
  have hle : ∀ p, a p * w ^ p ≤ a p * w0 ^ p := fun p =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hww p) (ha p)
  have hnn : ∀ p, 0 ≤ a p * w ^ p := fun p => mul_nonneg (ha p) (pow_nonneg hw p)
  have hsum : Summable (fun p => a p * w ^ p) := Summable.of_nonneg_of_le hnn hle hsum0
  refine ⟨hsum, ?_, ?_⟩
  · have h0 := hsum.le_tsum 0 (fun j _ => hnn j)
    simpa using h0
  · have htail : ∑' k, a (k + (n + 1)) * w0 ^ (k + (n + 1)) ≤ a n * w0 ^ n := by
      have hb : ∀ k, a (k + (n + 1)) * w0 ^ (k + (n + 1)) ≤ (a n * w0 ^ n / 2) * (1 / 2 : ℝ) ^ k := by
        intro k
        have h := hdom (k + 1)
        rw [show n + (k + 1) = k + (n + 1) by ring] at h
        calc _ ≤ a n * w0 ^ n * (1 / 2) ^ (k + 1) := h
          _ = (a n * w0 ^ n / 2) * (1 / 2) ^ k := by ring
      have hs1 : Summable (fun k => a (k + (n + 1)) * w0 ^ (k + (n + 1))) :=
        (summable_nat_add_iff (f := fun p => a p * w0 ^ p) (n + 1)).mpr hsum0
      have hs2 : Summable (fun k : ℕ => (a n * w0 ^ n / 2) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc ∑' k, a (k + (n + 1)) * w0 ^ (k + (n + 1))
          ≤ ∑' k : ℕ, (a n * w0 ^ n / 2) * (1 / 2 : ℝ) ^ k := hs1.tsum_le_tsum hb hs2
        _ = a n * w0 ^ n := by rw [tsum_mul_left, tsum_geometric_two]; ring
    calc ∑' p, a p * w ^ p ≤ ∑' p, a p * w0 ^ p := hsum.tsum_le_tsum hle hsum0
      _ = (∑ p ∈ range (n + 1), a p * w0 ^ p) + ∑' k, a (k + (n + 1)) * w0 ^ (k + (n + 1)) :=
          (hsum0.sum_add_tsum_nat_add (n + 1)).symm
      _ ≤ (∑ p ∈ range (n + 1), a p * w0 ^ p) + a n * w0 ^ n := by linarith

/-! ### Moments and coefficient families (kernel-computable, in ℚ) -/

/-- E X^{2p} for X a coordinate of the uniform point of S^{N-1}: E X^0 = 1, E X^{2p+2} = E X^{2p} (2p+1)/(2p+N) -/
def mom (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | p + 1 => mom N p * ((2 * p + 1 : ℕ) : ℚ) / ((2 * p + N : ℕ) : ℚ)

theorem mom_nonneg (N : ℕ) : ∀ p, 0 ≤ mom N p
  | 0 => by simp [mom]
  | p + 1 => by
    simp only [mom]
    have := mom_nonneg N p
    positivity

theorem mom_succ_le {N : ℕ} (hN : 1 ≤ N) (p : ℕ) : mom N (p + 1) ≤ mom N p := by
  simp only [mom]
  have h0 := mom_nonneg N p
  have hd : (0 : ℚ) < ((2 * p + N : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2 * p + N by omega)
  have hle : ((2 * p + 1 : ℕ) : ℚ) ≤ ((2 * p + N : ℕ) : ℚ) := by exact_mod_cast (show 2 * p + 1 ≤ 2 * p + N by omega)
  rw [mul_div_assoc]
  have : ((2 * p + 1 : ℕ) : ℚ) / ((2 * p + N : ℕ) : ℚ) ≤ 1 := (div_le_one hd).mpr hle
  calc mom N p * (((2 * p + 1 : ℕ) : ℚ) / ((2 * p + N : ℕ) : ℚ)) ≤ mom N p * 1 :=
        mul_le_mul_of_nonneg_left this h0
    _ = mom N p := mul_one _

/-- the N = 3 closed form E X^{2p} = 1/(2p+1) (the paper's value) -/
theorem mom_three : ∀ p : ℕ, mom 3 p = 1 / ((2 * p + 1 : ℕ) : ℚ)
  | 0 => by simp [mom]
  | p + 1 => by
    rw [mom, mom_three p]
    have h1 : ((2 * p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * p + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [show 2 * p + 3 = 2 * (p + 1) + 1 by ring] at h2
    field_simp
    push_cast
    ring

/-- the coefficient family mom N (p + s) / (2p + t)! -/
def cf (N s t p : ℕ) : ℚ := mom N (p + s) / ((2 * p + t).factorial : ℚ)

theorem cf_nonneg (N s t p : ℕ) : 0 ≤ cf N s t p := by
  unfold cf
  have := mom_nonneg N (p + s)
  positivity

theorem cf_shift (N s t p : ℕ) : cf N s t (p + 1) = cf N (s + 1) (t + 2) p := by
  unfold cf
  rw [show p + 1 + s = p + (s + 1) by ring, show 2 * (p + 1) + t = 2 * p + (t + 2) by ring]

theorem cf_succ_le {N : ℕ} (hN : 1 ≤ N) (s t p : ℕ) : cf N s t (p + 1) ≤ cf N s t p / 2 := by
  unfold cf
  have hm := mom_succ_le hN (p + s)
  rw [show p + 1 + s = p + s + 1 by ring]
  have hf : ((2 * p + t).factorial : ℚ) * 2 ≤ ((2 * (p + 1) + t).factorial : ℚ) := by
    have e : 2 * (p + 1) + t = (2 * p + t) + 1 + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    have hpos : (0 : ℚ) < ((2 * p + t).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (2 * p + t)
    have hx : (0 : ℚ) ≤ 2 * (p : ℚ) + (t : ℚ) := by positivity
    push_cast
    nlinarith [mul_nonneg hx hpos.le, mul_nonneg (mul_nonneg hx hx) hpos.le]
  have hfpos : (0 : ℚ) < ((2 * p + t).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have h0 := mom_nonneg N (p + s + 1)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc mom N (p + s + 1) * (((2 * p + t).factorial : ℚ) * 2) ≤ mom N (p + s) * (((2 * p + t).factorial : ℚ) * 2) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ mom N (p + s) * ((2 * (p + 1) + t).factorial : ℚ) := mul_le_mul_of_nonneg_left hf (mom_nonneg N _)

/-- partial sums in ℚ (structural, kernel-evaluable) -/
def psum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => psum f n + f n

theorem psum_cast (f : ℕ → ℚ) (n : ℕ) : ((psum f n : ℚ) : ℝ) = ∑ p ∈ range n, ((f p : ℚ) : ℝ) := by
  induction n with
  | zero => simp [psum]
  | succ n ih => rw [psum, Rat.cast_add, ih, sum_range_succ]

/-! ### The real series and its enclosure -/

/-- Σ_p cf N s t p · w^p -/
noncomputable def ser (N s t : ℕ) (w : ℝ) : ℝ := ∑' p : ℕ, ((cf N s t p : ℚ) : ℝ) * w ^ p

theorem ser_props {N : ℕ} (hN : 1 ≤ N) (s t : ℕ) {w0 : ℝ} (hw0 : 0 ≤ w0) (hw01 : w0 ≤ 1) (n : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hww : w ≤ w0) :
    Summable (fun p => ((cf N s t p : ℚ) : ℝ) * w ^ p) ∧ ((cf N s t 0 : ℚ) : ℝ) ≤ ser N s t w ∧
      ser N s t w ≤ (∑ p ∈ range (n + 1), ((cf N s t p : ℚ) : ℝ) * w0 ^ p) + ((cf N s t n : ℚ) : ℝ) * w0 ^ n := by
  have ha : ∀ p, (0 : ℝ) ≤ ((cf N s t p : ℚ) : ℝ) := fun p => by exact_mod_cast cf_nonneg N s t p
  have hr : ∀ p, n ≤ p → ((cf N s t (p + 1) : ℚ) : ℝ) * w0 ≤ ((cf N s t p : ℚ) : ℝ) / 2 := by
    intro p _
    have h1 : ((cf N s t (p + 1) : ℚ) : ℝ) ≤ ((cf N s t p : ℚ) : ℝ) / 2 := by
      have := cf_succ_le hN s t p
      exact_mod_cast this
    calc ((cf N s t (p + 1) : ℚ) : ℝ) * w0 ≤ ((cf N s t (p + 1) : ℚ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hw01 (ha _)
      _ ≤ ((cf N s t p : ℚ) : ℝ) / 2 := by rw [mul_one]; exact h1
  exact series_encl _ ha hw0 n hr hw hww

/-- The enclosure of `ser N s t` on [0, w0]: the lower end is the first coefficient, the upper end any rational U above the
partial sum to n plus the tail bound. The hypothesis `hU` is one rational inequality, for `decide +kernel`. -/
theorem ser_encl {N : ℕ} (hN : 1 ≤ N) (s t n : ℕ) (w0 L U : ℚ) (hw0 : 0 ≤ w0) (hw01 : w0 ≤ 1)
    (hL : L ≤ cf N s t 0) (hU : psum (fun p => cf N s t p * w0 ^ p) (n + 1) + cf N s t n * w0 ^ n ≤ U)
    {w : ℝ} (hw : 0 ≤ w) (hww : w ≤ (w0 : ℝ)) : (L : ℝ) ≤ ser N s t w ∧ ser N s t w ≤ (U : ℝ) := by
  have hw0' : (0 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast hw0
  have hw01' : (w0 : ℝ) ≤ 1 := by exact_mod_cast hw01
  obtain ⟨_, h1, h2⟩ := ser_props hN s t hw0' hw01' n hw hww
  refine ⟨le_trans (by exact_mod_cast hL) h1, le_trans h2 ?_⟩
  have hU' : ((psum (fun p => cf N s t p * w0 ^ p) (n + 1) + cf N s t n * w0 ^ n : ℚ) : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast hU
  rw [Rat.cast_add, psum_cast] at hU'
  push_cast at hU'
  exact hU'

/-- the shift identity ser N s t w = cf N s t 0 + w · ser N (s+1) (t+2) w on [0, 1] -/
theorem ser_shift {N : ℕ} (hN : 1 ≤ N) (s t : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ser N s t w = ((cf N s t 0 : ℚ) : ℝ) + w * ser N (s + 1) (t + 2) w := by
  obtain ⟨hsum, _, _⟩ := ser_props hN s t (w0 := 1) zero_le_one (le_refl 1) 0 hw hw1
  unfold ser
  rw [hsum.tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro p
  rw [cf_shift, pow_succ]
  ring

/-! ### The weak-coupling series of Appendix A (§A.1-A.2) -/

/-- k0 = E e^{JX} = Σ_p E X^{2p} J^{2p} / (2p)! -/
noncomputable def k0 (N : ℕ) (J : ℝ) : ℝ := ∑' p : ℕ, ((mom N p / ((2 * p).factorial : ℚ) : ℚ) : ℝ) * J ^ (2 * p)

/-- k1 = E X e^{JX} = Σ_p E X^{2p+2} J^{2p+1} / (2p+1)! -/
noncomputable def k1 (N : ℕ) (J : ℝ) : ℝ :=
  ∑' p : ℕ, ((mom N (p + 1) / ((2 * p + 1).factorial : ℚ) : ℚ) : ℝ) * J ^ (2 * p + 1)

/-- m2 = E X² e^{JX} = Σ_p E X^{2p+2} J^{2p} / (2p)! -/
noncomputable def m2 (N : ℕ) (J : ℝ) : ℝ := ∑' p : ℕ, ((mom N (p + 1) / ((2 * p).factorial : ℚ) : ℚ) : ℝ) * J ^ (2 * p)

/-- m3 = E X³ e^{JX} = Σ_p E X^{2p+4} J^{2p+1} / (2p+1)! -/
noncomputable def m3 (N : ℕ) (J : ℝ) : ℝ :=
  ∑' p : ℕ, ((mom N (p + 2) / ((2 * p + 1).factorial : ℚ) : ℚ) : ℝ) * J ^ (2 * p + 1)

/-- the remainders of enclosures.py (records/weak_coupling): (k0 - 1)/J², k1/J, (k1/J - 1/N)/J², (m2 - 1/N)/J², m3/J -/
noncomputable def K0r (N : ℕ) (J : ℝ) : ℝ := ser N 1 2 (J ^ 2)
noncomputable def K1r (N : ℕ) (J : ℝ) : ℝ := ser N 1 1 (J ^ 2)
noncomputable def K1rr (N : ℕ) (J : ℝ) : ℝ := ser N 2 3 (J ^ 2)
noncomputable def M2r (N : ℕ) (J : ℝ) : ℝ := ser N 2 2 (J ^ 2)
noncomputable def M3r (N : ℕ) (J : ℝ) : ℝ := ser N 2 1 (J ^ 2)

theorem k0_eq (N : ℕ) (J : ℝ) : k0 N J = ser N 0 0 (J ^ 2) := by
  unfold k0 ser cf
  apply tsum_congr
  intro p
  rw [add_zero, add_zero, pow_mul]

theorem k1_eq (N : ℕ) (J : ℝ) : k1 N J = J * K1r N J := by
  unfold k1 K1r ser cf
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [pow_succ, pow_mul]
  ring

theorem m2_eq (N : ℕ) (J : ℝ) : m2 N J = ser N 1 0 (J ^ 2) := by
  unfold m2 ser cf
  apply tsum_congr
  intro p
  rw [add_zero, pow_mul]

theorem m3_eq (N : ℕ) (J : ℝ) : m3 N J = J * M3r N J := by
  unfold m3 M3r ser cf
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [pow_succ, pow_mul]
  ring

theorem mom_one (N : ℕ) : mom N 1 = 1 / (N : ℚ) := by
  simp [mom]

/-- k0 = 1 + J² K0r -/
theorem k0_rem {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : J ^ 2 ≤ 1) : k0 N J = 1 + J ^ 2 * K0r N J := by
  rw [k0_eq, ser_shift hN 0 0 (sq_nonneg J) hJ]
  unfold K0r cf
  simp [mom]

/-- m2 = 1/N + J² M2r -/
theorem m2_rem {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : J ^ 2 ≤ 1) : m2 N J = 1 / N + J ^ 2 * M2r N J := by
  rw [m2_eq, ser_shift hN 1 0 (sq_nonneg J) hJ]
  unfold M2r cf
  simp [mom_one]

/-- K1r = 1/N + J² K1rr -/
theorem K1r_rem {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : J ^ 2 ≤ 1) : K1r N J = 1 / N + J ^ 2 * K1rr N J := by
  unfold K1r K1rr
  rw [ser_shift hN 1 1 (sq_nonneg J) hJ]
  unfold cf
  simp [mom_one]

end G2Num
