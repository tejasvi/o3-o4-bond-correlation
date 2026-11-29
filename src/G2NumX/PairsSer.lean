/-
G2NumX.PairsSer (kernel-only; the checker-independent part of pairsOkB_spec,: the Bessel data of
PairsEncl (G2Num.Link.besselDatum) as rational series, their term ratios, the geometric tail bound and the partial-sum
bound. Model 4: I_i(J) = Σ (J/2)^(i+2m)/(m! (i+m)!) (i ≥ 1); model 3: k_i(J) = Σ (J/2)^(i+2m) 2^(2i+2m+1) (i+m+1)!/(m! (2i+2m+2)!),
from Γ(N/2)/Γ(l+m+N/2) with Γ(n+1) = n! and Γ(n+1/2) = (2n)! √π/(4^n n!). The ratio t_(m+1)/t_m = (J/2)²/((m+1)(l+m+N/2)) decreases
in m, so the tail from M is at most t_M/(1 - r_M) when r_M < 1.
-/
import G2Num.LinkStmts
import G2S0.KData
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false

noncomputable section

namespace G2Num.PairsB

open G2Kernel Finset

/-- the m-th term of I_i(J) (model 4) -/
def bt4 (i : ℕ) (J : ℝ) (m : ℕ) : ℝ := (J / 2) ^ (i + 2 * m) / ((m.factorial : ℝ) * ((i + m).factorial : ℝ))

/-- the m-th term of k_i(J) at N = 3 (model 3) -/
def bt3 (i : ℕ) (J : ℝ) (m : ℕ) : ℝ :=
  (J / 2) ^ (i + 2 * m) * (2 ^ (2 * i + 2 * m + 1) * ((i + m + 1).factorial : ℝ)) /
    ((m.factorial : ℝ) * ((2 * i + 2 * m + 2).factorial : ℝ))

/-- the m-th term of the Bessel datum of entry i (split as G2Num.Link.besselDatum) -/
def bt (model i : ℕ) (J : ℝ) (m : ℕ) : ℝ := if model = 3 then bt3 i J m else bt4 i J m

/-- the term ratio (J/2)²/((m+1)(l+m+N/2)): kConc index l = i at N = 3, l = i - 1 at N = 4 -/
def br (model i : ℕ) (J : ℝ) (m : ℕ) : ℝ :=
  if model = 3 then (J / 2) ^ 2 / (((m : ℝ) + 1) * ((i : ℝ) + m + 3 / 2))
  else (J / 2) ^ 2 / (((m : ℝ) + 1) * ((i : ℝ) + m + 1))

/-! ### Γ at integers and half-integers -/

theorem Gamma_nat_add_half (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ)) * Real.sqrt Real.pi := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [e, Real.Gamma_add_one (by positivity), ih]
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h2, Nat.factorial_succ, Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

theorem Gamma_nat_add_one' (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n

/-! ### (a) the Bessel data as rational series -/

/-- kConc as the sum of its terms (s0 KData: summable_kTerm, kConc_eq_kSer) -/
theorem kConc_hasSum {N : ℕ} (hN : 2 ≤ N) (l : ℕ) (J : ℝ) :
    HasSum (fun m => kCoef N l m * (J / 2) ^ (l + 2 * m)) (kConc N l J) := by
  have hs := summable_kTerm hN l 0 J
  have e : (fun m => kCoef N l m * dpow 0 (l + 2 * m) J) = fun m => kCoef N l m * (J / 2) ^ (l + 2 * m) := by
    funext m
    simp [dpow]
  rw [e] at hs
  have hk : kConc N l J = ∑' m, kCoef N l m * (J / 2) ^ (l + 2 * m) := by
    rw [kConc_eq_kSer]
    unfold kSer
    rw [← e]
  rw [hk]
  exact hs.hasSum

theorem kCoef4 (l m : ℕ) : kCoef 4 l m = 1 / ((m.factorial : ℝ) * ((l + m + 1).factorial : ℝ)) := by
  unfold kCoef
  have e1 : ((4 : ℕ) : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have e2 : (l : ℝ) + m + ((4 : ℕ) : ℝ) / 2 = ((l + m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e2, e1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  simp

theorem kCoef3 (l m : ℕ) :
    kCoef 3 l m = 2 ^ (2 * l + 2 * m + 1) * ((l + m + 1).factorial : ℝ) /
      ((m.factorial : ℝ) * ((2 * l + 2 * m + 2).factorial : ℝ)) := by
  unfold kCoef
  have e1 : ((3 : ℕ) : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 / 2 := by norm_num
  have e2 : (l : ℝ) + m + ((3 : ℕ) : ℝ) / 2 = ((l + m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  rw [e2, e1, Gamma_nat_add_half, Gamma_nat_add_half]
  have h2 : 2 * (l + m + 1) = 2 * l + 2 * m + 2 := by ring
  rw [h2]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hf1 : (0 : ℝ) < ((2 * l + 2 * m + 2).factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < ((l + m + 1).factorial : ℝ) := by positivity
  have hf3 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have h4 : (4 : ℝ) ^ (l + m + 1) = 2 * 2 ^ (2 * l + 2 * m + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [show 2 * (l + m + 1) = (2 * l + 2 * m + 1) + 1 by ring, pow_succ]
    ring
  rw [h4]
  simp only [Nat.mul_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one, pow_one]
  field_simp
  ring

/-- ★ (a) the Bessel datum of entry i is the sum of its rational terms -/
theorem besselDatum_hasSum (model i : ℕ) (J : ℝ) (hi : model = 3 ∨ 1 ≤ i) :
    HasSum (bt model i J) (G2Num.Link.besselDatum model i J) := by
  unfold bt G2Num.Link.besselDatum
  by_cases h3 : model = 3
  · simp only [if_pos h3]
    have h := kConc_hasSum (N := 3) (by norm_num) i J
    convert h using 1
    funext m
    unfold bt3
    rw [kCoef3]
    ring
  · simp only [if_neg h3]
    have hi1 : 1 ≤ i := hi.resolve_left h3
    have h := (kConc_hasSum (N := 4) (by norm_num) (i - 1) J).mul_left (J / 2)
    convert h using 1
    funext m
    unfold bt4
    rw [kCoef4]
    have e1 : i - 1 + m + 1 = i + m := by omega
    have e2 : i + 2 * m = (i - 1 + 2 * m) + 1 := by omega
    rw [e1, e2, pow_succ]
    ring

/-! ### (b) the ratio identity and the geometric tail -/

theorem bt_succ (model i : ℕ) (J : ℝ) (m : ℕ) : bt model i J (m + 1) = br model i J m * bt model i J m := by
  unfold bt br
  by_cases h3 : model = 3
  · simp only [if_pos h3]
    unfold bt3
    have e1 : i + 2 * (m + 1) = (i + 2 * m) + 2 := by ring
    have e2 : 2 * i + 2 * (m + 1) + 1 = (2 * i + 2 * m + 1) + 2 := by ring
    have e3 : i + (m + 1) + 1 = (i + m + 1) + 1 := by ring
    have e4 : 2 * i + 2 * (m + 1) + 2 = (2 * i + 2 * m + 2 + 1) + 1 := by ring
    rw [e1, e2, e3, e4, pow_add, pow_add, Nat.factorial_succ (i + m + 1), Nat.factorial_succ (2 * i + 2 * m + 2 + 1),
      Nat.factorial_succ (2 * i + 2 * m + 2), Nat.factorial_succ m]
    have hf1 : (0 : ℝ) < ((2 * i + 2 * m + 2).factorial : ℝ) := by positivity
    have hf2 : (0 : ℝ) < ((i + m + 1).factorial : ℝ) := by positivity
    have hf3 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hd : (0 : ℝ) < (i : ℝ) + m + 3 / 2 := by positivity
    push_cast
    field_simp
    ring
  · simp only [if_neg h3]
    unfold bt4
    have e1 : i + 2 * (m + 1) = (i + 2 * m) + 2 := by ring
    have e3 : i + (m + 1) = (i + m) + 1 := by ring
    rw [e1, e3, pow_add, Nat.factorial_succ (i + m), Nat.factorial_succ m]
    have hf2 : (0 : ℝ) < ((i + m).factorial : ℝ) := by positivity
    have hf3 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    push_cast
    field_simp

theorem br_nonneg (model i : ℕ) (J : ℝ) (m : ℕ) : 0 ≤ br model i J m := by
  unfold br
  split_ifs <;> positivity

theorem br_anti (model i : ℕ) (J : ℝ) {m m' : ℕ} (h : m ≤ m') : br model i J m' ≤ br model i J m := by
  have hm : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast h
  unfold br
  split_ifs
  · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem bt_nonneg (model i : ℕ) {J : ℝ} (hJ : 0 ≤ J) (m : ℕ) : 0 ≤ bt model i J m := by
  unfold bt bt3 bt4
  split_ifs <;> positivity

theorem bt_shift_le (model i : ℕ) {J : ℝ} (hJ : 0 ≤ J) (M : ℕ) :
    ∀ k, bt model i J (k + M) ≤ br model i J M ^ k * bt model i J M := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + M = (k + M) + 1 by ring, bt_succ, pow_succ]
    have h1 : br model i J (k + M) ≤ br model i J M := br_anti model i J (by omega)
    calc br model i J (k + M) * bt model i J (k + M) ≤ br model i J M * (br model i J M ^ k * bt model i J M) :=
          mul_le_mul h1 ih (bt_nonneg model i hJ _) (br_nonneg model i J M)
      _ = br model i J M ^ k * br model i J M * bt model i J M := by ring

/-- ★ (b) the geometric tail from M -/
theorem bt_tail_le (model i : ℕ) {J : ℝ} (hJ : 0 ≤ J) (M : ℕ) (hr : br model i J M < 1) :
    Summable (fun k => bt model i J (k + M)) ∧
      ∑' k, bt model i J (k + M) ≤ bt model i J M / (1 - br model i J M) := by
  have hg : Summable (fun k => br model i J M ^ k * bt model i J M) :=
    (summable_geometric_of_lt_one (br_nonneg model i J M) hr).mul_right _
  have hs : Summable (fun k => bt model i J (k + M)) :=
    Summable.of_nonneg_of_le (fun k => bt_nonneg model i hJ _) (bt_shift_le model i hJ M) hg
  refine ⟨hs, ?_⟩
  calc ∑' k, bt model i J (k + M) ≤ ∑' k, br model i J M ^ k * bt model i J M :=
        Summable.tsum_le_tsum (bt_shift_le model i hJ M) hs hg
    _ = (1 - br model i J M)⁻¹ * bt model i J M := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (br_nonneg model i J M) hr]
    _ = bt model i J M / (1 - br model i J M) := by ring

/-- ★ (b) the Bessel datum is at most the partial sum to M plus the geometric tail -/
theorem besselDatum_le (model i : ℕ) {J : ℝ} (hJ : 0 ≤ J) (hi : model = 3 ∨ 1 ≤ i) (M : ℕ)
    (hr : br model i J M < 1) :
    G2Num.Link.besselDatum model i J ≤ ∑ m ∈ Finset.range M, bt model i J m + bt model i J M / (1 - br model i J M) := by
  have hS := besselDatum_hasSum model i J hi
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add M]
  exact add_le_add le_rfl (bt_tail_le model i hJ M hr).2

/-- ★ (c) every partial sum is at most the Bessel datum (positive terms) -/
theorem sum_le_besselDatum (model i : ℕ) {J : ℝ} (hJ : 0 ≤ J) (hi : model = 3 ∨ 1 ≤ i) (M : ℕ) :
    ∑ m ∈ Finset.range M, bt model i J m ≤ G2Num.Link.besselDatum model i J :=
  sum_le_hasSum (Finset.range M) (fun m _ => bt_nonneg model i hJ m) (besselDatum_hasSum model i J hi)

end G2Num.PairsB
