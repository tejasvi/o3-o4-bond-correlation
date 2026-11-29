/-
G2S4a.Vertex (Phase 3 stage C, §3): the vertex integral. (KL) ∫_{SU(2)} tr(U A)^N = [N even]
N!/(J!(J+1)!) det(A)^J, N = 2J (the complex moments of Spin); with A = Σ_k t_k z_k ξ_k† the coefficient of t^l of both sides
(MvPolynomial.funext) gives ∫ Π_k (ξ_k† U z_k)^{l_k} = C_v ι(z) conj ι(ξ), ι the bracket monomial.
-/
import G2S4a.Coherent

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Finite-sum lemmas -/

theorem sum_range_even (J : ℕ) (G : ℕ → ℂ) :
    ∑ k ∈ Finset.range (2 * J + 1), (if Even k then G (k / 2) else 0) = ∑ i ∈ Finset.range (J + 1), G i := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => G i) (J + 1)]
    have h1 : ¬ Even (2 * J + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one J
    have h2 : Even (2 * J + 1 + 1) := ⟨J + 1, by ring⟩
    rw [if_neg h1, if_pos h2, show (2 * J + 1 + 1) / 2 = J + 1 by omega]
    ring

theorem sum_diag (m : ℕ) (φ : ℕ → ℂ) :
    ∑ i ∈ Finset.range (m + 1), (if i = m - i then φ i else 0) = if Even m then φ (m / 2) else 0 := by
  by_cases hm : Even m
  · rw [if_pos hm, Finset.sum_eq_single (m / 2)]
    · obtain ⟨r, hr⟩ := hm
      rw [if_pos (by omega)]
    · intro i _ hi
      obtain ⟨r, hr⟩ := hm
      rw [if_neg (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [if_neg (fun h => hm ⟨i, by omega⟩)]

theorem triple_diag (N : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (N - k + 1),
      (if i = k - i ∧ j = N - k - j then F k i j else 0) =
    ∑ k ∈ Finset.range (N + 1), (if Even k ∧ Even (N - k) then F k (k / 2) ((N - k) / 2) else 0) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have inner : ∀ i, ∑ j ∈ Finset.range (N - k + 1), (if i = k - i ∧ j = N - k - j then F k i j else 0) =
      if i = k - i then (if Even (N - k) then F k i ((N - k) / 2) else 0) else 0 := by
    intro i
    by_cases hi : i = k - i
    · rw [if_pos hi, ← sum_diag (N - k) (fun j => F k i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = N - k - j
      · rw [if_pos ⟨hi, hj⟩, if_pos hj]
      · rw [if_neg (fun h => hj h.2), if_neg hj]
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun j _ => by rw [if_neg (fun h => hi h.1)]
  simp only [inner]
  rw [sum_diag k (fun i => if Even (N - k) then F k i ((N - k) / 2) else 0)]
  by_cases h1 : Even k <;> by_cases h2 : Even (N - k) <;> simp [h1, h2]

theorem integral_sum3 (s : Finset ℕ) (t : ℕ → Finset ℕ) (u : ℕ → ℕ → Finset ℕ) (F : ℕ → ℕ → ℕ → Sph 4 → ℂ)
    (hF : ∀ k i j, Continuous (F k i j)) :
    ∫ g, ∑ k ∈ s, ∑ i ∈ t k, ∑ j ∈ u k i, F k i j g ∂(omega 4) =
      ∑ k ∈ s, ∑ i ∈ t k, ∑ j ∈ u k i, ∫ g, F k i j g ∂(omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [integral_finsetSum _ fun k _ => integrable_of_continuous_compactC _
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hF k i j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous_compactC _
    (continuous_finsetSum _ fun j _ => hF k i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_of_continuous_compactC _ (hF k i j)]

/-! ### (KL) the trace-power moments -/

/-- ★ ∫ tr(U A)^N = [N even] N!/(J!(J+1)!) det(A)^J -/
theorem trace_power_integral (a b c d : ℂ) (N : ℕ) :
    ∫ g : Sph 4, (alphaQ (qOf g) * a + betaQ (qOf g) * c - conj (betaQ (qOf g)) * b +
      conj (alphaQ (qOf g)) * d) ^ N ∂(omega 4) =
      if Even N then ((N.factorial : ℂ) / (((N / 2).factorial : ℂ) * ((N / 2 + 1).factorial : ℂ))) *
        (a * d - b * c) ^ (N / 2) else 0 := by
  have e : ∀ g : Sph 4, (alphaQ (qOf g) * a + betaQ (qOf g) * c - conj (betaQ (qOf g)) * b +
      conj (alphaQ (qOf g)) * d) ^ N =
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (N - k + 1),
        (((N.choose k * k.choose i * (N - k).choose j : ℕ) : ℂ) * (a ^ i * d ^ (k - i) * c ^ j * (-b) ^ (N - k - j))) *
          momF i (k - i) j (N - k - j) g := by
    intro g
    rw [show alphaQ (qOf g) * a + betaQ (qOf g) * c - conj (betaQ (qOf g)) * b + conj (alphaQ (qOf g)) * d =
      (alphaQ (qOf g) * a + conj (alphaQ (qOf g)) * d) + (betaQ (qOf g) * c + -(conj (betaQ (qOf g)) * b)) by ring,
      add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, add_pow, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold momF
    push_cast
    ring
  simp only [e]
  rw [integral_sum3 _ _ _ (fun k i j g => (((N.choose k * k.choose i * (N - k).choose j : ℕ) : ℂ) *
      (a ^ i * d ^ (k - i) * c ^ j * (-b) ^ (N - k - j))) * momF i (k - i) j (N - k - j) g)
    (fun k i j => continuous_const.mul (continuous_momF _ _ _ _))]
  simp only [integral_const_mul, integral_momF, mul_ite, mul_zero]
  rw [triple_diag]
  by_cases hN : Even N
  · rw [if_pos hN]
    obtain ⟨J, hJ⟩ := hN
    have hN2 : N = 2 * J := by omega
    have e2 : ∀ k ∈ Finset.range (N + 1),
        (if Even k ∧ Even (N - k) then
          ((N.choose k * k.choose (k / 2) * (N - k).choose ((N - k) / 2) : ℕ) : ℂ) *
            (a ^ (k / 2) * d ^ (k - k / 2) * c ^ ((N - k) / 2) * (-b) ^ (N - k - (N - k) / 2)) *
            ((((k / 2).factorial * ((N - k) / 2).factorial : ℕ) : ℂ) / ((k / 2 + (N - k) / 2 + 1).factorial : ℂ))
        else 0) =
        if Even k then
          ((N.factorial : ℂ) / ((J.factorial : ℂ) * ((J + 1).factorial : ℂ))) *
            (((J.choose (k / 2) : ℕ) : ℂ) * ((a * d) ^ (k / 2) * (-(b * c)) ^ (J - k / 2)))
        else 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      by_cases hk2 : Even k
      · obtain ⟨i, hi⟩ := hk2
        have hev : Even k ∧ Even (N - k) := ⟨⟨i, hi⟩, ⟨J - i, by omega⟩⟩
        rw [if_pos hev, if_pos ⟨i, hi⟩]
        have e3 : k / 2 = i := by omega
        have e4 : k - k / 2 = i := by omega
        have e5 : (N - k) / 2 = J - i := by omega
        have e6 : N - k - (N - k) / 2 = J - i := by omega
        have e7 : k / 2 + (N - k) / 2 + 1 = J + 1 := by omega
        have hiJ : i ≤ J := by omega
        rw [e4, e6, e7, e3, e5, show k = 2 * i by omega, show N - 2 * i = 2 * (J - i) by omega, hN2]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_choose ℂ (show 2 * i ≤ 2 * J by omega),
          Nat.cast_choose ℂ (show i ≤ 2 * i by omega), Nat.cast_choose ℂ (show J - i ≤ 2 * (J - i) by omega),
          Nat.cast_choose ℂ hiJ]
        rw [show 2 * J - 2 * i = 2 * (J - i) by omega, show 2 * i - i = i by omega,
          show 2 * (J - i) - (J - i) = J - i by omega]
        push_cast
        have f1 : ((i.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f2 : (((J - i).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f3 : (((2 * i).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f4 : (((2 * (J - i)).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f5 : ((J.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f6 : (((J + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        field_simp
        ring
      · rw [if_neg (fun h => hk2 h.1), if_neg hk2]
    rw [Finset.sum_congr rfl e2, show N / 2 = J by omega, show N + 1 = 2 * J + 1 by omega,
      sum_range_even J (fun i => ((N.factorial : ℂ) / ((J.factorial : ℂ) * ((J + 1).factorial : ℂ))) *
        (((J.choose i : ℕ) : ℂ) * ((a * d) ^ i * (-(b * c)) ^ (J - i)))),
      ← Finset.mul_sum, sub_eq_add_neg (a * d), add_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [if_neg hN]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [if_neg]
    rintro ⟨⟨r, hr⟩, ⟨q, hq⟩⟩
    exact hN ⟨r + q, by have := Finset.mem_range.mp hk; omega⟩

end G2S4a
