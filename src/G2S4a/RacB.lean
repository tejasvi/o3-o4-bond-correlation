/-
G2S4a.RacB (Phase 3 stage C, §1 (B), part 1): the vertex coefficients iotaC with the third index
fixed. Both sides are coefficients of the dehomogenized vertex polynomial V = (u-t)^k3 (1-u)^k1 (t-1)^k2: once through
iotaB_expand at the spinors (1,t), (1,u), (1,1), once through (t-1) = -((u-t) + (1-u)) and the binomial theorem; the two
polynomials agree as functions on ℚ², hence coefficientwise (MvPolynomial.funext).
-/
import G2S4a.RacW2

noncomputable section

namespace G2S4a

open MvPolynomial

/-! ### Support of iotaC -/

theorem iotaC_eq_zero_of_sum_ne (l1 l2 l3 n m p : ℕ) (hs : n + m + p ≠ jj l1 l2 l3) : iotaC l1 l2 l3 n m p = 0 := by
  unfold iotaC
  split_ifs with h
  · refine Finset.sum_eq_zero fun i1 hi1 => Finset.sum_eq_zero fun i2 hi2 => Finset.sum_eq_zero fun i3 hi3 => ?_
    have h1 := Finset.mem_range.mp hi1
    have h2 := Finset.mem_range.mp hi2
    have h3 := Finset.mem_range.mp hi3
    rw [if_neg]
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hp, ha, hb, hc⟩ := h
    unfold jj at hs
    omega
  · rfl

/-! ### Two-variable monomials -/

theorem single2_eq_iff (r q n m : ℕ) :
    (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 q = Finsupp.single 0 n + Finsupp.single 1 m) ↔ (r = n ∧ q = m) := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem coeff_X0X1 (r q n m : ℕ) :
    (X 0 ^ r * X 1 ^ q : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 n + Finsupp.single 1 m) =
      if r = n ∧ q = m then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, MvPolynomial.coeff_monomial]
  by_cases h : r = n ∧ q = m
  · rw [if_pos ((single2_eq_iff r q n m).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((single2_eq_iff r q n m).mp h')), if_neg h]

/-! ### The vertex polynomial -/

/-- the dehomogenized vertex polynomial (u-t)^k3 (1-u)^k1 (t-1)^k2 -/
def vpol (k1 k2 k3 : ℕ) : MvPolynomial (Fin 2) ℚ := (X 1 - X 0) ^ k3 * (1 - X 1) ^ k1 * (X 0 - 1) ^ k2

theorem vpol_eq_iota (l1 l2 l3 : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) :
    vpol (kk1 l1 l2 l3) (kk2 l1 l2 l3) (kk3 l1 l2 l3) =
      ∑ t ∈ box3 l1 l2 l3, C (iotaC l1 l2 l3 t.1 t.2.1 t.2.2 : ℚ) * X 0 ^ t.1 * X 1 ^ t.2.1 := by
  apply MvPolynomial.funext
  intro x
  apply Rat.cast_injective (α := ℂ)
  have hE := iotaB_expand l1 l2 l3 h ![1, (x 0 : ℂ)] ![1, (x 1 : ℂ)] ![1, 1]
  simp only [iotaB, brk, mono, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul, mul_one]
    at hE
  simp only [vpol, kk1, kk2, kk3, map_mul, map_pow, map_sub, eval_X, map_one, map_sum, eval_C]
  push_cast
  rw [hE]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem iotaC_eq_zero_of_gt (l1 l2 l3 n m p : ℕ) (hb : ¬ (n ≤ l1 ∧ m ≤ l2 ∧ p ≤ l3)) : iotaC l1 l2 l3 n m p = 0 := by
  unfold iotaC
  split_ifs with h
  · refine Finset.sum_eq_zero fun i1 hi1 => Finset.sum_eq_zero fun i2 hi2 => Finset.sum_eq_zero fun i3 hi3 => ?_
    have h1 := Finset.mem_range.mp hi1
    have h2 := Finset.mem_range.mp hi2
    have h3 := Finset.mem_range.mp hi3
    rw [if_neg]
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hp, ha, hb', hc⟩ := h
    omega
  · rfl

/-- the binomial expansion of the vertex polynomial -/
theorem vpol_expand (k1 k2 k3 : ℕ) :
    vpol k1 k2 k3 = ∑ k ∈ Finset.range (k2 + 1), ∑ r ∈ Finset.range (k3 + k + 1), ∑ s ∈ Finset.range (k1 + k2 - k + 1),
      C ((-1) ^ k2 * (k2.choose k : ℚ) * ((k3 + k).choose r : ℚ) * ((k1 + k2 - k).choose s : ℚ) * (-1) ^ (r + s)) *
        (X 0 ^ r * X 1 ^ (k3 + k - r + s)) := by
  apply MvPolynomial.funext
  intro x
  simp only [vpol, map_mul, map_pow, map_sub, eval_X, map_one, map_sum, eval_C]
  rw [show x 0 - 1 = -((x 1 - x 0) + (1 - x 1)) by ring, neg_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : k ≤ k2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e1 : (x 1 - x 0) ^ k3 * (1 - x 1) ^ k1 * ((-1) ^ k2 * ((x 1 - x 0) ^ k * (1 - x 1) ^ (k2 - k) * (k2.choose k : ℚ))) =
      (-1) ^ k2 * (k2.choose k : ℚ) * ((-x 0 + x 1) ^ (k3 + k) * (-x 1 + 1) ^ (k1 + k2 - k)) := by
    rw [show k1 + k2 - k = k1 + (k2 - k) by omega, pow_add, pow_add]
    ring
  rw [e1, add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [neg_pow (x 0), neg_pow (x 1), pow_add (x 1) (k3 + k - r) s]
  ring

/-- ★ vertex coefficients with the third index fixed (STATEMENTS v14 §2) -/
theorem iotaC_coeff (l1 l2 l3 : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) (n m p : ℕ) (hs : n + m + p = jj l1 l2 l3)
    (hp : p ≤ l3) :
    (iotaC l1 l2 l3 n m p : ℚ) = (-1) ^ (kk2 l1 l2 l3 + n + (l3 - p)) *
      ∑ k ∈ Finset.range (kk2 l1 l2 l3 + 1), if k ≤ l3 - p then (-1) ^ k * ((kk2 l1 l2 l3).choose k : ℚ) *
        ((kk3 l1 l2 l3 + k).choose n : ℚ) * ((l3 - k).choose (l3 - p - k) : ℚ) else 0 := by
  have hPQ := (vpol_eq_iota l1 l2 l3 h).symm.trans (vpol_expand (kk1 l1 l2 l3) (kk2 l1 l2 l3) (kk3 l1 l2 l3))
  have hc := congrArg (fun P : MvPolynomial (Fin 2) ℚ => P.coeff (Finsupp.single 0 n + Finsupp.single 1 m)) hPQ
  simp only [MvPolynomial.coeff_sum, mul_assoc, MvPolynomial.coeff_C_mul, coeff_X0X1, mul_ite, mul_one, mul_zero] at hc
  obtain ⟨tp, ta, tb, tc⟩ := h
  have hl3 : kk1 l1 l2 l3 + kk2 l1 l2 l3 = l3 := by unfold kk1 kk2; omega
  -- left: the box sum is iotaC(n, m, p)
  have hL : ∑ t ∈ box3 l1 l2 l3, (if t.1 = n ∧ t.2.1 = m then (iotaC l1 l2 l3 t.1 t.2.1 t.2.2 : ℚ) else 0) =
      (iotaC l1 l2 l3 n m p : ℚ) := by
    simp only [box3, Finset.sum_product]
    by_cases hnm : n ≤ l1 ∧ m ≤ l2
    · rw [Finset.sum_eq_single n, Finset.sum_eq_single m, Finset.sum_eq_single p]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro p' _ hp'
        rw [if_pos ⟨rfl, rfl⟩, iotaC_eq_zero_of_sum_ne _ _ _ _ _ _ (by omega)]
        simp
      · intro h'
        exact absurd (Finset.mem_range.mpr (by omega)) h'
      · intro m' _ hm'
        exact Finset.sum_eq_zero fun p' _ => by rw [if_neg (fun h' => hm' h'.2)]
      · intro h'
        exact absurd (Finset.mem_range.mpr (by omega)) h'
      · intro n' _ hn'
        exact Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun p' _ => by rw [if_neg (fun h' => hn' h'.1)]
      · intro h'
        exact absurd (Finset.mem_range.mpr (by omega)) h'
    · rw [iotaC_eq_zero_of_gt _ _ _ _ _ _ (fun h' => hnm ⟨h'.1, h'.2.1⟩)]
      push_cast
      refine Finset.sum_eq_zero fun n' hn' => Finset.sum_eq_zero fun m' hm' => Finset.sum_eq_zero fun p' _ => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hnm ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hn'), Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')⟩
  rw [hL] at hc
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : k ≤ kk2 l1 l2 l3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  -- collapse r = n, then s
  by_cases hnk : n ≤ kk3 l1 l2 l3 + k
  · rw [Finset.sum_eq_single n]
    · by_cases hkp : k ≤ l3 - p
      · rw [if_pos hkp, Finset.sum_eq_single (l3 - p - k)]
        · rw [if_pos ⟨rfl, by unfold kk3 jj at *; omega⟩, show kk1 l1 l2 l3 + kk2 l1 l2 l3 - k = l3 - k by omega]
          have hsg : ((-1 : ℚ) ^ (l3 - p - k)) * (-1) ^ k = (-1) ^ (l3 - p) := by
            rw [← pow_add, show l3 - p - k + k = l3 - p by omega]
          have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [pow_add (-1 : ℚ) n (l3 - p - k), pow_add (-1 : ℚ) (kk2 l1 l2 l3 + n) (l3 - p), pow_add (-1 : ℚ) (kk2 l1 l2 l3) n,
            ← hsg]
          linear_combination (-((-1 : ℚ) ^ kk2 l1 l2 l3 * ((kk2 l1 l2 l3).choose k : ℚ) *
            ((kk3 l1 l2 l3 + k).choose n : ℚ) * ((l3 - k).choose (l3 - p - k) : ℚ) * (-1) ^ n * (-1) ^ (l3 - p - k))) * hsq
        · intro s _ hsne
          rw [if_neg]
          rintro ⟨-, hsum⟩
          apply hsne
          unfold kk3 jj at *
          omega
        · intro hni
          exfalso
          apply hni
          simp only [Finset.mem_range]
          unfold kk1 kk2 at *
          omega
      · rw [if_neg hkp, mul_zero]
        refine Finset.sum_eq_zero fun s hs' => ?_
        rw [if_neg]
        rintro ⟨-, hsum⟩
        apply hkp
        unfold kk3 jj at *
        omega
    · intro r _ hrne
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg]
      rintro ⟨hr, -⟩
      exact hrne hr
    · intro hni
      exfalso
      exact hni (Finset.mem_range.mpr (by omega))
  · -- n > kk3 + k: every term vanishes
    rw [Finset.sum_eq_zero]
    · split_ifs <;> simp [Nat.choose_eq_zero_of_lt (show kk3 l1 l2 l3 + k < n by omega)]
    · intro r hr
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg]
      rintro ⟨rfl, -⟩
      have := Finset.mem_range.mp hr
      omega

end G2S4a
