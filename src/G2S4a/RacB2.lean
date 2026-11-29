/-
G2S4a.RacB2 (Phase 3 stage C, §1 (B), part 2): TSum = const · KSum. The vertex-0 coefficients are
replaced by iotaC_coeff; after the interchange the i-sum closes by the upper-index Vandermonde identity
Σ_i (C3+i)! (f-i)! / (i! (N-i)!) = C3! (f-N)! (C3+f+1)! / (N! (C3+f+1-N)!), a consequence of the Chu–Vandermonde
identity for rising factorials.
-/
import G2S4a.RacB

noncomputable section

namespace G2S4a

/-! ### Chu–Vandermonde for rising factorials -/

theorem pascal_sum (n : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℚ) * g k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * g k + ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * g (k + 1) := by
  have h1 : ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℚ) * g k =
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * g (k + 1) + g 0 := by
    rw [Finset.sum_range_succ']
    simp
  have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * g k =
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℚ) * g (k + 1) + g 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k => (n.choose (k + 1) : ℚ) * g (k + 1)) n]
    simp [Nat.choose_succ_self]
  rw [h1, h2]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem poch_vandermonde (n : ℕ) (a b : ℚ) :
    poch (a + b) n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (poch a k * poch b (n - k)) := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [pascal_sum n (fun k => poch a k * poch b (n + 1 - k)), poch_succ, ih, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    beta_reduce
    rw [show n + 1 - k = (n - k) + 1 by omega, show n + 1 - (k + 1) = n - k by omega, poch_succ b (n - k), poch_succ a k,
      Nat.cast_sub hkn]
    ring

/-- the upper-index Vandermonde sum in factorial form -/
theorem upper_vdm (C N f : ℕ) (hN : N ≤ f) :
    ∑ i ∈ Finset.range (N + 1), ((C + i).factorial : ℚ) * ((f - i).factorial : ℚ) /
      ((i.factorial : ℚ) * ((N - i).factorial : ℚ)) =
      (C.factorial : ℚ) * ((f - N).factorial : ℚ) * ((C + f + 1).factorial : ℚ) /
        ((N.factorial : ℚ) * ((C + f + 1 - N).factorial : ℚ)) := by
  have hV := poch_vandermonde N ((C : ℚ) + 1) (((f - N : ℕ) : ℚ) + 1)
  rw [show (C : ℚ) + 1 + (((f - N : ℕ) : ℚ) + 1) = ((C + f + 1 - N : ℕ) : ℚ) + 1 by
      rw [Nat.cast_sub (show N ≤ C + f + 1 by omega), Nat.cast_sub hN]; push_cast; ring,
    poch_nat_succ, show C + f + 1 - N + N = C + f + 1 by omega] at hV
  have hC : (C.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfN : ((f - N).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hNf : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hCf : ((C + f + 1 - N).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hsum : ∑ i ∈ Finset.range (N + 1), ((C + i).factorial : ℚ) * ((f - i).factorial : ℚ) /
      ((i.factorial : ℚ) * ((N - i).factorial : ℚ)) =
      (C.factorial : ℚ) * ((f - N).factorial : ℚ) / (N.factorial : ℚ) *
        ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) * (poch ((C : ℚ) + 1) k * poch (((f - N : ℕ) : ℚ) + 1) (N - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [poch_nat_succ, poch_nat_succ, show f - N + (N - i) = f - i by omega, Nat.cast_choose ℚ hiN]
    have hi1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hi2 : ((N - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  rw [hsum, ← hV]
  field_simp

/-! ### (B) in strand numbers -/

/-- TSum with the vertex-0 coefficients written by iotaC_coeff -/
def TSumA (A2 A3 B2 B3 C1 C3 D1 a b c f : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (C1 + 1), (C1.choose i : ℚ) * (B2.choose i : ℚ) *
    ((-1) ^ (A2 + (B3 + i) + D1) * ∑ k ∈ Finset.range (A2 + 1), if k ≤ D1 then (-1) ^ k * (A2.choose k : ℚ) *
      ((A3 + k).choose (B3 + i) : ℚ) * ((c - k).choose (D1 - k) : ℚ) else 0) *
    edgeW a (B2 - i) * edgeW b (C3 + i) * edgeW f (f - i)

theorem TSumA_eq (A1 A2 A3 B1 B2 B3 C1 C3 D1 J3 a b c f : ℕ) (ha : a = B2 + B3) (hb : b = C1 + C3)
    (hc : c = A1 + A2) (hf : f = B1 + B2) (hAB : A2 + A3 = B2 + B3) (hD1 : D1 + A3 = B3 + C1) (hJ3 : J3 + A3 = C3 + f + B3) :
    TSumA A2 A3 B2 B3 C1 C3 D1 a b c f = (-1) ^ (A2 + B3 + D1 + B2 + C3 + f) *
      ((C1.factorial : ℚ) * (B2.factorial : ℚ) * (C3.factorial : ℚ) * ((C3 + f + 1).factorial : ℚ)) /
        (((a + 1).factorial : ℚ) * ((b + 1).factorial : ℚ) * ((f + 1).factorial : ℚ)) * KSumA A1 A2 A3 B1 B3 D1 J3 := by
  unfold TSumA KSumA
  -- pull the k-sum out and interchange
  have hsw : ∑ i ∈ Finset.range (C1 + 1), (C1.choose i : ℚ) * (B2.choose i : ℚ) *
      ((-1) ^ (A2 + (B3 + i) + D1) * ∑ k ∈ Finset.range (A2 + 1), if k ≤ D1 then (-1) ^ k * (A2.choose k : ℚ) *
        ((A3 + k).choose (B3 + i) : ℚ) * ((c - k).choose (D1 - k) : ℚ) else 0) *
      edgeW a (B2 - i) * edgeW b (C3 + i) * edgeW f (f - i) =
      ∑ k ∈ Finset.range (A2 + 1), ∑ i ∈ Finset.range (C1 + 1), (if k ≤ D1 then (C1.choose i : ℚ) * (B2.choose i : ℚ) *
        (-1) ^ (A2 + (B3 + i) + D1) * ((-1) ^ k * (A2.choose k : ℚ) * ((A3 + k).choose (B3 + i) : ℚ) *
          ((c - k).choose (D1 - k) : ℚ)) * edgeW a (B2 - i) * edgeW b (C3 + i) * edgeW f (f - i) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hsw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkA : k ≤ A2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hcond : B3 ≤ A3 + k ∧ k ≤ D1
  · obtain ⟨hB, hkD⟩ := hcond
    rw [if_pos ⟨hB, hkD⟩]
    simp only [if_pos hkD]
    -- restrict to i ≤ N
    have hNC : A3 + k - B3 ≤ C1 := by omega
    rw [← Finset.sum_subset (s₁ := Finset.range (A3 + k - B3 + 1)) (fun i hi => by
        simp only [Finset.mem_range] at hi ⊢; omega) (fun i hi hni => by
        simp only [Finset.mem_range, not_lt] at hni
        rw [Nat.choose_eq_zero_of_lt (show A3 + k < B3 + i by omega)]
        simp)]
    have hterm : ∀ i ∈ Finset.range (A3 + k - B3 + 1),
        (C1.choose i : ℚ) * (B2.choose i : ℚ) * (-1) ^ (A2 + (B3 + i) + D1) * ((-1) ^ k * (A2.choose k : ℚ) *
          ((A3 + k).choose (B3 + i) : ℚ) * ((c - k).choose (D1 - k) : ℚ)) * edgeW a (B2 - i) * edgeW b (C3 + i) *
          edgeW f (f - i) =
        (-1) ^ (A2 + B3 + D1 + B2 + C3 + f) * ((-1) ^ k * (A2.choose k : ℚ) * ((c - k).choose (D1 - k) : ℚ)) *
          ((C1.factorial : ℚ) * (B2.factorial : ℚ) * ((A3 + k).factorial : ℚ) /
            (((a + 1).factorial : ℚ) * ((b + 1).factorial : ℚ) * ((f + 1).factorial : ℚ))) *
          (((C3 + i).factorial : ℚ) * ((f - i).factorial : ℚ) / ((i.factorial : ℚ) * ((A3 + k - B3 - i).factorial : ℚ))) := by
      intro i hi
      have hiN : i ≤ A3 + k - B3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsign : ((-1 : ℚ) ^ (A2 + (B3 + i) + D1)) * (-1) ^ (B2 - i) * (-1) ^ (C3 + i) * (-1) ^ (f - i) =
          (-1) ^ (A2 + B3 + D1 + B2 + C3 + f) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      unfold edgeW
      rw [Nat.cast_choose ℚ (show i ≤ C1 by omega), Nat.cast_choose ℚ (show i ≤ B2 by omega),
        Nat.cast_choose ℚ (show B3 + i ≤ A3 + k by omega), show a - (B2 - i) = B3 + i by omega,
        show b - (C3 + i) = C1 - i by omega, show f - (f - i) = i by omega,
        show A3 + k - (B3 + i) = A3 + k - B3 - i by omega]
      push_cast
      have f1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f2 : ((C1 - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f3 : ((B2 - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f4 : ((B3 + i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f5 : ((A3 + k - B3 - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      rw [← hsign]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, upper_vdm C3 (A3 + k - B3) f (by omega)]
    rw [show c - k = A1 + A2 - k by omega, show A2 + B1 - k = f - (A3 + k - B3) by omega,
      show J3 + 1 - k = C3 + f + 1 - (A3 + k - B3) by omega, show A3 + k - B3 = A3 + k - B3 from rfl]
    have g1 : ((C3 + f + 1 - (A3 + k - B3)).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have g2 : ((A3 + k - B3).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have g3 : ((a + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have g4 : ((b + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have g5 : ((f + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  · rw [if_neg hcond, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hkD : k ≤ D1
    · rw [if_pos hkD, Nat.choose_eq_zero_of_lt (show A3 + k < B3 + i by omega)]
      simp
    · rw [if_neg hkD]

/-! ### (B) in labels -/

/-- the triangle sum (STATEMENTS v14) -/
def TSum (a b c d e f : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (kk1 d b f + 1), ((kk1 d b f).choose i : ℚ) * ((kk2 a e f).choose i : ℚ) *
    (iotaC a b c (kk3 a e f + i) (kk1 d b f - i) (kk2 d e c) : ℚ) * edgeW a (kk2 a e f - i) * edgeW b (kk3 d b f + i) *
      edgeW f (f - i)

theorem TSum_eq_TSumA (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    TSum a b c d e f = TSumA (kk2 a b c) (kk3 a b c) (kk2 a e f) (kk3 a e f) (kk1 d b f) (kk3 d b f) (kk1 d e c)
      a b c f := by
  unfold TSum TSumA
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiC : i ≤ kk1 d b f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h0' := h0
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0'
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3
  rw [iotaC_coeff a b c h0 (kk3 a e f + i) (kk1 d b f - i) (kk2 d e c)
      (by unfold kk1 kk2 kk3 jj at *; omega) (by unfold kk2; omega),
    show c - kk2 d e c = kk1 d e c by unfold kk1 kk2; omega]

theorem TSum_eq_KSum (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    TSum a b c d e f = (-1) ^ (c + kk1 a e f) * (((kk1 d b f).factorial * (kk2 a e f).factorial * (kk3 d b f).factorial *
      (kk3 d b f + f + 1).factorial : ℕ) : ℚ) / (((a + 1).factorial * (b + 1).factorial * (f + 1).factorial : ℕ) : ℚ) *
      KSum a b c d e f := by
  rw [TSum_eq_TSumA a b c d e f h0 h1 h2 h3, KSum_eq_KSumA a b c d e f h0 h1 h2 h3]
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3
  rw [TSumA_eq (kk1 a b c) (kk2 a b c) (kk3 a b c) (kk1 a e f) (kk2 a e f) (kk3 a e f) (kk1 d b f) (kk3 d b f)
      (kk1 d e c) (jj d e c) a b c f (by unfold kk2 kk3; omega) (by unfold kk1 kk3; omega) (by unfold kk1 kk2; omega)
      (by unfold kk1 kk2; omega) (by unfold kk2 kk3; omega) (by unfold kk1 kk3; omega)
      (by unfold kk3 jj; omega)]
  have hexp : kk2 a b c + kk3 a e f + kk1 d e c + kk2 a e f + kk3 d b f + f =
      c + kk1 a e f + 2 * (kk2 a e f + kk3 a e f) := by
    unfold kk1 kk2 kk3; omega
  rw [hexp, pow_add, pow_mul]
  push_cast
  ring

end G2S4a
