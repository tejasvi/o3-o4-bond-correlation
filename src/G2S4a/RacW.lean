/-
G2S4a.RacW (Phase 3 stage C, §1 (C)): the two Pfaff–Saalschütz instances of the Whipple step, in
factorial form. stepA expands (M+B+k)!/((J+1-k)!(M+k)!) (Saalschütz with n = k, a = -B, b = M+J+2, c = M+1); stepB sums
the inner series after the interchange (Saalschütz with n = N, a = -D, b = -Cc+D-Bq-1, c = -Cc).
-/
import G2S4a.RacS

noncomputable section

namespace G2S4a

/-! ### Rising factorials at integers -/

theorem poch_nat_succ (N k : ℕ) : poch ((N : ℚ) + 1) k = ((N + k).factorial : ℚ) / (N.factorial : ℚ) := by
  have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  induction k with
  | zero => rw [poch_zero, Nat.add_zero, div_self hN]
  | succ k ih =>
    rw [poch_succ, ih, show N + (k + 1) = N + k + 1 by omega, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem poch_neg_nat (N k : ℕ) (hk : k ≤ N) :
    poch (-(N : ℚ)) k = (-1) ^ k * (N.factorial : ℚ) / ((N - k).factorial : ℚ) := by
  induction k with
  | zero =>
    have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
    rw [poch_zero, pow_zero, one_mul, Nat.sub_zero, div_self hN]
  | succ k ih =>
    have hk' : k ≤ N := by omega
    rw [poch_succ, ih hk']
    have e : N - k = (N - (k + 1)) + 1 := by omega
    have h1 : ((N - (k + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : ((N - (k + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h3 : ((N - (k + 1) : ℕ) : ℚ) = (N : ℚ) - k - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e, Nat.factorial_succ]
    push_cast
    rw [h3] at h2 ⊢
    field_simp
    ring

theorem poch_neg_nat_eq_zero (N k : ℕ) (hk : N < k) : poch (-(N : ℚ)) k = 0 := by
  unfold poch
  exact Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr hk) (by ring)

/-! ### Step A: the k-expansion -/

theorem stepA (M B J k : ℕ) (hk : k ≤ J + 1) :
    (-1) ^ k * (((M + B + k).factorial : ℚ) / (((J + 1 - k).factorial : ℚ) * ((M + k).factorial : ℚ))) =
      ((M + B).factorial : ℚ) / ((J + 1).factorial : ℚ) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * poch (-(B : ℚ)) j * poch ((M : ℚ) + J + 2) j *
          poch ((B : ℚ) - J - 1) (k - j) / ((M + j).factorial : ℚ) := by
  have hS := saalschutz k (-(B : ℚ)) ((M : ℚ) + J + 2) ((M : ℚ) + 1)
  rw [show (M : ℚ) + 1 - -(B : ℚ) - ((M : ℚ) + J + 2) = (B : ℚ) - J - 1 by ring,
    show (M : ℚ) + 1 - -(B : ℚ) = ((M + B : ℕ) : ℚ) + 1 by push_cast; ring,
    show (M : ℚ) + 1 - ((M : ℚ) + J + 2) = -((J + 1 : ℕ) : ℚ) by push_cast; ring,
    poch_nat_succ, poch_neg_nat (J + 1) k hk] at hS
  obtain ⟨S, hSdef⟩ : ∃ S : ℚ, S = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * poch (-(B : ℚ)) j *
      poch ((M : ℚ) + J + 2) j * poch ((B : ℚ) - J - 1) (k - j) / ((M + j).factorial : ℚ) := ⟨_, rfl⟩
  have hsum : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * poch (-(B : ℚ)) j * poch ((M : ℚ) + J + 2) j *
      poch ((M : ℚ) + 1 + (j : ℚ)) (k - j) * poch ((B : ℚ) - J - 1) (k - j) = ((M + k).factorial : ℚ) * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show (M : ℚ) + 1 + (j : ℚ) = ((M + j : ℕ) : ℚ) + 1 by push_cast; ring, poch_nat_succ,
      show M + j + (k - j) = M + k by omega]
    ring
  rw [hsum] at hS
  rw [← hSdef]
  have h1 : ((M + k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((M + B).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : ((J + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : ((J + 1 - k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hS2 : S = ((M + B + k).factorial : ℚ) / ((M + B).factorial : ℚ) *
      ((-1) ^ k * ((J + 1).factorial : ℚ) / ((J + 1 - k).factorial : ℚ)) / ((M + k).factorial : ℚ) :=
    eq_div_of_mul_eq h1 (by rw [mul_comm]; exact hS)
  rw [hS2]
  field_simp

/-! ### Step B: the inner series after the interchange -/

theorem stepB (N D Cc Bq E : ℕ) (h1 : N + D ≤ Cc) (h2 : Bq = E + D) :
    ∑ m ∈ Finset.range (N + 1), (if m ≤ D then (N.choose m : ℚ) * ((Cc - m).factorial : ℚ) *
      ((Bq + N - m).factorial : ℚ) / ((D - m).factorial : ℚ) * poch (-(Cc : ℚ) + D - Bq - 1) m else 0) =
      ((Cc - N).factorial : ℚ) * (Bq.factorial : ℚ) * ((Cc - D).factorial : ℚ) * ((E + N).factorial : ℚ) /
        ((D.factorial : ℚ) * ((Cc - D - N).factorial : ℚ) * (E.factorial : ℚ)) := by
  have hS := saalschutz N (-(D : ℚ)) (-(Cc : ℚ) + D - Bq - 1) (-(Cc : ℚ))
  rw [show -(Cc : ℚ) - -(D : ℚ) - (-(Cc : ℚ) + D - Bq - 1) = ((Bq : ℕ) : ℚ) + 1 by ring,
    show -(Cc : ℚ) - -(D : ℚ) = -((Cc - D : ℕ) : ℚ) by rw [Nat.cast_sub (by omega)]; ring,
    show -(Cc : ℚ) - (-(Cc : ℚ) + D - Bq - 1) = ((E : ℕ) : ℚ) + 1 by rw [h2]; push_cast; ring,
    poch_neg_nat (Cc - D) N (by omega), poch_nat_succ E N] at hS
  obtain ⟨T, hTdef⟩ : ∃ T : ℚ, T = ∑ m ∈ Finset.range (N + 1), (if m ≤ D then (N.choose m : ℚ) *
      ((Cc - m).factorial : ℚ) * ((Bq + N - m).factorial : ℚ) / ((D - m).factorial : ℚ) *
        poch (-(Cc : ℚ) + D - Bq - 1) m else 0) := ⟨_, rfl⟩
  have hD : (D.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hCN : ((Cc - N).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hBq : (Bq.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hsum : ∑ m ∈ Finset.range (N + 1), (N.choose m : ℚ) * poch (-(D : ℚ)) m * poch (-(Cc : ℚ) + D - Bq - 1) m *
      poch (-(Cc : ℚ) + (m : ℚ)) (N - m) * poch (((Bq : ℕ) : ℚ) + 1) (N - m) =
      (-1) ^ N * (D.factorial : ℚ) / (((Cc - N).factorial : ℚ) * (Bq.factorial : ℚ)) * T := by
    rw [hTdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hmD : m ≤ D
    · rw [if_pos hmD, poch_neg_nat D m hmD,
        show -(Cc : ℚ) + (m : ℚ) = -((Cc - m : ℕ) : ℚ) by rw [Nat.cast_sub (by omega)]; ring,
        poch_neg_nat (Cc - m) (N - m) (by omega), poch_nat_succ Bq (N - m),
        show Cc - m - (N - m) = Cc - N by omega, show Bq + (N - m) = Bq + N - m by omega]
      have hsign : ((-1 : ℚ) ^ m) * (-1) ^ (N - m) = (-1) ^ N := by
        rw [← pow_add, show m + (N - m) = N by omega]
      linear_combination (N.choose m : ℚ) * ((D.factorial : ℚ) / ((D - m).factorial : ℚ)) *
        poch (-(Cc : ℚ) + D - Bq - 1) m * (((Cc - m).factorial : ℚ) / ((Cc - N).factorial : ℚ)) *
        (((Bq + N - m).factorial : ℚ) / (Bq.factorial : ℚ)) * hsign
    · rw [if_neg hmD, poch_neg_nat_eq_zero D m (by omega)]
      ring
  rw [hsum] at hS
  rw [← hTdef]
  have hCD : ((Cc - D - N).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hE : (E.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hsgn : ((-1 : ℚ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpre : (-1) ^ N * (D.factorial : ℚ) / (((Cc - N).factorial : ℚ) * (Bq.factorial : ℚ)) ≠ 0 := by positivity
  have hT2 : T = (-1) ^ N * ((Cc - D).factorial : ℚ) / ((Cc - D - N).factorial : ℚ) *
      (((E + N).factorial : ℚ) / (E.factorial : ℚ)) /
        ((-1) ^ N * (D.factorial : ℚ) / (((Cc - N).factorial : ℚ) * (Bq.factorial : ℚ))) :=
    eq_div_of_mul_eq hpre (by rw [mul_comm]; exact hS)
  rw [hT2]
  field_simp

end G2S4a
