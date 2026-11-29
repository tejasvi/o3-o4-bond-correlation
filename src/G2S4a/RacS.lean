/-
G2S4a.RacS (Phase 3 stage C, §2): rising factorials over ℚ and the Pfaff–Saalschütz identity in
polynomial (denominator-free) form
  Σ_k C(n,k) (a)_k (b)_k (c+k)_(n-k) (c-a-b)_(n-k) = (c-a)_n (c-b)_n,
proved by telescoping: P_(n+1)(k) - (c-a+n)(c-b+n) P_n(k) = H_n(k+1) - H_n(k) with
H_n(k) = -C(n,k-1) (a)_k (b)_k (c+k-1)_(n+1-k) (c-a-b)_(n+1-k) (a WZ certificate), then induction on n.
-/
import G2S4a.RecC

noncomputable section

namespace G2S4a

/-! ### Rising factorials -/

/-- the rising factorial (x)_n = x (x+1) ... (x+n-1) -/
def poch (x : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (x + i)

theorem poch_zero (x : ℚ) : poch x 0 = 1 := by
  simp [poch]

theorem poch_succ (x : ℚ) (n : ℕ) : poch x (n + 1) = poch x n * (x + n) := by
  simp only [poch, Finset.prod_range_succ]

theorem poch_one (x : ℚ) : poch x 1 = x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, poch_succ, poch_zero]
  simp

theorem poch_succ' (x : ℚ) (n : ℕ) : poch x (n + 1) = x * poch (x + 1) n := by
  simp only [poch, Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    ring

theorem poch_add (x : ℚ) (m n : ℕ) : poch x (m + n) = poch x m * poch (x + m) n := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [← add_assoc, poch_succ, ih, poch_succ]
    push_cast
    ring

/-! ### Pfaff–Saalschütz -/

/-- the summand -/
def sP (a b c : ℚ) (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) * poch a k * poch b k * poch (c + k) (n - k) * poch (c - a - b) (n - k)

/-- the certificate -/
def sH (a b c : ℚ) (n k : ℕ) : ℚ :=
  if k = 0 then 0 else
    -(n.choose (k - 1) : ℚ) * poch a k * poch b k * poch (c + k - 1) (n + 1 - k) * poch (c - a - b) (n + 1 - k)

theorem sP_step_zero (a b c : ℚ) (n : ℕ) :
    sP a b c (n + 1) 0 - (c - a + n) * (c - b + n) * sP a b c n 0 = sH a b c n (0 + 1) - sH a b c n 0 := by
  have h1 : sH a b c n (0 + 1) = -(a * b * poch c n * poch (c - a - b) n) := by
    simp only [sH, Nat.zero_add, one_ne_zero, if_false, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, poch_one,
      Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel]
    ring
  have h0 : sH a b c n 0 = 0 := by simp [sH]
  rw [h1, h0]
  simp only [sP, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, poch_zero, add_zero, Nat.sub_zero, one_mul]
  rw [poch_succ c n, poch_succ (c - a - b) n]
  ring

theorem sP_step_mid (a b c : ℚ) (j m : ℕ) :
    sP a b c (j + 1 + m + 1) (j + 1) - (c - a + ((j + 1 + m : ℕ) : ℚ)) * (c - b + ((j + 1 + m : ℕ) : ℚ)) *
      sP a b c (j + 1 + m) (j + 1) = sH a b c (j + 1 + m) (j + 1 + 1) - sH a b c (j + 1 + m) (j + 1) := by
  have e1 : j + 1 + m + 1 - (j + 1) = m + 1 := by omega
  have e2 : j + 1 + m - (j + 1) = m := by omega
  have e3 : j + 1 + m + 1 - (j + 1 + 1) = m := by omega
  have e4 : j + 1 + 1 - 1 = j + 1 := by omega
  have e5 : j + 1 - 1 = j := by omega
  have hrel : ((j + 1 + m).choose j : ℚ) * ((m : ℚ) + 1) = ((j + 1 + m).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (j + 1 + m) j
    rw [show j + 1 + m - j = m + 1 by omega] at h
    exact_mod_cast h.symm
  have hpas : ((j + 1 + m + 1).choose (j + 1) : ℚ) =
      ((j + 1 + m).choose (j + 1) : ℚ) + ((j + 1 + m).choose j : ℚ) := by
    rw [Nat.choose_succ_succ', Nat.cast_add, add_comm]
  have r1 : poch (c + ((j + 1 + 1 : ℕ) : ℚ) - 1) m = poch (c + ((j + 1 : ℕ) : ℚ)) m := by
    congr 1
    push_cast
    ring
  have r2 : poch (c + ((j + 1 : ℕ) : ℚ) - 1) (m + 1) = (c + (j : ℚ)) * poch (c + ((j + 1 : ℕ) : ℚ)) m := by
    rw [poch_succ']
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      ring
  simp only [sP, sH, Nat.succ_ne_zero, if_false, e1, e2, e3, e4, e5]
  rw [hpas, r1, r2, poch_succ (c + ((j + 1 : ℕ) : ℚ)) m, poch_succ (c - a - b) m, poch_succ a (j + 1),
    poch_succ b (j + 1)]
  push_cast
  linear_combination (poch a (j + 1) * poch b (j + 1) * poch (c + ((j : ℚ) + 1)) m * poch (c - a - b) m *
    (c - a - b + (m : ℚ))) * hrel

theorem sP_step_last (a b c : ℚ) (n : ℕ) :
    sP a b c (n + 1) (n + 1) - (c - a + n) * (c - b + n) * sP a b c n (n + 1) =
      sH a b c n (n + 1 + 1) - sH a b c n (n + 1) := by
  have hz : (n.choose (n + 1) : ℚ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
  have t1 : sP a b c (n + 1) (n + 1) = poch a (n + 1) * poch b (n + 1) := by
    simp only [sP, Nat.choose_self, Nat.cast_one, Nat.sub_self, poch_zero]
    ring
  have t2 : sP a b c n (n + 1) = 0 := by
    simp only [sP, hz]
    ring
  have t3 : sH a b c n (n + 1 + 1) = 0 := by
    simp only [sH, Nat.succ_ne_zero, if_false, show n + 1 + 1 - 1 = n + 1 by omega, hz]
    ring
  have t4 : sH a b c n (n + 1) = -(poch a (n + 1) * poch b (n + 1)) := by
    simp only [sH, Nat.succ_ne_zero, if_false, show n + 1 - 1 = n by omega, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, poch_zero]
    ring
  rw [t1, t2, t3, t4]
  ring

theorem sP_step (a b c : ℚ) (n k : ℕ) (hk : k ≤ n + 1) :
    sP a b c (n + 1) k - (c - a + n) * (c - b + n) * sP a b c n k = sH a b c n (k + 1) - sH a b c n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact sP_step_zero a b c n
  · rcases (show k ≤ n ∨ k = n + 1 by omega) with hkn | rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
      exact sP_step_mid a b c j m
    · exact sP_step_last a b c n

theorem sP_eq_zero_of_lt (a b c : ℚ) (n : ℕ) : sP a b c n (n + 1) = 0 := by
  have hz : (n.choose (n + 1) : ℚ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
  simp only [sP, hz]
  ring

theorem sH_last (a b c : ℚ) (n : ℕ) : sH a b c n (n + 1 + 1) = 0 := by
  have hz : (n.choose (n + 1) : ℚ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
  simp only [sH, Nat.succ_ne_zero, if_false, show n + 1 + 1 - 1 = n + 1 by omega, hz]
  ring

/-- ★ Pfaff–Saalschütz, polynomial form -/
theorem saalschutz (n : ℕ) (a b c : ℚ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * poch a k * poch b k * poch (c + k) (n - k) * poch (c - a - b) (n - k) =
      poch (c - a) n * poch (c - b) n := by
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), sP a b c n k = poch (c - a) n * poch (c - b) n := by
    intro n
    induction n with
    | zero => simp [sP, poch_zero]
    | succ n ih =>
      have htel : ∑ k ∈ Finset.range (n + 1 + 1),
          (sP a b c (n + 1) k - (c - a + n) * (c - b + n) * sP a b c n k) = 0 := by
        rw [Finset.sum_congr rfl fun k hk => sP_step a b c n k (by have := Finset.mem_range.mp hk; omega),
          Finset.sum_range_sub (sH a b c n) (n + 1 + 1), sH_last]
        simp [sH]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_succ (sP a b c n) (n + 1), sP_eq_zero_of_lt,
        add_zero, ih, sub_eq_zero] at htel
      rw [htel, poch_succ (c - a) n, poch_succ (c - b) n]
      ring
  exact key n

end G2S4a
