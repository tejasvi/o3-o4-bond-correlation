/-
G2S4a.Mid3 (Phase 3 stage D, §3, D5): the middle coefficient in closed form. Dixon's identity in the
symmetric form, Σ_k (-1)^k / ((P±k)!(Q±k)!(R±k)!) = (P+Q+R)!/(P!Q!R!(P+Q)!(Q+R)!(R+P)!), by a WZ pair in R: with
invf(n) = 1/n! on ℤ (0 for n < 0) every shift is invf(n - 1) = n invf(n), so the WZ equation is one polynomial identity
for every k ∈ ℤ, and the telescoping sum over k ∈ [-P, P] has vanishing ends. The middle coefficient iotaMid is
(-1)^g (2P)!(2Q)!(2R)! times the Dixon sum (the constraint of iotaC leaves one index, i3 = P + k), and 0 for odd sums
(the reflection i ↦ k - i of the three indices).
-/
import G2S4a.Tet3a

noncomputable section
open MeasureTheory Filter Topology Set

namespace G2S4a

open G2Kernel

/-! ### 1/n! on ℤ -/

/-- 1/n! on ℤ, 0 for n < 0 -/
def invf (n : ℤ) : ℚ := if 0 ≤ n then 1 / (n.toNat.factorial : ℚ) else 0

theorem invf_neg {n : ℤ} (h : n < 0) : invf n = 0 := by
  unfold invf
  rw [if_neg (not_le.mpr h)]

theorem invf_nat (n : ℕ) : invf (n : ℤ) = 1 / (n.factorial : ℚ) := by
  unfold invf
  rw [if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

theorem invf_zero : invf 0 = 1 := by
  simp [invf]

theorem invf_sub_one (n : ℤ) : invf (n - 1) = (n : ℚ) * invf n := by
  rcases lt_or_ge n 1 with h | h
  · have h0 : n ≤ 0 := by omega
    rcases lt_or_eq_of_le h0 with h' | h'
    · rw [invf_neg (by omega), invf_neg h', mul_zero]
    · subst h'
      rw [invf_neg (by norm_num)]
      simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, invf_nat, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      invf_nat, Nat.factorial_succ]
    push_cast
    field_simp

/-! ### The WZ pair -/

/-- the Dixon summand -/
def dxF (P Q R : ℕ) (k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k * invf (P + k) * invf (P - k) * invf (Q + k) * invf (Q - k) * invf (R + k) * invf (R - k)

/-- its WZ partner -/
def dxH (P Q R : ℕ) (k : ℤ) : ℚ :=
  -((-1 : ℚ) ^ k / 2) * invf (P + k - 1) * invf (P - k) * invf (Q + k - 1) * invf (Q - k) * invf (R + k) *
    invf (R + 1 - k)

theorem dx_wz (P Q R : ℕ) (k : ℤ) :
    ((R : ℚ) + 1) * ((Q : ℚ) + R + 1) * ((P : ℚ) + R + 1) * dxF P Q (R + 1) k - ((P : ℚ) + Q + R + 1) * dxF P Q R k =
      dxH P Q R (k + 1) - dxH P Q R k := by
  unfold dxF dxH
  push_cast
  rw [show (P : ℤ) + (k + 1) - 1 = (P : ℤ) + k by ring, show (P : ℤ) - (k + 1) = (P : ℤ) - k - 1 by ring,
    show (Q : ℤ) + (k + 1) - 1 = (Q : ℤ) + k by ring, show (Q : ℤ) - (k + 1) = (Q : ℤ) - k - 1 by ring,
    show (R : ℤ) + (k + 1) = (R : ℤ) + 1 + k by ring, show (R : ℤ) + 1 - (k + 1) = (R : ℤ) + 1 - k - 1 by ring,
    show (R : ℤ) + k = (R : ℤ) + 1 + k - 1 by ring, show (R : ℤ) - k = (R : ℤ) + 1 - k - 1 by ring]
  simp only [invf_sub_one]
  rw [zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0)]
  push_cast
  ring

/-- a sum over [-P, P] as a sum over range (2P+1) -/
theorem sum_Icc_eq_range (P : ℕ) (g : ℤ → ℚ) :
    ∑ k ∈ Finset.Icc (-(P : ℤ)) P, g k = ∑ i ∈ Finset.range (2 * P + 1), g ((i : ℤ) - P) := by
  refine (Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - P) (fun k : ℤ => (k + P).toNat) ?_ ?_ ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro i _
    simp
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    show ((k + P).toNat : ℤ) - P = k
    omega
  · intro i _
    rfl

theorem dixon_range_succ (P Q R : ℕ) :
    ((R : ℚ) + 1) * ((Q : ℚ) + R + 1) * ((P : ℚ) + R + 1) *
        ∑ i ∈ Finset.range (2 * P + 1), dxF P Q (R + 1) ((i : ℤ) - P) =
      ((P : ℚ) + Q + R + 1) * ∑ i ∈ Finset.range (2 * P + 1), dxF P Q R ((i : ℤ) - P) := by
  rw [← sub_eq_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [dx_wz]
  have ht := Finset.sum_range_sub (fun i : ℕ => dxH P Q R ((i : ℤ) - P)) (2 * P + 1)
  have e : ∀ i : ℕ, ((i + 1 : ℕ) : ℤ) - P = (i : ℤ) - P + 1 := fun i => by push_cast; ring
  simp only [e] at ht
  rw [ht]
  have h1 : dxH P Q R (((2 * P : ℕ) : ℤ) - P + 1) = 0 := by
    unfold dxH
    rw [invf_neg (show (P : ℤ) - (((2 * P : ℕ) : ℤ) - P + 1) < 0 by push_cast; omega)]
    ring
  have h0 : dxH P Q R (((0 : ℕ) : ℤ) - P) = 0 := by
    unfold dxH
    rw [invf_neg (show (P : ℤ) + (((0 : ℕ) : ℤ) - P) - 1 < 0 by push_cast; omega)]
    ring
  rw [h1, h0, sub_zero]

/-- ★ Dixon's identity, symmetric form -/
theorem dixon_sym (P Q R : ℕ) :
    ∑ k ∈ Finset.Icc (-(P : ℤ)) P, (-1 : ℚ) ^ k * invf (P + k) * invf (P - k) * invf (Q + k) * invf (Q - k) *
      invf (R + k) * invf (R - k) =
    ((P + Q + R).factorial : ℚ) /
      ((P.factorial * Q.factorial * R.factorial * (P + Q).factorial * (Q + R).factorial * (R + P).factorial : ℕ) : ℚ) := by
  show ∑ k ∈ Finset.Icc (-(P : ℤ)) P, dxF P Q R k = _
  rw [sum_Icc_eq_range P (dxF P Q R)]
  induction R with
  | zero =>
    rw [Finset.sum_eq_single P]
    · unfold dxF
      simp only [sub_self, add_zero, sub_zero, zpow_zero, one_mul, Nat.cast_zero, invf_nat, invf_zero, zero_add,
        Nat.factorial_zero]
      have hP : (P.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos P).ne'
      have hQ : (Q.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos Q).ne'
      have hPQ : ((P + Q).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      push_cast
      field_simp
    · intro i hi hiP
      unfold dxF
      rcases lt_or_gt_of_ne hiP with h | h
      · rw [invf_neg (show ((0 : ℕ) : ℤ) + ((i : ℤ) - P) < 0 by push_cast; omega)]
        ring
      · rw [invf_neg (show ((0 : ℕ) : ℤ) - ((i : ℤ) - P) < 0 by push_cast; omega)]
        ring
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  | succ R ih =>
    have hs := dixon_range_succ P Q R
    rw [ih] at hs
    have hα : ((R : ℚ) + 1) * ((Q : ℚ) + R + 1) * ((P : ℚ) + R + 1) ≠ 0 := by positivity
    have e : ∑ i ∈ Finset.range (2 * P + 1), dxF P Q (R + 1) ((i : ℤ) - P) =
        ((P : ℚ) + Q + R + 1) * (((P + Q + R).factorial : ℚ) /
          ((P.factorial * Q.factorial * R.factorial * (P + Q).factorial * (Q + R).factorial * (R + P).factorial : ℕ) : ℚ)) /
          (((R : ℚ) + 1) * ((Q : ℚ) + R + 1) * ((P : ℚ) + R + 1)) := by
      rw [eq_div_iff hα, ← hs]
      ring
    rw [e, show P + Q + (R + 1) = P + Q + R + 1 by ring, show Q + (R + 1) = Q + R + 1 by ring,
      show R + 1 + P = R + P + 1 by ring, Nat.factorial_succ (P + Q + R), Nat.factorial_succ R,
      Nat.factorial_succ (Q + R), Nat.factorial_succ (R + P)]
    have h1 : (P.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : (Q.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h3 : (R.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h4 : ((P + Q).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h5 : ((Q + R).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h6 : ((R + P).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    push_cast
    field_simp
    ring

/-! ### The middle coefficient -/

theorem choose_two_eq_invf (X : ℕ) (k : ℤ) (h1 : 0 ≤ (X : ℤ) + k) (h2 : 0 ≤ (X : ℤ) - k) :
    (((2 * X).choose ((X : ℤ) + k).toNat : ℕ) : ℚ) = ((2 * X).factorial : ℚ) * invf (X + k) * invf (X - k) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = X + k := ⟨((X : ℤ) + k).toNat, by omega⟩
  have hi2 : i ≤ 2 * X := by omega
  have e1 : ((X : ℤ) + k).toNat = i := by omega
  have e2 : (X : ℤ) - k = ((2 * X - i : ℕ) : ℤ) := by omega
  rw [e1, ← hi, e2, invf_nat, invf_nat]
  have hc := Nat.choose_mul_factorial_mul_factorial hi2
  have hf1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf2 : ((2 * X - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [← hc]
  push_cast
  field_simp

/-- for one value of the third index, the iotaC constraint fixes the other two -/
theorem iota_mid_slice (P Q R i3 : ℕ) (hi3 : i3 ≤ 2 * P) :
    ∑ i1 ∈ Finset.range (2 * Q + 1), ∑ i2 ∈ Finset.range (2 * R + 1),
      (((if (i3 + (2 * R - i2), 2 * P - i3 + i1, 2 * Q - i1 + i2) = (R + P, P + Q, Q + R) then
        ((-1) ^ (i1 + i2 + i3) * (((2 * Q).choose i1 * (2 * R).choose i2 * (2 * P).choose i3 : ℕ) : ℤ)) else 0 : ℤ)) : ℚ) =
    (-1) ^ (P + Q + R) * (((2 * P).factorial * (2 * Q).factorial * (2 * R).factorial : ℕ) : ℚ) *
      ((-1 : ℚ) ^ ((i3 : ℤ) - P) * invf (P + ((i3 : ℤ) - P)) * invf (P - ((i3 : ℤ) - P)) *
        invf (Q + ((i3 : ℤ) - P)) * invf (Q - ((i3 : ℤ) - P)) * invf (R + ((i3 : ℤ) - P)) * invf (R - ((i3 : ℤ) - P))) := by
  set k : ℤ := (i3 : ℤ) - P with hk
  have hc : ∀ i1 i2 : ℕ, i1 < 2 * Q + 1 → i2 < 2 * R + 1 →
      ((i3 + (2 * R - i2), 2 * P - i3 + i1, 2 * Q - i1 + i2) = (R + P, P + Q, Q + R) ↔
        ((i1 : ℤ) = Q + k ∧ (i2 : ℤ) = R + k)) := by
    intro i1 i2 h1 h2
    simp only [Prod.mk.injEq]
    omega
  by_cases hin : 0 ≤ (Q : ℤ) + k ∧ 0 ≤ (Q : ℤ) - k ∧ 0 ≤ (R : ℤ) + k ∧ 0 ≤ (R : ℤ) - k
  · obtain ⟨hq1, hq2, hr1, hr2⟩ := hin
    have ha : ((Q : ℤ) + k).toNat < 2 * Q + 1 := by omega
    have hb : ((R : ℤ) + k).toNat < 2 * R + 1 := by omega
    rw [Finset.sum_eq_single ((Q : ℤ) + k).toNat]
    · rw [Finset.sum_eq_single ((R : ℤ) + k).toNat]
      · rw [if_pos ((hc _ _ ha hb).mpr ⟨by omega, by omega⟩)]
        have hp1 : 0 ≤ (P : ℤ) + k := by omega
        have hp2 : 0 ≤ (P : ℤ) - k := by omega
        have e3 : i3 = ((P : ℤ) + k).toNat := by omega
        push_cast
        rw [choose_two_eq_invf Q k hq1 hq2, choose_two_eq_invf R k hr1 hr2]
        conv_lhs => rw [e3]
        rw [choose_two_eq_invf P k hp1 hp2]
        have hs : ((-1 : ℚ) ^ (((Q : ℤ) + k).toNat + ((R : ℤ) + k).toNat + ((P : ℤ) + k).toNat)) =
            (-1) ^ (P + Q + R) * (-1 : ℚ) ^ k := by
          rw [← zpow_natCast]
          have : ((((Q : ℤ) + k).toNat + ((R : ℤ) + k).toNat + ((P : ℤ) + k).toNat : ℕ) : ℤ) =
              ((P + Q + R : ℕ) : ℤ) + k + 2 * k := by push_cast; omega
          rw [this, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_mul]
          norm_num
        rw [hs]
        ring
      · intro i2 hi2 hne
        rw [if_neg (fun h => hne (by have := (hc _ _ ha (Finset.mem_range.mp hi2)).mp h; omega)), Int.cast_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr hb) h
    · intro i1 hi1 hne
      refine Finset.sum_eq_zero fun i2 hi2 => ?_
      rw [if_neg (fun h => hne (by have := (hc _ _ (Finset.mem_range.mp hi1) (Finset.mem_range.mp hi2)).mp h; omega)),
        Int.cast_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr ha) h
  · have hz : ∀ i1 ∈ Finset.range (2 * Q + 1), ∀ i2 ∈ Finset.range (2 * R + 1),
        ¬ ((i3 + (2 * R - i2), 2 * P - i3 + i1, 2 * Q - i1 + i2) = (R + P, P + Q, Q + R)) := by
      intro i1 hi1 i2 hi2 h
      have := (hc _ _ (Finset.mem_range.mp hi1) (Finset.mem_range.mp hi2)).mp h
      have h1 := Finset.mem_range.mp hi1
      have h2 := Finset.mem_range.mp hi2
      exact hin ⟨by omega, by omega, by omega, by omega⟩
    rw [Finset.sum_eq_zero fun i1 hi1 => Finset.sum_eq_zero fun i2 hi2 => by rw [if_neg (hz i1 hi1 i2 hi2), Int.cast_zero]]
    have hneg : (Q : ℤ) + k < 0 ∨ (Q : ℤ) - k < 0 ∨ (R : ℤ) + k < 0 ∨ (R : ℤ) - k < 0 := by
      by_contra hc'
      push_neg at hc'
      exact hin ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2⟩
    rcases hneg with h | h | h | h
    · rw [invf_neg h]; ring
    · rw [invf_neg h]; ring
    · rw [invf_neg h]; ring
    · rw [invf_neg h]; ring

/-- the middle coefficient as a Dixon sum -/
theorem iotaMid_PQR (P Q R : ℕ) :
    (iotaMid (R + P) (P + Q) (Q + R) : ℚ) =
      (-1) ^ (P + Q + R) * (((2 * P).factorial * (2 * Q).factorial * (2 * R).factorial : ℕ) : ℚ) *
        ∑ k ∈ Finset.Icc (-(P : ℤ)) P, (-1 : ℚ) ^ k * invf (P + k) * invf (P - k) * invf (Q + k) * invf (Q - k) *
          invf (R + k) * invf (R - k) := by
  have htri : G2Num.SixJ.triad (2 * (R + P)) (2 * (P + Q)) (2 * (Q + R)) :=
    ⟨by omega, by omega, by omega, by omega⟩
  have k1 : (2 * (P + Q) + 2 * (Q + R) - 2 * (R + P)) / 2 = 2 * Q := by omega
  have k2 : (2 * (R + P) + 2 * (Q + R) - 2 * (P + Q)) / 2 = 2 * R := by omega
  have k3 : (2 * (R + P) + 2 * (P + Q) - 2 * (Q + R)) / 2 = 2 * P := by omega
  unfold iotaMid iotaC
  rw [if_pos htri, k1, k2, k3]
  simp only [Int.cast_sum]
  rw [sum_Icc_eq_range, Finset.mul_sum]
  conv_lhs => arg 2; ext i1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i3 hi3 => ?_
  exact iota_mid_slice P Q R i3 (by have := Finset.mem_range.mp hi3; omega)
/-- ★ the middle coefficient in closed form (even sums) -/
theorem iotaMid_even (j1 j2 j3 g : ℕ) (hg : j1 + j2 + j3 = 2 * g) (h1 : j1 ≤ g) (h2 : j2 ≤ g) (h3 : j3 ≤ g) :
    (iotaMid j1 j2 j3 : ℚ) = (-1) ^ g * (((2 * (g - j1)).factorial * (2 * (g - j2)).factorial *
      (2 * (g - j3)).factorial * g.factorial : ℕ) : ℚ) / (((g - j1).factorial * (g - j2).factorial *
      (g - j3).factorial * j1.factorial * j2.factorial * j3.factorial : ℕ) : ℚ) := by
  obtain ⟨P, hP⟩ : ∃ P, P = g - j3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g - j1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g - j2 := ⟨_, rfl⟩
  have e1 : j1 = R + P := by omega
  have e2 : j2 = P + Q := by omega
  have e3 : j3 = Q + R := by omega
  have eg : g = P + Q + R := by omega
  rw [← hP, ← hQ, ← hR]
  subst e1 e2 e3 eg
  rw [iotaMid_PQR, dixon_sym]
  have f1 : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by exact_mod_cast (Nat.factorial_pos n).ne'
  have := f1 P; have := f1 Q; have := f1 R; have := f1 (P + Q); have := f1 (Q + R); have := f1 (R + P)
  push_cast
  field_simp

theorem sum_range_reflect' (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), f (n - j) = ∑ j ∈ Finset.range (n + 1), f j := by
  rw [← Finset.sum_range_reflect f (n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n + 1 - 1 - j = n - j by omega]

/-- ★ the middle coefficient vanishes for odd sums -/
theorem iotaMid_odd (j1 j2 j3 : ℕ) (h : (j1 + j2 + j3) % 2 = 1) : iotaMid j1 j2 j3 = 0 := by
  unfold iotaMid iotaC
  split_ifs with htri
  · obtain ⟨_, t1, t2, t3⟩ := htri
    have k1 : (2 * j2 + 2 * j3 - 2 * j1) / 2 = j2 + j3 - j1 := by omega
    have k2 : (2 * j1 + 2 * j3 - 2 * j2) / 2 = j1 + j3 - j2 := by omega
    have k3 : (2 * j1 + 2 * j2 - 2 * j3) / 2 = j1 + j2 - j3 := by omega
    rw [k1, k2, k3]
    set a := j2 + j3 - j1 with ha
    set b := j1 + j3 - j2 with hb
    set c := j1 + j2 - j3 with hc
    set F : ℕ → ℕ → ℕ → ℤ := fun i1 i2 i3 =>
      if (i3 + (b - i2), c - i3 + i1, a - i1 + i2) = (j1, j2, j3) then
        ((-1) ^ (i1 + i2 + i3) * ((a.choose i1 * b.choose i2 * c.choose i3 : ℕ) : ℤ)) else 0 with hF
    have hrefl : ∀ i1 ∈ Finset.range (a + 1), ∀ i2 ∈ Finset.range (b + 1), ∀ i3 ∈ Finset.range (c + 1),
        F (a - i1) (b - i2) (c - i3) = -F i1 i2 i3 := by
      intro i1 hi1 i2 hi2 i3 hi3
      have h1 := Finset.mem_range.mp hi1
      have h2 := Finset.mem_range.mp hi2
      have h3 := Finset.mem_range.mp hi3
      simp only [hF]
      have hcond : ((c - i3 + (b - (b - i2)), c - (c - i3) + (a - i1), a - (a - i1) + (b - i2)) = (j1, j2, j3)) ↔
          ((i3 + (b - i2), c - i3 + i1, a - i1 + i2) = (j1, j2, j3)) := by
        simp only [Prod.mk.injEq]
        omega
      by_cases hc' : (i3 + (b - i2), c - i3 + i1, a - i1 + i2) = (j1, j2, j3)
      · rw [if_pos (hcond.mpr hc'), if_pos hc', Nat.choose_symm (by omega), Nat.choose_symm (by omega),
          Nat.choose_symm (by omega)]
        have hpar : ((-1 : ℤ) ^ (a - i1 + (b - i2) + (c - i3))) = -(-1) ^ (i1 + i2 + i3) := by
          obtain ⟨m, hm⟩ : ∃ m, a + b + c = 2 * m + 1 := ⟨(a + b + c) / 2, by omega⟩
          rcases Nat.even_or_odd (i1 + i2 + i3) with hse | hso
          · have hto : Odd (a - i1 + (b - i2) + (c - i3)) := by
              obtain ⟨r, hr⟩ := hse
              exact ⟨m - r, by omega⟩
            rw [hto.neg_one_pow, hse.neg_one_pow]
          · have hte : Even (a - i1 + (b - i2) + (c - i3)) := by
              obtain ⟨r, hr⟩ := hso
              exact ⟨m - r, by omega⟩
            rw [hte.neg_one_pow, hso.neg_one_pow, neg_neg]
        rw [hpar]
        ring
      · rw [if_neg (fun h' => hc' (hcond.mp h')), if_neg hc', neg_zero]
    have hG : ∀ i1 ∈ Finset.range (a + 1),
        (∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1), F (a - i1) i2 i3) =
          -∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1), F i1 i2 i3 := by
      intro i1 hi1
      rw [← sum_range_reflect' (fun i2 => ∑ i3 ∈ Finset.range (c + 1), F (a - i1) i2 i3) b,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i2 hi2 => ?_
      show ∑ i3 ∈ Finset.range (c + 1), F (a - i1) (b - i2) i3 = _
      rw [← sum_range_reflect' (fun i3 => F (a - i1) (b - i2) i3) c, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i3 hi3 => ?_
      show F (a - i1) (b - i2) (c - i3) = _
      exact hrefl i1 hi1 i2 hi2 i3 hi3
    have hS : (∑ i1 ∈ Finset.range (a + 1), ∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1), F i1 i2 i3) =
        -∑ i1 ∈ Finset.range (a + 1), ∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1), F i1 i2 i3 := by
      conv_lhs => rw [← sum_range_reflect' (fun i1 => ∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1),
        F i1 i2 i3) a]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i1 hi1 => ?_
      show (∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1), F (a - i1) i2 i3) = _
      exact hG i1 hi1
    show (∑ i1 ∈ Finset.range (a + 1), ∑ i2 ∈ Finset.range (b + 1), ∑ i3 ∈ Finset.range (c + 1), F i1 i2 i3) = 0
    linarith
  · rfl

end G2S4a
