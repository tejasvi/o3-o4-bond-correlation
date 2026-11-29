/-
G2S4a.RacW2 (Phase 3 stage C, §1 (C)): the Whipple step in the twelve strand numbers. With the six
consistency relations (each edge label read at its two vertices) and J2 the largest vertex sum, the single sum KSumA
(the output of (B)) equals A1!A2!A3!B1!B3!C2!/((J3+1)!(J2+1)!) times the Racah sum written from z = J2 (RFA).
Proof: stepA expands each term (Saalschütz), Finset.sum_range_diag_flip interchanges, stepB sums the inner series
(Saalschütz), and the rising factorials of -B3 and J2+2 become factorials.
-/
import G2S4a.RacW

noncomputable section

namespace G2S4a

/-- KSum in strand numbers: c = A1 + A2, K0 = A2 + B1 -/
def KSumA (A1 A2 A3 B1 B3 D1 J3 : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (A2 + 1), if B3 ≤ A3 + k ∧ k ≤ D1 then
    (-1) ^ k * (A2.choose k : ℚ) * ((A1 + A2 - k).choose (D1 - k) : ℚ) * ((A3 + k).factorial : ℚ) *
      ((A2 + B1 - k).factorial : ℚ) / (((J3 + 1 - k).factorial : ℚ) * ((A3 + k - B3).factorial : ℚ)) else 0

/-- the Racah sum from z = J2, in strand numbers (z = J2 + j) -/
def RFA (A2 A3 B3 D1 D2 D3 J2 : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (A2 + 1), if j ≤ B3 ∧ j ≤ D1 then
    (-1) ^ j * ((J2 + 1 + j).factorial : ℚ) / ((j.factorial : ℚ) * ((D3 - B3 + j).factorial : ℚ) *
      ((D2 - A2 + j).factorial : ℚ) * ((A3 - B3 + j).factorial : ℚ) * ((B3 - j).factorial : ℚ) *
      ((D1 - j).factorial : ℚ) * ((A2 - j).factorial : ℚ)) else 0

/-- the Whipple double sum -/
def gW (A1 A2 A3 B1 B3 D1 J2 J3 : ℕ) (j m : ℕ) : ℚ :=
  if j + m ≤ D1 then (A2.choose (j + m) : ℚ) * ((A1 + A2 - (j + m)).choose (D1 - (j + m)) : ℚ) *
    ((A2 + B1 - (j + m)).factorial : ℚ) * ((j + m).choose j : ℚ) * poch (-(B3 : ℚ)) j * poch ((J2 : ℚ) + 2) j *
      poch ((B3 : ℚ) - J3 - 1) m / ((A3 - B3 + j).factorial : ℚ) else 0

section Abstract

variable {A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 : ℕ}

theorem KSumA_term (ra : A2 + A3 = B2 + B3) (rb : A1 + A3 = C1 + C3) (rc : A1 + A2 = D1 + D2)
    (rd : C2 + C3 = D2 + D3) (re : B1 + B3 = D1 + D3) (rf : B1 + B2 = C1 + C2)
    (h0 : A1 + A2 + A3 ≤ C1 + C2 + C3) (h1 : B1 + B2 + B3 ≤ C1 + C2 + C3) (h3 : D1 + D2 + D3 ≤ C1 + C2 + C3)
    (k : ℕ) (hk : k ≤ A2) :
    (if B3 ≤ A3 + k ∧ k ≤ D1 then
      (-1) ^ k * (A2.choose k : ℚ) * ((A1 + A2 - k).choose (D1 - k) : ℚ) * ((A3 + k).factorial : ℚ) *
        ((A2 + B1 - k).factorial : ℚ) / (((D1 + D2 + D3 + 1 - k).factorial : ℚ) * ((A3 + k - B3).factorial : ℚ))
      else 0) =
      (A3.factorial : ℚ) / ((D1 + D2 + D3 + 1).factorial : ℚ) *
        ∑ j ∈ Finset.range (k + 1), gW A1 A2 A3 B1 B3 D1 (C1 + C2 + C3) (D1 + D2 + D3) j (k - j) := by
  by_cases hkD : k ≤ D1
  · rw [if_pos ⟨by omega, hkD⟩]
    have hA := stepA (A3 - B3) B3 (D1 + D2 + D3) k (by omega)
    rw [show A3 - B3 + B3 + k = A3 + k by omega, show A3 - B3 + B3 = A3 by omega,
      show A3 - B3 + k = A3 + k - B3 by omega,
      show ((A3 - B3 : ℕ) : ℚ) + ((D1 + D2 + D3 : ℕ) : ℚ) + 2 = ((C1 + C2 + C3 : ℕ) : ℚ) + 2 by
        rw [← Nat.cast_add, show A3 - B3 + (D1 + D2 + D3) = C1 + C2 + C3 by omega]] at hA
    have hsum : ∑ j ∈ Finset.range (k + 1), gW A1 A2 A3 B1 B3 D1 (C1 + C2 + C3) (D1 + D2 + D3) j (k - j) =
        (A2.choose k : ℚ) * ((A1 + A2 - k).choose (D1 - k) : ℚ) * ((A2 + B1 - k).factorial : ℚ) *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * poch (-(B3 : ℚ)) j * poch (((C1 + C2 + C3 : ℕ) : ℚ) + 2) j *
            poch ((B3 : ℚ) - ((D1 + D2 + D3 : ℕ) : ℚ) - 1) (k - j) / ((A3 - B3 + j).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : j + (k - j) = k := by omega
      simp only [gW, e, if_pos hkD]
      push_cast
      ring
    rw [hsum]
    calc (-1) ^ k * (A2.choose k : ℚ) * ((A1 + A2 - k).choose (D1 - k) : ℚ) * ((A3 + k).factorial : ℚ) *
          ((A2 + B1 - k).factorial : ℚ) / (((D1 + D2 + D3 + 1 - k).factorial : ℚ) * ((A3 + k - B3).factorial : ℚ))
        = (A2.choose k : ℚ) * ((A1 + A2 - k).choose (D1 - k) : ℚ) * ((A2 + B1 - k).factorial : ℚ) *
          ((-1) ^ k * (((A3 + k).factorial : ℚ) / (((D1 + D2 + D3 + 1 - k).factorial : ℚ) *
            ((A3 + k - B3).factorial : ℚ)))) := by ring
      _ = _ := by
        rw [hA]
        push_cast
        ring
  · rw [if_neg (fun h => hkD h.2)]
    symm
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [gW, show j + (k - j) = k by omega, if_neg hkD]

theorem KSumA_double (ra : A2 + A3 = B2 + B3) (rb : A1 + A3 = C1 + C3) (rc : A1 + A2 = D1 + D2)
    (rd : C2 + C3 = D2 + D3) (re : B1 + B3 = D1 + D3) (rf : B1 + B2 = C1 + C2)
    (h0 : A1 + A2 + A3 ≤ C1 + C2 + C3) (h1 : B1 + B2 + B3 ≤ C1 + C2 + C3) (h3 : D1 + D2 + D3 ≤ C1 + C2 + C3) :
    KSumA A1 A2 A3 B1 B3 D1 (D1 + D2 + D3) = (A3.factorial : ℚ) / ((D1 + D2 + D3 + 1).factorial : ℚ) *
      ∑ j ∈ Finset.range (A2 + 1), ∑ m ∈ Finset.range (A2 + 1 - j),
        gW A1 A2 A3 B1 B3 D1 (C1 + C2 + C3) (D1 + D2 + D3) j m := by
  unfold KSumA
  rw [Finset.sum_congr rfl fun k hk => KSumA_term ra rb rc rd re rf h0 h1 h3 k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ← Finset.mul_sum,
    Finset.sum_range_diag_flip (A2 + 1) (gW A1 A2 A3 B1 B3 D1 (C1 + C2 + C3) (D1 + D2 + D3))]

theorem gW_inner (ra : A2 + A3 = B2 + B3) (rb : A1 + A3 = C1 + C3) (rc : A1 + A2 = D1 + D2)
    (rd : C2 + C3 = D2 + D3) (re : B1 + B3 = D1 + D3) (rf : B1 + B2 = C1 + C2)
    (h0 : A1 + A2 + A3 ≤ C1 + C2 + C3) (h1 : B1 + B2 + B3 ≤ C1 + C2 + C3) (h3 : D1 + D2 + D3 ≤ C1 + C2 + C3)
    (j : ℕ) (hj : j ≤ A2) :
    ∑ m ∈ Finset.range (A2 + 1 - j), gW A1 A2 A3 B1 B3 D1 (C1 + C2 + C3) (D1 + D2 + D3) j m =
      if j ≤ D1 then (A2.choose j : ℚ) * poch (-(B3 : ℚ)) j * poch (((C1 + C2 + C3 : ℕ) : ℚ) + 2) j /
        ((A3 - B3 + j).factorial : ℚ) * ((A1.factorial : ℚ) * (B1.factorial : ℚ) * (C2.factorial : ℚ)) /
          (((D1 - j).factorial : ℚ) * ((D2 - A2 + j).factorial : ℚ) * ((D3 - B3 + j).factorial : ℚ))
      else 0 := by
  by_cases hjD : j ≤ D1
  · rw [if_pos hjD]
    have hB := stepB (A2 - j) (D1 - j) (A1 + A2 - j) B1 (D3 - B3 + j) (by omega) (by omega)
    have hβ : -((A1 + A2 - j : ℕ) : ℚ) + ((D1 - j : ℕ) : ℚ) - (B1 : ℚ) - 1 =
        (B3 : ℚ) - ((D1 + D2 + D3 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      have rc' : (A1 : ℚ) + A2 = D1 + D2 := by exact_mod_cast rc
      have re' : (B1 : ℚ) + B3 = D1 + D3 := by exact_mod_cast re
      linarith
    rw [hβ, show A2 - j + 1 = A2 + 1 - j by omega, show A1 + A2 - j - (A2 - j) = A1 by omega,
      show A1 + A2 - j - (D1 - j) = D2 by omega, show D3 - B3 + j + (A2 - j) = C2 by omega,
      show D2 - (A2 - j) = D2 - A2 + j by omega] at hB
    have hD2 : (D2.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hsum : ∑ m ∈ Finset.range (A2 + 1 - j), gW A1 A2 A3 B1 B3 D1 (C1 + C2 + C3) (D1 + D2 + D3) j m =
        (A2.choose j : ℚ) * poch (-(B3 : ℚ)) j * poch (((C1 + C2 + C3 : ℕ) : ℚ) + 2) j /
          ((A3 - B3 + j).factorial : ℚ) / (D2.factorial : ℚ) *
        ∑ m ∈ Finset.range (A2 + 1 - j), (if m ≤ D1 - j then ((A2 - j).choose m : ℚ) *
          ((A1 + A2 - j - m).factorial : ℚ) * ((B1 + (A2 - j) - m).factorial : ℚ) / ((D1 - j - m).factorial : ℚ) *
            poch ((B3 : ℚ) - ((D1 + D2 + D3 : ℕ) : ℚ) - 1) m else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmA : m ≤ A2 - j := by have := Finset.mem_range.mp hm; omega
      by_cases hmD : m ≤ D1 - j
      · have hjm : j + m ≤ D1 := by omega
        rw [if_pos hmD]
        simp only [gW, if_pos hjm]
        have hcm : ((A2.choose (j + m) : ℕ) : ℚ) * (((j + m).choose j : ℕ) : ℚ) =
            ((A2.choose j : ℕ) : ℚ) * (((A2 - j).choose m : ℕ) : ℚ) := by
          have := Nat.choose_mul (n := A2) (k := j + m) (s := j) (by omega)
          rw [show j + m - j = m by omega] at this
          exact_mod_cast this
        have hcc : (((A1 + A2 - (j + m)).choose (D1 - (j + m)) : ℕ) : ℚ) =
            ((A1 + A2 - j - m).factorial : ℚ) / (((D1 - j - m).factorial : ℚ) * (D2.factorial : ℚ)) := by
          rw [Nat.cast_choose ℚ (show D1 - (j + m) ≤ A1 + A2 - (j + m) by omega),
            show A1 + A2 - (j + m) - (D1 - (j + m)) = D2 by omega, show A1 + A2 - (j + m) = A1 + A2 - j - m by omega,
            show D1 - (j + m) = D1 - j - m by omega]
        rw [hcc, show A2 + B1 - (j + m) = B1 + (A2 - j) - m by omega]
        have hDjm : ((D1 - j - m).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hAB : ((A3 - B3 + j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        linear_combination (((A1 + A2 - j - m).factorial : ℚ) / (((D1 - j - m).factorial : ℚ) * (D2.factorial : ℚ)) *
          ((B1 + (A2 - j) - m).factorial : ℚ) * poch (-(B3 : ℚ)) j * poch (((C1 + C2 + C3 : ℕ) : ℚ) + 2) j *
          poch ((B3 : ℚ) - ((D1 + D2 + D3 : ℕ) : ℚ) - 1) m / ((A3 - B3 + j).factorial : ℚ)) * hcm
      · rw [if_neg hmD]
        simp only [gW, if_neg (show ¬ (j + m ≤ D1) by omega), mul_zero]
    rw [hsum, hB]
    have hDj : ((D1 - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hDA : ((D2 - A2 + j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hDB : ((D3 - B3 + j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hAB : ((A3 - B3 + j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  · rw [if_neg hjD]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [gW, if_neg (show ¬ (j + m ≤ D1) by omega)]

theorem KSumA_eq (ra : A2 + A3 = B2 + B3) (rb : A1 + A3 = C1 + C3) (rc : A1 + A2 = D1 + D2)
    (rd : C2 + C3 = D2 + D3) (re : B1 + B3 = D1 + D3) (rf : B1 + B2 = C1 + C2)
    (h0 : A1 + A2 + A3 ≤ C1 + C2 + C3) (h1 : B1 + B2 + B3 ≤ C1 + C2 + C3) (h3 : D1 + D2 + D3 ≤ C1 + C2 + C3) :
    KSumA A1 A2 A3 B1 B3 D1 (D1 + D2 + D3) =
      ((A1.factorial * A2.factorial * A3.factorial * B1.factorial * B3.factorial * C2.factorial : ℕ) : ℚ) /
        (((D1 + D2 + D3 + 1).factorial * (C1 + C2 + C3 + 1).factorial : ℕ) : ℚ) * RFA A2 A3 B3 D1 D2 D3 (C1 + C2 + C3) := by
  rw [KSumA_double ra rb rc rd re rf h0 h1 h3,
    Finset.sum_congr rfl fun j hj => gW_inner ra rb rc rd re rf h0 h1 h3 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  unfold RFA
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjA : j ≤ A2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjD : j ≤ D1
  · by_cases hjB : j ≤ B3
    · rw [if_pos hjD, if_pos ⟨hjB, hjD⟩, poch_neg_nat B3 j hjB,
        show ((C1 + C2 + C3 : ℕ) : ℚ) + 2 = ((C1 + C2 + C3 + 1 : ℕ) : ℚ) + 1 by push_cast; ring,
        poch_nat_succ, Nat.cast_choose ℚ hjA]
      push_cast
      ring
    · rw [if_pos hjD, if_neg (fun h => hjB h.1), poch_neg_nat_eq_zero B3 j (by omega)]
      ring
  · rw [if_neg hjD, if_neg (fun h => hjD h.2)]
    ring

end Abstract

/-! ### The label form -/

/-- strand numbers of a triad (l1 l2 l3) and its half sum -/
def kk1 (l1 l2 l3 : ℕ) : ℕ := (l2 + l3 - l1) / 2
def kk2 (l1 l2 l3 : ℕ) : ℕ := (l1 + l3 - l2) / 2
def kk3 (l1 l2 l3 : ℕ) : ℕ := (l1 + l2 - l3) / 2
def jj (l1 l2 l3 : ℕ) : ℕ := (l1 + l2 + l3) / 2

/-- the single sum after (B) (STATEMENTS v14) -/
def KSum (a b c d e f : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (kk2 a b c + 1),
    if kk3 a e f ≤ kk3 a b c + k ∧ k ≤ kk1 d e c then
      (-1) ^ k * ((kk2 a b c).choose k : ℚ) * ((c - k).choose (kk1 d e c - k) : ℚ) * ((kk3 a b c + k).factorial : ℚ) *
        ((jj d e c - kk3 d b f - k).factorial : ℚ) /
          (((jj d e c + 1 - k).factorial : ℚ) * ((kk3 a b c + k - kk3 a e f).factorial : ℚ))
    else 0

theorem sum_range_cond (n μ : ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℚ) (hμ : μ ≤ n)
    (hp : ∀ j ≤ n, p j ↔ j ≤ μ) :
    ∑ j ∈ Finset.range (n + 1), (if p j then g j else 0) = ∑ j ∈ Finset.range (μ + 1), g j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    have := (hp j (by omega)).mp h2
    omega
  · intro h
    exact ⟨by omega, (hp j (by omega)).mpr (by omega)⟩

theorem KSum_eq_KSumA (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    KSum a b c d e f =
      KSumA (kk1 a b c) (kk2 a b c) (kk3 a b c) (kk1 a e f) (kk3 a e f) (kk1 d e c) (jj d e c) := by
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3
  have e1 : c = kk1 a b c + kk2 a b c := by unfold kk1 kk2; omega
  have e2 : jj d e c - kk3 d b f = kk2 a b c + kk1 a e f := by unfold kk1 kk2 kk3 jj; omega
  unfold KSum KSumA
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e2, ← e1]

theorem RFA_eq_racahSum (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c)
    (hJ0 : jj a b c ≤ jj d b f) (hJ1 : jj a e f ≤ jj d b f) (hJ3 : jj d e c ≤ jj d b f) :
    RFA (kk2 a b c) (kk3 a b c) (kk3 a e f) (kk1 d e c) (kk2 d e c) (kk3 d e c) (jj d b f) =
      (-1) ^ jj d b f * G2Num.SixJ.racahSum a b c d e f := by
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3
  have hlo : G2Num.SixJ.zlo a b c d e f = jj d b f := by
    unfold jj at hJ0 hJ1 hJ3
    unfold G2Num.SixJ.zlo jj
    rw [max_eq_left hJ3, max_eq_right (max_le hJ0 hJ1)]
  have y1 : (a + b + d + e) / 2 = jj d b f + kk3 a e f := by unfold jj kk3; omega
  have y2 : (b + c + e + f) / 2 = jj d b f + kk1 d e c := by unfold jj kk1; omega
  have y3 : (c + a + f + d) / 2 = jj d b f + kk2 a b c := by unfold jj kk2; omega
  have hhi : G2Num.SixJ.zhi a b c d e f = jj d b f + min (min (kk3 a e f) (kk1 d e c)) (kk2 a b c) := by
    unfold G2Num.SixJ.zhi
    rw [y1, y2, y3, Nat.add_min_add_left, Nat.add_min_add_left]
  have hlen : G2Num.SixJ.zhi a b c d e f + 1 - G2Num.SixJ.zlo a b c d e f =
      min (min (kk3 a e f) (kk1 d e c)) (kk2 a b c) + 1 := by
    rw [hhi, hlo]
    omega
  have x0 : ∀ j : ℕ, jj d b f + j - (a + b + c) / 2 = kk3 d e c - kk3 a e f + j := by
    intro j; unfold jj kk3 at *; omega
  have x1 : ∀ j : ℕ, jj d b f + j - (a + e + f) / 2 = kk2 d e c - kk2 a b c + j := by
    intro j; unfold jj kk2 at *; omega
  have x2 : ∀ j : ℕ, jj d b f + j - (d + b + f) / 2 = j := by
    intro j; unfold jj; omega
  have x3 : ∀ j : ℕ, jj d b f + j - (d + e + c) / 2 = kk3 a b c - kk3 a e f + j := by
    intro j; unfold jj kk3 at *; omega
  unfold G2Num.SixJ.racahSum RFA
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, hlen, hlo,
    sum_range_cond (kk2 a b c) (min (min (kk3 a e f) (kk1 d e c)) (kk2 a b c))
      (fun j => j ≤ kk3 a e f ∧ j ≤ kk1 d e c) _ (min_le_right _ _)
      (fun j hj => by
        simp only [le_min_iff]
        constructor
        · intro h; exact ⟨h, hj⟩
        · intro h; exact h.1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ min (min (kk3 a e f) (kk1 d e c)) (kk2 a b c) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [le_min_iff] at hj'
  obtain ⟨⟨hjB, hjD⟩, hjA⟩ := hj'
  rw [x0 j, x1 j, x2 j, x3 j, y1, y2, y3, show jj d b f + kk3 a e f - (jj d b f + j) = kk3 a e f - j by omega,
    show jj d b f + kk1 d e c - (jj d b f + j) = kk1 d e c - j by omega,
    show jj d b f + kk2 a b c - (jj d b f + j) = kk2 a b c - j by omega,
    show jj d b f + j + 1 = jj d b f + 1 + j by omega, pow_add]
  have hsq : ((-1 : ℚ) ^ jj d b f) * (-1) ^ jj d b f = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-((-1 : ℚ) ^ j * ((jj d b f + 1 + j).factorial : ℚ)) /
    ((j.factorial : ℚ) * ((kk3 d e c - kk3 a e f + j).factorial : ℚ) * ((kk2 d e c - kk2 a b c + j).factorial : ℚ) *
      ((kk3 a b c - kk3 a e f + j).factorial : ℚ) * ((kk3 a e f - j).factorial : ℚ) * ((kk1 d e c - j).factorial : ℚ) *
      ((kk2 a b c - j).factorial : ℚ))) * hsq

/-- ★ (C) in labels, J2 the largest vertex sum -/
theorem KSum_eq_racah (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c)
    (hJ0 : jj a b c ≤ jj d b f) (hJ1 : jj a e f ≤ jj d b f) (hJ3 : jj d e c ≤ jj d b f) :
    KSum a b c d e f = (-1) ^ jj d b f * (((kk1 a b c).factorial * (kk2 a b c).factorial * (kk3 a b c).factorial *
      (kk1 a e f).factorial * (kk3 a e f).factorial * (kk2 d b f).factorial : ℕ) : ℚ) /
      (((jj d e c + 1).factorial * (jj d b f + 1).factorial : ℕ) : ℚ) * G2Num.SixJ.racahSum a b c d e f := by
  have hK := KSum_eq_KSumA a b c d e f h0 h1 h2 h3
  have hR := RFA_eq_racahSum a b c d e f h0 h1 h2 h3 hJ0 hJ1 hJ3
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3
  unfold jj at hJ0 hJ1 hJ3
  have ra : kk2 a b c + kk3 a b c = kk2 a e f + kk3 a e f := by unfold kk2 kk3; omega
  have rb : kk1 a b c + kk3 a b c = kk1 d b f + kk3 d b f := by unfold kk1 kk3; omega
  have rc : kk1 a b c + kk2 a b c = kk1 d e c + kk2 d e c := by unfold kk1 kk2; omega
  have rd : kk2 d b f + kk3 d b f = kk2 d e c + kk3 d e c := by unfold kk2 kk3; omega
  have re : kk1 a e f + kk3 a e f = kk1 d e c + kk3 d e c := by unfold kk1 kk3; omega
  have rf : kk1 a e f + kk2 a e f = kk1 d b f + kk2 d b f := by unfold kk1 kk2; omega
  have g0 : kk1 a b c + kk2 a b c + kk3 a b c ≤ kk1 d b f + kk2 d b f + kk3 d b f := by unfold kk1 kk2 kk3; omega
  have g1 : kk1 a e f + kk2 a e f + kk3 a e f ≤ kk1 d b f + kk2 d b f + kk3 d b f := by unfold kk1 kk2 kk3; omega
  have g3 : kk1 d e c + kk2 d e c + kk3 d e c ≤ kk1 d b f + kk2 d b f + kk3 d b f := by unfold kk1 kk2 kk3; omega
  have eJ3 : kk1 d e c + kk2 d e c + kk3 d e c = jj d e c := by unfold kk1 kk2 kk3 jj; omega
  have eJ2 : kk1 d b f + kk2 d b f + kk3 d b f = jj d b f := by unfold kk1 kk2 kk3 jj; omega
  have hA := KSumA_eq ra rb rc rd re rf g0 g1 g3
  rw [eJ3, eJ2] at hA
  rw [hK, hA, hR]
  push_cast
  ring

end G2S4a
