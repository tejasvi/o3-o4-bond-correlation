/-
G2S4a.RacA2 (Phase 3 stage C, §1 (A')): the contraction with the fixed linear forms collapses to the
triangle sum. phiXi forces the vertex-3 indices (d, 0, ·); the vertex-2 and vertex-1 coefficients are then at extremal
indices, where iotaC is a single term (iotaC_unique); the support rule fixes the rest, and the six-index sum becomes the
i-sum TSum (Finset.sum_bij_ne_zero along i ↦ (B2-i, C3+i, D1, d, 0, f-i)).
-/
import G2S4a.RacG

noncomputable section

namespace G2S4a

/-! ### iotaC at extremal indices -/

theorem iotaC_unique (l1 l2 l3 n m p : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) (x1 x2 x3 : ℕ)
    (hx1 : x1 ≤ kk1 l1 l2 l3) (hx2 : x2 ≤ kk2 l1 l2 l3) (hx3 : x3 ≤ kk3 l1 l2 l3)
    (hm : (x3 + (kk2 l1 l2 l3 - x2), kk3 l1 l2 l3 - x3 + x1, kk1 l1 l2 l3 - x1 + x2) = (n, m, p))
    (huniq : ∀ i1 i2 i3 : ℕ, i1 ≤ kk1 l1 l2 l3 → i2 ≤ kk2 l1 l2 l3 → i3 ≤ kk3 l1 l2 l3 →
      (i3 + (kk2 l1 l2 l3 - i2), kk3 l1 l2 l3 - i3 + i1, kk1 l1 l2 l3 - i1 + i2) = (n, m, p) →
        i1 = x1 ∧ i2 = x2 ∧ i3 = x3) :
    iotaC l1 l2 l3 n m p = (-1) ^ (x1 + x2 + x3) * (((kk1 l1 l2 l3).choose x1 * (kk2 l1 l2 l3).choose x2 *
      (kk3 l1 l2 l3).choose x3 : ℕ) : ℤ) := by
  unfold iotaC
  rw [if_pos h]
  unfold kk1 kk2 kk3 at *
  rw [Finset.sum_eq_single x1, Finset.sum_eq_single x2, Finset.sum_eq_single x3]
  · rw [if_pos hm]
  · intro i3 hi3 hne
    rw [if_neg]
    intro hc
    exact hne (huniq x1 x2 i3 hx1 hx2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi3)) hc).2.2
  · intro h'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hx3)) h'
  · intro i2 hi2 hne
    refine Finset.sum_eq_zero fun i3 hi3 => ?_
    rw [if_neg]
    intro hc
    exact hne (huniq x1 i2 i3 hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi3)) hc).2.1
  · intro h'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hx2)) h'
  · intro i1 hi1 hne
    refine Finset.sum_eq_zero fun i2 hi2 => Finset.sum_eq_zero fun i3 hi3 => ?_
    rw [if_neg]
    intro hc
    exact hne (huniq i1 i2 i3 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi2)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi3)) hc).1
  · intro h'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hx1)) h'

/-- second index maximal: iotaC (k2 - q) l2 q = (-1)^(k1+q) C(k2, q) -/
theorem iotaC_second_max (l1 l2 l3 q : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) (hq : q ≤ kk2 l1 l2 l3) :
    iotaC l1 l2 l3 (kk2 l1 l2 l3 - q) l2 q = (-1) ^ (kk1 l1 l2 l3 + q) * ((kk2 l1 l2 l3).choose q : ℤ) := by
  have h' := h
  obtain ⟨tp, ta, tb, tc⟩ := h'
  rw [iotaC_unique l1 l2 l3 _ _ _ h (kk1 l1 l2 l3) q 0 le_rfl hq (Nat.zero_le _)]
  · simp
  · simp only [Prod.mk.injEq]
    unfold kk1 kk2 kk3 at *
    omega
  · intro i1 i2 i3 hi1 hi2 hi3 hc
    simp only [Prod.mk.injEq] at hc
    unfold kk1 kk2 kk3 at *
    omega

/-- first index zero: iotaC 0 (k3 + i) (k1 + k2 - i) = (-1)^(i+k2) C(k1, i) -/
theorem iotaC_first_zero (l1 l2 l3 i : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) (hi : i ≤ kk1 l1 l2 l3) :
    iotaC l1 l2 l3 0 (kk3 l1 l2 l3 + i) (kk1 l1 l2 l3 + kk2 l1 l2 l3 - i) =
      (-1) ^ (i + kk2 l1 l2 l3) * ((kk1 l1 l2 l3).choose i : ℤ) := by
  have h' := h
  obtain ⟨tp, ta, tb, tc⟩ := h'
  rw [iotaC_unique l1 l2 l3 _ _ _ h i (kk2 l1 l2 l3) 0 hi le_rfl (Nat.zero_le _)]
  · simp
  · simp only [Prod.mk.injEq]
    unfold kk1 kk2 kk3 at *
    omega
  · intro i1 i2 i3 hi1 hi2 hi3 hc
    simp only [Prod.mk.injEq] at hc
    unfold kk1 kk2 kk3 at *
    omega

/-- support at first index zero -/
theorem iotaC_first_zero_supp (l1 l2 l3 m p : ℕ) (hne : iotaC l1 l2 l3 0 m p ≠ 0) :
    kk3 l1 l2 l3 ≤ m ∧ m ≤ kk3 l1 l2 l3 + kk1 l1 l2 l3 := by
  by_contra hc
  apply hne
  unfold iotaC
  split_ifs
  · refine Finset.sum_eq_zero fun i1 hi1 => Finset.sum_eq_zero fun i2 hi2 => Finset.sum_eq_zero fun i3 hi3 => ?_
    have h1 := Finset.mem_range.mp hi1
    have h2 := Finset.mem_range.mp hi2
    have h3 := Finset.mem_range.mp hi3
    rw [if_neg]
    intro heq
    simp only [Prod.mk.injEq] at heq
    unfold kk1 kk3 at hc
    omega
  · rfl

/-! ### The collapse -/

theorem choose_mul_edgeW (c D : ℕ) (hD : D ≤ c) : (c.choose D : ℚ) * edgeW c D = (-1) ^ D / ((c : ℚ) + 1) := by
  unfold edgeW
  rw [Nat.cast_choose ℚ hD, show c + 1 = (c + 1) by rfl, Nat.factorial_succ]
  have h1 : (D.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((c - D).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : (c : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- the i-th term after the collapse -/
theorem ycTermg_xi (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) (i : ℕ) (hiC : i ≤ kk1 d b f) (hiB : i ≤ kk2 a e f) :
    ycTermg a b c d e f (phiXi d e c) (kk2 a e f - i, kk3 d b f + i, kk1 d e c, d, 0, f - i) =
      (-1) ^ (d + kk1 d e c + kk1 a e f + kk2 d b f) * edgeW d d * edgeW e 0 / ((c : ℚ) + 1) *
        (((kk1 d b f).choose i : ℚ) * ((kk2 a e f).choose i : ℚ) *
          (iotaC a b c (kk3 a e f + i) (kk1 d b f - i) (kk2 d e c) : ℚ) * edgeW a (kk2 a e f - i) *
            edgeW b (kk3 d b f + i) * edgeW f (f - i)) := by
  have h0' := h0
  have h1' := h1
  have h2' := h2
  have h3' := h3
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0'
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1'
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2'
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3'
  simp only [ycTermg, phiXi, and_self, if_true, Nat.sub_self, Nat.sub_zero]
  have eA : a - (kk2 a e f - i) = kk3 a e f + i := by unfold kk2 kk3 at *; omega
  have eB : b - (kk3 d b f + i) = kk1 d b f - i := by unfold kk1 kk3 at *; omega
  have eC : c - kk1 d e c = kk2 d e c := by unfold kk1 kk2 at *; omega
  have eF : f - (f - i) = i := by unfold kk1 at *; omega
  have eF2 : f - i = kk1 d b f + kk2 d b f - i := by unfold kk1 kk2 at *; omega
  have hD1c : kk1 d e c ≤ c := by unfold kk1 at *; omega
  rw [eA, eB, eC, eF, eF2, iotaC_first_zero d b f i h2 hiC, iotaC_second_max a e f i h1 hiB, ← eF2]
  have key := choose_mul_edgeW c (kk1 d e c) hD1c
  have hsg : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc _ = ((iotaC a b c (kk3 a e f + i) (kk1 d b f - i) (kk2 d e c) : ℤ) : ℚ) *
          ((-1) ^ (kk1 a e f + i) * ((kk2 a e f).choose i : ℚ)) * ((-1) ^ (i + kk2 d b f) * ((kk1 d b f).choose i : ℚ)) *
          (-1) ^ d * ((c.choose (kk1 d e c) : ℚ) * edgeW c (kk1 d e c)) * edgeW a (kk2 a e f - i) *
          edgeW b (kk3 d b f + i) * edgeW d d * edgeW e 0 * edgeW f (f - i) := by push_cast; ring
    _ = _ := by
        rw [key, pow_add (-1 : ℚ) (kk1 a e f) i, pow_add (-1 : ℚ) i (kk2 d b f),
          pow_add (-1 : ℚ) (d + kk1 d e c + kk1 a e f) (kk2 d b f), pow_add (-1 : ℚ) (d + kk1 d e c) (kk1 a e f),
          pow_add (-1 : ℚ) d (kk1 d e c)]
        linear_combination (((iotaC a b c (kk3 a e f + i) (kk1 d b f - i) (kk2 d e c) : ℤ) : ℚ) *
          ((kk2 a e f).choose i : ℚ) * ((kk1 d b f).choose i : ℚ) * (-1) ^ kk1 a e f * (-1) ^ kk2 d b f * (-1) ^ d *
          ((-1) ^ kk1 d e c / ((c : ℚ) + 1)) * edgeW a (kk2 a e f - i) * edgeW b (kk3 d b f + i) * edgeW d d *
          edgeW e 0 * edgeW f (f - i)) * hsg

theorem collapse_nat (a b c d e f ma mb mc mf : ℕ) (p0 : (a + b + c) % 2 = 0) (t0a : a ≤ b + c) (t0b : b ≤ a + c)
    (t0c : c ≤ a + b) (p1 : (a + e + f) % 2 = 0) (t1a : a ≤ e + f) (t1b : e ≤ a + f) (t1c : f ≤ a + e)
    (p2 : (d + b + f) % 2 = 0) (t2a : d ≤ b + f) (t2b : b ≤ d + f) (t2c : f ≤ d + b) (p3 : (d + e + c) % 2 = 0)
    (t3a : d ≤ e + c) (t3b : e ≤ d + c) (t3c : c ≤ d + e) (hma : ma < a + 1) (hmb : mb < b + 1) (hmc : mc < c + 1)
    (hmf : mf < f + 1) (s2a : (d + b - f) / 2 ≤ mb) (u2 : mb + mf = (d + b + f) / 2)
    (u1 : ma + e + (f - mf) = (a + e + f) / 2) (u0 : (a - ma) + (b - mb) + (c - mc) = (a + b + c) / 2) :
    (a + f - e) / 2 - (mb - (d + b - f) / 2) = ma ∧ (d + b - f) / 2 + (mb - (d + b - f) / 2) = mb ∧
      (e + c - d) / 2 = mc ∧ f - (mb - (d + b - f) / 2) = mf := by
  omega

/-- (A') the collapse -/
theorem Ycphi_xi_eq_TSum (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    Ycphi a b c d e f (phiXi d e c) = (-1) ^ (d + kk1 d e c + kk1 a e f + kk2 d b f) * edgeW d d * edgeW e 0 /
      ((c : ℚ) + 1) * TSum a b c d e f := by
  have h0' := h0
  have h1' := h1
  have h2' := h2
  have h3' := h3
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0'
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1'
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2'
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3'
  unfold TSum Ycphi
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => (kk2 a e f - i, kk3 d b f + i, kk1 d e c, d, 0, f - i)) ?_ ?_ ?_ ?_
  · intro i hi _
    have hiC := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [B6, Finset.mem_product, Finset.mem_range]
    unfold kk1 kk2 kk3 at *
    omega
  · intro i _ _ i' _ _ h
    simp only [Prod.mk.injEq] at h
    omega
  · rintro ⟨ma, mb, mc, md, me, mf⟩ hμ hG
    simp only [B6, Finset.mem_product, Finset.mem_range] at hμ
    unfold ycTermg at hG
    have hG1 := left_ne_zero_of_mul (left_ne_zero_of_mul hG)
    have hG2 := right_ne_zero_of_mul (left_ne_zero_of_mul hG)
    have hG1' : (iotaC a b c (a - ma) (b - mb) (c - mc) * iotaC a e f ma (e - me) (f - mf) *
        iotaC d b f (d - md) mb mf : ℤ) ≠ 0 := by exact_mod_cast hG1
    have hi0 := left_ne_zero_of_mul (left_ne_zero_of_mul hG1')
    have hi1 := right_ne_zero_of_mul (left_ne_zero_of_mul hG1')
    have hi2 := right_ne_zero_of_mul hG1'
    have hmd : md = d ∧ me = 0 := by
      by_contra hc
      apply hG2
      simp only [phiXi, if_neg hc]
    obtain ⟨hmd1, hme1⟩ := hmd
    subst md
    subst me
    rw [Nat.sub_self] at hi2
    have s2 := iotaC_first_zero_supp d b f mb mf hi2
    have u2 : 0 + mb + mf = jj d b f := by
      by_contra hc
      exact hi2 (iotaC_eq_zero_of_sum_ne _ _ _ _ _ _ hc)
    have u1 : ma + (e - 0) + (f - mf) = jj a e f := by
      by_contra hc
      exact hi1 (iotaC_eq_zero_of_sum_ne _ _ _ _ _ _ hc)
    have u0 : (a - ma) + (b - mb) + (c - mc) = jj a b c := by
      by_contra hc
      exact hi0 (iotaC_eq_zero_of_sum_ne _ _ _ _ _ _ hc)
    have hiB : mb - kk3 d b f ≤ kk2 a e f := by unfold kk1 kk2 kk3 jj at *; omega
    have hiC : mb - kk3 d b f ≤ kk1 d b f := by unfold kk1 kk3 at *; omega
    have himg : (kk2 a e f - (mb - kk3 d b f), kk3 d b f + (mb - kk3 d b f), kk1 d e c, d, 0, f - (mb - kk3 d b f)) =
        (ma, mb, mc, d, 0, mf) := by
      have hn := collapse_nat a b c d e f ma mb mc mf p0 t0a t0b t0c p1 t1a t1b t1c p2 t2a t2b t2c p3 t3a t3b t3c
        hμ.1 hμ.2.1 hμ.2.2.1 hμ.2.2.2.2.2 (by unfold kk3 at s2; exact s2.1) (by unfold jj at u2; omega)
        (by unfold jj at u1; simpa using u1) (by unfold jj at u0; exact u0)
      simp only [Prod.mk.injEq]
      unfold kk1 kk2 kk3
      exact ⟨hn.1, hn.2.1, hn.2.2.1, trivial, trivial, hn.2.2.2⟩
    refine ⟨mb - kk3 d b f, Finset.mem_range.mpr (Nat.lt_succ_of_le hiC), ?_, himg⟩
    rw [← ycTermg_xi a b c d e f h0 h1 h2 h3 _ hiC hiB, himg]
    exact hG
  · intro i hi hF
    have hiC := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiB : i ≤ kk2 a e f := by
      by_contra hc
      apply hF
      rw [Nat.choose_eq_zero_of_lt (show kk2 a e f < i by omega)]
      simp
    rw [ycTermg_xi a b c d e f h0 h1 h2 h3 i hiC hiB]

/-- ★ (A, A') STATEMENTS v14 -/
theorem Ycomb_eq_TSum (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    Cvert d e c * (-1) ^ kk2 d e c * Ycomb a b c d e f =
      (-1) ^ (d + kk1 d e c + kk1 a e f + kk2 d b f) * edgeW d d * edgeW e 0 / (c + 1) * TSum a b c d e f := by
  rw [Ycomb_invariance a b c d e f h0 h1 h2 h3, Ycphi_xi_eq_TSum a b c d e f h0 h1 h2 h3]

end G2S4a
