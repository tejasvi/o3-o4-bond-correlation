/- generated from G2SJ.S2l3 d713fe43 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2l3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part l): the arithmetic of the final λ5 value (distances d_k,
angles th0_k, the squared-angle sum s2, the signs of the terms) and the unpacking of the stage checks of stage 2.
-/
import G2SJ.S2k3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the distance from x to an interval holding y is at most |y - x| -/
theorem distI_le (x lo hi : ℤ) (y : ℝ) (h1 : (lo : ℝ) ≤ y) (h2 : y ≤ (hi : ℝ)) : ((distI x lo hi : ℤ) : ℝ) ≤ |y - x| := by
  unfold distI
  push_cast
  apply max_le
  · apply max_le
    · have := le_abs_self (y - x); linarith
    · have := neg_abs_le (y - x); linarith
  · exact abs_nonneg _

/-- the min fold of d_k is below each listed distance and below its start -/
theorem dks_fold_le (x : ℤ) (k : ℕ) (g : ℕ → ℤ) : ∀ (l : List ℕ) (b : ℤ),
    l.foldl (fun dk j => if j != k then min dk (g j) else dk) b ≤ b ∧
      ∀ j ∈ l, j ≠ k → l.foldl (fun dk j => if j != k then min dk (g j) else dk) b ≤ g j := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons y l ih =>
    intro b
    simp only [List.foldl_cons]
    by_cases hy : y = k
    · have hb : (y != k) = false := by simp [hy]
      simp only [hb, Bool.false_eq_true, if_false]
      obtain ⟨h1, h2⟩ := ih b
      refine ⟨h1, fun j hj hjk => ?_⟩
      rcases List.mem_cons.mp hj with h | h
      · exact absurd (h ▸ hy) hjk
      · exact h2 j h hjk
    · have hb : (y != k) = true := by simp [hy]
      simp only [hb, if_true]
      obtain ⟨h1, h2⟩ := ih (min b (g y))
      refine ⟨le_trans h1 (min_le_left _ _), fun j hj hjk => ?_⟩
      rcases List.mem_cons.mp hj with h | h
      · subst h; exact le_trans h1 (min_le_right _ _)
      · exact h2 j h hjk

/-- the sum of the squared angles as a finite sum -/
theorem foldl_umul_sq (a : Array ℤ) : a.foldl (fun x t => x + umul t t) 0 = ∑ i ∈ Finset.range a.size, umul a[i]! a[i]! := by
  have key := Array.foldl_induction (as := a) (motive := fun k b => b = ∑ i ∈ Finset.range k, umul a[i]! a[i]!)
    (init := 0) (f := fun x t => x + umul t t) (by simp) (by
      intro i b hb
      simp [hb, Finset.sum_range_succ])
  exact key

/-- **the angle bound**: th0 ≥ r0 / (d √den0) (scale 2^Q), when the check th0 < 2^Q passed -/
theorem th0_bound (r0 dk den0 : ℤ) (hdk : 0 < dk) (hden : 0 < den0)
    (hth : (SI.pt r0 / SI.pt dk / SI.sqrt (SI.pt den0)).hi < SQ) :
    (r0 : ℝ) / 2 ^ Q / ((dk : ℝ) / 2 ^ Q) / Real.sqrt ((den0 : ℝ) / 2 ^ Q) * 2 ^ Q ≤
      ((SI.pt r0 / SI.pt dk / SI.sqrt (SI.pt den0)).hi : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have m1 := SI.mem_div (SI.mem_pt r0) (SI.mem_pt dk) (Or.inl hdk)
  have ms := SI.mem_sqrt (SI.mem_pt den0) (by positivity)
  by_cases hs : 0 < (SI.sqrt (SI.pt den0)).lo
  · exact (SI.mem_div m1 ms (Or.inl hs)).2
  · exfalso
    have hhi : ¬ ((SI.sqrt (SI.pt den0)).hi < 0) := by
      simp only [SI.sqrt]; push_neg; exact Int.natCast_nonneg _
    have hw : SI.pt r0 / SI.pt dk / SI.sqrt (SI.pt den0) = SI.wide := by
      show SI.div (SI.pt r0 / SI.pt dk) (SI.sqrt (SI.pt den0)) = SI.wide
      unfold SI.div; rw [if_neg hs, if_neg hhi]
    rw [hw] at hth
    have h1 : (1 : ℤ) ≤ SQ := SQ_pos
    have h0 : (0 : ℤ) ≤ SQ := by omega
    have hbig : SQ ≤ SI.BIG := by
      show SQ ≤ SQ * SQ * SQ * SQ
      have a1 : SQ ≤ SQ * SQ := le_mul_of_one_le_right h0 h1
      have a2 : SQ * SQ ≤ SQ * SQ * SQ := le_mul_of_one_le_right (mul_nonneg h0 h0) h1
      have a3 : SQ * SQ * SQ ≤ SQ * SQ * SQ * SQ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg h0 h0) h0) h1
      exact le_trans a1 (le_trans a2 a3)
    have hw' : (SI.wide).hi = SI.BIG := rfl
    rw [hw'] at hth
    exact absurd hth (not_lt.mpr hbig)

/-- cdQ of a nonnegative product is nonnegative, and at least the product over 2^Q -/
theorem umul_ge (a b : ℤ) : (a : ℝ) * b / 2 ^ Q ≤ ((umul a b : ℤ) : ℝ) := by
  have := le_cdQ (a * b); unfold umul; push_cast at this ⊢; exact this

theorem umul_nonneg (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ umul a b := by
  have h := umul_ge a b
  have : (0 : ℝ) ≤ (a : ℝ) * b / 2 ^ Q := by positivity
  exact_mod_cast le_trans this h

/-- the stage checks of stage 2, unpacked -/
structure PtOk (r : R0) (f : R1) : Prop where
  m4 : 4 ≤ pmM r
  lsz : r.Lam.size = pmM r
  vsh : VShape r
  phsz : (pmPhi r).size = 4
  phent : ∀ k < 4, ((pmPhi r)[k]!).size = pmN r
  mussz : f.mus.size = 4
  r0sz : f.r0s.size = 4
  densz : f.den0s.size = 4
  ord : pmOrderOk r = true
  gram : decide (2 * pmFQ r < SQ) = true
  dpos : ∀ k < 4, (0 : ℤ) < (pmDks r f)[k]!
  den0pos : ∀ k < 4, (0 : ℤ) < f.den0s[k]!
  thlt : ∀ k < 4, (pmTh0 r f)[k]! < SQ

theorem ptOk_of (r : R0) (f : R1) (h : (pointSt r f).ok = true) : PtOk r f := by
  rw [pointSt_ok] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs, ho⟩, hg⟩, hgp⟩ := h
  have hv := vshape_of_ok r f hs
  simp only [pmShapeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hl⟩, _⟩, hp⟩, hpe⟩, hmu⟩, hr0⟩, hd0⟩ := hs
  simp only [pmGapsOk, List.all_eq_true, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq] at hgp
  refine ⟨hm, hl, hv, hp, fun k hk => ?_, hmu, hr0, hd0, ho, hg, fun k hk => (hgp k ⟨by omega, by omega⟩).1.1,
    fun k hk => (hgp k ⟨by omega, by omega⟩).1.2, fun k hk => (hgp k ⟨by omega, by omega⟩).2⟩
  have hk' : k < (pmPhi r).size := by rw [hp]; exact hk
  have := hpe k hk'
  simp only [Array.getElem!_eq_getD, Array.getD, dif_pos hk']
  exact this

end G2Num.CertSJ3Y
