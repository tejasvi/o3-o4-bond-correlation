/- generated from G2SJ.S2d3 8fc3aa65 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2d3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part d): fro ≥ ‖T0‖_F² (scale 2^{2P}) from the dense columns of
the symmetric half (the column fold of colStep, the symmetric reindexing of the double sum), and e ≥ ‖T0 - Vᵀ Λ V‖_F (scale
2^Q) from fro, trLo and ggUp (Frobenius expansion, SI.sqrt).
-/
import G2SJ.S2c3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the symmetric half of a double sum: diagonal once, below the diagonal twice -/
theorem sym_reindex (a : ℕ → ℕ → ℝ) (ha : ∀ i j, a i j = a j i) : ∀ n : ℕ,
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i j =
      ∑ s ∈ Finset.range n, ∑ i0 ∈ Finset.range (n - s), (if i0 = 0 then a s s else 2 * a (s + i0) s) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), a i j =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i j + 2 * ∑ s ∈ Finset.range n, a n s + a n n := by
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]
      have : ∑ i ∈ Finset.range n, a i n = ∑ s ∈ Finset.range n, a n s :=
        Finset.sum_congr rfl (fun i _ => ha i n)
      rw [this]; ring
    have hR : ∑ s ∈ Finset.range (n + 1), ∑ i0 ∈ Finset.range (n + 1 - s), (if i0 = 0 then a s s else 2 * a (s + i0) s) =
        ∑ s ∈ Finset.range n, ∑ i0 ∈ Finset.range (n - s), (if i0 = 0 then a s s else 2 * a (s + i0) s) +
          2 * ∑ s ∈ Finset.range n, a n s + a n n := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      have hs : ∀ s ∈ Finset.range n, ∑ i0 ∈ Finset.range (n + 1 - s), (if i0 = 0 then a s s else 2 * a (s + i0) s) =
          ∑ i0 ∈ Finset.range (n - s), (if i0 = 0 then a s s else 2 * a (s + i0) s) + 2 * a n s := by
        intro s hs
        have hsn : s < n := Finset.mem_range.mp hs
        rw [show n + 1 - s = n - s + 1 by omega, Finset.sum_range_succ]
        have hne : n - s ≠ 0 := by omega
        rw [if_neg hne, show s + (n - s) = n by omega]
      rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [hL, hR, ih]

/-- the column contribution of column s to fro -/
def colFro (r : R0) (s : Nat) : Nat :=
  ((List.range' 0 (pmN r - s)).map (fun i0 =>
    let mg := max ((denseCol r s).1.lo[i0]!).natAbs ((denseCol r s).1.hi[i0]!).natAbs
    if i0 == 0 then mg * mg else 2 * (mg * mg))).sum

theorem colStep_fst (r : R0) (Phi : Array (Array Int)) (B : Array IVec) (Cm : Array (Array (Int × Int)))
    (acc : Nat × Array Nat) (s : Nat) : (colStep r Phi B Cm acc s).1 = acc.1 + colFro r s := by
  simp only [colStep, colFro]
  rw [foldl_add_nat]
  rfl

theorem colFold_fst (r : R0) (Phi : Array (Array Int)) (B : Array IVec) (Cm : Array (Array (Int × Int))) :
    ∀ (l : List Nat) (acc : Nat × Array Nat), (l.foldl (colStep r Phi B Cm) acc).1 = acc.1 + (l.map (colFro r)).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons s l ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, colStep_fst]; ring

/-- **fro ≥ ‖T0‖_F²** (scale 2^{2P}) for a symmetric T0 whose dense columns enclose its lower half -/
theorem fro_bound (r : R0) (T0 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hsym : ∀ i j, T0 i j = T0 j i)
    (hcol : ∀ s < pmN r, (denseCol r s).1.Mem (pmN r - s)
      (fun i0 => if h : s + i0 < pmN r ∧ s < pmN r then T0 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0)) :
    (∑ i, ∑ j, T0 i j ^ 2) * 2 ^ (2 * P) ≤ ((pmFr r).1 : ℝ) := by
  set a : ℕ → ℕ → ℝ := fun i j => if h : i < (pmN r) ∧ j < (pmN r) then T0 ⟨i, h.1⟩ ⟨j, h.2⟩ ^ 2 else 0 with ha
  have hasym : ∀ i j, a i j = a j i := by
    intro i j
    simp only [ha]
    by_cases h : i < (pmN r) ∧ j < (pmN r)
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, hsym]
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  have hfull : ∑ i, ∑ j, T0 i j ^ 2 = ∑ i ∈ Finset.range (pmN r), ∑ j ∈ Finset.range (pmN r), a i j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    simp [ha, i.isLt, j.isLt]
  have hfro : ((pmFr r).1 : ℝ) = ∑ s ∈ Finset.range (pmN r), (colFro r s : ℝ) := by
    simp only [pmFr]
    rw [colFold_fst, Nat.cast_add, Nat.cast_list_sum, List.map_map, ← list_sum_range']
    simp only [Nat.cast_zero, zero_add]
    rfl
  rw [hfull, sym_reindex a hasym (pmN r), Finset.sum_mul, hfro]
  apply Finset.sum_le_sum
  intro s hs
  have hsn : s < (pmN r) := Finset.mem_range.mp hs
  obtain ⟨_, _, hm⟩ := hcol s hsn
  simp only [colFro, Nat.cast_list_sum, List.map_map]
  rw [list_sum_range', Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i0 hi0
  have hi0n : i0 < (pmN r) - s := Finset.mem_range.mp hi0
  have hin : s + i0 < (pmN r) := by omega
  obtain ⟨h1, h2⟩ := hm i0 hi0n
  simp only [hin, hsn, and_self, dif_pos] at h1 h2
  set x := T0 ⟨s + i0, hin⟩ ⟨s, hsn⟩
  set mg := max ((denseCol r s).1.lo[i0]!).natAbs ((denseCol r s).1.hi[i0]!).natAbs
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hx : |x * 2 ^ P| ≤ (mg : ℝ) := by
    rw [abs_le]
    have l1 : -(mg : ℝ) ≤ ((denseCol r s).1.lo[i0]! : ℝ) := by
      have : (((denseCol r s).1.lo[i0]!).natAbs : ℝ) ≤ mg := by exact_mod_cast le_max_left _ _
      have h' : ((((denseCol r s).1.lo[i0]!).natAbs : ℕ) : ℝ) = |(((denseCol r s).1.lo[i0]! : ℤ) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have := neg_abs_le ((denseCol r s).1.lo[i0]! : ℝ)
      linarith
    have l2 : ((denseCol r s).1.hi[i0]! : ℝ) ≤ mg := by
      have : (((denseCol r s).1.hi[i0]!).natAbs : ℝ) ≤ mg := by exact_mod_cast le_max_right _ _
      have h' : ((((denseCol r s).1.hi[i0]!).natAbs : ℕ) : ℝ) = |(((denseCol r s).1.hi[i0]! : ℤ) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have := le_abs_self ((denseCol r s).1.hi[i0]! : ℝ)
      linarith
    constructor <;> linarith
  have hsq : x ^ 2 * 2 ^ (2 * P) ≤ (mg : ℝ) * mg := by
    have := mul_self_le_mul_self (abs_nonneg _) hx
    rw [abs_mul_abs_self] at this
    rw [show (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P by rw [two_mul, pow_add]]
    nlinarith [this]
  have hax : a (s + i0) s = x ^ 2 := by simp only [ha]; rw [dif_pos ⟨hin, hsn⟩]
  simp only [Function.comp_apply]
  by_cases h0 : i0 = 0
  · subst h0
    have has : a s s = x ^ 2 := hax
    simp only [beq_self_eq_true, ↓reduceIte, has, Nat.cast_mul]
    nlinarith [hsq]
  · have hb : (i0 == 0) = false := by simp [h0]
    simp only [h0, hb, Bool.false_eq_true, ↓reduceIte, hax, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [hsq]

end G2Num.CertSJ3Y
