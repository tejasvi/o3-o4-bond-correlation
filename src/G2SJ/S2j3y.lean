/- generated from G2SJ.S2j3 80b201c2 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2j3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part j): the rowAbs fold of the stage holds, at every row j, the
entry bounds of the symmetric half that meet row j; so the row sums of |M| are at most rowAbs_j / 2^{2P} and
|xᵀ M x| ≤ (q1 / 2^Q) ‖x‖² (G2Num.Quad.quad_rowsum).
-/
import G2SJ.S2i3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the entry bound of column s at row offset i0 -/
def UE (r : R0) (s i0 : ℕ) : ℕ := qcEntry (pmPhi r) (pmB r) (qcCol (pmPhi r) (pmB r) (pmCm r) s) (denseCol r s).2 s i0

theorem colStep_snd (r : R0) (acc : Nat × Array Nat) (s : Nat) :
    (colStep r (pmPhi r) (pmB r) (pmCm r) acc s).2 = (List.range' 0 (pmN r - s)).foldl (rowStep s (UE r s)) acc.2 := rfl

theorem colFold_snd (r : R0) : ∀ (L : List ℕ) (acc : Nat × Array Nat), (∀ s ∈ L, s < pmN r) → acc.2.size = pmN r →
    (L.foldl (colStep r (pmPhi r) (pmB r) (pmCm r)) acc).2.size = pmN r ∧ ∀ j < pmN r,
      (L.foldl (colStep r (pmPhi r) (pmB r) (pmCm r)) acc).2[j]! = acc.2[j]! + (L.map (fun s =>
        ((List.range' 0 (pmN r - s)).map (fun i0 => (if s + i0 = j then UE r s i0 else 0) +
          (if 0 < i0 ∧ s = j then UE r s i0 else 0))).sum)).sum := by
  intro L
  induction L with
  | nil => intro acc _ h; exact ⟨h, fun j _ => by simp⟩
  | cons s L ih =>
    intro acc hL hsz
    have hs : s < pmN r := hL s List.mem_cons_self
    have hrs := rowStep_spec s (UE r s) (List.range' 0 (pmN r - s)) acc.2
      (fun i0 hi0 => by rw [hsz]; simp at hi0; omega)
    have h2 := colStep_snd r acc s
    obtain ⟨h3, h4⟩ := ih (colStep r (pmPhi r) (pmB r) (pmCm r) acc s) (fun x hx => hL x (List.mem_cons_of_mem s hx))
      (by rw [h2, hrs.1, hsz])
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨h3, fun j hj => ?_⟩
    rw [h4 j hj, h2, hrs.2 j (by rw [hsz]; exact hj)]
    ring

/-- the maximum fold bounds every entry -/
theorem le_foldl_max (l : List ℕ) : ∀ (a : ℕ) (x : ℕ), x ∈ l → x ≤ l.foldl max a := by
  induction l with
  | nil => intro a x hx; simp at hx
  | cons y l ih =>
    intro a x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst h
      have : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; simp
        | cons z l ih' => intro b; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih' _)
      exact le_trans (le_max_right _ _) (this l _)
    · exact ih _ x h

/-- **the row sums of |M|**: Σ_c |M_jc| 2^{2P} ≤ rowAbs_j -/
theorem rowsum_M (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hsym : ∀ i j, T1 i j = T1 j i)
    (hT1c : ∀ s < pmN r, (denseCol r s).2.Mem (pmN r - s)
      (fun i0 => if h : s + i0 < pmN r ∧ s < pmN r then T1 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0))
    (hB : ∀ k < 4, ((pmB r)[k]!).Mem (pmN r) (BR r T1 k))
    (hPhs : ∀ k < 4, ((pmPhv r)[k]!).Mem (pmN r) (PhR r k)) (j : ℕ) (hj : j < pmN r) :
    (∑ c ∈ Finset.range (pmN r), |MR r T1 j c|) * 2 ^ (2 * P) ≤ (((pmFr r).2[j]! : ℕ) : ℝ) := by
  have hfold := (colFold_snd r (List.range' 0 (pmN r)) (0, Array.replicate (pmN r) 0) (fun s hs => by simp at hs; omega)
    (by simp)).2 j hj
  have hpm : (pmFr r).2 = ((List.range' 0 (pmN r)).foldl (colStep r (pmPhi r) (pmB r) (pmCm r)) (0, Array.replicate (pmN r) 0)).2 := rfl
  rw [hpm, hfold]
  have h0 : (Array.replicate (pmN r) 0 : Array ℕ)[j]! = 0 := by simp [hj]
  simp only [h0, zero_add, Nat.cast_list_sum, List.map_map]
  rw [list_sum_range']
  -- the two parts of the row
  have hsplit : ∑ c ∈ Finset.range (pmN r), |MR r T1 j c| =
      ∑ c ∈ Finset.range (j + 1), |MR r T1 j c| + ∑ i ∈ Finset.range (pmN r - (j + 1)), |MR r T1 j (j + 1 + i)| := by
    have h := Finset.sum_range_add (fun c => |MR r T1 j c|) (j + 1) (pmN r - (j + 1))
    rw [show j + 1 + (pmN r - (j + 1)) = pmN r by omega] at h
    exact h
  rw [hsplit, add_mul]
  -- the lower part: column c, offset j - c
  have hlow : (∑ c ∈ Finset.range (j + 1), |MR r T1 j c|) * 2 ^ (2 * P) ≤
      ∑ s ∈ Finset.range (pmN r), (if s ≤ j then (UE r s (j - s) : ℝ) else 0) := by
    rw [Finset.sum_mul]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (pmN r) := by
      intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    calc ∑ c ∈ Finset.range (j + 1), |MR r T1 j c| * 2 ^ (2 * P)
        ≤ ∑ c ∈ Finset.range (j + 1), (if c ≤ j then (UE r c (j - c) : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro c hc
          have hcj : c ≤ j := by simp at hc; omega
          rw [if_pos hcj]
          have := qcEntry_bound r T1 c (j - c) (by omega) (hT1c c (by omega)) hB hPhs
          rw [show c + (j - c) = j by omega] at this
          exact this
      _ ≤ ∑ s ∈ Finset.range (pmN r), (if s ≤ j then (UE r s (j - s) : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by split_ifs <;> positivity)
  -- the upper part: column j, offset 1 + i (symmetry of M)
  have hup : (∑ i ∈ Finset.range ((pmN r) - (j + 1)), |MR r T1 j (j + 1 + i)|) * 2 ^ (2 * P) ≤
      ∑ i0 ∈ Finset.range ((pmN r) - j), (if 0 < i0 then (UE r j i0 : ℝ) else 0) := by
    rw [Finset.sum_mul, show (pmN r) - j = ((pmN r) - (j + 1)) + 1 by omega, Finset.sum_range_succ']
    simp only [lt_irrefl, if_false, add_zero, Nat.succ_pos, if_true, Nat.lt_irrefl]
    apply Finset.sum_le_sum; intro i hi
    have hi' : j + 1 + i < (pmN r) := by simp at hi; omega
    rw [MR_symm r T1 hsym j (j + 1 + i) hj hi']
    have := qcEntry_bound r T1 j (1 + i) (by omega) (hT1c j hj) hB hPhs
    rw [show j + (1 + i) = j + 1 + i by omega] at this
    rw [show i + 1 = 1 + i by omega]
    exact this
  -- the fold value as the two parts
  have hA : ∀ s ∈ Finset.range (pmN r), (((List.range' 0 ((pmN r) - s)).map (fun i0 => (if s + i0 = j then UE r s i0 else 0) +
      (if 0 < i0 ∧ s = j then UE r s i0 else 0))).sum : ℝ) ≥
      (if s ≤ j then (UE r s (j - s) : ℝ) else 0) + (if s = j then ∑ i0 ∈ Finset.range ((pmN r) - j),
        (if 0 < i0 then (UE r j i0 : ℝ) else 0) else 0) := by
    intro s hs
    have hsn : s < (pmN r) := Finset.mem_range.mp hs
    rw [Nat.cast_list_sum, List.map_map, list_sum_range']
    simp only [Function.comp_apply, Nat.cast_add, Finset.sum_add_distrib]
    apply add_le_add
    · by_cases hsj : s ≤ j
      · rw [if_pos hsj, Finset.sum_eq_single (j - s)]
        · simp [show s + (j - s) = j by omega]
        · intro b _ hb; simp only [show ¬ (s + b = j) by omega, if_false, Nat.cast_zero]
        · intro h; simp at h; omega
      · rw [if_neg hsj]
        apply le_of_eq; symm
        apply Finset.sum_eq_zero; intro b _; simp only [show ¬ (s + b = j) by omega, if_false, Nat.cast_zero]
    · by_cases hsj : s = j
      · subst hsj
        rw [if_pos rfl]; apply le_of_eq
        apply Finset.sum_congr rfl; intro i0 _
        by_cases h : 0 < i0 <;> simp [h]
      · rw [if_neg hsj]; apply le_of_eq; symm
        apply Finset.sum_eq_zero; intro b _; simp [hsj]
  have hsum := Finset.sum_le_sum hA
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range, hj, if_true] at hsum
  simp only [Function.comp_apply]
  linarith [hlow, hup, hsum]

/-- **|xᵀ M x| ≤ (q1 / 2^Q) ‖x‖²** -/
theorem quad_M_le (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hsym : ∀ i j, T1 i j = T1 j i)
    (hT1c : ∀ s < pmN r, (denseCol r s).2.Mem (pmN r - s)
      (fun i0 => if h : s + i0 < pmN r ∧ s < pmN r then T1 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0))
    (hB : ∀ k < 4, ((pmB r)[k]!).Mem (pmN r) (BR r T1 k))
    (hPhs : ∀ k < 4, ((pmPhv r)[k]!).Mem (pmN r) (PhR r k)) (x : Fin (pmN r) → ℝ) :
    |∑ a : Fin (pmN r), ∑ b : Fin (pmN r), MR r T1 a.val b.val * x a * x b| ≤
      (pmQ1 r : ℝ) / 2 ^ Q * ∑ a : Fin (pmN r), x a ^ 2 := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  apply G2Num.Quad.quad_rowsum (fun a b : Fin (pmN r) => MR r T1 a.val b.val)
    (fun a b => MR_symm r T1 hsym a.val b.val a.isLt b.isLt)
  intro a
  have hrow := rowsum_M r T1 hsym hT1c hB hPhs a.val a.isLt
  have hsz : (pmFr r).2.size = pmN r :=
    (colFold_snd r (List.range' 0 (pmN r)) (0, Array.replicate (pmN r) 0) (fun s hs => by simp at hs; omega)
      (by simp)).1
  have hmax : (pmFr r).2[a.val]! ≤ (pmFr r).2.foldl max 0 := by
    have key := Array.foldl_induction (as := (pmFr r).2) (motive := fun k b => ∀ i < k, (pmFr r).2[i]! ≤ b)
      (init := 0) (f := max) (by intro i hi; omega) (by
        intro i b hb i' hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
        · exact le_trans (hb i' h) (le_max_left _ _)
        · subst h; simp [le_max_right])
    exact key a.val (by rw [hsz]; exact a.isLt)
  have hq1 : (pmQ1 r : ℝ) / 2 ^ Q = (((pmFr r).2.foldl max 0 : ℕ) : ℝ) / 2 ^ (2 * P) := by
    simp only [pmQ1]
    push_cast
    rw [SQ2P_cast]
    have := pow_Q2P
    rw [show (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P by rw [two_mul, pow_add]]
    field_simp
    nlinarith [this]
  rw [hq1, le_div_iff₀ hP2]
  have hrow' : (∑ b : Fin (pmN r), |MR r T1 a.val b.val|) * 2 ^ (2 * P) ≤ (((pmFr r).2[a.val]! : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun c => |MR r T1 a.val c|)]
    exact hrow
  have hm' : (((pmFr r).2[a.val]! : ℕ) : ℝ) ≤ (((pmFr r).2.foldl max 0 : ℕ) : ℝ) := by exact_mod_cast hmax
  linarith

end G2Num.CertSJ3Y
