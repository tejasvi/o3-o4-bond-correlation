/- generated from G2SJ.S2b3 4483ff66 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2b3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part b): the exact Gram matrix of the Eckart-Young vectors and
f ≥ ‖V Vᵀ - 1‖_F (point inner products are exact, mdot; f2 is the exact squared deviation at scale 2^{2Q}; ceilSqrt rounds up).
-/
import G2SJ.S2a3y
import G2SJ.Spec3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- a left fold of additions is the start plus the sum (Nat) -/
theorem foldl_add_nat {α : Type} (f : α → ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun s x => s + f x) a = a + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

/-- a left fold of additions is the start plus the sum (Int) -/
theorem foldl_add_int {α : Type} (f : α → ℤ) : ∀ (l : List α) (a : ℤ),
    l.foldl (fun s x => s + f x) a = a + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

/-- the inner-product fold of two point vectors keeps its two ends equal -/
theorem mdot_point_fold (a b : Array ℤ) : ∀ (l : List ℕ) (s : ℤ × ℤ), s.1 = s.2 →
    (l.foldl (fun s i => mdotStep (IVec.ofPoint a) (IVec.ofPoint b) i s) s).1 =
      (l.foldl (fun s i => mdotStep (IVec.ofPoint a) (IVec.ofPoint b) i s) s).2 := by
  intro l
  induction l with
  | nil => intro s hs; exact hs
  | cons i l ih =>
    intro s hs
    simp only [List.foldl_cons]
    apply ih
    simp [mdotStep, IVec.ofPoint, hs]

/-- the inner product of two point vectors is exact -/
theorem mdot_point_exact (a b : Array ℤ) (n : ℕ) (ha : a.size = n) (hb : b.size = n) :
    ((mdot (IVec.ofPoint a) (IVec.ofPoint b)).lo : ℝ) =
      (∑ i ∈ Finset.range n, (a[i]! : ℝ) / 2 ^ P * ((b[i]! : ℝ) / 2 ^ P)) * 2 ^ Q := by
  have hma : (IVec.ofPoint a).Mem n (fun i => (a[i]! : ℝ) / 2 ^ P) := by rw [← ha]; exact IVec.mem_ofPoint a
  have hmb : (IVec.ofPoint b).Mem n (fun i => (b[i]! : ℝ) / 2 ^ P) := by rw [← hb]; exact IVec.mem_ofPoint b
  obtain ⟨h1, h2⟩ := mem_mdot hma hmb
  have heq : (mdot (IVec.ofPoint a) (IVec.ofPoint b)).lo = (mdot (IVec.ofPoint a) (IVec.ofPoint b)).hi := by
    rw [mdot_spec]
    exact congrArg (· * SQ2P) (mdot_point_fold a b _ (0, 0) rfl)
  rw [← heq] at h2
  linarith

/-- the Eckart-Young vectors as a real matrix and their values (rows k < m) -/
def Vr (r : R0) : Matrix (Fin (pmM r)) (Fin (pmN r)) ℝ := fun k i => ((r.Vm[k.val]!)[i.val]! : ℝ) / 2 ^ P
def Lr (r : R0) : Fin (pmM r) → ℝ := fun k => (r.Lam[k.val]! : ℝ) / 2 ^ Q

/-- every Eckart-Young vector has n entries (stage "point data shape") -/
def VShape (r : R0) : Prop := ∀ k < pmM r, (r.Vm[k]!).size = pmN r

theorem vshape_of_ok (r : R0) (f : R1) (h : pmShapeOk r f = true) : VShape r := by
  intro k hk
  simp only [pmShapeOk, Bool.and_eq_true, Array.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have := h3 k (by simpa [pmM] using hk)
  have hk2 : k < r.Vm.size := by simpa [pmM] using hk
  simp only [Array.getElem!_eq_getD, Array.getD, dif_pos hk2]
  exact this

/-- the Gram matrix of the stage is the exact Gram matrix V Vᵀ at scale 2^Q -/
theorem gram_eq (r : R0) (hV : VShape r) (k l : Fin (pmM r)) :
    (((pmG r)[k.val]!)[l.val]! : ℝ) = (Vr r * (Vr r).transpose) k l * 2 ^ Q := by
  have hk := k.isLt
  have hl := l.isLt
  have hvk : (pmVv r)[k.val]! = IVec.ofPoint r.Vm[k.val]! := by
    simp [pmVv, Array.getElem!_eq_getD, Array.getD, pmM] at hk ⊢; simp [hk]
  have hvl : (pmVv r)[l.val]! = IVec.ofPoint r.Vm[l.val]! := by
    simp [pmVv, Array.getElem!_eq_getD, Array.getD, pmM] at hl ⊢; simp [hl]
  have hG : ((pmG r)[k.val]!)[l.val]! = (mdot (pmVv r)[k.val]! (pmVv r)[l.val]!).lo := by
    simp [pmG, Array.getElem!_eq_getD, Array.getD, hk, hl]
  rw [hG, hvk, hvl, mdot_point_exact _ _ (pmN r) (hV k.val hk) (hV l.val hl), Matrix.mul_apply]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((r.Vm[k.val]!)[i]! : ℝ) / 2 ^ P * (((r.Vm[l.val]!)[i]! : ℝ) / 2 ^ P))]
  rfl

/-- the squared deviation fold as a double sum -/
theorem pmF2_eq (r : R0) : (pmF2 r : ℝ) = ∑ k ∈ Finset.range (pmM r), ∑ l ∈ Finset.range (pmM r),
    ((if k = l then ((pmG r)[k]!)[l]! - SQ else ((pmG r)[k]!)[l]! : ℤ) : ℝ) ^ 2 := by
  have h : pmF2 r = ((List.range' 0 (pmM r)).map (fun k => ((List.range' 0 (pmM r)).map (fun l =>
      (if k == l then ((pmG r)[k]!)[l]! - SQ else ((pmG r)[k]!)[l]!).natAbs *
        (if k == l then ((pmG r)[k]!)[l]! - SQ else ((pmG r)[k]!)[l]!).natAbs)).sum)).sum := by
    simp only [pmF2, foldl_add_nat, zero_add]
  rw [h, Nat.cast_list_sum, List.map_map]
  rw [← list_sum_range']
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.cast_list_sum, List.map_map]
  rw [← list_sum_range']
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, beq_iff_eq, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  rw [abs_mul_abs_self, sq]

/-- **f ≥ ‖V Vᵀ - 1‖_F** (scale 2^Q) -/
theorem f_bound (r : R0) (hV : VShape r) :
    Real.sqrt (∑ i, ∑ j, ((Vr r * (Vr r).transpose) i j - (1 : Matrix (Fin (pmM r)) (Fin (pmM r)) ℝ) i j) ^ 2) ≤
      (pmFQ r : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hS : (pmF2 r : ℝ) = (∑ i : Fin (pmM r), ∑ j : Fin (pmM r),
      ((Vr r * (Vr r).transpose) i j - (1 : Matrix (Fin (pmM r)) (Fin (pmM r)) ℝ) i j) ^ 2) * (2 ^ Q) ^ 2 := by
    rw [pmF2_eq, Finset.sum_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range (pmM r),
      ((if k = l then ((pmG r)[k]!)[l]! - SQ else ((pmG r)[k]!)[l]! : ℤ) : ℝ) ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun l =>
      ((if i.val = l then ((pmG r)[i.val]!)[l]! - SQ else ((pmG r)[i.val]!)[l]! : ℤ) : ℝ) ^ 2)]
    apply Finset.sum_congr rfl
    intro j _
    have hg := gram_eq r hV i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, if_true]
      push_cast
      rw [hg, SQ_cast]
      ring
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [Matrix.one_apply_ne hij, hv, if_false]
      rw [hg]
      ring
  have hsq : Real.sqrt (pmF2 r : ℝ) ≤ (pmFQ r : ℝ) := by
    have := SI.sqrt_le_ceilSqrt (pmF2 r)
    simpa [pmFQ] using this
  rw [hS, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hQ)] at hsq
  rw [le_div_iff₀ hQ]
  exact hsq

end G2Num.CertSJ3Y
