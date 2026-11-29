/- generated from G2SJ.S2k3 fd4fd84e (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2k3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part k): the second-order and remainder terms. From applyK on the
unit box (PT at order 2, BL at order 3) the row sums of |X2|/2 and |X3|/6 are at most rT2 and rT3 (scale 2^P); so for |t| ≤ h,
t²/2 xᵀ X2 x + t³/6 xᵀ X3 x ≤ h² (t2 / 2^Q) ‖x‖² (G2Num.Quad.quad_rowsum on X2/2 + t X3/6).
-/
import G2SJ.S2j3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the maximum fold bounds every term (Int) -/
theorem le_foldl_max_int (g : ℕ → ℤ) : ∀ (l : List ℕ) (a : ℤ) (x : ℕ), x ∈ l → g x ≤ l.foldl (fun a rr => max a (g rr)) a := by
  have base : ∀ (l : List ℕ) (b : ℤ), b ≤ l.foldl (fun a rr => max a (g rr)) b := by
    intro l; induction l with
    | nil => intro b; simp
    | cons z l ih => intro b; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
  intro l
  induction l with
  | nil => intro a x hx; simp at hx
  | cons y l ih =>
    intro a x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst h; exact le_trans (le_max_right _ _) (base l _)
    · exact ih _ x h

/-- the unit box encloses every vector with entries in [-1, 1] -/
theorem box_mem (r : R0) (y : ℕ → ℝ) (hy : ∀ i < pmN r, |y i| ≤ 1) : (pmBox r).Mem (pmN r) y := by
  refine ⟨by simp [pmBox], by simp [pmBox], fun i hi => ?_⟩
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have h := hy i hi
  rw [abs_le] at h
  have hlo : (Array.replicate (pmN r) (-SP))[i]! = -SP := by simp [hi]
  have hhi : (Array.replicate (pmN r) SP)[i]! = SP := by simp [hi]
  show ((Array.replicate (pmN r) (-SP))[i]! : ℝ) ≤ y i * 2 ^ P ∧ y i * 2 ^ P ≤ ((Array.replicate (pmN r) SP)[i]! : ℝ)
  rw [hlo, hhi]
  push_cast
  rw [SP_cast]
  constructor <;> nlinarith

/-- the row sum of |X| from an enclosure of X y on the unit box -/
theorem rowsum_of_box (r : R0) (X : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (o : IVec) (m : ℕ) (hm : 0 < m)
    (hbox : ∀ y : ℕ → ℝ, (∀ i < pmN r, |y i| ≤ 1) →
      o.Mem (pmN r) (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), X ⟨i, h⟩ j * y j.val else 0))
    (i : Fin (pmN r)) : (∑ j, |X i j|) / m * 2 ^ P ≤ (((IVec.divN m o).absMax)[i.val]! : ℝ) := by
  set y : ℕ → ℝ := fun j => if h : j < pmN r then (if 0 ≤ X i ⟨j, h⟩ then 1 else -1) else 0 with hy
  have hy1 : ∀ j < pmN r, |y j| ≤ 1 := by
    intro j hj; simp only [hy, hj, dif_pos]; split_ifs <;> simp
  have hd := IVec.mem_divN m hm (hbox y hy1)
  have ha := IVec.mem_absMax hd i.isLt
  have hs : ∑ j : Fin (pmN r), X i j * y j.val = ∑ j, |X i j| := by
    apply Finset.sum_congr rfl; intro j _
    simp only [hy, j.isLt, dif_pos, Fin.eta]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.mp h)]; ring
  simp only [i.isLt, dif_pos, Fin.eta, hs] at ha
  have hnn : 0 ≤ (∑ j, |X i j|) / m := by positivity
  rw [abs_of_nonneg hnn] at ha
  exact ha

/-- **the second-order and remainder terms** -/
theorem t2_part (r : R0) (X2 X3 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hs2 : ∀ i j, X2 i j = X2 j i)
    (hs3 : ∀ i j, X3 i j = X3 j i)
    (hb2 : ∀ y : ℕ → ℝ, (∀ i < pmN r, |y i| ≤ 1) → ((applyK r.PT (pmBox r) #[.S] #[2]).1[0]!)[0]!.Mem (pmN r)
      (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), X2 ⟨i, h⟩ j * y j.val else 0))
    (hb3 : ∀ y : ℕ → ℝ, (∀ i < pmN r, |y i| ≤ 1) → ((applyK r.BL (pmBox r) #[.S] #[3]).1[0]!)[0]!.Mem (pmN r)
      (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), X3 ⟨i, h⟩ j * y j.val else 0))
    (t : ℝ) (ht : |t| ≤ (r.c.h : ℝ) / 2 ^ Q) (x : Fin (pmN r) → ℝ) :
    t ^ 2 / 2 * (∑ a, ∑ b, X2 a b * x a * x b) + t ^ 3 / 6 * (∑ a, ∑ b, X3 a b * x a * x b) ≤
      ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q) * ∑ a, x a ^ 2 := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hh0 : 0 ≤ (r.c.h : ℝ) / 2 ^ Q := le_trans (abs_nonneg t) ht
  -- t2 / 2^Q = t2P / 2^P
  have ht2 : (pmT2 r : ℝ) / 2 ^ Q = (pmT2P r : ℝ) / 2 ^ P := by
    simp only [pmT2]; push_cast
    rw [SQP_cast, div_eq_div_iff hQ.ne' hP.ne', mul_assoc, pow_QP]
  -- the row bound of N = X2/2 + t X3/6
  have hrow : ∀ i : Fin (pmN r), ∑ j, |X2 i j / 2 + t / 6 * X3 i j| ≤ (pmT2 r : ℝ) / 2 ^ Q := by
    intro i
    have r2 : (∑ j, |X2 i j|) / (2 : ℕ) * 2 ^ P ≤ ((pmRT2 r)[i.val]! : ℝ) := rowsum_of_box r X2 _ 2 (by norm_num) hb2 i
    have r3 : (∑ j, |X3 i j|) / (6 : ℕ) * 2 ^ P ≤ ((pmRT3 r)[i.val]! : ℝ) := rowsum_of_box r X3 _ 6 (by norm_num) hb3 i
    push_cast at r2 r3
    have hmax : (pmRT2 r)[i.val]! + cdQ ((pmRT3 r)[i.val]! * r.c.h) ≤ pmT2P r :=
      le_foldl_max_int (fun rr => (pmRT2 r)[rr]! + cdQ ((pmRT3 r)[rr]! * r.c.h)) (List.range' 0 (pmN r)) 0 i.val
        (by simp [i.isLt])
    have hcd := le_cdQ ((pmRT3 r)[i.val]! * r.c.h)
    have hmax' : ((pmRT2 r)[i.val]! : ℝ) + ((pmRT3 r)[i.val]! : ℝ) * (r.c.h : ℝ) / 2 ^ Q ≤ (pmT2P r : ℝ) := by
      have h1 : (((pmRT2 r)[i.val]! + cdQ ((pmRT3 r)[i.val]! * r.c.h) : ℤ) : ℝ) ≤ (pmT2P r : ℝ) := by exact_mod_cast hmax
      push_cast at h1 hcd
      linarith
    have h1 : ∑ j, |X2 i j / 2 + t / 6 * X3 i j| ≤ (∑ j, |X2 i j|) / 2 + |t| * ((∑ j, |X3 i j|) / 6) := by
      have e : (∑ j, |X2 i j|) / 2 + |t| * ((∑ j, |X3 i j|) / 6) = ∑ j, (|X2 i j| / 2 + |t| * (|X3 i j| / 6)) := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      rw [e]
      apply Finset.sum_le_sum; intro j _
      calc |X2 i j / 2 + t / 6 * X3 i j| ≤ |X2 i j / 2| + |t / 6 * X3 i j| := abs_add_le _ _
        _ = |X2 i j| / 2 + |t| * (|X3 i j| / 6) := by
          rw [abs_div, abs_mul, abs_div, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; ring
    have a1 : (∑ j, |X2 i j|) / 2 ≤ ((pmRT2 r)[i.val]! : ℝ) / 2 ^ P := by rw [le_div_iff₀ hP]; exact r2
    have a2 : |t| * ((∑ j, |X3 i j|) / 6) ≤ ((r.c.h : ℝ) / 2 ^ Q) * (((pmRT3 r)[i.val]! : ℝ) / 2 ^ P) :=
      mul_le_mul ht (by rw [le_div_iff₀ hP]; exact r3) (by positivity) hh0
    have a3 : ((pmRT2 r)[i.val]! : ℝ) / 2 ^ P + ((r.c.h : ℝ) / 2 ^ Q) * (((pmRT3 r)[i.val]! : ℝ) / 2 ^ P) ≤
        (pmT2P r : ℝ) / 2 ^ P := by
      have e : ((pmRT2 r)[i.val]! : ℝ) / 2 ^ P + ((r.c.h : ℝ) / 2 ^ Q) * (((pmRT3 r)[i.val]! : ℝ) / 2 ^ P) =
          (((pmRT2 r)[i.val]! : ℝ) + ((pmRT3 r)[i.val]! : ℝ) * (r.c.h : ℝ) / 2 ^ Q) / 2 ^ P := by ring
      rw [e]
      exact div_le_div_of_nonneg_right hmax' hP.le
    rw [ht2]
    linarith [h1, a1, a2, a3]
  -- quad_rowsum on N
  have hq := G2Num.Quad.quad_rowsum (fun a b : Fin (pmN r) => X2 a b / 2 + t / 6 * X3 a b)
    (fun a b => by simp only [hs2 a b, hs3 a b]) _ hrow x
  have hN : t ^ 2 / 2 * (∑ a, ∑ b, X2 a b * x a * x b) + t ^ 3 / 6 * (∑ a, ∑ b, X3 a b * x a * x b) =
      t ^ 2 * ∑ a, ∑ b, (X2 a b / 2 + t / 6 * X3 a b) * x a * x b := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hN]
  have ht2nn : (0 : ℝ) ≤ (pmT2 r : ℝ) / 2 ^ Q := by
    have base : ∀ (l : List ℕ) (b : ℤ),
        b ≤ l.foldl (fun a rr => max a ((pmRT2 r)[rr]! + cdQ ((pmRT3 r)[rr]! * r.c.h))) b := by
      intro l; induction l with
      | nil => intro b; simp
      | cons z l ih => intro b; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
    have h0 : (0 : ℤ) ≤ pmT2P r := base _ 0
    have h0' : (0 : ℝ) ≤ (pmT2P r : ℝ) := by exact_mod_cast h0
    rw [ht2]; positivity
  have hx2 : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have habs := (abs_le.mp hq).2
  have htt : t ^ 2 ≤ ((r.c.h : ℝ) / 2 ^ Q) ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  calc t ^ 2 * ∑ a, ∑ b, (X2 a b / 2 + t / 6 * X3 a b) * x a * x b ≤ t ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q * ∑ a, x a ^ 2) :=
        mul_le_mul_of_nonneg_left habs (sq_nonneg t)
    _ ≤ ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q * ∑ a, x a ^ 2) :=
        mul_le_mul_of_nonneg_right htt (by positivity)
    _ = ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q) * ∑ a, x a ^ 2 := by ring

end G2Num.CertSJ3Y
