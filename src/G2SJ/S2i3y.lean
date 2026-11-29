/- generated from G2SJ.S2i3 eb0829cc (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2i3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part i): the T1 part on the frame complement, completed. M has
the quadratic form of T1 on x ⊥ Φ and is symmetric; the rowAbs fold of colStep holds the symmetric-half row sums of the entry
bounds; so |xᵀ M x| ≤ (q1 / 2^Q) ‖x‖² (G2Num.Eigen.quad_rowsum).
-/
import G2SJ.S2h3y
import G2Num.Eigen2

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- on x ⊥ Φ the quadratic forms of M and T1 agree -/
theorem quad_M_orth (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (x : Fin (pmN r) → ℝ)
    (hx : ∀ k < 4, ∑ i : Fin (pmN r), PhR r k i.val * x i = 0) :
    ∑ a : Fin (pmN r), ∑ b : Fin (pmN r), MR r T1 a.val b.val * x a * x b =
      ∑ a : Fin (pmN r), ∑ b : Fin (pmN r), T1 a b * x a * x b := by
  have hfac : ∀ (f g : ℕ → ℝ), ∑ a : Fin (pmN r), ∑ b : Fin (pmN r), f a.val * g b.val * x a * x b =
      (∑ a : Fin (pmN r), f a.val * x a) * (∑ b : Fin (pmN r), g b.val * x b) := by
    intro f g
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  have e : ∀ a b : Fin (pmN r), MR r T1 a.val b.val * x a * x b = T1 a b * x a * x b -
      ∑ k ∈ Finset.range 4, (PhR r k a.val * BR r T1 k b.val * x a * x b + BR r T1 k a.val * PhR r k b.val * x a * x b) +
      ∑ k ∈ Finset.range 4, PhR r k a.val * DR r T1 k b.val * x a * x b := by
    intro a b
    simp only [MR, a.isLt, b.isLt, and_self, dif_pos, Fin.eta]
    have h1 : ∑ k ∈ Finset.range 4, (PhR r k a.val * BR r T1 k b.val * x a * x b + BR r T1 k a.val * PhR r k b.val * x a * x b) =
        (∑ k ∈ Finset.range 4, (PhR r k a.val * BR r T1 k b.val + BR r T1 k a.val * PhR r k b.val)) * x a * x b := by
      rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    have h2 : ∑ k ∈ Finset.range 4, PhR r k a.val * DR r T1 k b.val * x a * x b =
        (∑ k ∈ Finset.range 4, PhR r k a.val * DR r T1 k b.val) * x a * x b := by
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have z1a : ∀ k ∈ Finset.range 4, ∑ a : Fin (pmN r), ∑ b : Fin (pmN r), PhR r k a.val * BR r T1 k b.val * x a * x b = 0 := by
    intro k hk; rw [hfac (PhR r k) (BR r T1 k), hx k (Finset.mem_range.mp hk)]; ring
  have z1b : ∀ k ∈ Finset.range 4, ∑ a : Fin (pmN r), ∑ b : Fin (pmN r), BR r T1 k a.val * PhR r k b.val * x a * x b = 0 := by
    intro k hk; rw [hfac (BR r T1 k) (PhR r k), hx k (Finset.mem_range.mp hk)]; ring
  have z2 : ∀ k ∈ Finset.range 4, ∑ a : Fin (pmN r), ∑ b : Fin (pmN r), PhR r k a.val * DR r T1 k b.val * x a * x b = 0 := by
    intro k hk; rw [hfac (PhR r k) (DR r T1 k), hx k (Finset.mem_range.mp hk)]; ring
  have swap3 : ∀ F : Fin (pmN r) → Fin (pmN r) → ℕ → ℝ, (∀ k ∈ Finset.range 4, ∑ a, ∑ b, F a b k = 0) →
      ∑ a, ∑ b, ∑ k ∈ Finset.range 4, F a b k = 0 := by
    intro F hF
    calc _ = ∑ a, ∑ k ∈ Finset.range 4, ∑ b, F a b k := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ k ∈ Finset.range 4, ∑ a, ∑ b, F a b k := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero hF
  rw [swap3 _ z1a, swap3 _ z1b, swap3 _ z2]
  ring

/-- C is symmetric when T1 is -/
theorem CR_symm (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hsym : ∀ i j, T1 i j = T1 j i) (k l : ℕ) :
    CR r T1 k l = CR r T1 l k := by
  have h : ∀ k l, CR r T1 k l = ∑ i : Fin (pmN r), ∑ j : Fin (pmN r), PhR r k i.val * T1 i j * PhR r l j.val := by
    intro k l
    simp only [CR]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    simp only [BR, i.isLt, dif_pos, Fin.eta, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h, h, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [hsym]; ring

/-- M is symmetric when T1 is -/
theorem MR_symm (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hsym : ∀ i j, T1 i j = T1 j i) (a b : ℕ)
    (ha : a < pmN r) (hb : b < pmN r) : MR r T1 a b = MR r T1 b a := by
  have hD : ∑ k ∈ Finset.range 4, PhR r k a * DR r T1 k b = ∑ k ∈ Finset.range 4, PhR r k b * DR r T1 k a := by
    simp only [DR, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _
    rw [CR_symm r T1 hsym l k]; ring
  simp only [MR, ha, hb, and_self, dif_pos]
  rw [hsym, hD]
  congr 1
  congr 1
  apply Finset.sum_congr rfl; intro k _; ring

/-- the rowAbs update of one column -/
def rowStep (s : ℕ) (U : ℕ → ℕ) (ra : Array ℕ) (i0 : ℕ) : Array ℕ :=
  let u := U i0
  let ra := ra.set! (s + i0) (ra[s + i0]! + u)
  if i0 > 0 then ra.set! s (ra[s]! + u) else ra

theorem rowStep_spec (s : ℕ) (U : ℕ → ℕ) : ∀ (L : List ℕ) (ra : Array ℕ), (∀ i0 ∈ L, s + i0 < ra.size) →
    (L.foldl (rowStep s U) ra).size = ra.size ∧ ∀ j, j < ra.size → (L.foldl (rowStep s U) ra)[j]! =
      ra[j]! + (L.map (fun i0 => (if s + i0 = j then U i0 else 0) + (if 0 < i0 ∧ s = j then U i0 else 0))).sum := by
  intro L
  induction L with
  | nil => intro ra _; simp
  | cons i0 L ih =>
    intro ra hL
    have hi0 : s + i0 < ra.size := hL i0 List.mem_cons_self
    have hs : s < ra.size := by omega
    have hsz : (rowStep s U ra i0).size = ra.size := by
      unfold rowStep; split_ifs <;> simp [G2S4a.LimbCol.size_setb]
    obtain ⟨h1, h2⟩ := ih (rowStep s U ra i0) (fun x hx => by rw [hsz]; exact hL x (List.mem_cons_of_mem i0 hx))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨by rw [h1, hsz], fun j hj => ?_⟩
    rw [h2 j (by rw [hsz]; exact hj)]
    have hstep : (rowStep s U ra i0)[j]! = ra[j]! + ((if s + i0 = j then U i0 else 0) + (if 0 < i0 ∧ s = j then U i0 else 0)) := by
      simp only [rowStep]
      by_cases hp : i0 > 0
      · have hne : s + i0 ≠ s := by omega
        rw [if_pos hp, G2S4a.LimbCol.setb_get', G2S4a.LimbCol.size_setb]
        by_cases hsj : s = j
        · subst hsj
          rw [if_pos ⟨rfl, hs⟩, G2S4a.LimbCol.setb_get', if_neg (fun h => hne h.1), if_neg hne, if_pos ⟨hp, rfl⟩]
          ring
        · rw [if_neg (fun h => hsj h.1), G2S4a.LimbCol.setb_get']
          by_cases hij : s + i0 = j
          · rw [if_pos ⟨hij, hj⟩, if_pos hij, if_neg (fun h => hsj h.2), ← hij]
            ring
          · rw [if_neg (fun h => hij h.1), if_neg hij, if_neg (fun h => hsj h.2)]
            ring
      · rw [if_neg hp, G2S4a.LimbCol.setb_get']
        by_cases hij : s + i0 = j
        · rw [if_pos ⟨hij, hj⟩, if_pos hij, if_neg (fun h => hp h.1), ← hij]
          ring
        · rw [if_neg (fun h => hij h.1), if_neg hij, if_neg (fun h => hp h.1)]
          ring
    rw [hstep]; ring

end G2Num.CertSJ3Y
