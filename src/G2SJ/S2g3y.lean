/- generated from G2SJ.S2g3 9792cc47 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2g3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part g): the T1 part on the frame complement. With the real
frame Φ_k at J0, B = T1 Φ, C = Φᵀ B and D = C Φᵀ, the matrix M_rs = T1_rs - Σ_k (Φ_kr B_ks + B_kr Φ_ks) + Σ_k Φ_kr D_ks
(= (Qc T1 Qc)_rs, Qc = 1 - Φ Φᵀ) has the quadratic form of T1 on every x ⊥ Φ, is symmetric, and its entry (s + i0, s) is
bounded by qcEntry at scale 2^{2P} (the interval arithmetic of the stage: mulE, mdot, toPlo/toPhi, fdP/cdP).
-/
import G2SJ.S2f3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the exact product of an integer and an enclosed real: mulE gives its lower and upper ends -/
theorem mulE_encl (a lo hi : ℤ) (y : ℝ) (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ (hi : ℝ)) :
    ((mulE a lo hi).1 : ℝ) ≤ (a : ℝ) * y ∧ (a : ℝ) * y ≤ ((mulE a lo hi).2 : ℝ) := by
  unfold mulE
  split_ifs with ha
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hlo ha', mul_le_mul_of_nonneg_left hhi ha'⟩
  · have ha' : (a : ℝ) ≤ 0 := by have : a < 0 := not_le.mp ha; exact_mod_cast this.le
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hhi ha', mul_le_mul_of_nonpos_left hlo ha'⟩

/-- the real frame at J0, B = T1 Φ, C = Φᵀ B, D = C Φᵀ, and M -/
def PhR (r : R0) (k : ℕ) (i : ℕ) : ℝ := (((pmPhi r)[k]!)[i]! : ℝ) / 2 ^ P
def BR (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (k : ℕ) (s : ℕ) : ℝ :=
  if h : s < pmN r then ∑ j : Fin (pmN r), T1 ⟨s, h⟩ j * PhR r k j.val else 0
def CR (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (k l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (pmN r), PhR r k i * BR r T1 l i
def DR (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (k s : ℕ) : ℝ :=
  ∑ l ∈ Finset.range 4, CR r T1 k l * PhR r l s
def MR (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (a b : ℕ) : ℝ :=
  (if h : a < pmN r ∧ b < pmN r then T1 ⟨a, h.1⟩ ⟨b, h.2⟩ else 0) -
    ∑ k ∈ Finset.range 4, (PhR r k a * BR r T1 k b + BR r T1 k a * PhR r k b) +
    ∑ k ∈ Finset.range 4, PhR r k a * DR r T1 k b

/-- a fold of interval steps keeps an enclosure of the running sum of the step values -/
theorem fold_encl {α : Type} (step : ℤ × ℤ → α → ℤ × ℤ) (val : α → ℝ) : ∀ (l : List α) (acc : ℤ × ℤ) (v : ℝ),
    (acc.1 : ℝ) ≤ v → v ≤ (acc.2 : ℝ) →
    (∀ acc' v' x, x ∈ l → (acc'.1 : ℝ) ≤ v' → v' ≤ (acc'.2 : ℝ) →
      ((step acc' x).1 : ℝ) ≤ v' + val x ∧ v' + val x ≤ ((step acc' x).2 : ℝ)) →
    ((l.foldl step acc).1 : ℝ) ≤ v + (l.map val).sum ∧ v + (l.map val).sum ≤ ((l.foldl step acc).2 : ℝ) := by
  intro l
  induction l with
  | nil => intro acc v h1 h2 _; simpa using ⟨h1, h2⟩
  | cons x l ih =>
    intro acc v h1 h2 hs
    obtain ⟨a1, a2⟩ := hs acc v x (List.mem_cons_self) h1 h2
    have := ih (step acc x) (v + val x) a1 a2 (fun acc' v' y hy => hs acc' v' y (List.mem_cons_of_mem x hy))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    constructor <;> linarith [this.1, this.2]

/-- the D fold of qcCol -/
def dsFold (Phi : Array (Array Int)) (Cm : Array (Array (Int × Int))) (s k : Nat) : Int × Int :=
  (List.range' 0 4).foldl (fun (acc : Int × Int) l =>
      let (a, b) := mulE ((Array.range 4).map (fun k => (Phi[k]!)[s]!))[l]! (Cm[k]!)[l]!.1 (Cm[k]!)[l]!.2
      (acc.1 + a, acc.2 + b)) (0, 0)

theorem qcCol_eq (Phi : Array (Array Int)) (B : Array IVec) (Cm : Array (Array (Int × Int))) (s : Nat) :
    qcCol Phi B Cm s = ((Array.range 4).map (fun k => (B[k]!.lo[s]!, B[k]!.hi[s]!)),
      (Array.range 4).map (fun k => (Phi[k]!)[s]!),
      (Array.range 4).map (fun k => (fdP (dsFold Phi Cm s k).1, cdP (dsFold Phi Cm s k).2))) := rfl

/-- the main fold of qcEntry, for a column triple (Bs, Ps, Ds) -/
def qeStep (Phi : Array (Array Int)) (B : Array IVec) (Bs : Array (Int × Int)) (Ps : Array Int) (Ds : Array (Int × Int))
    (rr : Nat) (acc : Int × Int) (k : Nat) : Int × Int :=
  let pr := (Phi[k]!)[rr]!
  let (a1, b1) := mulE pr Bs[k]!.1 Bs[k]!.2
  let (a2, b2) := mulE Ps[k]! B[k]!.lo[rr]! B[k]!.hi[rr]!
  let (a3, b3) := mulE pr Ds[k]!.1 Ds[k]!.2
  (acc.1 - b1 - b2 + a3, acc.2 - a1 - a2 + b3)

theorem qcEntry_eq (Phi : Array (Array Int)) (B : Array IVec) (Cm : Array (Array (Int × Int))) (T1c : IVec) (s i0 : Nat) :
    qcEntry Phi B (qcCol Phi B Cm s) T1c s i0 =
      let q := (List.range' 0 4).foldl (qeStep Phi B ((Array.range 4).map (fun k => (B[k]!.lo[s]!, B[k]!.hi[s]!)))
        ((Array.range 4).map (fun k => (Phi[k]!)[s]!))
        ((Array.range 4).map (fun k => (fdP (dsFold Phi Cm s k).1, cdP (dsFold Phi Cm s k).2))) (s + i0))
        (T1c.lo[i0]! * SP, T1c.hi[i0]! * SP)
      max q.1.natAbs q.2.natAbs := rfl

/-- an integer interval enclosing v bounds |v| by the larger absolute end -/
theorem abs_le_natAbs_max (lo hi : ℤ) (v : ℝ) (h1 : (lo : ℝ) ≤ v) (h2 : v ≤ (hi : ℝ)) :
    |v| ≤ ((max lo.natAbs hi.natAbs : ℕ) : ℝ) := by
  have e1 : ((lo.natAbs : ℕ) : ℝ) = |(lo : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have e2 : ((hi.natAbs : ℕ) : ℝ) = |(hi : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have m1 : ((lo.natAbs : ℕ) : ℝ) ≤ ((max lo.natAbs hi.natAbs : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have m2 : ((hi.natAbs : ℕ) : ℝ) ≤ ((max lo.natAbs hi.natAbs : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [abs_le]
  constructor
  · have := neg_abs_le (lo : ℝ); linarith
  · have := le_abs_self (hi : ℝ); linarith

end G2Num.CertSJ3Y
