/- generated (mode n2s4c) from L5AK4.lean 5eb8deb8 -/
/-
G2Num.SJ4.L5AK4 (kernel-only; L5.2 applyK for core 5c, part 4): `applyK_holds : stmt_L52_applyK`. Invariants over applyK's five loops
(kinds, orders, i, j, k): the caches hold their values or nothing (CDX, CYS, CZS), the accumulator encloses the partial Leibniz sum
(AccInv, nonempty after the first k-step), and each kind's output entry for order n encloses leibnizR.
-/
import G2Num.SJ4.L5AK3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.L5

open G2Num.PilotS4c

/-- the partial Leibniz sums: all i' < i; for fixed i all j' < j; for fixed i, j all k' < k -/
def sumI (F : OpFam) (f1 f2 nn : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i0 : ℕ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range i0, ∑ j ∈ Finset.range (nn + 1 - i), ∑ k ∈ Finset.range (nn + 1 - i - j),
    termR F f1 f2 nn i j k dl dr a1 a2 ξ r
def sumJ (F : OpFam) (f1 f2 nn : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i j0 : ℕ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range j0, ∑ k ∈ Finset.range (nn + 1 - i - j), termR F f1 f2 nn i j k dl dr a1 a2 ξ r
def sumK (F : OpFam) (f1 f2 nn : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i j k0 : ℕ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range k0, termR F f1 f2 nn i j k dl dr a1 a2 ξ r

theorem accInv_congr {n : ℕ} {acc : Option IVec} {S S' : ℕ → ℝ} (h : ∀ r, S r = S' r) (hA : AccInv n acc S) :
    AccInv n acc S' := by
  have e : S = S' := funext h
  rw [← e]; exact hA

/-- the i-loop invariant -/
def InvI (F : OpFam) (x : IVec) (n m1 f1 f2 nn : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i : ℕ)
    (s : AKi) : Prop :=
  CDX F x m1 s.1 ∧ CYS F x m1 s.2.1 ∧ CZS F x m1 f1 f2 s.2.2.2.1 ∧
    AccInv n s.2.2.2.2 (sumI F f1 f2 nn dl dr a1 a2 ξ i) ∧ (0 < i → s.2.2.2.2 ≠ none)

/-- the j-loop invariant (inside step i) -/
def InvJ (F : OpFam) (x : IVec) (n m1 f1 f2 nn : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i j : ℕ)
    (s : AKi) : Prop :=
  CDX F x m1 s.1 ∧ CYS F x m1 s.2.1 ∧ CZS F x m1 f1 f2 s.2.2.2.1 ∧
    AccInv n s.2.2.2.2 (fun r => sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r) ∧
    (0 < i ∨ 0 < j → s.2.2.2.2 ≠ none)

/-- the k-loop invariant (inside steps i, j) -/
def InvK (F : OpFam) (x : IVec) (n m1 f1 f2 nn : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (i j k : ℕ)
    (s : AKi) : Prop :=
  CDX F x m1 s.1 ∧ CYS F x m1 s.2.1 ∧ CZS F x m1 f1 f2 s.2.2.2.1 ∧
    AccInv n s.2.2.2.2 (fun r => sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r +
      sumK F f1 f2 nn dl dr a1 a2 ξ i j k r) ∧
    (0 < i ∨ 0 < j ∨ 0 < k → s.2.2.2.2 ≠ none)

/-- the orders-loop invariant (inside kind q with flags f1, f2) -/
def InvO (F : OpFam) (x : IVec) (orders : Array ℕ) (n m1 f1 f2 : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ)
    (o : ℕ) (s : AKo) : Prop :=
  CDX F x m1 s.1 ∧ CYS F x m1 s.2.1 ∧ CZS F x m1 f1 f2 s.2.2.2.1 ∧ s.2.2.2.2.size = o ∧
    ∀ o' < o, (s.2.2.2.2[o']!).Mem n (leibnizR F f1 f2 orders[o']! dl dr a1 a2 ξ)

/-- the kinds-loop invariant -/
def InvKd (F : OpFam) (x : IVec) (kinds : Array Kind) (orders : Array ℕ) (n m1 : ℕ) (dl dr : ℕ → ℕ → ℝ)
    (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (q : ℕ) (s : AKk) : Prop :=
  CDX F x m1 s.1 ∧ CYS F x m1 s.2.1 ∧ s.2.2.2.size = q ∧
    ∀ q' < q, ∀ o < orders.size, ((s.2.2.2[q']!)[o]!).Mem n
      (leibnizR F (kf1 F kinds[q']!) (kf2 F kinds[q']!) orders[o]! dl dr a1 a2 ξ)

end G2Num.CertSJ4.L5
