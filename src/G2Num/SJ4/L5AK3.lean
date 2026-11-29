/- generated (mode n2s4c) from L5AK3.lean a21a6102 -/
/-
G2Num.SJ4.L5AK3 (kernel-only; L5.2 applyK for core 5c, part 3): `applyK_holds : stmt_L52_applyK`. Invariants over applyK's five
loops (kinds, orders, i, j, k): the caches hold their values or nothing (CDX, CYS, CZS), and the accumulator encloses the partial
Leibniz sum (AccInv), nonempty after the first k-step; each kind's output entry for order n encloses leibnizR.
-/
import G2Num.SJ4.L5AK2

set_option autoImplicit false

namespace G2Num.CertSJ4.L5

open G2Num.PilotS4c

abbrev AKk := Array (Option IVec) × Array (Option IVec) × ℕ × Array (Array IVec)
abbrev AKo := Array (Option IVec) × Array (Option IVec) × ℕ × Array (Option IVec) × Array IVec
abbrev AKi := Array (Option IVec) × Array (Option IVec) × ℕ × Array (Option IVec) × Option IVec

theorem kf1_lt (F : OpFam) (kd : Kind) : kf1 F kd < 2 := by
  unfold kf1; cases kd <;> split <;> simp [Kind.f1, Kind.f2]

theorem kf2_lt (F : OpFam) (kd : Kind) : kf2 F kd < 2 := by
  unfold kf2; cases kd <;> split <;> simp [Kind.f1, Kind.f2]

theorem CDX_empty (F : OpFam) (x : IVec) (m1 : ℕ) : CDX F x m1 (Array.replicate m1 none) := by
  refine ⟨Array.size_replicate, fun l hl => Or.inl ?_⟩
  rw [getElem!_pos _ _ (by simpa using hl)]
  simp

theorem CYS_empty (F : OpFam) (x : IVec) (m1 : ℕ) : CYS F x m1 (Array.replicate (2 * m1 * m1) none) := by
  refine ⟨Array.size_replicate, fun f hf k hk l hl => Or.inl ?_⟩
  have hlt : (f * m1 + k) * m1 + l < 2 * m1 * m1 := idx3_lt hf hk hl
  rw [getElem!_pos _ _ (by simpa using hlt)]
  simp

theorem getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (v : α) {i : ℕ} (hi : i < a.size) :
    (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos (a.push v) i (by simp; omega), getElem!_pos a i hi, Array.getElem_push_lt]

theorem getElem!_push_eq {α : Type} [Inhabited α] (a : Array α) (v : α) : (a.push v)[a.size]! = v := by
  rw [getElem!_pos (a.push v) a.size (by simp), Array.getElem_push_eq]

end G2Num.CertSJ4.L5
