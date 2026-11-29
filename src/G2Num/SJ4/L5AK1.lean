/- generated (mode n2s4c) from L5AK1.lean 7acebe2b -/
/-
G2Num.SJ4.L5AK1 (kernel-only; L5.2 applyK for core 5c, part 1): invariant lemmas for forIn loops in Id over lists, arrays and ranges
(the element at step q is l[q]!, arr[q]!, or q), and a first use on applyK: the output has one entry per kind.
-/
import G2Num.SJ4.L5StmtsF

set_option autoImplicit false

namespace G2Num.CertSJ4.L5

open G2Num.PilotS4c

/-- an invariant P q over the steps of a forIn over a list in Id, each step a yield -/
theorem forIn_inv_list {α β : Type} [Inhabited α] (l : List α) (P : ℕ → β → Prop) (f : α → β → Id (ForInStep β)) :
    ∀ (n : ℕ) (b : β), n ≤ l.length → P n b →
      (∀ q < l.length, ∀ b, P q b → ∃ b', f l[q]! b = pure (ForInStep.yield b') ∧ P (q + 1) b') →
      P l.length (Id.run (forIn (l.drop n) b f)) := by
  intro n
  induction h : l.length - n generalizing n with
  | zero =>
    intro b hn hP _
    have hn' : n = l.length := by omega
    subst hn'
    rw [List.drop_length]
    exact hP
  | succ d ih =>
    intro b hn hP hs
    have hlt : n < l.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.forIn_cons]
    obtain ⟨b', hb', hP'⟩ := hs n hlt b hP
    have e : l[n]! = l[n] := getElem!_pos l n hlt
    rw [e] at hb'
    rw [hb']
    exact ih (n + 1) (by omega) b' (by omega) hP' hs

theorem forIn_inv_arr {α β : Type} [Inhabited α] (arr : Array α) (P : ℕ → β → Prop) (f : α → β → Id (ForInStep β)) (b : β)
    (h0 : P 0 b) (hs : ∀ q < arr.size, ∀ b, P q b → ∃ b', f arr[q]! b = pure (ForInStep.yield b') ∧ P (q + 1) b') :
    P arr.size (Id.run (forIn arr b f)) := by
  rw [← Array.forIn_toList]
  have h := forIn_inv_list arr.toList P f 0 b (Nat.zero_le _) h0 (fun q hq b hb => by
    rw [Array.length_toList] at hq
    have e : arr.toList[q]! = arr[q]! := by
      rw [getElem!_pos arr.toList q (by simpa using hq), getElem!_pos arr q hq]; simp
    rw [e]; exact hs q hq b hb)
  rw [List.drop_zero, Array.length_toList] at h
  exact h

theorem forIn_inv_range {β : Type} (n : ℕ) (P : ℕ → β → Prop) (f : ℕ → β → Id (ForInStep β)) (b : β)
    (h0 : P 0 b) (hs : ∀ q < n, ∀ b, P q b → ∃ b', f q b = pure (ForInStep.yield b') ∧ P (q + 1) b') :
    P n (Id.run (forIn [:n] b f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one]
  have h := forIn_inv_list (List.range' 0 n) P f 0 b (Nat.zero_le _) (by simpa using h0) (fun q hq b hb => by
    rw [List.length_range'] at hq
    have e : (List.range' 0 n)[q]! = q := by
      rw [getElem!_pos (List.range' 0 n) q (by simpa using hq)]; simp
    rw [e]; exact hs q hq b hb)
  rw [List.drop_zero, List.length_range'] at h
  exact h

/-- applyK returns one entry per kind (test of the invariant lemmas on applyK's outer loop) -/
theorem applyK_size (F : OpFam) (x : IVec) (kinds : Array Kind) (orders : Array Nat) :
    (applyK F x kinds orders).1.size = kinds.size := by
  show (fun s : Array (Option IVec) × Array (Option IVec) × Nat × Array (Array IVec) => s.2.2.2.size = kinds.size)
    (Id.run (forIn kinds _ _))
  refine forIn_inv_arr kinds (fun q (s : Array (Option IVec) × Array (Option IVec) × Nat × Array (Array IVec)) =>
    s.2.2.2.size = q) _ _ rfl (fun q _ b hb => ⟨_, rfl, ?_⟩)
  simp only [Array.size_push]
  rw [hb]

end G2Num.CertSJ4.L5
