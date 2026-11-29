/- G2Num.SJ3N.L5AK1 (generated from G2Num.L5AK1; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5CTa
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2Num.PilotS3c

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

end G2Num.CertSJ3N.L5
