/- G2Num.SJ3N.L5QbC (generated from G2Num.L5QbC; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5QbB
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c Finset

theorem list_range_map_sum (x : ℕ → ℝ) (n : ℕ) : ((List.range n).map x).sum = ∑ l ∈ Finset.range n, x l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem mem_foldl_list (wf : ℕ → SI) (x : ℕ → ℝ) (L : List ℕ) (hw : ∀ l ∈ L, (wf l).Mem (x l)) :
    ∀ (acc : SI) (A : ℝ), acc.Mem A → (L.foldl (fun acc l => acc + wf l) acc).Mem (A + (L.map x).sum) := by
  induction L with
  | nil => intro acc A h; simpa using h
  | cons l L ih =>
    intro acc A h
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) (acc + wf l) (A + x l)
      (SI.mem_add h (hw l (List.mem_cons_self ..)))
    rw [show A + (x l + (L.map x).sum) = A + x l + (L.map x).sum by ring]
    exact this

theorem mem_range_fold (n : ℕ) (wf : ℕ → SI) (x : ℕ → ℝ) (hw : ∀ l < n, (wf l).Mem (x l)) :
    ((Array.range n).foldl (fun acc l => acc + wf l) SI.zero).Mem (∑ l ∈ Finset.range n, x l) := by
  rw [← Array.foldl_toList, Array.toList_range]
  have := mem_foldl_list wf x (List.range n) (fun l hl => hw l (List.mem_range.mp hl)) SI.zero 0 TM.mem_zero
  rw [zero_add, list_range_map_sum] at this
  exact this

end G2Num.CertSJ3N.L5
