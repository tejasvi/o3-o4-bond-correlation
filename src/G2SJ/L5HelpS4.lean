/-
G2SJ.L5HelpS4 (kernel-only): the fold lemmas of G2Num.L5QbC (the pin, sha8
a83eb1ec, lines 14-45, copied unchanged up to the namespace) that G2Num.L5Fam1 uses, for the small-J core c
(the rest of L5QbC is core-5c truncation and is not needed here).
-/
import G2Num.SJ4.L5StmtsF
import G2Num.ExpSoundS4c

set_option autoImplicit false

namespace G2Num.CertSJ4.L5

open G2S4a G2Kernel G2Num.PilotS4c Finset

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

theorem mem_terms_fold (m : ℕ) (g : ℕ → SI) (x : ℕ → ℝ) (hg : ∀ i < m, (g i).Mem (x i)) :
    (((Array.range m).map g).foldl (· + ·) SI.zero).Mem (∑ i ∈ Finset.range m, x i) := by
  rw [Array.foldl_map]
  exact mem_range_fold m g x hg

end G2Num.CertSJ4.L5
