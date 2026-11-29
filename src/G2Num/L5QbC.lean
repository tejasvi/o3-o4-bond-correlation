/-
G2Num.L5QbC (kernel-only; L5.4 for core 5c, model 4, Qb and RQb, part C): the SI side of the sums. The folds of the core over
Array.range enclose the finite sums (mem_range_fold, mem_terms_fold); gtail encloses the explicit terms plus last · q/(1 - q) when its
flag holds (mem_gtail); the weights k3M, k1M, rrxC enclose (l+1) k_l³, (l+1) k_l, (l/J_lo + 1)²; the tail ratios qFM, qGM, qFrM, qGrM
enclose their real values, which are < 1 by the flags.
-/
import G2Num.L5QbA
import G2Num.L5QbB

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

/-! ### folds -/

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

theorem terms_last (m : ℕ) (hm : 0 < m) (g : ℕ → SI) : ((Array.range m).map g)[((Array.range m).map g).size - 1]! = g (m - 1) := by
  have hs : ((Array.range m).map g).size = m := by simp
  rw [hs, getElem!_amap _ _ (by simp; omega)]
  congr 1
  rw [getElem!_pos (Array.range m) (m - 1) (by simp; omega)]
  simp

/-- gtail encloses the explicit terms plus last · q/(1 - q) when its flag holds -/
theorem mem_gtail {m : ℕ} (hm : 0 < m) (g : ℕ → SI) (x : ℕ → ℝ) (hg : ∀ i < m, (g i).Mem (x i)) {q : SI} {qr : ℝ}
    (hq : q.Mem qr) (hflag : q.hi < SQ) :
    (gtail ((Array.range m).map g) q).1.Mem (∑ i ∈ Finset.range m, x i + x (m - 1) * qr / (1 - qr)) := by
  unfold gtail
  dsimp only
  have hs := mem_terms_fold m g x hg
  have hl : (((Array.range m).map g)[((Array.range m).map g).size - 1]!).Mem (x (m - 1)) := by
    rw [terms_last m hm g]; exact hg (m - 1) (by omega)
  have hden : (SI.one - q).Mem (1 - qr) := SI.mem_sub mem_one' hq
  have hlo : 0 < (SI.one - q).lo := by
    show 0 < (SI.ofInt 1).lo - q.hi
    show 0 < 1 * SQ - q.hi
    omega
  exact SI.mem_add hs (SI.mem_div (SI.mem_mul hl hq) hden (Or.inl hlo))

/-! ### the weights -/

/-- (l+1) k_l³, (l+1) k_l at J; (l/J_lo + 1)² -/
noncomputable def K3R (J : ℝ) (l : ℕ) : ℝ := ((l : ℝ) + 1) * kConc 4 l J ^ 3
noncomputable def K1R (J : ℝ) (l : ℕ) : ℝ := ((l : ℝ) + 1) * kConc 4 l J
noncomputable def rrR (Jl : ℝ) (l : ℕ) : ℝ := ((l : ℝ) / Jl + 1) ^ 2

theorem mem_k3M {ks : Array SI} {J : ℝ} {l : ℕ} (hk : (ks[l]!).Mem (kConc 4 l J)) : (k3M 4 ks l).Mem (K3R J l) := by
  have h := SI.mem_smulN (multM 4 l) (SI.mem_mul (SI.mem_mul hk hk) hk)
  have e : ((multM 4 l : ℤ) : ℝ) * (kConc 4 l J * kConc 4 l J * kConc 4 l J) = K3R J l := by
    unfold multM K3R; simp only [show ((4 : ℕ) == 3) = false from rfl, Bool.false_eq_true, if_false]; push_cast; ring
  rw [e] at h
  exact h

theorem mem_k1M {ks : Array SI} {J : ℝ} {l : ℕ} (hk : (ks[l]!).Mem (kConc 4 l J)) : (k1M 4 ks l).Mem (K1R J l) := by
  have h := SI.mem_smulN (multM 4 l) hk
  have e : ((multM 4 l : ℤ) : ℝ) * kConc 4 l J = K1R J l := by
    unfold multM K1R; simp only [show ((4 : ℕ) == 3) = false from rfl, Bool.false_eq_true, if_false]; push_cast; ring
  rw [e] at h
  exact h

theorem mem_rrxC {Jl : SI} {Jlr : ℝ} (hJ : Jl.Mem Jlr) (hlo : 0 < Jl.lo) (l : ℕ) : (rrxC Jl l).Mem (rrR Jlr l) := by
  unfold rrxC rrR
  have h1 : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
  have hv := SI.mem_add (SI.mem_div h1 hJ (Or.inl hlo)) mem_one'
  have := SI.mem_mul hv hv
  rw [show ((l : ℝ) / Jlr + 1) ^ 2 = ((l : ℝ) / Jlr + 1) * ((l : ℝ) / Jlr + 1) by ring]
  exact this

/-! ### the tail ratios -/

/-- (AEX + 2)/(AEX + 1) and J/(2 AEX + 3), ((AEX + 1)/AEX)² -/
noncomputable def m2R (A : ℕ) : ℝ := ((A : ℝ) + 2) / ((A : ℝ) + 1)
noncomputable def krR (A : ℕ) (J : ℝ) : ℝ := J / (2 * (A : ℝ) + 3)
noncomputable def rqR (A : ℕ) : ℝ := (((A : ℝ) + 1) / (A : ℝ)) * (((A : ℝ) + 1) / (A : ℝ))

theorem mem_m2xM (cf : Cfg) : (m2xM 4 cf).Mem (m2R cf.AEX) := by
  have e : m2xM 4 cf = SI.ofInt ((cf.AEX : ℤ) + 2) / SI.ofInt ((cf.AEX : ℤ) + 1) := by
    unfold m2xM; rw [if_neg (by decide)]
  rw [e]; unfold m2R
  have hpos : 0 < (SI.ofInt ((cf.AEX : ℤ) + 1)).lo := by
    show 0 < ((cf.AEX : ℤ) + 1) * SQ; exact mul_pos (by positivity) SQ_pos
  have h1 : (SI.ofInt ((cf.AEX : ℤ) + 2)).Mem ((cf.AEX : ℝ) + 2) := by
    have := SI.mem_ofInt ((cf.AEX : ℤ) + 2); push_cast at this; exact this
  have h2 : (SI.ofInt ((cf.AEX : ℤ) + 1)).Mem ((cf.AEX : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.AEX : ℤ) + 1); push_cast at this; exact this
  exact SI.mem_div h1 h2 (Or.inl hpos)

theorem mem_krxM (cf : Cfg) {Ja : SI} {Jar : ℝ} (hJ : Ja.Mem Jar) : (krxM 4 cf Ja).Mem (krR cf.AEX Jar) := by
  have e : krxM 4 cf Ja = Ja / SI.ofInt (2 * (cf.AEX : ℤ) + 3) := by
    unfold krxM; rw [if_neg (by decide)]
  rw [e]; unfold krR
  have hpos : 0 < (SI.ofInt (2 * (cf.AEX : ℤ) + 3)).lo := by
    show 0 < (2 * (cf.AEX : ℤ) + 3) * SQ; exact mul_pos (by positivity) SQ_pos
  have h2 : (SI.ofInt (2 * (cf.AEX : ℤ) + 3)).Mem (2 * (cf.AEX : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.AEX : ℤ) + 3); push_cast at this; exact this
  exact SI.mem_div hJ h2 (Or.inl hpos)

theorem mem_rqxC (cf : Cfg) (hA : 0 < cf.AEX) : (rqxC cf).Mem (rqR cf.AEX) := by
  unfold rqxC rqR
  have hpos : 0 < (SI.ofInt (cf.AEX : ℤ)).lo := by
    show 0 < (cf.AEX : ℤ) * SQ; exact mul_pos (by exact_mod_cast hA) SQ_pos
  have h1 : (SI.ofInt ((cf.AEX : ℤ) + 1)).Mem ((cf.AEX : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.AEX : ℤ) + 1); push_cast at this; exact this
  have h2 : (SI.ofInt (cf.AEX : ℤ)).Mem (cf.AEX : ℝ) := by
    have := SI.mem_ofInt (cf.AEX : ℤ); push_cast at this; exact this
  have hd := SI.mem_div h1 h2 (Or.inl hpos)
  exact SI.mem_mul hd hd

/-- a real value enclosed by an interval with hi < SQ is < 1 -/
theorem lt_one_of_mem {q : SI} {qr : ℝ} (hq : q.Mem qr) (h : q.hi < SQ) : qr < 1 := by
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have h1 := hq.2
  have h3 : (q.hi : ℝ) < 2 ^ Q := by rw [← SQ_cast]; exact_mod_cast h
  have := lt_of_le_of_lt h1 h3
  nlinarith

end G2Num.L5
