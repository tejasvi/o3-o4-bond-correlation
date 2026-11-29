/- generated (mode s4c2s3c) from TransposeSoundS4c.lean 506b1dfe -/
/- generated (mode f5c2s4c) from TransposeSound5c.lean 386687f9 -/
/-
G2Num.TransposeSoundS3c (kernel-only; L4.3 rest for core 5c, seventh part): transposeF, the counting-sort transpose.
Phase 1 counts the entries of each column, phase 2 forms the prefix sums cnt k = #{e : col e < k} (cntL), phase 3 scatters entry e
to the position trPos e = cnt (col e) + #{e' < e : col e' = col e}; trPos is a bijection of [0, ne) onto itself (trInv its inverse).
mem_transposeF: for a well formed F (Fac.WF: contiguous non-decreasing rows, columns < nc) the transposed factor encloses the
transposed entries, is well formed with F.nr columns, and its row sums are the column sums of F.
-/
import G2Num.SparseSoundS3cf

namespace G2Num.PilotS3c

/-! ### arrays and ranges -/

theorem aset_self {α : Type} [Inhabited α] (a : Array α) {i : ℕ} (h : i < a.size) (v : α) : (a.set! i v)[i]! = v := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by simpa [Array.size_setIfInBounds] using h), Array.getElem_setIfInBounds h]
  simp

theorem aset_other {α : Type} [Inhabited α] (a : Array α) {i k : ℕ} (h : i ≠ k) (v : α) : (a.set! i v)[k]! = a[k]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hk : k < a.size
  · rw [getElem!_pos (a.setIfInBounds i v) k (by simpa [Array.size_setIfInBounds] using hk), Array.getElem_setIfInBounds hk,
      if_neg h, getElem!_pos a k hk]
  · rw [getElem!_neg (a.setIfInBounds i v) k (by simpa [Array.size_setIfInBounds] using hk), getElem!_neg a k hk]

theorem arep_nat (n k : ℕ) : (Array.replicate n (0 : ℕ))[k]! = 0 := by
  by_cases hk : k < n
  · rw [getElem!_pos _ _ (by simpa using hk)]; simp
  · rw [getElem!_neg _ _ (by simpa using hk)]; rfl

theorem range'_split (s a b : ℕ) (h : a ≤ b) : List.range' s b = List.range' s a ++ List.range' (s + a) (b - a) := by
  have := @List.range'_append s a (b - a) 1
  rw [one_mul, Nat.add_sub_of_le h] at this
  exact this.symm

theorem mem_range'_iff {s n e : ℕ} : e ∈ List.range' s n ↔ s ≤ e ∧ e < s + n := List.mem_range'_1

theorem list_sum_range'_Ico (f : ℕ → ℝ) (n : ℕ) : ∀ s : ℕ, ((List.range' s n).map f).sum = ∑ i ∈ Finset.Ico s (s + n), f i := by
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (s + 1), show s + 1 + n = s + (n + 1) by omega,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (n + 1))]

/-! ### well formed factors -/

/-- F is a CSR factor with nc columns: indptr has nr + 1 entries, starts at 0, is non-decreasing and ends at the entry count
(contiguous rows), and every column index is < nc -/
def Fac.WF (F : Fac) (nc : ℕ) : Prop :=
  F.indptr.size = F.nr + 1 ∧ F.indptr[0]! = 0 ∧ (∀ r < F.nr, F.indptr[r]! ≤ F.indptr[r + 1]!) ∧
    F.indptr[F.nr]! = F.indices.size ∧ ∀ e < F.indices.size, F.indices[e]! < nc

theorem indptr_le {F : Fac} {nc : ℕ} (hwf : F.WF nc) {r r' : ℕ} (h : r ≤ r') (h' : r' ≤ F.nr) :
    F.indptr[r]! ≤ F.indptr[r']! := by
  obtain ⟨_, _, hmono, _, _⟩ := hwf
  induction r' with
  | zero =>
    have : r = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge r (k + 1) with hlt | hge
    · exact le_trans (ih (by omega) (by omega)) (hmono k (by omega))
    · have : r = k + 1 := by omega
      subst this; exact le_rfl

theorem row_unique {F : Fac} {nc : ℕ} (hwf : F.WF nc) {r r' e : ℕ} (hr : r < F.nr) (hr' : r' < F.nr)
    (h1 : F.indptr[r]! ≤ e) (h2 : e < F.indptr[r + 1]!) (h1' : F.indptr[r']! ≤ e) (h2' : e < F.indptr[r' + 1]!) : r = r' := by
  rcases lt_trichotomy r r' with h | h | h
  · have := indptr_le hwf (show r + 1 ≤ r' by omega) (by omega); omega
  · exact h
  · have := indptr_le hwf (show r' + 1 ≤ r by omega) (by omega); omega

theorem rows_partition {F : Fac} {nc : ℕ} (hwf : F.WF nc) (g : ℕ → ℝ) :
    ∀ R ≤ F.nr, ((List.range' 0 R).map (fun r => ((rowEnts F.indptr r).map g).sum)).sum =
      ((List.range' 0 F.indptr[R]!).map g).sum := by
  intro R
  induction R with
  | zero => intro _; rw [hwf.2.1]; simp
  | succ R ih =>
    intro hR
    rw [List.range'_concat, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, one_mul]
    unfold rowEnts
    have hle := hwf.2.2.1 R (by omega)
    have hs := range'_split 0 F.indptr[R]! F.indptr[R + 1]! hle
    rw [zero_add] at hs
    rw [hs, List.map_append, List.sum_append]

/-! ### counts and positions -/

/-- #{e' < E : col e' = j} -/
def cntB (F : Fac) (j E : ℕ) : ℕ := (List.range' 0 E).countP (fun e => decide (F.indices[e]! = j))
/-- #{e < ne : col e < k} -/
def cntL (F : Fac) (k : ℕ) : ℕ := (List.range' 0 F.indices.size).countP (fun e => decide (F.indices[e]! < k))
/-- the scatter position of entry e -/
def trPos (F : Fac) (e : ℕ) : ℕ := cntL F F.indices[e]! + cntB F F.indices[e]! e

theorem cntB_succ (F : Fac) (j E : ℕ) : cntB F j (E + 1) = cntB F j E + if F.indices[E]! = j then 1 else 0 := by
  unfold cntB
  rw [List.range'_concat, List.countP_append]
  simp

theorem cntL_zero (F : Fac) : cntL F 0 = 0 := by
  unfold cntL; rw [List.countP_eq_zero]; intro a _; simp

theorem cntL_mono (F : Fac) {k k' : ℕ} (h : k ≤ k') : cntL F k ≤ cntL F k' := by
  unfold cntL; apply List.countP_mono_left; intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; omega

theorem cntL_full (F : Fac) {nc : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) : cntL F nc = F.indices.size := by
  unfold cntL; rw [List.countP_eq_length.mpr, List.length_range']
  intro a ha; rw [mem_range'_iff] at ha; simp only [decide_eq_true_eq]; exact hc a (by omega)

theorem countP_lt_succ (F : Fac) (L : List ℕ) (k : ℕ) :
    L.countP (fun e => decide (F.indices[e]! < k + 1)) = L.countP (fun e => decide (F.indices[e]! < k)) +
      L.countP (fun e => decide (F.indices[e]! = k)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

theorem cntL_succ (F : Fac) (k : ℕ) : cntL F (k + 1) = cntL F k + cntB F k F.indices.size := by
  unfold cntL cntB; exact countP_lt_succ F _ k

theorem cntB_strict (F : Fac) {e e' : ℕ} (h : e < e') : cntB F F.indices[e]! e < cntB F F.indices[e]! e' := by
  unfold cntB
  rw [range'_split 0 e e' h.le, List.countP_append]
  have : 0 < List.countP (fun x => decide (F.indices[x]! = F.indices[e]!)) (List.range' (0 + e) (e' - e)) := by
    apply List.countP_pos_iff.mpr
    exact ⟨e, mem_range'_iff.mpr ⟨by omega, by omega⟩, by simp⟩
  omega

theorem trPos_lt (F : Fac) {e : ℕ} (he : e < F.indices.size) : trPos F e < cntL F (F.indices[e]! + 1) := by
  unfold trPos; rw [cntL_succ]
  have := cntB_strict F he
  omega

theorem trPos_ge (F : Fac) (e : ℕ) : cntL F F.indices[e]! ≤ trPos F e := by unfold trPos; omega

theorem trPos_inj (F : Fac) {e e' : ℕ} (he : e < F.indices.size) (he' : e' < F.indices.size) (h : trPos F e = trPos F e') :
    e = e' := by
  by_contra hne
  rcases lt_trichotomy F.indices[e]! F.indices[e']! with hlt | heq | hgt
  · have h1 := trPos_lt F he
    have h2 := cntL_mono F (show F.indices[e]! + 1 ≤ F.indices[e']! by omega)
    have h3 := trPos_ge F e'
    omega
  · rcases Nat.lt_or_gt_of_ne hne with hl | hg
    · have := cntB_strict F hl
      unfold trPos at h; rw [← heq] at h; omega
    · have := cntB_strict F hg
      unfold trPos at h; rw [heq] at h; omega
  · have h1 := trPos_lt F he'
    have h2 := cntL_mono F (show F.indices[e']! + 1 ≤ F.indices[e]! by omega)
    have h3 := trPos_ge F e
    omega

theorem trPos_lt_ne (F : Fac) {nc : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) {e : ℕ} (he : e < F.indices.size) :
    trPos F e < F.indices.size := by
  have h1 := trPos_lt F he
  have h2 := cntL_mono F (show F.indices[e]! + 1 ≤ nc from hc e he)
  rw [cntL_full F hc] at h2
  omega

theorem trPos_col (F : Fac) {e j : ℕ} (he : e < F.indices.size) (h1 : cntL F j ≤ trPos F e) (h2 : trPos F e < cntL F (j + 1)) :
    F.indices[e]! = j := by
  rcases lt_trichotomy F.indices[e]! j with hlt | heq | hgt
  · have := trPos_lt F he; have := cntL_mono F (show F.indices[e]! + 1 ≤ j by omega); omega
  · exact heq
  · have := trPos_ge F e; have := cntL_mono F (show j + 1 ≤ F.indices[e]! by omega); omega

theorem trPos_surj (F : Fac) {nc : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) :
    ∀ p < F.indices.size, ∃ e, e < F.indices.size ∧ trPos F e = p := by
  intro p hp
  obtain ⟨e, he, hpe⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range F.indices.size)
    (t := Finset.range F.indices.size) (fun e _ => trPos F e)
    (fun e he => Finset.mem_range.mpr (trPos_lt_ne F hc (Finset.mem_range.mp he)))
    (fun e1 e2 h1 h2 h => trPos_inj F (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) h) le_rfl p (Finset.mem_range.mpr hp)
  exact ⟨e, Finset.mem_range.mp he, hpe.symm⟩

/-- the entry placed at position p -/
noncomputable def trInv (F : Fac) (p : ℕ) : ℕ :=
  if h : ∃ e, e < F.indices.size ∧ trPos F e = p then Classical.choose h else 0

theorem trInv_pos (F : Fac) {nc : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) {p : ℕ} (hp : p < F.indices.size) :
    trInv F p < F.indices.size ∧ trPos F (trInv F p) = p := by
  have h := trPos_surj F hc p hp
  unfold trInv; rw [dif_pos h]; exact Classical.choose_spec h

theorem trInv_trPos (F : Fac) {nc : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) {e : ℕ} (he : e < F.indices.size) :
    trInv F (trPos F e) = e := by
  have h := trInv_pos F hc (trPos_lt_ne F hc he)
  exact trPos_inj F h.1 he h.2

/-! ### phases 1 and 2: the counts -/

def cntStep (F : Fac) (b : Array ℕ) (a : ℕ) : Array ℕ := b.set! (F.indices[a]! + 1) (b[F.indices[a]! + 1]! + 1)
def preStep (b : Array ℕ) (i : ℕ) : Array ℕ := b.set! (i + 1) (b[i + 1]! + b[i]!)
theorem preStep_eq (b : Array ℕ) (i : ℕ) : preStep b i = b.set! (i + 1) (b[i + 1]! + b[i]!) := rfl
/-- indptr of the transpose -/
def trCnt (F : Fac) (nc : ℕ) : Array ℕ :=
  (List.range' 0 nc).foldl preStep ((List.range' 0 F.indices.size).foldl (cntStep F) (Array.replicate (nc + 1) 0))

theorem cnt_fold (F : Fac) {nc : ℕ} (L : List ℕ) (hL : ∀ a ∈ L, F.indices[a]! < nc) :
    ∀ c : Array ℕ, c.size = nc + 1 → (L.foldl (cntStep F) c).size = nc + 1 ∧
      ∀ k < nc + 1, (L.foldl (cntStep F) c)[k]! = c[k]! + L.countP (fun e => decide (F.indices[e]! + 1 = k)) := by
  induction L with
  | nil => intro c hc; simp [hc]
  | cons a L ih =>
    intro c hc
    have ha := hL a (List.mem_cons_self ..)
    have hc' : (cntStep F c a).size = nc + 1 := by unfold cntStep; rw [Array.size_set!]; exact hc
    obtain ⟨h1, h2⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (cntStep F c a) hc'
    refine ⟨h1, fun k hk => ?_⟩
    rw [List.foldl_cons, h2 k hk, List.countP_cons]
    unfold cntStep
    by_cases hka : F.indices[a]! + 1 = k
    · rw [← hka, aset_self _ (by omega), if_pos (by simp)]
      omega
    · rw [aset_other _ hka, if_neg (by simpa using hka), add_zero]

theorem pre_fold (F : Fac) {nc : ℕ} (c1 : Array ℕ) (hs : c1.size = nc + 1) (h0 : c1[0]! = 0)
    (hc1 : ∀ k < nc, c1[k + 1]! = cntB F k F.indices.size) :
    ∀ m ≤ nc, ((List.range' 0 m).foldl preStep c1).size = nc + 1 ∧
      (∀ k ≤ m, ((List.range' 0 m).foldl preStep c1)[k]! = cntL F k) ∧
      (∀ k, m < k → ((List.range' 0 m).foldl preStep c1)[k]! = c1[k]!) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simpa using hs, fun k hk => ?_, fun k _ => by simp⟩
    have : k = 0 := by omega
    subst this; simp [h0, cntL_zero]
  | succ m ih =>
    intro hm
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, zero_add, one_mul]
    rw [preStep_eq]
    refine ⟨by rw [Array.size_set!]; exact i1, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hkm : k = m + 1
      · rw [hkm, aset_self _ (by omega), i3 (m + 1) (by omega), i2 m le_rfl, hc1 m (by omega), cntL_succ]
        omega
      · rw [aset_other _ (Ne.symm hkm)]
        exact i2 k (by omega)
    · rw [aset_other _ (by omega)]
      exact i3 k (by omega)

theorem trCnt_spec (F : Fac) {nc : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) :
    (trCnt F nc).size = nc + 1 ∧ ∀ k ≤ nc, (trCnt F nc)[k]! = cntL F k := by
  have hL : ∀ a ∈ List.range' 0 F.indices.size, F.indices[a]! < nc := fun a ha => hc a (by rw [mem_range'_iff] at ha; omega)
  obtain ⟨c1s, c1v⟩ := cnt_fold F (List.range' 0 F.indices.size) hL (Array.replicate (nc + 1) 0) (by simp)
  have h0 : ((List.range' 0 F.indices.size).foldl (cntStep F) (Array.replicate (nc + 1) 0))[0]! = 0 := by
    rw [c1v 0 (by omega), arep_nat, List.countP_eq_zero.mpr (fun a _ => by simp)]
  have hc1 : ∀ k < nc, ((List.range' 0 F.indices.size).foldl (cntStep F) (Array.replicate (nc + 1) 0))[k + 1]! =
      cntB F k F.indices.size := by
    intro k hk
    rw [c1v (k + 1) (by omega), arep_nat, zero_add]
    unfold cntB
    apply List.countP_congr
    intro x _
    simp
  obtain ⟨p1, p2, _⟩ := pre_fold F _ c1s h0 hc1 nc le_rfl
  exact ⟨p1, p2⟩

/-! ### phase 3: the scatter -/

abbrev TrSt := Array ℕ × Array ℕ × Array ℤ × Array ℤ

def trStep (F : Fac) (r : ℕ) (b : TrSt) (e : ℕ) : TrSt :=
  (b.1.set! F.indices[e]! (b.1[F.indices[e]!]! + 1), b.2.1.set! b.1[F.indices[e]!]! r,
    b.2.2.1.set! b.1[F.indices[e]!]! F.dlo[e]!, b.2.2.2.set! b.1[F.indices[e]!]! F.dhi[e]!)

def trRow (F : Fac) (b : TrSt) (r : ℕ) : TrSt := (rowEnts F.indptr r).foldl (trStep F r) b

def trInit (F : Fac) (nc : ℕ) : TrSt :=
  (trCnt F nc, Array.replicate F.indices.size 0, Array.replicate F.indices.size 0, Array.replicate F.indices.size 0)

def trFin (F : Fac) (nc : ℕ) : TrSt := (List.range' 0 F.nr).foldl (trRow F) (trInit F nc)

theorem transposeF_spec (F : Fac) (nc : ℕ) :
    transposeF F nc = ⟨nc, trCnt F nc, (trFin F nc).2.1, (trFin F nc).2.2.1, (trFin F nc).2.2.2⟩ := by
  simp only [transposeF, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

/-- the scatter invariant after the entries [0, E) -/
def TrInv (F : Fac) (nc E : ℕ) (b : TrSt) : Prop :=
  b.1.size = nc + 1 ∧ b.2.1.size = F.indices.size ∧ b.2.2.1.size = F.indices.size ∧ b.2.2.2.size = F.indices.size ∧
    (∀ j < nc, b.1[j]! = cntL F j + cntB F j E) ∧
    ∀ e < E, (b.2.1[trPos F e]! < F.nr ∧ F.indptr[b.2.1[trPos F e]!]! ≤ e ∧ e < F.indptr[b.2.1[trPos F e]! + 1]!) ∧
      b.2.2.1[trPos F e]! = F.dlo[e]! ∧ b.2.2.2[trPos F e]! = F.dhi[e]!

theorem trStep_inv (F : Fac) {nc E r : ℕ} (hc : ∀ e < F.indices.size, F.indices[e]! < nc) (hE : E < F.indices.size)
    (hr : r < F.nr) (hr1 : F.indptr[r]! ≤ E) (hr2 : E < F.indptr[r + 1]!) {b : TrSt} (hb : TrInv F nc E b) :
    TrInv F nc (E + 1) (trStep F r b E) := by
  obtain ⟨s1, s2, s3, s4, hpos, hdat⟩ := hb
  have hj := hc E hE
  have hp : b.1[F.indices[E]!]! = trPos F E := by rw [hpos _ hj]; rfl
  have hpl := trPos_lt_ne F hc hE
  unfold trStep
  refine ⟨?_, ?_, ?_, ?_, fun j hjn => ?_, fun e he => ?_⟩
  · dsimp only; rw [Array.size_set!]; exact s1
  · dsimp only; rw [Array.size_set!]; exact s2
  · dsimp only; rw [Array.size_set!]; exact s3
  · dsimp only; rw [Array.size_set!]; exact s4
  · dsimp only
    rw [cntB_succ]
    by_cases hjE : F.indices[E]! = j
    · rw [← hjE, aset_self _ (by omega), hpos _ hj, if_pos rfl]
      omega
    · rw [aset_other _ hjE, hpos _ hjn, if_neg hjE, add_zero]
  · dsimp only
    rw [hp]
    by_cases heE : e = E
    · rw [heE, aset_self _ (by omega), aset_self _ (by omega), aset_self _ (by omega)]
      exact ⟨⟨hr, hr1, hr2⟩, rfl, rfl⟩
    · have he' : e < E := by omega
      have hne : trPos F E ≠ trPos F e := fun h => heE (trPos_inj F (by omega) hE h.symm)
      rw [aset_other _ hne, aset_other _ hne, aset_other _ hne]
      exact hdat e he'

theorem trRow_inv {F : Fac} {nc r : ℕ} (hwf : F.WF nc) (hr : r < F.nr) {b : TrSt} (hb : TrInv F nc F.indptr[r]! b) :
    TrInv F nc F.indptr[r + 1]! (trRow F b r) := by
  have hle : F.indptr[r]! ≤ F.indptr[r + 1]! := hwf.2.2.1 r hr
  have hne : F.indptr[r + 1]! ≤ F.indices.size := by
    rw [← hwf.2.2.2.1]; exact indptr_le hwf (by omega) le_rfl
  have key : ∀ m ≤ F.indptr[r + 1]! - F.indptr[r]!,
      TrInv F nc (F.indptr[r]! + m) ((List.range' F.indptr[r]! m).foldl (trStep F r) b) := by
    intro m
    induction m with
    | zero => intro _; simpa using hb
    | succ m ih =>
      intro hm
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, one_mul]
      have := trStep_inv F hwf.2.2.2.2 (E := F.indptr[r]! + m) (by omega) hr (by omega) (by omega) (ih (by omega))
      rw [show F.indptr[r]! + (m + 1) = F.indptr[r]! + m + 1 by omega]
      exact this
  have := key _ le_rfl
  rw [Nat.add_sub_of_le hle] at this
  exact this

theorem trInit_inv {F : Fac} {nc : ℕ} (hwf : F.WF nc) : TrInv F nc 0 (trInit F nc) := by
  obtain ⟨cs, cv⟩ := trCnt_spec F hwf.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_, fun e he => absurd he (Nat.not_lt_zero e)⟩
  · exact cs
  · simp [trInit]
  · simp [trInit]
  · simp [trInit]
  · show (trCnt F nc)[j]! = cntL F j + cntB F j 0
    rw [cv j (by omega)]; simp [cntB]

theorem trFin_inv {F : Fac} {nc : ℕ} (hwf : F.WF nc) : TrInv F nc F.indices.size (trFin F nc) := by
  have key : ∀ R ≤ F.nr, TrInv F nc F.indptr[R]! ((List.range' 0 R).foldl (trRow F) (trInit F nc)) := by
    intro R
    induction R with
    | zero => intro _; rw [hwf.2.1]; exact trInit_inv hwf
    | succ R ih =>
      intro hR
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, zero_add, one_mul]
      exact trRow_inv hwf (by omega) (ih (by omega))
  have := key F.nr le_rfl
  rw [hwf.2.2.2.1] at this
  exact this

/-! ### the transpose theorem -/

theorem mem_transposeF {F : Fac} {nc : ℕ} {a : ℕ → ℝ} (hF : F.Mem a) (hwf : F.WF nc) :
    ∃ aT : ℕ → ℝ, (transposeF F nc).Mem aT ∧ (transposeF F nc).WF F.nr ∧
      ∀ j < nc, ∀ ξ : ℕ → ℝ, csrRow (transposeF F nc).indptr (transposeF F nc).indices aT ξ j =
        ((List.range' 0 F.nr).map (fun r =>
          ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then a e else 0)).sum * ξ r)).sum := by
  have hc := hwf.2.2.2.2
  obtain ⟨cs, cv⟩ := trCnt_spec F hc
  obtain ⟨s1, s2, s3, s4, hpos, hdat⟩ := trFin_inv hwf
  rw [transposeF_spec]
  refine ⟨fun p => a (trInv F p), ?_, ?_, ?_⟩
  · -- the enclosure
    intro p hp
    dsimp only at hp ⊢
    rw [s2] at hp
    obtain ⟨he, hpe⟩ := trInv_pos F hc hp
    have hd := hdat _ he
    rw [hpe] at hd
    obtain ⟨_, h1, h2⟩ := hd
    rw [h1, h2]
    exact hF _ he
  · -- well formed with F.nr columns
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact cs
    · show (trCnt F nc)[0]! = 0
      rw [cv 0 (by omega)]; exact cntL_zero F
    · intro r hr
      show (trCnt F nc)[r]! ≤ (trCnt F nc)[r + 1]!
      rw [cv r (by exact Nat.le_of_lt hr), cv (r + 1) (by exact hr)]; exact cntL_mono F (by omega)
    · show (trCnt F nc)[nc]! = (trFin F nc).2.1.size
      rw [cv nc le_rfl, cntL_full F hc, s2]
    · intro p hp
      show (trFin F nc).2.1[p]! < F.nr
      have hp' : p < F.indices.size := by rw [← s2]; exact hp
      obtain ⟨he, hpe⟩ := trInv_pos F hc hp'
      rw [← hpe]
      exact (hdat _ he).1.1
  · -- the row sums of the transpose are the column sums of F
    intro j hj ξ
    show csrRow (trCnt F nc) (trFin F nc).2.1 (fun p => a (trInv F p)) ξ j = _
    have hIco : ∀ p ∈ Finset.Ico (cntL F j) (cntL F (j + 1)), p < F.indices.size := by
      intro p hp
      rw [Finset.mem_Ico] at hp
      have := cntL_mono F (show j + 1 ≤ nc by omega)
      rw [cntL_full F hc] at this
      omega
    have hL : csrRow (trCnt F nc) (trFin F nc).2.1 (fun p => a (trInv F p)) ξ j =
        ∑ p ∈ Finset.Ico (cntL F j) (cntL F (j + 1)), a (trInv F p) * ξ ((trFin F nc).2.1[p]!) := by
      unfold csrRow rowEnts
      rw [list_sum_range'_Ico, cv j (by omega), cv (j + 1) (by omega), Nat.add_sub_of_le (cntL_mono F (by omega))]
    have hR : ((List.range' 0 F.nr).map (fun r =>
        ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then a e else 0)).sum * ξ r)).sum =
        ∑ e ∈ (Finset.range F.indices.size).filter (fun e => F.indices[e]! = j), a e * ξ ((trFin F nc).2.1[trPos F e]!) := by
      have step1 : ∀ r ∈ List.range' 0 F.nr,
          ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then a e else 0)).sum * ξ r =
          ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then a e * ξ ((trFin F nc).2.1[trPos F e]!) else 0)).sum := by
        intro r hr
        rw [← List.sum_map_mul_right]
        congr 1
        apply List.map_congr_left
        intro e he
        rw [mem_range'_iff] at hr
        have hrr : r < F.nr := by omega
        unfold rowEnts at he
        rw [mem_range'_iff] at he
        have hle := hwf.2.2.1 r hrr
        have he2 : e < F.indptr[r + 1]! := by omega
        have hene : e < F.indices.size := by
          have := indptr_le hwf (show r + 1 ≤ F.nr by omega) le_rfl
          rw [hwf.2.2.2.1] at this; omega
        obtain ⟨⟨hro, hro1, hro2⟩, _, _⟩ := hdat e hene
        have := row_unique hwf hrr hro he.1 he2 hro1 hro2
        rw [← this]
        split_ifs <;> simp
      rw [List.map_congr_left step1, rows_partition hwf _ F.nr le_rfl, hwf.2.2.2.1, list_sum_range'_Ico, zero_add,
        ← Finset.range_eq_Ico, Finset.sum_filter]
    have hbij : ∑ e ∈ (Finset.range F.indices.size).filter (fun e => F.indices[e]! = j),
        a e * ξ ((trFin F nc).2.1[trPos F e]!) =
        ∑ p ∈ Finset.Ico (cntL F j) (cntL F (j + 1)), a (trInv F p) * ξ ((trFin F nc).2.1[p]!) := by
      apply Finset.sum_bij' (fun e _ => trPos F e) (fun p _ => trInv F p)
      · intro e he
        rw [Finset.mem_filter, Finset.mem_range] at he
        rw [Finset.mem_Ico]
        have h1 := trPos_ge F e
        have h2 := trPos_lt F he.1
        rw [he.2] at h1 h2
        exact ⟨h1, h2⟩
      · intro p hp
        have hpn := hIco p hp
        rw [Finset.mem_Ico] at hp
        obtain ⟨he, hpe⟩ := trInv_pos F hc hpn
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨he, trPos_col F he ?_ ?_⟩
        · rw [hpe]; exact hp.1
        · rw [hpe]; exact hp.2
      · intro e he
        rw [Finset.mem_filter, Finset.mem_range] at he
        exact trInv_trPos F hc he.1
      · intro p hp
        exact (trInv_pos F hc (hIco p hp)).2
      · intro e he
        rw [Finset.mem_filter, Finset.mem_range] at he
        rw [trInv_trPos F hc he.1]
    rw [hL, hR, hbij]

end G2Num.PilotS3c
