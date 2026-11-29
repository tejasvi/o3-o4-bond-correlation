/-
G2S4a.L53e (post-freeze; L5.3 for the authors, part e;. The two index arrays of buildStruct: the state index
sidx (state loop) and the hub index hidx (hub loop). Every written position keeps pointing at an entry with its own code (no
distinctness argument needed); with the injective mixed-radix codes this gives sidx(t, h, b) = position of (t, h, b) in the
admissible triples and hidx(bb, g, tp) = position of (bb, g, tp) in the admissible hubs. Also list-sum helpers.
-/
import G2S4a.L53d

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS

/-! ### Mixed-radix codes -/

theorem code2_inj {x y x' y' m : ℕ} (hy : y < m) (hy' : y' < m) (h : x * m + y = x' * m + y') : x = x' ∧ y = y' := by
  have hm : 0 < m := by omega
  have e1 : (x * m + y) / m = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, Nat.zero_add]
  have e2 : (x' * m + y') / m = x' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy', Nat.zero_add]
  have e3 : (x * m + y) % m = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have e4 : (x' * m + y') % m = y' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
  exact ⟨by rw [← e1, ← e2, h], by rw [← e3, ← e4, h]⟩

theorem code3_inj {a b c a' b' c' m k : ℕ} (hb : b < m) (hb' : b' < m) (hc : c < k) (hc' : c' < k)
    (h : (a * m + b) * k + c = (a' * m + b') * k + c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := code2_inj hc hc' h
  obtain ⟨h3, h4⟩ := code2_inj hb hb' h1
  exact ⟨h3, h4, h2⟩

theorem code3_lt {a b c n m k : ℕ} (ha : a < n) (hb : b < m) (hc : c < k) : (a * m + b) * k + c < n * m * k := by
  have h1 : a * m + b < n * m := by
    have : (a + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h2 : (a * m + b + 1) * k ≤ n * m * k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-! ### Arrays and lists at a position -/

theorem setb_get (A : Array ℕ) (k v j : ℕ) (hj : j < A.size) : (A.set! k v)[j]! = if k = j then v else A[j]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (A.setIfInBounds k v) j (by rw [Array.size_setIfInBounds]; exact hj),
    getElem!_pos A j hj, Array.getElem_setIfInBounds hj]

theorem size_setb (A : Array ℕ) (k v : ℕ) : (A.set! k v).size = A.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem lget_append_lt {α : Type} [Inhabited α] (T : List α) (x : α) (j : ℕ) (hj : j < T.length) :
    (T ++ [x])[j]! = T[j]! := by
  rw [getElem!_pos (T ++ [x]) j (by rw [List.length_append]; omega), getElem!_pos T j hj, List.getElem_append_left hj]

theorem lget_append_eq {α : Type} [Inhabited α] (T : List α) (x : α) : (T ++ [x])[T.length]! = x := by
  rw [getElem!_pos (T ++ [x]) T.length (by rw [List.length_append, List.length_singleton]; omega),
    List.getElem_append_right (Nat.le_refl _)]
  simp

theorem lget_mem {α : Type} [Inhabited α] (T : List α) (j : ℕ) (hj : j < T.length) : T[j]! ∈ T := by
  rw [getElem!_pos T j hj]
  exact List.getElem_mem hj

/-! ### Index arrays -/

/-- every listed entry y has a position A[code y] in the list holding an entry with the code of y -/
def IX {α : Type} [Inhabited α] (code : α → ℕ) (A : Array ℕ) (T : List α) : Prop :=
  (∀ y ∈ T, code y < A.size) ∧ ∀ y ∈ T, A[code y]! < T.length ∧ code T[A[code y]!]! = code y

theorem ix_nil {α : Type} [Inhabited α] (code : α → ℕ) (A : Array ℕ) : IX code A [] :=
  ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

theorem ix_push {α : Type} [Inhabited α] {code : α → ℕ} {A : Array ℕ} {T : List α} (H : IX code A T) (x : α)
    (hx : code x < A.size) : IX code (A.set! (code x) T.length) (T ++ [x]) := by
  obtain ⟨hall, hpos⟩ := H
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [size_setb]
    rcases List.mem_append.mp hy with hy | hy
    · exact hall y hy
    · rw [List.mem_singleton.mp hy]
      exact hx
  · have hyA : code y < A.size := by
      rcases List.mem_append.mp hy with hy | hy
      · exact hall y hy
      · rw [List.mem_singleton.mp hy]
        exact hx
    rw [setb_get A _ _ _ hyA]
    by_cases hc : code x = code y
    · rw [if_pos hc, lget_append_eq, List.length_append, List.length_singleton]
      exact ⟨by omega, hc⟩
    · rw [if_neg hc]
      have hyT : y ∈ T := by
        rcases List.mem_append.mp hy with hy | hy
        · exact hy
        · exact absurd (by rw [List.mem_singleton.mp hy]) hc
      obtain ⟨h1, h2⟩ := hpos y hyT
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [lget_append_lt T x _ h1]
      exact h2

/-! ### The state index sidx -/

def codeS (n : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := (x.1 * n + x.2.1) * n + x.2.2

def SI (n : ℕ) (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  IX (codeS n) s.1 T ∧ s.2.1.size = T.length ∧ s.1.size = n * n * n

theorem si_foldB (n t h : ℕ) (ht : t < n) (hh : h < n) (lb : List ℕ) (hlb : ∀ b ∈ lb, b < n) :
    ∀ (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ)), SI n s T →
      SI n (lb.foldl (stStep n t h) s) (T ++ (lb.filter fun b => admB t h b).map fun b => (t, h, b)) := by
  induction lb with
  | nil =>
    intro s T H
    simpa using H
  | cons b lb ih =>
    intro s T H
    have hb : b < n := hlb b (List.mem_cons_self ..)
    have hlb' : ∀ b ∈ lb, b < n := fun b' hb' => hlb b' (List.mem_cons_of_mem _ hb')
    rw [List.foldl_cons, List.filter_cons]
    by_cases hadm : admB t h b = true
    · have H1 : SI n (stStep n t h s b) (T ++ [(t, h, b)]) := by
        obtain ⟨hix, hsz, hA⟩ := H
        have hx : codeS n (t, h, b) < s.1.size := by
          rw [hA]
          exact code3_lt ht hh hb
        unfold stStep
        rw [if_pos hadm]
        refine ⟨?_, ?_, ?_⟩
        · show IX (codeS n) (s.1.set! (codeS n (t, h, b)) s.2.1.size) (T ++ [(t, h, b)])
          rw [hsz]
          exact ix_push hix (t, h, b) hx
        · show (s.2.1.push t).size = (T ++ [(t, h, b)]).length
          rw [Array.size_push, List.length_append, List.length_singleton, hsz]
        · show (s.1.set! ((t * n + h) * n + b) s.2.1.size).size = n * n * n
          rw [size_setb, hA]
      have H2 := ih hlb' _ _ H1
      rw [if_pos hadm, List.map_cons, ← List.singleton_append, ← List.append_assoc]
      exact H2
    · have H1 : stStep n t h s b = s := by
        unfold stStep
        rw [if_neg hadm]
      rw [H1, if_neg hadm]
      exact ih hlb' s T H

theorem si_foldH (n t : ℕ) (ht : t < n) (lh lb : List ℕ) (hlh : ∀ h ∈ lh, h < n) (hlb : ∀ b ∈ lb, b < n) :
    ∀ (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ)), SI n s T →
      SI n (lh.foldl (fun s h => lb.foldl (stStep n t h) s) s)
        (T ++ lh.flatMap fun h => (lb.filter fun b => admB t h b).map fun b => (t, h, b)) := by
  induction lh with
  | nil =>
    intro s T H
    simpa using H
  | cons h lh ih =>
    intro s T H
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih (fun h' hh' => hlh h' (List.mem_cons_of_mem _ hh')) _ _
      (si_foldB n t h ht (hlh h (List.mem_cons_self ..)) lb hlb s T H)

theorem si_foldT (n : ℕ) (lt lh lb : List ℕ) (hlt : ∀ t ∈ lt, t < n) (hlh : ∀ h ∈ lh, h < n) (hlb : ∀ b ∈ lb, b < n) :
    ∀ (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ)), SI n s T →
      SI n (lt.foldl (fun s t => lh.foldl (fun s h => lb.foldl (stStep n t h) s) s) s)
        (T ++ lt.flatMap fun t => lh.flatMap fun h => (lb.filter fun b => admB t h b).map fun b => (t, h, b)) := by
  induction lt with
  | nil =>
    intro s T H
    simpa using H
  | cons t lt ih =>
    intro s T H
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih (fun t' ht' => hlt t' (List.mem_cons_of_mem _ ht')) _ _
      (si_foldH n t (hlt t (List.mem_cons_self ..)) lh lb hlh hlb s T H)

theorem range'_lt (n : ℕ) : ∀ x ∈ List.range' 0 n, x < n := by
  intro x hx
  rw [List.mem_range'_1] at hx
  omega

theorem stLoop_si (L : ℕ) : SI (L + 1) (stLoop L) (admTriples L) := by
  rw [stLoop_eq]
  have h0 : SI (L + 1) (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0, (#[] : Array ℕ), (#[] : Array ℕ),
      (#[] : Array ℕ)) [] := ⟨ix_nil _ _, rfl, by simp⟩
  have h1 := si_foldT (L + 1) (List.range' 0 (L + 1)) (List.range' 0 (L + 1)) (List.range' 0 (L + 1))
    (range'_lt _) (range'_lt _) (range'_lt _) _ [] h0
  rw [List.nil_append] at h1
  exact h1

/-- ★ the state index: sidx(t, h, b) is the position of (t, h, b) in the admissible triples -/
theorem sidx_spec (L t h b : ℕ) (hx : (t, h, b) ∈ admTriples L) :
    (stLoop L).1[(t * (L + 1) + h) * (L + 1) + b]! < (admTriples L).length ∧
      (admTriples L)[(stLoop L).1[(t * (L + 1) + h) * (L + 1) + b]!]! = (t, h, b) := by
  obtain ⟨⟨_, hpos⟩, _, _⟩ := stLoop_si L
  have key := hpos (t, h, b) hx
  have e : codeS (L + 1) (t, h, b) = (t * (L + 1) + h) * (L + 1) + b := rfl
  rw [e] at key
  obtain ⟨h1, h2⟩ := key
  refine ⟨h1, ?_⟩
  have hm := lget_mem (admTriples L) _ h1
  have hb1 := (mem_admTriples L t h b).mp hx
  generalize (admTriples L)[(stLoop L).1[(t * (L + 1) + h) * (L + 1) + b]!]! = y at h2 hm ⊢
  obtain ⟨y1, y2, y3⟩ := y
  have hb2 := (mem_admTriples L y1 y2 y3).mp hm
  have h3 : (y1 * (L + 1) + y2) * (L + 1) + y3 = (t * (L + 1) + h) * (L + 1) + b := h2
  obtain ⟨e1, e2, e3⟩ := code3_inj (by omega) (by omega) (by omega) (by omega) h3
  rw [e1, e2, e3]

/-! ### The hub index hidx -/

/-- the admissible hubs (bb, g, tp), bb, tp ≤ L, g ≤ 2L, in lexicographic order -/
def admHubs (L : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 0 (L + 1)).flatMap fun bb => (List.range' 0 (2 * L + 1)).flatMap fun g =>
    ((List.range' 0 (L + 1)).filter fun tp => admB bb g tp).map fun tp => (bb, g, tp)

theorem mem_admHubs (L bb g tp : ℕ) : (bb, g, tp) ∈ admHubs L ↔ bb ≤ L ∧ g ≤ 2 * L ∧ tp ≤ L ∧ admB bb g tp = true := by
  simp only [admHubs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨bb', ⟨_, hbb⟩, g', ⟨_, hg⟩, tp', ⟨⟨_, htp⟩, hadm⟩, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, hadm⟩
  · rintro ⟨hbb, hg, htp, hadm⟩
    exact ⟨bb, ⟨by omega, by omega⟩, g, ⟨by omega, by omega⟩, tp, ⟨⟨by omega, by omega⟩, hadm⟩, rfl, rfl, rfl⟩

def codeH (L : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := (x.1 * (2 * L + 1) + x.2.1) * (L + 1) + x.2.2

def HI (L : ℕ) (s : Array ℕ × ℕ) (H : List (ℕ × ℕ × ℕ)) : Prop :=
  IX (codeH L) s.1 H ∧ s.2 = H.length ∧ s.1.size = (L + 1) * (2 * L + 1) * (L + 1)

theorem hi_foldTP (L bb g : ℕ) (hbb : bb < L + 1) (hg : g < 2 * L + 1) (ltp : List ℕ) (hl : ∀ tp ∈ ltp, tp < L + 1) :
    ∀ (s : Array ℕ × ℕ) (H : List (ℕ × ℕ × ℕ)), HI L s H →
      HI L (ltp.foldl (hubStep L bb g) s) (H ++ (ltp.filter fun tp => admB bb g tp).map fun tp => (bb, g, tp)) := by
  induction ltp with
  | nil =>
    intro s H hH
    simpa using hH
  | cons tp ltp ih =>
    intro s H hH
    have htp : tp < L + 1 := hl tp (List.mem_cons_self ..)
    have hl' : ∀ tp ∈ ltp, tp < L + 1 := fun tp' h' => hl tp' (List.mem_cons_of_mem _ h')
    rw [List.foldl_cons, List.filter_cons]
    by_cases hadm : admB bb g tp = true
    · have H1 : HI L (hubStep L bb g s tp) (H ++ [(bb, g, tp)]) := by
        obtain ⟨hix, hsz, hA⟩ := hH
        have hx : codeH L (bb, g, tp) < s.1.size := by
          rw [hA]
          exact code3_lt hbb hg htp
        unfold hubStep
        rw [if_pos hadm]
        refine ⟨?_, ?_, ?_⟩
        · show IX (codeH L) (s.1.set! (codeH L (bb, g, tp)) s.2) (H ++ [(bb, g, tp)])
          rw [hsz]
          exact ix_push hix (bb, g, tp) hx
        · show s.2 + 1 = (H ++ [(bb, g, tp)]).length
          rw [List.length_append, List.length_singleton, hsz]
        · show (s.1.set! ((bb * (2 * L + 1) + g) * (L + 1) + tp) s.2).size = (L + 1) * (2 * L + 1) * (L + 1)
          rw [size_setb, hA]
      have H2 := ih hl' _ _ H1
      rw [if_pos hadm, List.map_cons, ← List.singleton_append, ← List.append_assoc]
      exact H2
    · have H1 : hubStep L bb g s tp = s := by
        unfold hubStep
        rw [if_neg hadm]
      rw [H1, if_neg hadm]
      exact ih hl' s H hH

theorem hi_foldG (L bb : ℕ) (hbb : bb < L + 1) (lg ltp : List ℕ) (hlg : ∀ g ∈ lg, g < 2 * L + 1)
    (hl : ∀ tp ∈ ltp, tp < L + 1) :
    ∀ (s : Array ℕ × ℕ) (H : List (ℕ × ℕ × ℕ)), HI L s H →
      HI L (lg.foldl (fun s g => ltp.foldl (hubStep L bb g) s) s)
        (H ++ lg.flatMap fun g => (ltp.filter fun tp => admB bb g tp).map fun tp => (bb, g, tp)) := by
  induction lg with
  | nil =>
    intro s H hH
    simpa using hH
  | cons g lg ih =>
    intro s H hH
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih (fun g' h' => hlg g' (List.mem_cons_of_mem _ h')) _ _
      (hi_foldTP L bb g hbb (hlg g (List.mem_cons_self ..)) ltp hl s H hH)

theorem hi_foldBB (L : ℕ) (lb lg ltp : List ℕ) (hlb : ∀ bb ∈ lb, bb < L + 1) (hlg : ∀ g ∈ lg, g < 2 * L + 1)
    (hl : ∀ tp ∈ ltp, tp < L + 1) :
    ∀ (s : Array ℕ × ℕ) (H : List (ℕ × ℕ × ℕ)), HI L s H →
      HI L (lb.foldl (fun s bb => lg.foldl (fun s g => ltp.foldl (hubStep L bb g) s) s) s)
        (H ++ lb.flatMap fun bb => lg.flatMap fun g => (ltp.filter fun tp => admB bb g tp).map fun tp => (bb, g, tp)) := by
  induction lb with
  | nil =>
    intro s H hH
    simpa using hH
  | cons bb lb ih =>
    intro s H hH
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih (fun b' h' => hlb b' (List.mem_cons_of_mem _ h')) _ _
      (hi_foldG L bb (hlb bb (List.mem_cons_self ..)) lg ltp hlg hl s H hH)

theorem hubLoop_hi (L : ℕ) : HI L (hubLoop L) (admHubs L) := by
  rw [hubLoop_eq]
  have h0 : HI L (Array.replicate ((L + 1) * (2 * L + 1) * (L + 1)) 0, 0) [] := ⟨ix_nil _ _, rfl, by simp⟩
  have h1 := hi_foldBB L (List.range' 0 (L + 1)) (List.range' 0 (2 * L + 1)) (List.range' 0 (L + 1))
    (range'_lt _) (range'_lt _) (range'_lt _) _ [] h0
  rw [List.nil_append] at h1
  exact h1

theorem nH_eq (L P : ℕ) : (buildStruct L P).nH = (admHubs L).length := by
  rw [buildStruct_nH]
  exact (hubLoop_hi L).2.1

/-- ★ the hub index: hidx(bb, g, tp) is the position of (bb, g, tp) in the admissible hubs -/
theorem hidx_spec (L bb g tp : ℕ) (hx : (bb, g, tp) ∈ admHubs L) :
    (hubLoop L).1[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < (admHubs L).length ∧
      (admHubs L)[(hubLoop L).1[(bb * (2 * L + 1) + g) * (L + 1) + tp]!]! = (bb, g, tp) := by
  obtain ⟨⟨_, hpos⟩, _, _⟩ := hubLoop_hi L
  have key := hpos (bb, g, tp) hx
  have e : codeH L (bb, g, tp) = (bb * (2 * L + 1) + g) * (L + 1) + tp := rfl
  rw [e] at key
  obtain ⟨h1, h2⟩ := key
  refine ⟨h1, ?_⟩
  have hm := lget_mem (admHubs L) _ h1
  have hb1 := (mem_admHubs L bb g tp).mp hx
  generalize (admHubs L)[(hubLoop L).1[(bb * (2 * L + 1) + g) * (L + 1) + tp]!]! = y at h2 hm ⊢
  obtain ⟨y1, y2, y3⟩ := y
  have hb2 := (mem_admHubs L y1 y2 y3).mp hm
  have h3 : (y1 * (2 * L + 1) + y2) * (L + 1) + y3 = (bb * (2 * L + 1) + g) * (L + 1) + tp := h2
  obtain ⟨e1, e2, e3⟩ := code3_inj (by omega) (by omega) (by omega) (by omega) h3
  rw [e1, e2, e3]

/-! ### List sums -/

theorem list_sum_range' (f : ℕ → ℝ) (n : ℕ) : ((List.range' 0 n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_filter {α : Type} (xs : List α) (p : α → Bool) (g : α → ℝ) :
    ((xs.filter p).map g).sum = (xs.map fun x => if p x = true then g x else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hp : p x = true
    · rw [if_pos hp, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, if_pos hp]
    · rw [if_neg hp, ih, List.map_cons, List.sum_cons, if_neg hp, zero_add]

/-- a sum over the positions of a duplicate-free list is the sum over its entries at their positions -/
theorem sum_range_nodup {α : Type} [Inhabited α] [BEq α] [LawfulBEq α] (T : List α) (hT : T.Nodup) (F : α → ℕ → ℝ) :
    ∑ j ∈ Finset.range T.length, F T[j]! j = (T.map fun x => F x (T.idxOf x)).sum := by
  rw [← list_sum_range']
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range'_1, Nat.zero_add]
    rw [List.Nodup.idxOf_getElem hT i (by simpa using h2), getElem!_pos T i (by simpa using h2)]

end G2S4a.L53
