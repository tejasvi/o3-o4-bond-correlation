/-
G2Num.L5CTa (kernel-only; L5.4 vec mode for core 5c, part a): the program side of the Combes-Thomas bound. mkCT as maps over the
grid (ctCon, ctValid, ctG of the grid point d; the inner loop ctLoop, the tail ratio ctQQ, lamT = ctLamT); beta as the minimum
over the valid grid points of betaTerm = cdiv(con · ⌈√Σ_j (G_j x_j)²⌉, SQ SP) started at BIG (beta_lt_big: β < BIG is the term of a
valid grid point); the entries of unpackI of unsigned packed data are ≥ 0 (unpackI_nonneg).
-/
import G2Num.L5QbE

namespace G2Num.L5

open G2Num.PilotF5c

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-! ### mkCT -/

/-- the inner loop of mkCT at a grid point: (e2^(PE+1), Σ_{p ≤ PE} terms, the term at PE) -/
def ctLoop (model : Nat) (cf : Cfg) (ks : Array SI) (e2 : SI) : SI × SI × SI :=
  (List.range' 0 (cf.PE + 1)).foldl (fun (r : SI × SI × SI) (p : Nat) =>
    (r.1 * e2, r.2.1 + SI.smulN (if (model == 3) = true then 2 * (p : Int) + 1 else ((p : Int) + 1) * ((p : Int) + 1)) (ks[p]! * r.1),
      SI.smulN (if (model == 3) = true then 2 * (p : Int) + 1 else ((p : Int) + 1) * ((p : Int) + 1)) (ks[p]! * r.1)))
    (SI.one, SI.zero, SI.zero)

/-- the tail ratio of mkCT -/
def ctQQ (model : Nat) (cf : Cfg) (Ja e2 : SI) : SI :=
  if (model == 3) = true then
    SI.ofInt (2 * (cf.PE : Int) + 3) / SI.ofInt (2 * (cf.PE : Int) + 1) * Ja / SI.ofInt (2 * (cf.PE : Int) + 2) * e2
  else SI.ofInt ((cf.PE : Int) + 2) / SI.ofInt ((cf.PE : Int) + 1) * (SI.ofInt ((cf.PE : Int) + 2) / SI.ofInt ((cf.PE : Int) + 1)) *
    Ja / SI.ofInt (2 * (cf.PE : Int) + 3) * e2

def ctValid (model : Nat) (cf : Cfg) (Ja : SI) (d : Int) : Bool :=
  decide ((ctQQ model cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi < SQ) &&
    (model != 3 || d == 0 || decide ((SI.one - expI (SI.smulN (-2) (SI.pt d))).lo > 0))

def ctLamT (model : Nat) (cf : Cfg) (ks : Array SI) (Ja : SI) (d : Int) : SI :=
  (ctLoop model cf ks (expI (SI.smulN 2 (SI.pt d)))).2.1 + (ctLoop model cf ks (expI (SI.smulN 2 (SI.pt d)))).2.2 *
    ctQQ model cf Ja (expI (SI.smulN 2 (SI.pt d))) / (SI.one - ctQQ model cf Ja (expI (SI.smulN 2 (SI.pt d))))

def ctCon (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (d : Int) : Int :=
  if ctValid model cf Ja d = true then
    (expI (SI.smulN (-(2 * ((cf.LL : Int) + 1))) (SI.pt d)) * kapt.sqrt *
      (if (model == 3) = true then
        (if (d == 0) = true then expI (SI.smulN 2 Ja) else
          ctLamT model cf ks Ja d * ctLamT model cf ks Ja d / (SI.one - expI (SI.smulN (-2) (SI.pt d))))
      else ctLamT model cf ks Ja d * ctLamT model cf ks Ja d)).hi
  else 0

/-- the label weights g_l = ⌈√ks[l] e^{l d}⌉ of a grid point -/
def ctg (cf : Cfg) (ks : Array SI) (d : Int) : Array Int :=
  (Array.range (cf.LL + 1)).map (fun (l : Nat) => (ks[l]!.sqrt * expI (SI.smulN (l : Int) (SI.pt d))).hi)

def ctG (cf : Cfg) (ks : Array SI) (st : States) (d : Int) : Array Int :=
  Array.map (fun (s : Nat) => umul (umul (ctg cf ks d)[st.t[s]!]! (ctg cf ks d)[st.h[s]!]!) (ctg cf ks d)[st.b[s]!]!)
    (Array.range st.t.size)

theorem mkCT_eq_foldl (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (grid : Array Int) (st : States) :
    mkCT model cf ks kapt Ja grid st =
      ⟨(grid.foldl (fun (acc : Array Int × Array Bool × Array (Array Int)) d =>
          (acc.1.push (ctCon model cf ks kapt Ja d), acc.2.1.push (ctValid model cf Ja d), acc.2.2.push (ctG cf ks st d)))
          (#[], #[], #[])).2.1.any id,
        (grid.foldl (fun (acc : Array Int × Array Bool × Array (Array Int)) d =>
          (acc.1.push (ctCon model cf ks kapt Ja d), acc.2.1.push (ctValid model cf Ja d), acc.2.2.push (ctG cf ks st d)))
          (#[], #[], #[])).1,
        (grid.foldl (fun (acc : Array Int × Array Bool × Array (Array Int)) d =>
          (acc.1.push (ctCon model cf ks kapt Ja d), acc.2.1.push (ctValid model cf Ja d), acc.2.2.push (ctG cf ks st d)))
          (#[], #[], #[])).2.1,
        (grid.foldl (fun (acc : Array Int × Array Bool × Array (Array Int)) d =>
          (acc.1.push (ctCon model cf ks kapt Ja d), acc.2.1.push (ctValid model cf Ja d), acc.2.2.push (ctG cf ks st d)))
          (#[], #[], #[])).2.2⟩ := by
  simp only [mkCT, Id.run, Array.forIn_pure_yield_eq_foldl, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    tsub_zero, add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

theorem foldl_push3 {α β γ δ : Type} (f : α → β) (g : α → γ) (h : α → δ) (l : List α) :
    ∀ (A : Array β) (B : Array γ) (C : Array δ),
      l.foldl (fun (acc : Array β × Array γ × Array δ) a => (acc.1.push (f a), acc.2.1.push (g a), acc.2.2.push (h a)))
          (A, B, C) =
        (A ++ (l.map f).toArray, B ++ (l.map g).toArray, C ++ (l.map h).toArray) := by
  induction l with
  | nil => intro A B C; simp
  | cons a l ih =>
    intro A B C
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.map_cons, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (apply Array.ext'; simp)

theorem mkCT_fields (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (grid : Array Int) (st : States) :
    (mkCT model cf ks kapt Ja grid st).con = grid.map (ctCon model cf ks kapt Ja) ∧
      (mkCT model cf ks kapt Ja grid st).valid = grid.map (ctValid model cf Ja) ∧
      (mkCT model cf ks kapt Ja grid st).G = grid.map (ctG cf ks st) := by
  rw [mkCT_eq_foldl]
  dsimp only
  rw [← Array.foldl_toList, foldl_push3]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Array.empty_append, ← Array.toList_map, Array.toArray_toList]

theorem mkCT_con_size (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (grid : Array Int) (st : States) :
    (mkCT model cf ks kapt Ja grid st).con.size = grid.size := by
  rw [(mkCT_fields model cf ks kapt Ja grid st).1, Array.size_map]

theorem mkCT_con_get (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (grid : Array Int) (st : States) {i : ℕ}
    (hi : i < grid.size) : (mkCT model cf ks kapt Ja grid st).con[i]! = ctCon model cf ks kapt Ja grid[i]! := by
  rw [(mkCT_fields model cf ks kapt Ja grid st).1, getElem!_amap _ _ hi]

theorem mkCT_valid_get (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (grid : Array Int) (st : States) {i : ℕ}
    (hi : i < grid.size) : (mkCT model cf ks kapt Ja grid st).valid[i]! = ctValid model cf Ja grid[i]! := by
  rw [(mkCT_fields model cf ks kapt Ja grid st).2.1, getElem!_amap _ _ hi]

theorem mkCT_G_get (model : Nat) (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (grid : Array Int) (st : States) {i : ℕ}
    (hi : i < grid.size) : (mkCT model cf ks kapt Ja grid st).G[i]! = ctG cf ks st grid[i]! := by
  rw [(mkCT_fields model cf ks kapt Ja grid st).2.2, getElem!_amap _ _ hi]

/-! ### beta -/

/-- the squared norm Σ_{j < x.size} ((G_j x_j)⁺)² of beta -/
def sumSq (Gi x : Array Int) : Nat :=
  (List.range' 0 x.size).foldl (fun (s : Nat) (j : Nat) => s + (Gi[j]! * x[j]!).toNat * (Gi[j]! * x[j]!).toNat) 0

/-- the term of grid point i -/
def betaTerm (ct : CTd) (x : Array Int) (i : Nat) : Int :=
  cdiv (ct.con[i]! * ((ceilSqrt (sumSq ct.G[i]! x) : Nat) : Int)) (SQ * SP)

theorem beta_eq (ct : CTd) (x : Array Int) : beta ct x =
    (List.range' 0 ct.con.size).foldl (fun (best : Int) (i : Nat) =>
      if ct.valid[i]! = true then min best (betaTerm ct x i) else best) SI.BIG := by
  simp only [beta, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right,
    Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind, ite_pure_yield]
  rfl

theorem foldl_min_cases (v : ℕ → Bool) (T : ℕ → ℤ) (l : List ℕ) : ∀ b : ℤ,
    l.foldl (fun best i => if v i = true then min best (T i) else best) b = b ∨
      ∃ i ∈ l, v i = true ∧ l.foldl (fun best i => if v i = true then min best (T i) else best) b = T i := by
  induction l with
  | nil => intro b; left; rfl
  | cons i l ih =>
    intro b
    simp only [List.foldl_cons]
    rcases ih (if v i = true then min b (T i) else b) with h | ⟨j, hj, hvj, hj2⟩
    · rw [h]
      by_cases hv : v i = true
      · rw [if_pos hv]
        rcases min_choice b (T i) with hm | hm
        · left; exact hm
        · right; exact ⟨i, List.mem_cons_self .., hv, hm⟩
      · left; rw [if_neg hv]
    · right; exact ⟨j, List.mem_cons_of_mem _ hj, hvj, hj2⟩

/-- β < BIG is the term of a valid grid point -/
theorem beta_lt_big {ct : CTd} {x : Array Int} (h : beta ct x < SI.BIG) :
    ∃ i, i < ct.con.size ∧ ct.valid[i]! = true ∧ beta ct x = betaTerm ct x i := by
  rw [beta_eq] at h ⊢
  rcases foldl_min_cases (fun i => ct.valid[i]!) (betaTerm ct x) (List.range' 0 ct.con.size) SI.BIG with h1 | ⟨i, hi, hv, he⟩
  · rw [h1] at h; exact absurd h (lt_irrefl _)
  · exact ⟨i, by rw [List.mem_range'_1] at hi; omega, hv, he⟩

/-! ### unpackI of unsigned data -/

theorem unpackI_eq (d : PackedData) : unpackI d =
    d.chunks.foldl (fun (out : Array Int) (c : Nat) =>
      ((List.range' 0 (8192 / d.width)).foldl (fun (r : Array Int × Nat) (_ : Nat) =>
        if r.1.size < d.count then
          (r.1.push (((r.2 &&& (2 ^ d.width - 1) : Nat) : Int) -
            (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0)), r.2 >>> d.width)
        else (r.1, r.2)) (out, c)).1) (Array.mkEmpty d.count) := by
  simp only [unpackI, Id.run, List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    tsub_zero, add_tsub_cancel_right, Nat.div_one, bind_pure_comp, map_pure, pure_bind, ite_pure_yield]
  rfl

theorem unpackI_nonneg (d : PackedData) (hs : d.signed = false) (i : ℕ) : 0 ≤ (unpackI d)[i]! := by
  have inner : ∀ (l : List ℕ) (r : Array Int × Nat), (∀ x ∈ r.1, 0 ≤ x) →
      ∀ x ∈ (l.foldl (fun (r : Array Int × Nat) (_ : Nat) =>
        if r.1.size < d.count then
          (r.1.push (((r.2 &&& (2 ^ d.width - 1) : Nat) : Int) -
            (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0)), r.2 >>> d.width)
        else (r.1, r.2)) r).1, 0 ≤ x := by
    intro l
    induction l with
    | nil => intro r hr; exact hr
    | cons a l ih =>
      intro r hr
      simp only [List.foldl_cons]
      apply ih
      by_cases hc : r.1.size < d.count
      · rw [if_pos hc]
        intro x hx
        rcases Array.mem_push.mp hx with hx | hx
        · exact hr x hx
        · rw [hx, hs]; simp only [Bool.false_eq_true, if_false, sub_zero]; exact Int.natCast_nonneg _
      · rw [if_neg hc]; exact hr
  have outer : ∀ (l : List ℕ) (out : Array Int), (∀ x ∈ out, 0 ≤ x) →
      ∀ x ∈ l.foldl (fun (out : Array Int) (c : Nat) =>
        ((List.range' 0 (8192 / d.width)).foldl (fun (r : Array Int × Nat) (_ : Nat) =>
          if r.1.size < d.count then
            (r.1.push (((r.2 &&& (2 ^ d.width - 1) : Nat) : Int) -
              (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0)), r.2 >>> d.width)
          else (r.1, r.2)) (out, c)).1) out, 0 ≤ x := by
    intro l
    induction l with
    | nil => intro out h; exact h
    | cons a l ih =>
      intro out h
      simp only [List.foldl_cons]
      exact ih _ (inner _ (out, a) h)
  rw [unpackI_eq]
  have hA := outer d.chunks (Array.mkEmpty d.count) (by intro x hx; simp at hx)
  by_cases hi : i < (d.chunks.foldl (fun (out : Array Int) (c : Nat) =>
      ((List.range' 0 (8192 / d.width)).foldl (fun (r : Array Int × Nat) (_ : Nat) =>
        if r.1.size < d.count then
          (r.1.push (((r.2 &&& (2 ^ d.width - 1) : Nat) : Int) -
            (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0)), r.2 >>> d.width)
        else (r.1, r.2)) (out, c)).1) (Array.mkEmpty d.count)).size
  · rw [getElem!_pos _ i hi]; exact hA _ (Array.getElem_mem hi)
  · rw [getElem!_neg _ i hi]; exact le_refl 0

end G2Num.L5
