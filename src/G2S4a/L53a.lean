/-
G2S4a.L53a (post-freeze; L5.3 for the authors, part a;. The loops of G2Num.StripS.buildStruct as list folds
(Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl; no evaluation), the state loop as the lexicographic
list of admissible triples, and stmt_stRep_isEnum.
-/
import G2Num.L5StmtsF

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then (pure (ForInStep.yield x) : Id (ForInStep β)) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

theorem range_size (n : ℕ) : [0:n].size = n := by
  simp only [Std.Legacy.Range.size]
  omega

theorem admB_iff (a b c : ℕ) : admB a b c = true ↔ G2S4a.adm a b c := by
  unfold admB G2S4a.adm
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.even_iff]
  split <;> omega

/-! ### The state loop -/

/-- the state loop of buildStruct, copied (its fields are those of buildStruct by rfl) -/
def stLoop (L : ℕ) : Array ℕ × Array ℕ × Array ℕ × Array ℕ := Id.run do
  let n := L + 1
  let mut sidx : Array Nat := Array.replicate (n * n * n) 0
  let mut ts : Array Nat := #[]
  let mut hs : Array Nat := #[]
  let mut bs : Array Nat := #[]
  for t in [0:n] do
    for h in [0:n] do
      for b in [0:n] do
        if admB t h b then
          sidx := sidx.set! ((t * n + h) * n + b) ts.size
          ts := ts.push t
          hs := hs.push h
          bs := bs.push b
  return (sidx, ts, hs, bs)

theorem buildStruct_ts (L P : ℕ) : (buildStruct L P).ts = (stLoop L).2.1 := rfl
theorem buildStruct_hs (L P : ℕ) : (buildStruct L P).hs = (stLoop L).2.2.1 := rfl
theorem buildStruct_bs (L P : ℕ) : (buildStruct L P).bs = (stLoop L).2.2.2 := rfl
theorem buildStruct_nS (L P : ℕ) : (buildStruct L P).nS = (stLoop L).2.1.size := rfl
theorem buildStruct_L (L P : ℕ) : (buildStruct L P).L = L := rfl

/-- one step of the state loop -/
def stStep (n t h : ℕ) (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (b : ℕ) :
    Array ℕ × Array ℕ × Array ℕ × Array ℕ :=
  if admB t h b = true then (s.1.set! ((t * n + h) * n + b) s.2.1.size, s.2.1.push t, s.2.2.1.push h, s.2.2.2.push b)
  else s

theorem stLoop_eq (L : ℕ) : stLoop L =
    (List.range' 0 (L + 1)).foldl (fun s t => (List.range' 0 (L + 1)).foldl (fun s h =>
      (List.range' 0 (L + 1)).foldl (stStep (L + 1) t h) s) s)
      (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0, #[], #[], #[]) := by
  simp only [stLoop, stStep, Std.Legacy.Range.forIn_eq_forIn_range', range_size, ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

/-- the admissible triples (t, h, bb), labels ≤ L, in lexicographic order -/
def admTriples (L : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 0 (L + 1)).flatMap fun t => (List.range' 0 (L + 1)).flatMap fun h =>
    ((List.range' 0 (L + 1)).filter fun b => admB t h b).map fun b => (t, h, b)

/-- the three label arrays of a state are the projections of a list of triples -/
def Proj (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  s.2.1.toList = T.map (·.1) ∧ s.2.2.1.toList = T.map (·.2.1) ∧ s.2.2.2.toList = T.map (·.2.2)

theorem proj_foldB (n t h : ℕ) (lb : List ℕ) (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ))
    (hs : Proj s T) : Proj (lb.foldl (stStep n t h) s) (T ++ (lb.filter fun b => admB t h b).map fun b => (t, h, b)) := by
  induction lb generalizing s T with
  | nil => simpa using hs
  | cons b lb ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases hb : admB t h b = true
    · have h1 : Proj (stStep n t h s b) (T ++ [(t, h, b)]) := by
        obtain ⟨h1, h2, h3⟩ := hs
        simp [stStep, hb, Proj, h1, h2, h3]
      have h2 := ih _ _ h1
      simpa [hb, List.append_assoc] using h2
    · have h1 : stStep n t h s b = s := by simp [stStep, hb]
      rw [h1]
      simpa [hb] using ih s T hs

theorem proj_foldH (n t : ℕ) (lh lb : List ℕ) (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ))
    (hs : Proj s T) : Proj (lh.foldl (fun s h => lb.foldl (stStep n t h) s) s)
      (T ++ lh.flatMap fun h => (lb.filter fun b => admB t h b).map fun b => (t, h, b)) := by
  induction lh generalizing s T with
  | nil => simpa using hs
  | cons h lh ih =>
    rw [List.foldl_cons, List.flatMap_cons]
    have h1 := proj_foldB n t h lb s T hs
    have h2 := ih _ _ h1
    simpa [List.append_assoc] using h2

theorem proj_foldT (n : ℕ) (lt lh lb : List ℕ) (s : Array ℕ × Array ℕ × Array ℕ × Array ℕ) (T : List (ℕ × ℕ × ℕ))
    (hs : Proj s T) : Proj (lt.foldl (fun s t => lh.foldl (fun s h => lb.foldl (stStep n t h) s) s) s)
      (T ++ lt.flatMap fun t => lh.flatMap fun h => (lb.filter fun b => admB t h b).map fun b => (t, h, b)) := by
  induction lt generalizing s T with
  | nil => simpa using hs
  | cons t lt ih =>
    rw [List.foldl_cons, List.flatMap_cons]
    have h1 := proj_foldH n t lh lb s T hs
    have h2 := ih _ _ h1
    simpa [List.append_assoc] using h2

theorem stLoop_proj (L : ℕ) : Proj (stLoop L) (admTriples L) := by
  rw [stLoop_eq]
  have h0 : Proj (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0, (#[] : Array ℕ), (#[] : Array ℕ), (#[] : Array ℕ)) [] := by
    simp [Proj]
  simpa [admTriples] using proj_foldT (L + 1) (List.range' 0 (L + 1)) (List.range' 0 (L + 1)) (List.range' 0 (L + 1)) _ [] h0

theorem ts_toList (L P : ℕ) : (buildStruct L P).ts.toList = (admTriples L).map (·.1) := by
  rw [buildStruct_ts]
  exact (stLoop_proj L).1
theorem hs_toList (L P : ℕ) : (buildStruct L P).hs.toList = (admTriples L).map (·.2.1) := by
  rw [buildStruct_hs]
  exact (stLoop_proj L).2.1
theorem bs_toList (L P : ℕ) : (buildStruct L P).bs.toList = (admTriples L).map (·.2.2) := by
  rw [buildStruct_bs]
  exact (stLoop_proj L).2.2

theorem nS_eq (L P : ℕ) : (buildStruct L P).nS = (admTriples L).length := by
  rw [buildStruct_nS, ← Array.length_toList, (stLoop_proj L).1, List.length_map]

/-- the entries of the label arrays at a valid index -/
theorem ts_get (L P i : ℕ) (hi : i < (admTriples L).length) :
    (buildStruct L P).ts[i]! = ((admTriples L)[i]'hi).1 := by
  have h1 := ts_toList L P
  have hlen : i < (buildStruct L P).ts.size := by
    rw [← Array.length_toList, h1, List.length_map]; exact hi
  rw [getElem!_pos (buildStruct L P).ts i hlen, ← Array.getElem_toList]
  simp only [h1, List.getElem_map]
theorem hs_get (L P i : ℕ) (hi : i < (admTriples L).length) :
    (buildStruct L P).hs[i]! = ((admTriples L)[i]'hi).2.1 := by
  have h1 := hs_toList L P
  have hlen : i < (buildStruct L P).hs.size := by
    rw [← Array.length_toList, h1, List.length_map]; exact hi
  rw [getElem!_pos (buildStruct L P).hs i hlen, ← Array.getElem_toList]
  simp only [h1, List.getElem_map]
theorem bs_get (L P i : ℕ) (hi : i < (admTriples L).length) :
    (buildStruct L P).bs[i]! = ((admTriples L)[i]'hi).2.2 := by
  have h1 := bs_toList L P
  have hlen : i < (buildStruct L P).bs.size := by
    rw [← Array.length_toList, h1, List.length_map]; exact hi
  rw [getElem!_pos (buildStruct L P).bs i hlen, ← Array.getElem_toList]
  simp only [h1, List.getElem_map]

theorem mem_admTriples (L t h b : ℕ) : (t, h, b) ∈ admTriples L ↔ t ≤ L ∧ h ≤ L ∧ b ≤ L ∧ G2S4a.adm t h b := by
  simp only [admTriples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨t', ⟨_, ht⟩, h', ⟨_, hh⟩, b', ⟨⟨_, hb⟩, hadm⟩, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, (admB_iff _ _ _).mp hadm⟩
  · rintro ⟨ht, hh, hb, hadm⟩
    exact ⟨t, ⟨by omega, by omega⟩, h, ⟨by omega, by omega⟩, b, ⟨⟨by omega, by omega⟩, (admB_iff _ _ _).mpr hadm⟩, rfl, rfl, rfl⟩

theorem nodup_admTriples (L : ℕ) : (admTriples L).Nodup := by
  unfold admTriples
  refine List.nodup_flatMap.mpr ⟨fun t _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun h _ => ?_, ?_⟩
    · exact (List.Nodup.filter _ List.nodup_range').map fun b b' e => by simpa using e
    · refine List.Nodup.pairwise_of_forall_ne List.nodup_range' fun h1 _ h2 _ hne => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_filter]
      rintro _ ⟨b1, _, rfl⟩ ⟨b2, _, e⟩
      simp only [Prod.mk.injEq] at e
      exact hne e.2.1.symm
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range' fun t1 _ t2 _ hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map, List.mem_filter]
    rintro _ ⟨h1, _, b1, _, rfl⟩ ⟨h2, _, b2, _, e⟩
    simp only [Prod.mk.injEq] at e
    exact hne e.1.symm

/-- ★ stmt_stRep_isEnum -/
theorem stmt_stRep_isEnum_holds : G2Num.Link.stmt_stRep_isEnum := by
  intro L
  have hn : G2Num.Link.nAdm L = (admTriples L).length := nS_eq L 0
  have hst : ∀ i : Fin (G2Num.Link.nAdm L), G2Num.Link.stRep L i =
      ![((admTriples L)[(i : ℕ)]'(hn ▸ i.isLt)).1, ((admTriples L)[(i : ℕ)]'(hn ▸ i.isLt)).2.1,
        ((admTriples L)[(i : ℕ)]'(hn ▸ i.isLt)).2.2] := by
    intro i
    unfold G2Num.Link.stRep
    rw [ts_get L 0 i (hn ▸ i.isLt), hs_get L 0 i (hn ▸ i.isLt), bs_get L 0 i (hn ▸ i.isLt)]
  constructor
  · intro i j hij
    rw [hst i, hst j] at hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    have h2 := congrFun hij 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    have htrip : (admTriples L)[(i : ℕ)]'(hn ▸ i.isLt) = (admTriples L)[(j : ℕ)]'(hn ▸ j.isLt) :=
      Prod.ext h0 (Prod.ext h1 h2)
    exact Fin.ext ((nodup_admTriples L).getElem_inj_iff.mp htrip)
  · intro s
    have hs : s = ![s 0, s 1, s 2] := by
      funext k
      fin_cases k <;> rfl
    constructor
    · intro hmem
      simp only [G2S4a.admBox, G2S4a.box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hmem
      obtain ⟨hbox, hadm⟩ := hmem
      have hm : (s 0, s 1, s 2) ∈ admTriples L :=
        (mem_admTriples L _ _ _).mpr ⟨by have := hbox 0; omega, by have := hbox 1; omega, by have := hbox 2; omega, hadm⟩
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
      refine ⟨⟨k, hn ▸ hk⟩, ?_⟩
      rw [hst, hs]
      simp only [hke]
    · rintro ⟨i, rfl⟩
      rw [hst i]
      have hm := List.getElem_mem (hn ▸ i.isLt : (i : ℕ) < (admTriples L).length)
      have h3 := (mem_admTriples L ((admTriples L)[(i : ℕ)]'(hn ▸ i.isLt)).1 ((admTriples L)[(i : ℕ)]'(hn ▸ i.isLt)).2.1
        ((admTriples L)[(i : ℕ)]'(hn ▸ i.isLt)).2.2).mp (by simpa using hm)
      simp only [G2S4a.admBox, G2S4a.box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp <;> omega
      · simpa using h3.2.2.2

end G2S4a.L53
