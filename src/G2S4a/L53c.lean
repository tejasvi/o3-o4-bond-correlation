/-
G2S4a.L53c (post-freeze; L5.3 for the authors, part c;. The hub, A1 and A2 loops (copies in L53b) as
nested List.foldl of explicit step functions.
-/
import G2S4a.L53b

set_option autoImplicit false
set_option linter.auxLemma false

namespace G2S4a.L53

open G2Num.StripS G2Num.SixJ

abbrev St7 := Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Nat
abbrev St8 := Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat
abbrev St9 := Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat ×
  Array Nat
abbrev St6 := Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Nat

theorem a1match_pure {β : Type} (o : Option Nat) (X : Nat → β) (Y : β) :
    a1Loop.match_1 (fun _ => Id (ForInStep β)) o (fun c => pure (ForInStep.yield (X c)))
      (fun _ => pure (ForInStep.yield Y)) = pure (ForInStep.yield (Option.elim o Y X)) := by
  cases o <;> rfl

/-! ### The hub loop -/

def hubStep (L bb g : Nat) (s : Array Nat × Nat) (tp : Nat) : Array Nat × Nat :=
  if admB bb g tp = true then (s.1.set! ((bb * (2 * L + 1) + g) * (L + 1) + tp) s.2, s.2 + 1) else s

theorem hubLoop_eq (L : Nat) : hubLoop L =
    (List.range' 0 (L + 1)).foldl (fun s bb => (List.range' 0 (2 * L + 1)).foldl (fun s g =>
      (List.range' 0 (L + 1)).foldl (hubStep L bb g) s) s)
      (Array.replicate ((L + 1) * (2 * L + 1) * (L + 1)) 0, 0) := by
  simp only [hubLoop, hubStep, Std.Legacy.Range.forIn_eq_forIn_range', range_size, ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

/-! ### The A1 loop -/

/-- one label a of the A1 entry (bb g tp; t h): state (cmap, clo, chi, l1, c1, g1, cnt) -/
def tupStep1 (L P bb g tp t h : Nat) (b : St7) (a : Nat) : St7 :=
  if (admB a g h && admB a t tp) = true then
    (b.1.get? (canonKey bb g tp a t h)).elim
      (if (b.2.2.1.push (sixjSqP (factTable (8 * L + 2)) P bb g tp a t h).2)[b.2.1.size]! > 0 then
        (b.1.insert (canonKey bb g tp a t h) b.2.1.size, b.2.1.push (sixjSqP (factTable (8 * L + 2)) P bb g tp a t h).1,
          b.2.2.1.push (sixjSqP (factTable (8 * L + 2)) P bb g tp a t h).2, b.2.2.2.1.push a, b.2.2.2.2.1.push b.2.1.size,
          b.2.2.2.2.2.1.push (g + 1), b.2.2.2.2.2.2 + 1)
      else
        (b.1.insert (canonKey bb g tp a t h) b.2.1.size, b.2.1.push (sixjSqP (factTable (8 * L + 2)) P bb g tp a t h).1,
          b.2.2.1.push (sixjSqP (factTable (8 * L + 2)) P bb g tp a t h).2, b.2.2.2))
      fun c => if b.2.2.1[c]! > 0 then
        (b.1, b.2.1, b.2.2.1, b.2.2.2.1.push a, b.2.2.2.2.1.push c, b.2.2.2.2.2.1.push (g + 1), b.2.2.2.2.2.2 + 1)
      else b
  else b

def tupFold1 (L P bb g tp t h : Nat) (s : St7) : St7 := (List.range' 0 (2 * L + 1)).foldl (tupStep1 L P bb g tp t h) s

/-- one state (t, h) of the A1 row (bb g tp): state (cmap, clo, chi, i1, q1, l1, c1, g1) -/
def entStep1 (L P bb g tp t : Nat) (sidx : Array Nat) (b : St8) (h : Nat) : St8 :=
  if admB t h bb = true then
    if (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.2.2 > 0 then
      ((tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1.push sidx[(t * (L + 1) + h) * (L + 1) + bb]!,
        b.2.2.2.2.1.push
          (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.1.size,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.2.1)
    else
      ((tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1, b.2.2.2.2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.1,
        (tupFold1 L P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.2.1)
  else b

def entFold1 (L P bb g tp : Nat) (sidx : Array Nat) (s : St8) : St8 :=
  (List.range' 0 (L + 1)).foldl (fun b t => (List.range' 0 (L + 1)).foldl (entStep1 L P bb g tp t sidx) b) s

/-- one hub (bb g tp) of A1: state (cmap, clo, chi, p1, i1, q1, l1, c1, g1) -/
def rowStep1 (L P bb g : Nat) (sidx : Array Nat) (b : St9) (tp : Nat) : St9 :=
  if admB bb g tp = true then
    ((entFold1 L P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).1,
      (entFold1 L P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.1,
      (entFold1 L P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.1,
      b.2.2.2.1.push (entFold1 L P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2.1.size,
      (entFold1 L P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2)
  else b

def a1Fold (L P : Nat) (sidx : Array Nat) : St9 :=
  (List.range' 0 (L + 1)).foldl (fun b bb => (List.range' 0 (2 * L + 1)).foldl (fun b g =>
    (List.range' 0 (L + 1)).foldl (rowStep1 L P bb g sidx) b) b) (∅, #[], #[], #[0], #[], #[0], #[], #[], #[])

theorem a1Loop_eq (L P : Nat) (sidx : Array Nat) : a1Loop L P sidx = a1Fold L P sidx := by
  simp only [a1Loop, a1Fold, rowStep1, entFold1, entStep1, tupFold1, tupStep1, Std.Legacy.Range.forIn_eq_forIn_range',
    range_size, ite_pure_yield, a1match_pure, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

/-! ### The A2 loop -/

abbrev St7b := Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat

/-- one label b of the A2 entry (tp hp bbp; bb g): state (cmap, clo, chi, l2, c2, cnt) -/
def tupStep2 (L P tp hp bbp bb g : Nat) (b : St6) (x : Nat) : St6 :=
  if (admB x hp g && admB x bb bbp) = true then
    (b.1.get? (canonKey tp hp bbp x bb g)).elim
      (if (b.2.2.1.push (sixjSqP (factTable (8 * L + 2)) P tp hp bbp x bb g).2)[b.2.1.size]! > 0 then
        (b.1.insert (canonKey tp hp bbp x bb g) b.2.1.size,
          b.2.1.push (sixjSqP (factTable (8 * L + 2)) P tp hp bbp x bb g).1,
          b.2.2.1.push (sixjSqP (factTable (8 * L + 2)) P tp hp bbp x bb g).2, b.2.2.2.1.push x,
          b.2.2.2.2.1.push b.2.1.size, b.2.2.2.2.2 + 1)
      else
        (b.1.insert (canonKey tp hp bbp x bb g) b.2.1.size,
          b.2.1.push (sixjSqP (factTable (8 * L + 2)) P tp hp bbp x bb g).1,
          b.2.2.1.push (sixjSqP (factTable (8 * L + 2)) P tp hp bbp x bb g).2, b.2.2.2))
      fun c => if b.2.2.1[c]! > 0 then
        (b.1, b.2.1, b.2.2.1, b.2.2.2.1.push x, b.2.2.2.2.1.push c, b.2.2.2.2.2 + 1)
      else b
  else b

def tupFold2 (L P tp hp bbp bb g : Nat) (s : St6) : St6 :=
  (List.range' 0 (2 * L + 1)).foldl (tupStep2 L P tp hp bbp bb g) s

/-- one hub (bb, g) of the A2 row of the state (tp hp bbp): state (cmap, clo, chi, i2, q2, l2, c2) -/
def entStep2 (L P tp hp bbp bb : Nat) (hidx : Array Nat) (b : St7b) (g : Nat) : St7b :=
  if admB bb g tp = true then
    if (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.2.2 > 0 then
      ((tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1.push hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]!,
        b.2.2.2.2.1.push (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.1.size,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.2.1)
    else
      ((tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1, b.2.2.2.2.1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold2 L P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.2.1)
  else b

def entFold2 (L P tp hp bbp : Nat) (hidx : Array Nat) (s : St7b) : St7b :=
  (List.range' 0 (L + 1)).foldl (fun b bb => (List.range' 0 (2 * L + 1)).foldl (entStep2 L P tp hp bbp bb hidx) b) s

/-- one state row s of A2: state (cmap, clo, chi, p2, i2, q2, l2, c2) -/
def rowStep2 (L P : Nat) (ts hs bs hidx : Array Nat) (b : St8) (s : Nat) : St8 :=
  ((entFold2 L P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).1,
    (entFold2 L P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.1,
    (entFold2 L P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.1,
    b.2.2.2.1.push (entFold2 L P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2.1.size,
    (entFold2 L P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2)

def a2Fold (L P : Nat) (ts hs bs hidx : Array Nat) (cm : Std.HashMap Nat Nat) (clo0 chi0 : Array Nat) : St8 :=
  (List.range' 0 ts.size).foldl (rowStep2 L P ts hs bs hidx) (cm, clo0, chi0, #[0], #[], #[0], #[], #[])

theorem a2Loop_eq (L P : Nat) (ts hs bs hidx : Array Nat) (cm : Std.HashMap Nat Nat) (clo0 chi0 : Array Nat) :
    a2Loop L P ts hs bs hidx cm clo0 chi0 = a2Fold L P ts hs bs hidx cm clo0 chi0 := by
  simp only [a2Loop, a2Fold, rowStep2, entFold2, entStep2, tupFold2, tupStep2, Std.Legacy.Range.forIn_eq_forIn_range',
    range_size, ite_pure_yield, a1match_pure, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

end G2S4a.L53
