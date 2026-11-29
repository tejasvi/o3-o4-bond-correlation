/-
G2S4a.L53Vc (kernel-only; L5.3 for the small-J N = 4 structure, part c;. The A1 and A2 loops of
buildStructV (copies in L53Vb) as nested List.foldl of L53c's step functions (tupStep1, tupStep2 do not depend on the label
range); only the label folds run over [0, Lv]. Text from L53c by.
-/
import G2S4a.L53Vb

set_option autoImplicit false
set_option linter.auxLemma false

namespace G2S4a.L53

open G2Num.StripS G2Num.SixJ

theorem a1match_pureV {β : Type} (o : Option Nat) (X : Nat → β) (Y : β) :
    a1LoopV.match_1 (fun _ => Id (ForInStep β)) o (fun c => pure (ForInStep.yield (X c)))
      (fun _ => pure (ForInStep.yield Y)) = pure (ForInStep.yield (Option.elim o Y X)) := by
  cases o <;> rfl

def tupFold1V (L Lv P bb g tp t h : Nat) (s : St7) : St7 := (List.range' 0 (Lv + 1)).foldl (tupStep1 L P bb g tp t h) s

/-- one state (t, h) of the A1 row (bb g tp): state (cmap, clo, chi, i1, q1, l1, c1, g1) -/
def entStep1V (L Lv P bb g tp t : Nat) (sidx : Array Nat) (b : St8) (h : Nat) : St8 :=
  if admB t h bb = true then
    if (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.2.2 > 0 then
      ((tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1.push sidx[(t * (L + 1) + h) * (L + 1) + bb]!,
        b.2.2.2.2.1.push
          (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.1.size,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.2.1)
    else
      ((tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1, b.2.2.2.2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.1,
        (tupFold1V L Lv P bb g tp t h (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, 0)).2.2.2.2.2.1)
  else b

def entFold1V (L Lv P bb g tp : Nat) (sidx : Array Nat) (s : St8) : St8 :=
  (List.range' 0 (L + 1)).foldl (fun b t => (List.range' 0 (L + 1)).foldl (entStep1V L Lv P bb g tp t sidx) b) s

/-- one hub (bb g tp) of A1: state (cmap, clo, chi, p1, i1, q1, l1, c1, g1) -/
def rowStep1V (L Lv P bb g : Nat) (sidx : Array Nat) (b : St9) (tp : Nat) : St9 :=
  if admB bb g tp = true then
    ((entFold1V L Lv P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).1,
      (entFold1V L Lv P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.1,
      (entFold1V L Lv P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.1,
      b.2.2.2.1.push (entFold1V L Lv P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2.1.size,
      (entFold1V L Lv P bb g tp sidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2)
  else b

def a1FoldV (L Lv P : Nat) (sidx : Array Nat) : St9 :=
  (List.range' 0 (L + 1)).foldl (fun b bb => (List.range' 0 (2 * L + 1)).foldl (fun b g =>
    (List.range' 0 (L + 1)).foldl (rowStep1V L Lv P bb g sidx) b) b) (∅, #[], #[], #[0], #[], #[0], #[], #[], #[])

theorem a1Loop_eqV (L Lv P : Nat) (sidx : Array Nat) : a1LoopV L Lv P sidx = a1FoldV L Lv P sidx := by
  simp only [a1LoopV, a1FoldV, rowStep1V, entFold1V, entStep1V, tupFold1V, tupStep1, Std.Legacy.Range.forIn_eq_forIn_range',
    range_size, ite_pure_yield, a1match_pureV, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

/-! ### The A2 loop -/

def tupFold2V (L Lv P tp hp bbp bb g : Nat) (s : St6) : St6 :=
  (List.range' 0 (Lv + 1)).foldl (tupStep2 L P tp hp bbp bb g) s

/-- one hub (bb, g) of the A2 row of the state (tp hp bbp): state (cmap, clo, chi, i2, q2, l2, c2) -/
def entStep2V (L Lv P tp hp bbp bb : Nat) (hidx : Array Nat) (b : St7b) (g : Nat) : St7b :=
  if admB bb g tp = true then
    if (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.2.2 > 0 then
      ((tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1.push hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]!,
        b.2.2.2.2.1.push (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.1.size,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.2.1)
    else
      ((tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.1,
        b.2.2.2.1, b.2.2.2.2.1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.1,
        (tupFold2V L Lv P tp hp bbp bb g (b.1, b.2.1, b.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2, 0)).2.2.2.2.1)
  else b

def entFold2V (L Lv P tp hp bbp : Nat) (hidx : Array Nat) (s : St7b) : St7b :=
  (List.range' 0 (L + 1)).foldl (fun b bb => (List.range' 0 (2 * L + 1)).foldl (entStep2V L Lv P tp hp bbp bb hidx) b) s

/-- one state row s of A2: state (cmap, clo, chi, p2, i2, q2, l2, c2) -/
def rowStep2V (L Lv P : Nat) (ts hs bs hidx : Array Nat) (b : St8) (s : Nat) : St8 :=
  ((entFold2V L Lv P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).1,
    (entFold2V L Lv P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.1,
    (entFold2V L Lv P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.1,
    b.2.2.2.1.push (entFold2V L Lv P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2.1.size,
    (entFold2V L Lv P ts[s]! hs[s]! bs[s]! hidx (b.1, b.2.1, b.2.2.1, b.2.2.2.2)).2.2.2)

def a2FoldV (L Lv P : Nat) (ts hs bs hidx : Array Nat) (cm : Std.HashMap Nat Nat) (clo0 chi0 : Array Nat) : St8 :=
  (List.range' 0 ts.size).foldl (rowStep2V L Lv P ts hs bs hidx) (cm, clo0, chi0, #[0], #[], #[0], #[], #[])

theorem a2Loop_eqV (L Lv P : Nat) (ts hs bs hidx : Array Nat) (cm : Std.HashMap Nat Nat) (clo0 chi0 : Array Nat) :
    a2LoopV L Lv P ts hs bs hidx cm clo0 chi0 = a2FoldV L Lv P ts hs bs hidx cm clo0 chi0 := by
  simp only [a2LoopV, a2FoldV, rowStep2V, entFold2V, entStep2V, tupFold2V, tupStep2, Std.Legacy.Range.forIn_eq_forIn_range',
    range_size, ite_pure_yield, a1match_pureV, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

end G2S4a.L53
