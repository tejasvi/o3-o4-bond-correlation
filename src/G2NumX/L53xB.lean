/-
G2NumX.L53xB (kernel-only; L5.3 at N = 3, part B): the g table, A1 and A2 loop copies of G2NumX.L53xA as nested
List.foldl of explicit step functions. The label (tuple), entry and row steps are generic (tupStepG, entStepG, rowStepG) and
shared by A1 and A2; the cache `match` becomes Option.elim through one lemma (both loops use the matcher a1Loop3.match_1).
No evaluation.
-/
import G2NumX.L53xA

set_option autoImplicit false
set_option linter.auxLemma false

namespace G2Num.L53x

open G2Num.StripS (TupS admB)
open G2Num.StripS3 (StructL3 imul coef3)

abbrev CM := Std.HashMap Nat (Int × Int)
/-- (cmap, k1s, k0s, krs, kns, l, cnt) -/
abbrev St7 := CM × Array Nat × Array Nat × Array Nat × Array Bool × Array Nat × Nat
/-- (cmap, k1s, k0s, krs, kns, i, q, l) -/
abbrev St8 := CM × Array Nat × Array Nat × Array Nat × Array Bool × Array Nat × Array Nat × Array Nat
/-- (cmap, k1s, k0s, krs, kns, p, i, q, l) -/
abbrev St9 := CM × Array Nat × Array Nat × Array Nat × Array Bool × Array Nat × Array Nat × Array Nat × Array Nat

theorem match3_pure {β : Type} (o : Option (Int × Int)) (X : Int × Int → β) (Y : β) :
    a1Loop3.match_1 (fun _ => Id (ForInStep β)) o (fun v => pure (ForInStep.yield (X v)))
      (fun _ => pure (ForInStep.yield Y)) = pure (ForInStep.yield (Option.elim o Y X)) := by
  cases o <;> rfl

/-- push one tuple: label x, coefficient enclosure cf (scale 2^P) in mid-radius limb form -/
def pushT (s : St7) (x : Nat) (cf : Int × Int) : St7 :=
  (s.1, s.2.1.push (((cf.1 + cf.2) / 2).natAbs / 67108864), s.2.2.1.push (((cf.1 + cf.2) / 2).natAbs % 67108864),
    s.2.2.2.1.push (cf.2 - (cf.1 + cf.2) / 2).toNat, s.2.2.2.2.1.push (decide ((cf.1 + cf.2) / 2 < 0)),
    s.2.2.2.2.2.1.push x, s.2.2.2.2.2.2 + 1)

/-- one label x of an entry (labels failing cond are skipped): the signed 6j enclosure from the cache at key x, or fresh
(sx x, then cached); the coefficient coef3 neg (g1 x) (g2 x) (6j) P 52, pushed when its enclosure is not [0, 0] -/
def tupStepG (neg : Bool) (g1 g2 : Nat → Int × Int) (cond : Nat → Bool) (key : Nat → Nat) (sx : Nat → Int × Int)
    (P : Nat) (s : St7) (x : Nat) : St7 :=
  if cond x = true then
    (s.1.get? (key x)).elim
      (if ((coef3 neg (g1 x) (g2 x) (sx x) P 52).1 != 0 || (coef3 neg (g1 x) (g2 x) (sx x) P 52).2 != 0) = true then
        pushT (s.1.insert (key x) (sx x), s.2) x (coef3 neg (g1 x) (g2 x) (sx x) P 52)
      else (s.1.insert (key x) (sx x), s.2))
      fun v => if ((coef3 neg (g1 x) (g2 x) v P 52).1 != 0 || (coef3 neg (g1 x) (g2 x) v P 52).2 != 0) = true then
        pushT s x (coef3 neg (g1 x) (g2 x) v P 52)
      else s
  else s

/-- one entry (column col; admissible iff adm) of a row: the label fold tf from cnt = 0; the entry is kept iff it has a tuple -/
def entStepG (adm : Bool) (col : Nat) (tf : St7 → St7) (s : St8) : St8 :=
  if adm = true then
    let r := tf (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.2, 0)
    if r.2.2.2.2.2.2 > 0 then
      (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, s.2.2.2.2.2.1.push col, s.2.2.2.2.2.2.1.push r.2.2.2.2.2.1.size,
        r.2.2.2.2.2.1)
    else (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, r.2.2.2.2.2.1)
  else s

/-- one row: the entry fold ef, then the row pointer -/
def rowStepG (ef : St8 → St8) (s : St9) : St9 :=
  let r := ef (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2)
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, s.2.2.2.2.2.1.push r.2.2.2.2.2.1.size, r.2.2.2.2.2)

/-! ### The g table -/

def gtFold (L : Nat) : Array (Int × Int) :=
  (List.range' 0 (2 * L + 1)).foldl (fun g x => (List.range' 0 (2 * L + 1)).foldl (fun g y =>
    (List.range' 0 (2 * L + 1)).foldl (fun g z => g.push (G2Num.SixJ.gFacP (G2Num.SixJ.factTable (16 * L + 2)) 52 x y z))
      g) g) (Array.mkEmpty ((2 * L + 1) * (2 * L + 1) * (2 * L + 1)))

theorem gtLoop3_eq (L : Nat) : gtLoop3 L = gtFold L := by
  simp only [gtLoop3, gtFold, Std.Legacy.Range.forIn_eq_forIn_range', G2S4a.L53.range_size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run]
  rfl

/-! ### A1: rows = hubs (a, b2, c2), entries = states (a, b, c), labels q -/

def tupFold1 (L Lv P : Nat) (gt : Array (Int × Int)) (a b2 c2 b c : Nat) (s : St7) : St7 :=
  (List.range' 0 (Lv + 1)).foldl (tupStepG ((a + c + c2) % 2 == 1)
    (fun q => gt[(b2 * (2 * L + 1) + q) * (2 * L + 1) + b]!) (fun q => gt[(c2 * (2 * L + 1) + q) * (2 * L + 1) + c]!)
    (fun q => admB b2 b q && admB c c2 q) (fun q => G2Num.SixJ.canonKey b2 c2 a c b q)
    (fun q => G2Num.SixJ.sixjIntP (G2Num.SixJ.factTable (16 * L + 2)) 52 b2 c2 a c b q) P) s

def entFold1 (L Lv P : Nat) (gt : Array (Int × Int)) (sidx : Array Nat) (a b2 c2 : Nat) (s : St8) : St8 :=
  (List.range' 0 (L + 1)).foldl (fun s b => (List.range' 0 (L + 1)).foldl (fun s c =>
    entStepG (admB a b c) sidx[(a * (L + 1) + b) * (L + 1) + c]! (tupFold1 L Lv P gt a b2 c2 b c) s) s) s

def rowStep1 (L Lv P : Nat) (gt : Array (Int × Int)) (sidx : Array Nat) (a b2 c2 : Nat) (s : St9) : St9 :=
  if admB a b2 c2 = true then rowStepG (entFold1 L Lv P gt sidx a b2 c2) s else s

def a1Fold3 (L Lv P : Nat) (gt : Array (Int × Int)) (sidx : Array Nat) : St9 :=
  (List.range' 0 (L + 1)).foldl (fun s a => (List.range' 0 (2 * L + 1)).foldl (fun s b2 =>
    (List.range' 0 (L + 1)).foldl (fun s c2 => rowStep1 L Lv P gt sidx a b2 c2 s) s) s)
    (∅, #[], #[], #[], #[], #[0], #[], #[0], #[])

theorem a1Loop3_eq (L Lv P : Nat) (gt : Array (Int × Int)) (sidx : Array Nat) :
    a1Loop3 L Lv P gt sidx = a1Fold3 L Lv P gt sidx := by
  simp only [a1Loop3, a1Fold3, rowStep1, rowStepG, entFold1, entStepG, tupFold1,
    Std.Legacy.Range.forIn_eq_forIn_range', G2S4a.L53.range_size, G2S4a.L53.ite_pure_yield, match3_pure,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

/-! ### A2: rows = states s = (a1, b1, c2), entries = hubs (a, b2, c2), labels p -/

def tupFold2 (L Lv P : Nat) (gt : Array (Int × Int)) (a1 b1 c2 a b2 : Nat) (s : St7) : St7 :=
  (List.range' 0 (Lv + 1)).foldl (tupStepG ((a + b1) % 2 == 1)
    (fun p => gt[(a1 * (2 * L + 1) + p) * (2 * L + 1) + a]!) (fun p => gt[(b1 * (2 * L + 1) + p) * (2 * L + 1) + b2]!)
    (fun p => admB a1 a p && admB b2 b1 p) (fun p => G2Num.SixJ.canonKey a1 b1 c2 b2 a p)
    (fun p => G2Num.SixJ.sixjIntP (G2Num.SixJ.factTable (16 * L + 2)) 52 a1 b1 c2 b2 a p) P) s

def entFold2 (L Lv P : Nat) (gt : Array (Int × Int)) (hidx : Array Nat) (a1 b1 c2 : Nat) (s : St8) : St8 :=
  (List.range' 0 (L + 1)).foldl (fun s a => (List.range' 0 (2 * L + 1)).foldl (fun s b2 =>
    entStepG (admB a b2 c2) hidx[(a * (2 * L + 1) + b2) * (L + 1) + c2]! (tupFold2 L Lv P gt a1 b1 c2 a b2) s) s) s

def a2Fold3 (L Lv P : Nat) (gt : Array (Int × Int)) (ts hs bs hidx : Array Nat) (cm0 : CM) (k1s0 k0s0 krs0 : Array Nat)
    (kns0 : Array Bool) : St9 :=
  (List.range' 0 ts.size).foldl (fun s st => rowStepG (entFold2 L Lv P gt hidx ts[st]! hs[st]! bs[st]!) s)
    (cm0, k1s0, k0s0, krs0, kns0, #[0], #[], #[0], #[])

theorem a2Loop3_eq (L Lv P : Nat) (gt : Array (Int × Int)) (ts hs bs hidx : Array Nat) (cm0 : CM)
    (k1s0 k0s0 krs0 : Array Nat) (kns0 : Array Bool) :
    a2Loop3 L Lv P gt ts hs bs hidx cm0 k1s0 k0s0 krs0 kns0 = a2Fold3 L Lv P gt ts hs bs hidx cm0 k1s0 k0s0 krs0 kns0 := by
  simp only [a2Loop3, a2Fold3, rowStepG, entFold2, entStepG, tupFold2,
    Std.Legacy.Range.forIn_eq_forIn_range', G2S4a.L53.range_size, G2S4a.L53.ite_pure_yield, match3_pure,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Prod.mk.eta]
  rfl

/-! ### The loop results of buildStruct3V as folds -/

theorem A1of_eq (L Lv P : Nat) : A1of L Lv P = a1Fold3 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1 := by
  unfold A1of
  rw [a1Loop3_eq, gtLoop3_eq]

theorem A2of_eq (L Lv P : Nat) : A2of L Lv P =
    a2Fold3 L Lv P (gtFold L) (G2S4a.L53.stLoop L).2.1 (G2S4a.L53.stLoop L).2.2.1 (G2S4a.L53.stLoop L).2.2.2
      (G2S4a.L53.hubLoop L).1 (A1of L Lv P).1 (A1of L Lv P).2.1 (A1of L Lv P).2.2.1 (A1of L Lv P).2.2.2.1
      (A1of L Lv P).2.2.2.2.1 := by
  unfold A2of
  rw [a2Loop3_eq, gtLoop3_eq]

end G2Num.L53x
