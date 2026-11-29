/-
G2Num.StripStructN4: the structure of the three-row strip transfer at N = 4 for any L, built in core Lean (no data module). It is the
construction of (which reproduces the certified run's counts at L = 14):
- states (t, h, bb), labels ≤ L, admissible, in lexicographic order; hubs (bb, g, tp), g ≤ 2L, admissible, lexicographic;
- A1 (rows = hubs, columns = states): for each hub (bb, g, tp) and state (t, h, bb), the tuples (a, {bb g tp; a t h}², g + 1) over the
  vertical labels a ≤ Lv = 2L with adm(a, g, h), adm(a, t, tp) and a nonzero 6j symbol;
- A2 (rows = states (tp, hp, bbp), columns = hubs (bb, g, tp)): the tuples (b, {tp hp bbp; b bb g}², 1) over b ≤ Lv with
  adm(b, hp, g), adm(b, bb, bbp) and a nonzero 6j symbol;
- CSR order (row, column, label); 6j² by the Racah formula on doubled labels in exact integers, one value per symmetry class (the
  canonical key of: the minimum over the four row swaps of the sorted columns), stored as [floor, ceil] at scale
  2^P.
The 6j² values and the canonical key come from the shared 6j module (G2Num.SixJCore: `sixjSqP`, `canonKey`, `factTable`), whose
agreement with the exact Racah definition is proved in G2Num.SixJ (sixjSqP_spec, sixjSq_decodeKey;. They
enter the strip check through native_decide together with the rest of the computation; S4(a)'s Phase 3 (hRecoupling) links them
to the transfer operator.
Hypotheses of those two theorems at every evaluated symbol: four labels are at most L and two at most 2L, so the label sum is at
most 8L and `factTable (8 * L + 2)` is long enough (sixjSqP_spec); every label is at most 2L < 128 for L < 64 (sixjSq_decodeKey).
Zero symbols (ceiling 0) are skipped.
-/
import Std.Data.HashMap
import G2Num.SixJCore

namespace G2Num.StripS

def admB (a b c : Nat) : Bool := (a + b + c) % 2 == 0 && (if a ≥ b then a - b else b - a) ≤ c && c ≤ a + b

/-- a sparse factor's tuple structure (as G2Num.PilotF.Tup) -/
structure TupS where
  nr : Nat
  indptr : Array Nat
  indices : Array Nat
  tptr : Array Nat
  lab : Array Nat
  cls : Array Nat
  gmul : Array Nat
deriving Inhabited

structure StructL where
  L : Nat
  nS : Nat
  nH : Nat
  ts : Array Nat
  hs : Array Nat
  bs : Array Nat
  t1 : TupS
  t2 : TupS
  clsLo : Array Nat
  clsHi : Array Nat
deriving Inhabited

def buildStruct (L P : Nat) : StructL := Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := 2 * L + 1
  let F := G2Num.SixJ.factTable (8 * L + 2)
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
  let mut hidx : Array Nat := Array.replicate (n * ng * n) 0
  let mut nH := 0
  for bb in [0:n] do
    for g in [0:ng] do
      for tp in [0:n] do
        if admB bb g tp then
          hidx := hidx.set! ((bb * ng + g) * n + tp) nH
          nH := nH + 1
  let mut cmap : Std.HashMap Nat Nat := {}
  let mut clo : Array Nat := #[]
  let mut chi : Array Nat := #[]
  -- A1: rows = hubs (bb, g, tp); columns = states (t, h, bb); labels a
  let mut p1 : Array Nat := #[0]
  let mut i1 : Array Nat := #[]
  let mut q1 : Array Nat := #[0]
  let mut l1 : Array Nat := #[]
  let mut c1 : Array Nat := #[]
  let mut g1 : Array Nat := #[]
  for bb in [0:n] do
    for g in [0:ng] do
      for tp in [0:n] do
        if admB bb g tp then
          for t in [0:n] do
            for h in [0:n] do
              if admB t h bb then
                let mut cnt := 0
                for a in [0:nv] do
                  if admB a g h && admB a t tp then
                    let key := G2Num.SixJ.canonKey bb g tp a t h
                    let mut ci := 0
                    match cmap.get? key with
                    | some c => ci := c
                    | none =>
                      let v := G2Num.SixJ.sixjSqP F P bb g tp a t h
                      ci := clo.size
                      cmap := cmap.insert key ci
                      clo := clo.push v.1
                      chi := chi.push v.2
                    if chi[ci]! > 0 then
                      l1 := l1.push a
                      c1 := c1.push ci
                      g1 := g1.push (g + 1)
                      cnt := cnt + 1
                if cnt > 0 then
                  i1 := i1.push sidx[(t * n + h) * n + bb]!
                  q1 := q1.push l1.size
          p1 := p1.push i1.size
  -- A2: rows = states (tp, hp, bbp); columns = hubs (bb, g, tp); labels b
  let mut p2 : Array Nat := #[0]
  let mut i2 : Array Nat := #[]
  let mut q2 : Array Nat := #[0]
  let mut l2 : Array Nat := #[]
  let mut c2 : Array Nat := #[]
  for s in [0:ts.size] do
    let tp := ts[s]!
    let hp := hs[s]!
    let bbp := bs[s]!
    for bb in [0:n] do
      for g in [0:ng] do
        if admB bb g tp then
          let mut cnt := 0
          for b in [0:nv] do
            if admB b hp g && admB b bb bbp then
              let key := G2Num.SixJ.canonKey tp hp bbp b bb g
              let mut ci := 0
              match cmap.get? key with
              | some c => ci := c
              | none =>
                let v := G2Num.SixJ.sixjSqP F P tp hp bbp b bb g
                ci := clo.size
                cmap := cmap.insert key ci
                clo := clo.push v.1
                chi := chi.push v.2
              if chi[ci]! > 0 then
                l2 := l2.push b
                c2 := c2.push ci
                cnt := cnt + 1
          if cnt > 0 then
            i2 := i2.push hidx[(bb * ng + g) * n + tp]!
            q2 := q2.push l2.size
    p2 := p2.push i2.size
  let ones := Array.replicate l2.size 1
  return ⟨L, ts.size, nH, ts, hs, bs, ⟨nH, p1, i1, q1, l1, c1, g1⟩, ⟨ts.size, p2, i2, q2, l2, c2, ones⟩, clo, chi⟩

end G2Num.StripS
