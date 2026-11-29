/-
G2Num.StripStructN4v: G2Num.StripStructN4.buildStruct (a64a3fff, unchanged) with the vertical label range as a parameter:
`buildStructV L Lv P` keeps the vertical labels a, b ≤ Lv (the certified run's op mode: Lv = L; Lv = 2L is buildStruct). The factorial table
8L + 2 is long enough for every Lv ≤ 2L (label sum ≤ 6L + Lv). Same types (G2Num.StripS.StructL, TupS) and the same shared 6j evaluator.
-/
import Std.Data.HashMap
import G2Num.SixJCore
import G2Num.StripStructN4

namespace G2Num.StripS4v

open G2Num.StripS (TupS StructL admB)

def buildStructV (L Lv P : Nat) : StructL := Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := Lv + 1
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

end G2Num.StripS4v
