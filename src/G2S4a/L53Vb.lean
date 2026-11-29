/-
G2S4a.L53Vb (kernel-only; L5.3 for the small-J N = 4 structure, part b;. The A1 and A2 loops of
G2Num.StripS4v.buildStructV L Lv P (labels a, b ≤ Lv) as copies linked to buildStructV by rfl. The state loop is L53a's
stLoop and the hub loop L53b's hubLoop (the same code in buildStructV). No evaluation.
-/
import G2S4a.L53i
import G2Num.L5StmtsFSJ

set_option autoImplicit false
set_option linter.auxLemma false

namespace G2S4a.L53

open G2Num.StripS

def a1LoopV (L Lv P : Nat) (sidx : Array Nat) :
    Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat :=
  Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := Lv + 1
  let F := G2Num.SixJ.factTable (8 * L + 2)
  let mut cmap : Std.HashMap Nat Nat := {}
  let mut clo : Array Nat := #[]
  let mut chi : Array Nat := #[]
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
  return (cmap, clo, chi, p1, i1, q1, l1, c1, g1)

def a2LoopV (L Lv P : Nat) (ts hs bs hidx : Array Nat) (cm : Std.HashMap Nat Nat) (clo0 chi0 : Array Nat) :
    Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat :=
  Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := Lv + 1
  let F := G2Num.SixJ.factTable (8 * L + 2)
  let mut cmap := cm
  let mut clo := clo0
  let mut chi := chi0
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
  return (cmap, clo, chi, p2, i2, q2, l2, c2)

/-! ### The rfl links -/

theorem buildStructV_L (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).L = L := rfl
theorem buildStructV_nH (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).nH = (hubLoop L).2 := rfl

theorem buildStructV_t1 (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t1 =
    ⟨(hubLoop L).2, (a1LoopV L Lv P (stLoop L).1).2.2.2.1, (a1LoopV L Lv P (stLoop L).1).2.2.2.2.1,
      (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.1, (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.2.1,
      (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.2.2.1, (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.2.2.2⟩ := rfl

/-- the A2 loop of buildStructV, from the class map and the class arrays left by A1 -/
def a2OfV (L Lv P : Nat) :
    Std.HashMap Nat Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat :=
  a2LoopV L Lv P (stLoop L).2.1 (stLoop L).2.2.1 (stLoop L).2.2.2 (hubLoop L).1 (a1LoopV L Lv P (stLoop L).1).1
    (a1LoopV L Lv P (stLoop L).1).2.1 (a1LoopV L Lv P (stLoop L).1).2.2.1

theorem t2V_nr (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.nr = (G2Num.StripS4v.buildStructV L Lv P).nS := rfl
set_option maxHeartbeats 1000000 in
theorem t2V_indptr (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.indptr = (a2OfV L Lv P).2.2.2.1 := rfl
set_option maxHeartbeats 1000000 in
theorem t2V_indices (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.indices = (a2OfV L Lv P).2.2.2.2.1 := rfl
set_option maxHeartbeats 1000000 in
theorem t2V_tptr (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.tptr = (a2OfV L Lv P).2.2.2.2.2.1 := rfl
set_option maxHeartbeats 1000000 in
theorem t2V_lab (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.lab = (a2OfV L Lv P).2.2.2.2.2.2.1 := rfl
set_option maxHeartbeats 1000000 in
theorem t2V_cls (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.cls = (a2OfV L Lv P).2.2.2.2.2.2.2 := rfl
theorem t2V_gmul (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).t2.gmul =
    Array.replicate (G2Num.StripS4v.buildStructV L Lv P).t2.lab.size 1 := rfl
set_option maxHeartbeats 1000000 in
theorem buildStructV_clsLo (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).clsLo = (a2OfV L Lv P).2.1 := rfl
set_option maxHeartbeats 1000000 in
theorem buildStructV_clsHi (L Lv P : Nat) : (G2Num.StripS4v.buildStructV L Lv P).clsHi = (a2OfV L Lv P).2.2.1 := rfl

end G2S4a.L53
