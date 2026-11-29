/-
G2NumX.L53xA (kernel-only; L5.3 at N = 3, part A): the loops of G2Num.StripS3v.buildStruct3V L Lv P as copies linked to it by
rfl (the g table gtLoop3, the A1 loop a1Loop3, the A2 loop a2Loop3; the state and hub loops are G2S4a.L53.stLoop and
hubLoop, the same code), and buildStruct3 L P = buildStruct3V L (2L) P. No evaluation.
-/
import G2Num.L5StmtsFSJ
import G2S4a.L53e

set_option autoImplicit false

namespace G2Num.L53x

open G2Num.StripS (TupS admB)
open G2Num.StripS3 (StructL3 imul coef3)

/-- the g table loop of buildStruct3V -/
def gtLoop3 (L : Nat) : Array (Int × Int) := Id.run do
  let ng := 2 * L + 1
  let F := G2Num.SixJ.factTable (16 * L + 2)
  let PP := 52
  let mut gt : Array (Int × Int) := Array.mkEmpty (ng * ng * ng)
  for x in [0:ng] do
    for y in [0:ng] do
      for z in [0:ng] do
        gt := gt.push (G2Num.SixJ.gFacP F PP x y z)
  return gt

/-- the A1 loop of buildStruct3V: (cmap, k1s, k0s, krs, kns, p1, i1, q1, l1) -/
def a1Loop3 (L Lv P : Nat) (gt : Array (Int × Int)) (sidx : Array Nat) :
    Std.HashMap Nat (Int × Int) × Array Nat × Array Nat × Array Nat × Array Bool × Array Nat × Array Nat × Array Nat ×
      Array Nat := Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := Lv + 1
  let F := G2Num.SixJ.factTable (16 * L + 2)
  let PP := 52
  let gv (x y z : Nat) : Int × Int := gt[(x * ng + y) * ng + z]!
  let mut cmap : Std.HashMap Nat (Int × Int) := {}
  let mut k1s : Array Nat := #[]
  let mut k0s : Array Nat := #[]
  let mut krs : Array Nat := #[]
  let mut kns : Array Bool := #[]
  let mut p1 : Array Nat := #[0]
  let mut i1 : Array Nat := #[]
  let mut q1 : Array Nat := #[0]
  let mut l1 : Array Nat := #[]
  for a in [0:n] do
    for b2 in [0:ng] do
      for c2 in [0:n] do
        if admB a b2 c2 then
          for b in [0:n] do
            for c in [0:n] do
              if admB a b c then
                let mut cnt := 0
                for q in [0:nv] do
                  if admB b2 b q && admB c c2 q then
                    let key := G2Num.SixJ.canonKey b2 c2 a c b q
                    let mut sv : Int × Int := (0, 0)
                    match cmap.get? key with
                    | some v => sv := v
                    | none =>
                      sv := G2Num.SixJ.sixjIntP F PP b2 c2 a c b q
                      cmap := cmap.insert key sv
                    let cf := coef3 ((a + c + c2) % 2 == 1) (gv b2 q b) (gv c2 q c) sv P PP
                    if cf.1 != 0 || cf.2 != 0 then
                      l1 := l1.push q
                      let cc := (cf.1 + cf.2) / 2
                      let ab := cc.natAbs
                      k1s := k1s.push (ab / 67108864)
                      k0s := k0s.push (ab % 67108864)
                      krs := krs.push (cf.2 - cc).toNat
                      kns := kns.push (decide (cc < 0))
                      cnt := cnt + 1
                if cnt > 0 then
                  i1 := i1.push sidx[(a * n + b) * n + c]!
                  q1 := q1.push l1.size
          p1 := p1.push i1.size
  return (cmap, k1s, k0s, krs, kns, p1, i1, q1, l1)

/-- the A2 loop of buildStruct3V: (cmap, k1s, k0s, krs, kns, p2, i2, q2, l2) -/
def a2Loop3 (L Lv P : Nat) (gt : Array (Int × Int)) (ts hs bs hidx : Array Nat) (cmap0 : Std.HashMap Nat (Int × Int))
    (k1s0 k0s0 krs0 : Array Nat) (kns0 : Array Bool) :
    Std.HashMap Nat (Int × Int) × Array Nat × Array Nat × Array Nat × Array Bool × Array Nat × Array Nat × Array Nat ×
      Array Nat := Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := Lv + 1
  let F := G2Num.SixJ.factTable (16 * L + 2)
  let PP := 52
  let gv (x y z : Nat) : Int × Int := gt[(x * ng + y) * ng + z]!
  let mut cmap : Std.HashMap Nat (Int × Int) := cmap0
  let mut k1s : Array Nat := k1s0
  let mut k0s : Array Nat := k0s0
  let mut krs : Array Nat := krs0
  let mut kns : Array Bool := kns0
  let mut p2 : Array Nat := #[0]
  let mut i2 : Array Nat := #[]
  let mut q2 : Array Nat := #[0]
  let mut l2 : Array Nat := #[]
  for s in [0:ts.size] do
    let a1 := ts[s]!
    let b1 := hs[s]!
    let c2 := bs[s]!
    for a in [0:n] do
      for b2 in [0:ng] do
        if admB a b2 c2 then
          let mut cnt := 0
          for p in [0:nv] do
            if admB a1 a p && admB b2 b1 p then
              let key := G2Num.SixJ.canonKey a1 b1 c2 b2 a p
              let mut sv : Int × Int := (0, 0)
              match cmap.get? key with
              | some v => sv := v
              | none =>
                sv := G2Num.SixJ.sixjIntP F PP a1 b1 c2 b2 a p
                cmap := cmap.insert key sv
              let cf := coef3 ((a + b1) % 2 == 1) (gv a1 p a) (gv b1 p b2) sv P PP
              if cf.1 != 0 || cf.2 != 0 then
                l2 := l2.push p
                let cc := (cf.1 + cf.2) / 2
                let ab := cc.natAbs
                k1s := k1s.push (ab / 67108864)
                k0s := k0s.push (ab % 67108864)
                krs := krs.push (cf.2 - cc).toNat
                kns := kns.push (decide (cc < 0))
                cnt := cnt + 1
          if cnt > 0 then
            i2 := i2.push hidx[(a * ng + b2) * n + c2]!
            q2 := q2.push l2.size
    p2 := p2.push i2.size
  return (cmap, k1s, k0s, krs, kns, p2, i2, q2, l2)

/-- the A1 loop's result in buildStruct3V L Lv P -/
def A1of (L Lv P : Nat) := a1Loop3 L Lv P (gtLoop3 L) (G2S4a.L53.stLoop L).1

/-- the A2 loop's result in buildStruct3V L Lv P -/
def A2of (L Lv P : Nat) :=
  a2Loop3 L Lv P (gtLoop3 L) (G2S4a.L53.stLoop L).2.1 (G2S4a.L53.stLoop L).2.2.1 (G2S4a.L53.stLoop L).2.2.2
    (G2S4a.L53.hubLoop L).1 (A1of L Lv P).1 (A1of L Lv P).2.1 (A1of L Lv P).2.2.1 (A1of L Lv P).2.2.2.1 (A1of L Lv P).2.2.2.2.1

theorem bs3_eq (L P : Nat) : G2Num.StripS3.buildStruct3 L P = G2Num.StripS3v.buildStruct3V L (2 * L) P := rfl

section links
variable (L Lv P : Nat)
set_option maxHeartbeats 4000000
theorem bs3V_L : (G2Num.StripS3v.buildStruct3V L Lv P).L = L := rfl
theorem bs3V_ts : (G2Num.StripS3v.buildStruct3V L Lv P).ts = (G2S4a.L53.stLoop L).2.1 := rfl
theorem bs3V_hs : (G2Num.StripS3v.buildStruct3V L Lv P).hs = (G2S4a.L53.stLoop L).2.2.1 := rfl
theorem bs3V_bs : (G2Num.StripS3v.buildStruct3V L Lv P).bs = (G2S4a.L53.stLoop L).2.2.2 := rfl
theorem bs3V_nS : (G2Num.StripS3v.buildStruct3V L Lv P).nS = (G2S4a.L53.stLoop L).2.1.size := rfl
theorem bs3V_nH : (G2Num.StripS3v.buildStruct3V L Lv P).nH = (G2S4a.L53.hubLoop L).2 := rfl
theorem bs3V_t1 : (G2Num.StripS3v.buildStruct3V L Lv P).t1 = ⟨(G2S4a.L53.hubLoop L).2, (A1of L Lv P).2.2.2.2.2.1,
    (A1of L Lv P).2.2.2.2.2.2.1, (A1of L Lv P).2.2.2.2.2.2.2.1, (A1of L Lv P).2.2.2.2.2.2.2.2, #[], #[]⟩ := rfl
theorem bs3V_t2_nr : (G2Num.StripS3v.buildStruct3V L Lv P).t2.nr = (G2S4a.L53.stLoop L).2.1.size := rfl
theorem bs3V_t2_indptr : (G2Num.StripS3v.buildStruct3V L Lv P).t2.indptr = (A2of L Lv P).2.2.2.2.2.1 := rfl
theorem bs3V_t2_indices : (G2Num.StripS3v.buildStruct3V L Lv P).t2.indices = (A2of L Lv P).2.2.2.2.2.2.1 := rfl
theorem bs3V_t2_tptr : (G2Num.StripS3v.buildStruct3V L Lv P).t2.tptr = (A2of L Lv P).2.2.2.2.2.2.2.1 := rfl
theorem bs3V_t2_lab : (G2Num.StripS3v.buildStruct3V L Lv P).t2.lab = (A2of L Lv P).2.2.2.2.2.2.2.2 := rfl
theorem bs3V_t2_cls : (G2Num.StripS3v.buildStruct3V L Lv P).t2.cls = #[] := rfl
theorem bs3V_t2_gmul : (G2Num.StripS3v.buildStruct3V L Lv P).t2.gmul = #[] := rfl
theorem bs3V_k1 : (G2Num.StripS3v.buildStruct3V L Lv P).k1 = (A2of L Lv P).2.1 := rfl
theorem bs3V_k0 : (G2Num.StripS3v.buildStruct3V L Lv P).k0 = (A2of L Lv P).2.2.1 := rfl
theorem bs3V_kr : (G2Num.StripS3v.buildStruct3V L Lv P).kr = (A2of L Lv P).2.2.2.1 := rfl
theorem bs3V_kn : (G2Num.StripS3v.buildStruct3V L Lv P).kn = (A2of L Lv P).2.2.2.2.1 := rfl
theorem bs3V_n1 : (G2Num.StripS3v.buildStruct3V L Lv P).n1 = (A1of L Lv P).2.2.2.2.2.2.2.2.size := rfl
end links

end G2Num.L53x
