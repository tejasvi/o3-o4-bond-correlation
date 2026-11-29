/-
G2Num.StripStructN3: the structure of the three-row strip transfer at N = 3 for any L, built in core Lean, with the formulas of the
release module o3mfstruct.py (o3struct.py; reviewed in RV21_43):
- states (a, b, c), labels ≤ L, admissible (triangle, even sum), lexicographic; hubs (a, b2, c'), b2 ≤ 2L, admissible, lexicographic;
- A1 (bottom bond, rows = hubs, columns = states with the same a): tuples (q, coefficient) over q ≤ 2L with
  coefficient (-1)^(a+c+c') g(b2, q, b) g(c', q, c) {b2 c' a; c b q};
- A2 (top bond, rows = states (a', b', c'), columns = hubs (a, b2, c') with the same c'): tuples (p, coefficient) over p ≤ 2L with
  coefficient (-1)^(a+b') g(a', p, a) g(b', p, b2) {a' b' c'; b2 a p};
- the weights W_q, W_p stay with the per-interval data (as at N = 4). Each tuple's coefficient is the outward-rounded product of the
  enclosures of g, g and the signed 6j at scale 2^52 (G2Num.SixJCore2: gFacP, sixjIntP; signed 6j cached by the canonical key of
  G2Num.SixJCore, exact by sixjInt_decodeKey), stored as [lo, hi] at scale 2^P; its class is its own position (cls and gmul empty), stored as Nat limbs (see StructL3);
  zero coefficients are skipped. Factorial table 16L + 2: the doubled labels of every evaluated symbol sum to at most 16L.
-/
import Std.Data.HashMap
import G2Num.SixJCore2
import G2Num.StripStructN4

namespace G2Num.StripS3

open G2Num.StripS (TupS admB)

structure StructL3 where
  L : Nat
  nS : Nat
  nH : Nat
  ts : Array Nat
  hs : Array Nat
  bs : Array Nat
  t1 : TupS
  t2 : TupS
  /-- tuple coefficients in mid-radius form on small Nat limbs (Lean Int scalars are 32-bit; Nat scalars 63-bit): center
  (-1)^kn (k1 2^26 + k0), radius kr, at scale 2^P; A1 tuples first (positions 0 .. n1 - 1), then A2; cls and gmul are empty -/
  k1 : Array Nat
  k0 : Array Nat
  kr : Array Nat
  kn : Array Bool
  n1 : Nat
deriving Inhabited

/-- outward interval product of two enclosures (exact) -/
@[inline] def imul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- sign * g1 * g2 * s (each at scale 2^PP), rounded outward to scale 2^P (P ≤ 3 PP) -/
@[inline] def coef3 (neg : Bool) (g1 g2 s : Int × Int) (P PP : Nat) : Int × Int :=
  let r := imul (imul g1 g2) s
  let r' := if neg then (-r.2, -r.1) else r
  let d : Int := ((2 ^ (3 * PP - P) : Nat) : Int)
  (r'.1 / d, -((-r'.2) / d))

def buildStruct3 (L P : Nat) : StructL3 := Id.run do
  let n := L + 1
  let ng := 2 * L + 1
  let nv := 2 * L + 1
  let F := G2Num.SixJ.factTable (16 * L + 2)
  let PP := 52
  -- g(x, y, z) for labels ≤ 2L
  let mut gt : Array (Int × Int) := Array.mkEmpty (ng * ng * ng)
  for x in [0:ng] do
    for y in [0:ng] do
      for z in [0:ng] do
        gt := gt.push (G2Num.SixJ.gFacP F PP x y z)
  let gv (x y z : Nat) : Int × Int := gt[(x * ng + y) * ng + z]!
  let mut sidx : Array Nat := Array.replicate (n * n * n) 0
  let mut ts : Array Nat := #[]
  let mut hs : Array Nat := #[]
  let mut bs : Array Nat := #[]
  for a in [0:n] do
    for b in [0:n] do
      for c in [0:n] do
        if admB a b c then
          sidx := sidx.set! ((a * n + b) * n + c) ts.size
          ts := ts.push a
          hs := hs.push b
          bs := bs.push c
  let mut hidx : Array Nat := Array.replicate (n * ng * n) 0
  let mut nH := 0
  for a in [0:n] do
    for b2 in [0:ng] do
      for c2 in [0:n] do
        if admB a b2 c2 then
          hidx := hidx.set! ((a * ng + b2) * n + c2) nH
          nH := nH + 1
  let mut cmap : Std.HashMap Nat (Int × Int) := {}
  let mut k1s : Array Nat := #[]
  let mut k0s : Array Nat := #[]
  let mut krs : Array Nat := #[]
  let mut kns : Array Bool := #[]
  -- A1: rows = hubs (a, b2, c'); columns = states (a, b, c); labels q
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
  -- A2: rows = states (a', b', c'); columns = hubs (a, b2, c'); labels p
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
  return ⟨L, ts.size, nH, ts, hs, bs, ⟨nH, p1, i1, q1, l1, #[], #[]⟩, ⟨ts.size, p2, i2, q2, l2, #[], #[]⟩, k1s, k0s, krs, kns,
    l1.size⟩

end G2Num.StripS3
