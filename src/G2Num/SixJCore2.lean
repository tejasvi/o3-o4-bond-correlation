/-
G2Num.SixJCore2 (core Lean, computable): the N = 3 fast evaluator of the shared 6j module. The signed 6j for
integer spins and the factor g(x, y, z) of the 3j(000) symbols as outward enclosures at scale 2^P, through `Nat.sqrt` of the exact
squares. The v1 module G2Num.SixJCore is unchanged.
-/
import G2Num.SixJCore

namespace G2Num.SixJ

/-- ⌊√(n/d) · 2^P⌋ -/
def sqrtFloorQ (n d P : Nat) : Nat := Nat.sqrt (n * 4 ^ P / d)

/-- ⌈√(n/d) · 2^P⌉ -/
def sqrtCeilQ (n d P : Nat) : Nat :=
  let m := (n * 4 ^ P + d - 1) / d
  let r := Nat.sqrt m
  if r * r < m then r + 1 else r

/-- an enclosure of (-1)^neg · √(n/d) at scale 2^P -/
def signedSqrtP (neg : Bool) (n d P : Nat) : Int × Int :=
  if neg then (-(sqrtCeilQ n d P : Int), -(sqrtFloorQ n d P : Int))
  else ((sqrtFloorQ n d P : Int), (sqrtCeilQ n d P : Int))

/-- the signed {j1 j2 j3; j4 j5 j6} for integer spins at scale 2^P -/
def sixjIntP (F : Array Nat) (P : Nat) (j1 j2 j3 j4 j5 j6 : Nat) : Int × Int :=
  let q := sixjSqQ F (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6)
  let s := (racahInt F (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6)).1
  signedSqrtP (decide (s < 0)) q.1 q.2 P

/-- (x y z; 0 0 0)² exactly, as (numerator, denominator); (0, 1) unless x + y + z is even and the triangle rule holds -/
def three0SqQ (F : Array Nat) (x y z : Nat) : Nat × Nat :=
  if (x + y + z) % 2 == 0 && decide (x ≤ y + z) && decide (y ≤ x + z) && decide (z ≤ x + y) then
    let L := x + y + z
    let g := L / 2
    let dd := F[g - x]! * F[g - y]! * F[g - z]!
    (F[L - 2 * x]! * F[L - 2 * y]! * F[L - 2 * z]! * (F[g]! * F[g]!), F[L + 1]! * (dd * dd))
  else (0, 1)

/-- g(x, y, z) = (-1)^((x+y+z)/2) √((2x+1)(2y+1)(2z+1) (x y z; 0 0 0)²) at scale 2^P -/
def gFacP (F : Array Nat) (P : Nat) (x y z : Nat) : Int × Int :=
  let q := three0SqQ F x y z
  signedSqrtP (((x + y + z) / 2) % 2 == 1) ((2 * x + 1) * (2 * y + 1) * (2 * z + 1) * q.1) q.2 P

end G2Num.SixJ
