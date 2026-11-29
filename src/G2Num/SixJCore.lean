/-
G2Num.SixJCore: the computable part of the shared 6j module, 53f90135; owner the authors). Core Lean, no Mathlib.
Doubled spins (a = 2 j1, ...) as su2lib.sixj_sq; the triads of {a b c; d e f} are (a b c), (a e f), (d b f), (d e c).
- `factTable m` = [0!, ..., m!]; `racahInt` = (K · Racah sum, K) as integers; `sixjSqQ` = the exact {a b c; d e f}² as
  (numerator, denominator); `sixjSqP` = (⌊· 2^P⌋, ⌈· 2^P⌉);
- `canonKey` = the canonical key under the 24 tetrahedral symmetries (base 128), `decodeKey` = its six digits.
The agreement with the exact definitions of G2Num.SixJ is proved there (sixjSqQ_spec, sixjSqP_spec, sixjSq_decodeKey).
-/
namespace G2Num.SixJ

/-- triad of doubled spins: even sum and the triangle rule -/
def triadB (a b c : Nat) : Bool :=
  (a + b + c) % 2 == 0 && decide (a ≤ b + c) && decide (b ≤ a + c) && decide (c ≤ a + b)

/-- the factorial, by the same recursion as Mathlib's `Nat.factorial` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- the table [0!, 1!, ..., m!] -/
def factTable (m : Nat) : Array Nat := (List.range (m + 1)).toArray.map fact

/-- one term of the integer Racah sum: (-1)^z (z+1)! ∏_i (zh - x_i)!/(z - x_i)! ∏_j (y_j - zl)!/(y_j - z)! (exact divisions for
zl ≤ z ≤ zh) -/
def racahTermG (F : Array Nat) (x1 x2 x3 x4 y1 y2 y3 zl zh z : Nat) : Int :=
  let t : Nat := F[z + 1]! * (F[zh - x1]! / F[z - x1]!) * (F[zh - x2]! / F[z - x2]!) * (F[zh - x3]! / F[z - x3]!) *
    (F[zh - x4]! / F[z - x4]!) * (F[y1 - zl]! / F[y1 - z]!) * (F[y2 - zl]! / F[y2 - z]!) * (F[y3 - zl]! / F[y3 - z]!)
  if z % 2 == 0 then (t : Int) else -(t : Int)

/-- (S, K) for the triad half-sums x_i and the quadrilateral half-sums y_j: K = ∏_i (zh - x_i)! ∏_j (y_j - zl)!,
S = K · (Racah sum), zl = max x_i, zh = min y_j -/
def racahIntG (F : Array Nat) (x1 x2 x3 x4 y1 y2 y3 : Nat) : Int × Nat :=
  let zl := max (max x1 x2) (max x3 x4)
  let zh := min (min y1 y2) y3
  let K := F[zh - x1]! * F[zh - x2]! * F[zh - x3]! * F[zh - x4]! * F[y1 - zl]! * F[y2 - zl]! * F[y3 - zl]!
  (((List.range (zh + 1 - zl)).map (fun i => racahTermG F x1 x2 x3 x4 y1 y2 y3 zl zh (zl + i))).sum, K)

/-- (S, K) with K = ∏_α (zhi - α)! ∏_β (β - zlo)! and S = K · (Racah sum), for doubled spins -/
def racahInt (F : Array Nat) (a b c d e f : Nat) : Int × Nat :=
  racahIntG F ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2) ((a + b + d + e) / 2)
    ((b + c + e + f) / 2) ((c + a + f + d) / 2)

/-- the exact {a b c; d e f}² as (numerator, denominator); (0, 1) unless the four triads are admissible -/
def sixjSqQ (F : Array Nat) (a b c d e f : Nat) : Nat × Nat :=
  if triadB a b c && triadB a e f && triadB d b f && triadB d e c then
    let r := racahInt F a b c d e f
    let dn (x y w : Nat) : Nat := F[(x + y - w) / 2]! * F[(x + w - y) / 2]! * F[(y + w - x) / 2]!
    let dd (x y w : Nat) : Nat := F[(x + y + w) / 2 + 1]!
    (dn a b c * dn a e f * dn d b f * dn d e c * (r.1.natAbs * r.1.natAbs),
     dd a b c * dd a e f * dd d b f * dd d e c * (r.2 * r.2))
  else (0, 1)

/-- (⌊{a b c; d e f}² · 2^P⌋, ⌈{a b c; d e f}² · 2^P⌉) -/
def sixjSqP (F : Array Nat) (P : Nat) (a b c d e f : Nat) : Nat × Nat :=
  let q := sixjSqQ F a b c d e f
  (q.1 * 2 ^ P / q.2, (q.1 * 2 ^ P + q.2 - 1) / q.2)

/-- the three numbers in increasing order -/
def sort3 (x y z : Nat) : Nat × Nat × Nat :=
  if x ≤ y then
    if y ≤ z then (x, y, z) else if x ≤ z then (x, z, y) else (z, x, y)
  else
    if x ≤ z then (y, x, z) else if y ≤ z then (y, z, x) else (z, y, x)

/-- sort the three columns (top, bottom), code top * 128 + bottom, and encode (top1, top2, top3, bottom1, bottom2, bottom3) -/
def encCols (t1 b1 t2 b2 t3 b3 : Nat) : Nat :=
  let s := sort3 (t1 * 128 + b1) (t2 * 128 + b2) (t3 * 128 + b3)
  ((((s.1 / 128 * 128 + s.2.1 / 128) * 128 + s.2.2 / 128) * 128 + s.1 % 128) * 128 + s.2.1 % 128) * 128 + s.2.2 % 128

/-- canonical key of {a b c; d e f} under the 24 tetrahedral symmetries: the minimum over the four row-swap patterns
(none; columns 1, 2; columns 1, 3; columns 2, 3) of the encoded sorted columns -/
def canonKey (a b c d e f : Nat) : Nat :=
  min (min (encCols a d b e c f) (encCols d a e b c f)) (min (encCols d a b e f c) (encCols a d e b f c))

/-- the six base-128 digits of a key, most significant first: the symbol {top1 top2 top3; bottom1 bottom2 bottom3} -/
def decodeKey (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (k / 128 ^ 5 % 128, k / 128 ^ 4 % 128, k / 128 ^ 3 % 128, k / 128 ^ 2 % 128, k / 128 % 128, k % 128)

end G2Num.SixJ
