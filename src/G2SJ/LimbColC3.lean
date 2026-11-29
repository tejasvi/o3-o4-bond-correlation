/-
G2SJ.LimbColC3 (executable definitions only; Mathlib-free, generated): the code
of G2S4a.LimbCol 0a63169b that the staged small-J core runs (LFam, acc7g, Cv, Rv, qStep, ents, e2Body, e1Body,
zaCol, fdivP, cdivP), block for block, with the naturals and integers written Nat and Int, in namespace G2Num.CertSJ3.LC.
It imports nothing, so the native library of the rerun core G2SJ.Stage3r needs no stub (: no hand-written C
in the native trust base). G2SJ.BridgeR3 proves each definition equal to LimbCol's by rfl, so lemmas apply.
-/
set_option autoImplicit false

namespace G2Num.CertSJ3.LC

/-- add the limbs (q2, q1, q0) to the positive (neg = false) or negative slots of the block b, and R to its slot 6 -/
def acc7g (A : Array Nat) (b : Nat) (q2 q1 q0 : Nat) (neg : Bool) (R : Nat) : Array Nat :=
  if neg then
    let A := A.set! (b + 3) (A[b + 3]! + q2)
    let A := A.set! (b + 4) (A[b + 4]! + q1)
    let A := A.set! (b + 5) (A[b + 5]! + q0)
    A.set! (b + 6) (A[b + 6]! + R)
  else
    let A := A.set! b (A[b]! + q2)
    let A := A.set! (b + 1) (A[b + 1]! + q1)
    let A := A.set! (b + 2) (A[b + 2]! + q0)
    A.set! (b + 6) (A[b + 6]! + R)

/-- the signed center sum of the block b (positive minus negative limb slots) -/
def Cv (A : Array Nat) (b : Nat) : Int :=
  ((A[b]! * 2 ^ 52 + A[b + 1]! * 2 ^ 26 + A[b + 2]! : Nat) : Int) - ((A[b + 3]! * 2 ^ 52 + A[b + 4]! * 2 ^ 26 + A[b + 5]! : Nat) : Int)

/-- the radius sum of the block b -/
def Rv (A : Array Nat) (b : Nat) : Int := (A[b + 6]! : Int)

/-- the limb data of a family of factors: entry e of order o -/
structure LFam where
  c1 : Nat → Nat → Nat
  c0 : Nat → Nat → Nat
  neg : Nat → Nat → Bool
  ca : Nat → Nat → Nat
  r : Nat → Nat → Nat

/-- one order pair q of the pair (e1, e2): acc7 at the block (q, i0) -/
def qStep (F1 F2 : LFam) (JK : Array (Nat × Nat)) (len i0 e1 e2 : Nat) (za : Array Nat) (q : Nat) : Array Nat :=
  acc7g za ((q * len + i0) * 7)
    (F2.c1 (JK[q]!).1 e2 * F1.c1 (JK[q]!).2 e1)
    (F2.c1 (JK[q]!).1 e2 * F1.c0 (JK[q]!).2 e1 + F2.c0 (JK[q]!).1 e2 * F1.c1 (JK[q]!).2 e1)
    (F2.c0 (JK[q]!).1 e2 * F1.c0 (JK[q]!).2 e1)
    (F2.neg (JK[q]!).1 e2 != F1.neg (JK[q]!).2 e1)
    (F2.ca (JK[q]!).1 e2 * F1.r (JK[q]!).2 e1 + F2.r (JK[q]!).1 e2 * (F1.ca (JK[q]!).2 e1 + F1.r (JK[q]!).2 e1))

/-- the entries of row i of a CSR pattern -/
def ents (ip : Array Nat) (i : Nat) : List Nat := List.range' ip[i]! (ip[i + 1]! - ip[i]!)

/-- the body of the inner (A2^T) loop -/
def e2Body (F1 F2 : LFam) (JK : Array (Nat × Nat)) (ix2 : Array Nat) (nq m s e1 : Nat) (za : Array Nat) (e2 : Nat) : Array Nat :=
  if s ≤ ix2[e2]! then (List.range' 0 nq).foldl (qStep F1 F2 JK (m - s) (ix2[e2]! - s) e1 e2) za else za

/-- the body of the outer (A1^T) loop -/
def e1Body (F1 F2 : LFam) (JK : Array (Nat × Nat)) (ip2 ix1 ix2 : Array Nat) (nq m s : Nat) (za : Array Nat) (e1 : Nat) : Array Nat :=
  (ents ip2 ix1[e1]!).foldl (e2Body F1 F2 JK ix2 nq m s e1) za

/-- the za array of column s (nq order pairs, m rows) -/
def zaCol (F1 F2 : LFam) (ip1 ix1 ip2 ix2 : Array Nat) (JK : Array (Nat × Nat)) (nq m s : Nat) : Array Nat :=
  (ents ip1 s).foldl (e1Body F1 F2 JK ip2 ix1 ix2 nq m s) (Array.replicate (nq * (m - s) * 7) 0)

/-- outward rounding to scale 2^p -/
def fdivP (p : Nat) (x : Int) : Int := x / ((2 ^ p : Nat) : Int)
def cdivP (p : Nat) (x : Int) : Int := -((-x) / ((2 ^ p : Nat) : Int))

end G2Num.CertSJ3.LC
