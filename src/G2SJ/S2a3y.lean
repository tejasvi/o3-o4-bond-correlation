/- generated from G2SJ.S2a3 b2a87f8e (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2a3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part a): the named quantities of the staged pointMinMax
(G2SJ.Stage3b pointSt) and its record fields as definitional equalities (rfl), so that the proof of S2 can name every
intermediate value: the Gram matrix and f, the trace and Gram sums of the Frobenius expansion, B = T1 Φ, C = Φ^T B, the column
fold (fro, rowAbs), the row sums of T2 and T3, e, the Eckart-Young enclosures, the distances d_k and the angles th0_k.
-/
import G2SJ.Stage3by

set_option autoImplicit false

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

def pmN (r : R0) : Nat := r.cf.nS
def pmM (r : R0) : Nat := r.Vm.size
def pmPhi (r : R0) : Array (Array Int) := r.V.map (·[0]!)
def pmVv (r : R0) : Array IVec := r.Vm.map IVec.ofPoint
def pmG (r : R0) : Array (Array Int) :=
  (Array.range (pmM r)).map (fun k => (Array.range (pmM r)).map (fun l => (mdot (pmVv r)[k]! (pmVv r)[l]!).lo))
def pmF2 (r : R0) : Nat := (List.range' 0 (pmM r)).foldl (fun a k => (List.range' 0 (pmM r)).foldl (fun a l =>
    let d := if k == l then ((pmG r)[k]!)[l]! - SQ else ((pmG r)[k]!)[l]!
    a + d.natAbs * d.natAbs) a) 0
def pmFQ (r : R0) : Int := (ceilSqrt (pmF2 r) : Int)
def pmTrLo (r : R0) : Int := (List.range' 0 (pmM r)).foldl (fun a k =>
    a + (SI.pt r.Lam[k]! * mdot (pmVv r)[k]! ((applyK r.PT (pmVv r)[k]! #[.S] #[0]).1[0]!)[0]!).lo) 0
def pmGgUp (r : R0) : Int := (List.range' 0 (pmM r)).foldl (fun a k => (List.range' 0 (pmM r)).foldl (fun a l =>
    a + (SI.pt r.Lam[k]! * SI.pt r.Lam[l]! * SI.pt ((pmG r)[k]!)[l]! * SI.pt ((pmG r)[k]!)[l]!).hi) a) 0
def pmPhv (r : R0) : Array IVec := (pmPhi r).map IVec.ofPoint
def pmB (r : R0) : Array IVec := (Array.range 4).map (fun k => ((applyK r.PT (pmPhv r)[k]! #[.S] #[1]).1[0]!)[0]!)
def pmCm (r : R0) : Array (Array (Int × Int)) := (Array.range 4).map (fun k => (Array.range 4).map (fun l =>
    let x := mdot (pmPhv r)[k]! (pmB r)[l]!
    (toPlo x, toPhi x)))
def pmFr (r : R0) : Nat × Array Nat :=
  (List.range' 0 (pmN r)).foldl (colStep r (pmPhi r) (pmB r) (pmCm r)) (0, Array.replicate (pmN r) 0)
def pmBox (r : R0) : IVec := ⟨Array.replicate (pmN r) (-SP), Array.replicate (pmN r) SP⟩
def pmRT2 (r : R0) : Array Int := (IVec.divN 2 ((applyK r.PT (pmBox r) #[.S] #[2]).1[0]!)[0]!).absMax
def pmRT3 (r : R0) : Array Int := (IVec.divN 6 ((applyK r.BL (pmBox r) #[.S] #[3]).1[0]!)[0]!).absMax
def pmT2P (r : R0) : Int := (List.range' 0 (pmN r)).foldl (fun a rr => max a ((pmRT2 r)[rr]! + cdQ ((pmRT3 r)[rr]! * r.c.h))) 0
def pmT2 (r : R0) : Int := pmT2P r * SQP
def pmQ1 (r : R0) : Int := (((pmFr r).2.foldl max 0 : Nat) : Int) * SQ2P
def pmE2 (r : R0) : Int := ((pmFr r).1 : Int) * SQ2P - 2 * pmTrLo r + pmGgUp r
def pmEQ (r : R0) : Int := (SI.sqrt (SI.pt (max (pmE2 r) 0))).hi
def pmEncLo (r : R0) : Array Int := r.Lam.map (fun l => (SI.pt l * (SI.one - SI.pt (pmFQ r))).lo - pmEQ r)
def pmEncHi (r : R0) : Array Int := r.Lam.map (fun l => (SI.pt l * (SI.one + SI.pt (pmFQ r))).hi + pmEQ r)
def pmEnc5 (r : R0) : Int := if pmM r ≥ 5 then (pmEncHi r)[4]! else pmEQ r
def pmEnc1 (r : R0) : Int := (pmEncHi r)[0]!
def pmDks (r : R0) (f : R1) : Array Int := (Array.range 4).map (fun k =>
    (List.range' 0 (pmM r)).foldl (fun dk j => if j != k then min dk (distI f.mus[k]! (pmEncLo r)[j]! (pmEncHi r)[j]!) else dk)
      (if pmM r < pmN r then distI f.mus[k]! (-(pmEQ r)) (pmEQ r) else SI.BIG))
def pmTh0 (r : R0) (f : R1) : Array Int :=
  (Array.range 4).map (fun k => (SI.pt f.r0s[k]! / SI.pt (pmDks r f)[k]! / SI.sqrt (SI.pt f.den0s[k]!)).hi)
def pmS2 (r : R0) (f : R1) : Int := (pmTh0 r f).foldl (fun a t => a + umul t t) 0
def pmShapeOk (r : R0) (f : R1) : Bool :=
  pmM r ≥ 4 && r.Lam.size == pmM r && r.Vm.all (·.size == pmN r) && (pmPhi r).size == 4 && (pmPhi r).all (·.size == pmN r) &&
    f.mus.size == 4 && f.r0s.size == 4 && f.den0s.size == 4
def pmOrderOk (r : R0) : Bool :=
  decide (r.Lam[pmM r - 1]! > 0) && (List.range' 0 (pmM r - 1)).all (fun i => decide (r.Lam[i]! ≥ r.Lam[i + 1]!))
def pmGapsOk (r : R0) (f : R1) : Bool :=
  (List.range' 0 4).all (fun k => decide ((pmDks r f)[k]! > 0) && decide (f.den0s[k]! > 0) && decide ((pmTh0 r f)[k]! < SQ))

theorem pointSt_ok (r : R0) (f : R1) :
    (pointSt r f).ok = (pmShapeOk r f && pmOrderOk r && decide (2 * pmFQ r < SQ) && pmGapsOk r f) := rfl

theorem pointSt_lam5 (r : R0) (f : R1) :
    (pointSt r f).lam5 = max (pmEnc5 r) 0 + umul (max (pmEnc1 r) 0) (pmS2 r f) + umul r.c.h (pmQ1 r) + umul r.c.H2 (pmT2 r) :=
  rfl

end G2Num.CertSJ3Y
