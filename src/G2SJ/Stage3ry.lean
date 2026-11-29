/- generated from Stage3r.lean ebefabde (the model-3 bIt fix; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.Stage3r (executable definitions; Mathlib-free, generated): the restaged core
c, N = 3, the small-J rerun core (the decision of 2026-11-28 after two-core pilot), namespace G2Num.CertSJ3Y.RC:
the text of G2SJ.Stage3b 88dfca0a and G2SJ.Stage3c 6a5513c4, over G2SJ.Stage3 (imported unchanged), with these changes:
- the hoist: A1Of, A2Of (the transposed factors of PT as FacM) and their limb families are built once per interval in pointSt
  and passed through colStep to denseColH (G2SJ.Stage3b rebuilt them for every column: 1.5-2.2x the core time at L = 16 in
  the pilot; measured test copies, make the same change); denseCol r s :=
  denseColH r (A1Of r) (A2Of r) (lfamOf (A1Of r)) (lfamOf (A2Of r)) s is the column that stmt_S0_dense reads;
- the limb code is G2SJ.LimbColC3 (the executable text of G2S4a.LimbCol 0a63169b, Mathlib-free), so the native library of
  this core needs no stub: no Real helper and no specialization compiled in Mathlib;
- verdictOfCF: verdictOfC computed once per stage (extraOkOf_SJ's conjunct right after the gaps stage);
- checkIntervalC: the report of the restaged core, ok := verdictOfCF iv.
G2SJ.BridgeR3 proves: the limb definitions equal LimbCol's, denseCol and the stage-2 values equal those of G2SJ.Stage3b,
verdictOfC = the verdictOfC of G2SJ.Stage3c (rfl), verdictOfCF = verdictOfC, and M0 for checkIntervalC.
-/
import G2SJ.Stage3y
import G2SJ.LimbColC3

set_option autoImplicit false

namespace G2Num.CertSJ3Y.RC

open G2Num.PilotS3c

/-- the limb data of an array of mid-radius factors (order o, entry e) -/
def lfamOf (A : Array FacM) : G2Num.CertSJ3.LC.LFam :=
  ⟨fun o e => (A[o]!).c1[e]!, fun o e => (A[o]!).c0[e]!, fun o e => (A[o]!).neg[e]!, fun o e => (A[o]!).ca[e]!,
    fun o e => (A[o]!).r[e]!⟩

/-- the order pairs (j, k) of A2^(j) A1^(k) for the orders 0 and 1 -/
def JK3 : Array (Nat × Nat) := #[(0, 0), (1, 0), (0, 1)]

/-- record of stage 2 -/
structure R2 where
  ok : Bool
  lam5 : Int
  fQ : Int
  trLo : Int
  ggUp : Int
  fro : Nat
  rowAbs : Array Nat
  t2 : Int
  q1 : Int
  eQ : Int
  encLo : Array Int
  encHi : Array Int
  enc1 : Int
  enc5 : Int
  dks : Array Int
  th0 : Array Int

/-- the transposed factors of PT as mid-radius factors, orders 0 and 1 (A1Of: n columns, A2Of: n_H columns), built once
per interval by pointSt -/
def A1Of (r : R0) : Array FacM := (Array.range 2).map (fun k => toFacM (transposeF (r.PT.A1[0]!)[k]! r.cf.nS))
def A2Of (r : R0) : Array FacM := (Array.range 2).map (fun j => toFacM (transposeF (r.PT.A2[0]!)[j]! r.cf.nH))

/-- one column s of the dense symmetric half: the interval columns (rows s..n-1) of T0 and T1, from A1, A2 and their
limb families -/
def denseColH (r : R0) (A1 A2 : Array FacM) (LA1 LA2 : G2Num.CertSJ3.LC.LFam) (s : Nat) : IVec × IVec :=
  let n := r.cf.nS
  let PT := r.PT
  let A10 := A1[0]!
  let len := n - s
  let za := G2Num.CertSJ3.LC.zaCol LA1 LA2 A10.indptr A10.indices A2[0]!.indptr A2[0]!.indices JK3 3 n s
  let z (q : Nat) : IVec :=
    ⟨((List.range len).map (fun i0 => G2Num.CertSJ3.LC.fdivP P (G2Num.CertSJ3.LC.Cv za ((q * len + i0) * 7) -
        G2Num.CertSJ3.LC.Rv za ((q * len + i0) * 7)))).toArray,
      ((List.range len).map (fun i0 => G2Num.CertSJ3.LC.cdivP P (G2Num.CertSJ3.LC.Cv za ((q * len + i0) * 7) +
        G2Num.CertSJ3.LC.Rv za ((q * len + i0) * 7)))).toArray⟩
  let Y0 := z 0
  let Y1 := (z 1).add (z 2)
  let ds (l : Nat) : Int × Int := (PT.Dr[l]!.lo[s]!, PT.Dr[l]!.hi[s]!)
  let W0 := svP Y0 (ds 0)
  let W1 := (svP Y1 (ds 0)).add (svP Y0 (ds 1))
  let Dl0 := sliceV PT.Dl[0]! s n
  let Dl1 := sliceV PT.Dl[1]! s n
  (dmul Dl0 W0, (dmul Dl1 W0).add (dmul Dl0 W1))

/-- one column s of the dense symmetric half through denseColH (the denseCol of G2SJ.Stage3b, read by
stmt_S0_dense) -/
def denseCol (r : R0) (s : Nat) : IVec × IVec := denseColH r (A1Of r) (A2Of r) (lfamOf (A1Of r)) (lfamOf (A2Of r)) s

/-- the column data of Qc T1 Qc at column s: B_s, Phi_s and D_s = C Phi_s (scale P) -/
def qcCol (Phi : Array (Array Int)) (B : Array IVec) (Cm : Array (Array (Int × Int))) (s : Nat) :
    Array (Int × Int) × Array Int × Array (Int × Int) :=
  let Bs := (Array.range 4).map (fun k => (B[k]!.lo[s]!, B[k]!.hi[s]!))
  let Ps := (Array.range 4).map (fun k => (Phi[k]!)[s]!)
  let Ds := (Array.range 4).map (fun k =>
    let lohi := (List.range' 0 4).foldl (fun (acc : Int × Int) l =>
      let (a, b) := mulE Ps[l]! (Cm[k]!)[l]!.1 (Cm[k]!)[l]!.2
      (acc.1 + a, acc.2 + b)) (0, 0)
    (fdP lohi.1, cdP lohi.2))
  (Bs, Ps, Ds)

/-- the entry bound |(Qc T1 Qc)_{s+i0, s}| (scale 2P) of column s -/
def qcEntry (Phi : Array (Array Int)) (B : Array IVec) (col : Array (Int × Int) × Array Int × Array (Int × Int)) (T1c : IVec)
    (s i0 : Nat) : Nat :=
  let rr := s + i0
  let (Bs, Ps, Ds) := col
  let lohi := (List.range' 0 4).foldl (fun (acc : Int × Int) k =>
    let pr := (Phi[k]!)[rr]!
    let (a1, b1) := mulE pr Bs[k]!.1 Bs[k]!.2
    let (a2, b2) := mulE Ps[k]! B[k]!.lo[rr]! B[k]!.hi[rr]!
    let (a3, b3) := mulE pr Ds[k]!.1 Ds[k]!.2
    (acc.1 - b1 - b2 + a3, acc.2 - a1 - a2 + b3)) (T1c.lo[i0]! * SP, T1c.hi[i0]! * SP)
  max lohi.1.natAbs lohi.2.natAbs

/-- the column step: (fro, rowAbs) after column s -/
def colStep (r : R0) (A1 A2 : Array FacM) (LA1 LA2 : G2Num.CertSJ3.LC.LFam) (Phi : Array (Array Int)) (B : Array IVec)
    (Cm : Array (Array (Int × Int))) (acc : Nat × Array Nat) (s : Nat) : Nat × Array Nat :=
  let n := r.cf.nS
  let (T0c, T1c) := denseColH r A1 A2 LA1 LA2 s
  let len := n - s
  let fro := (List.range' 0 len).foldl (fun a i0 =>
    let mg := max T0c.lo[i0]!.natAbs T0c.hi[i0]!.natAbs
    a + (if i0 == 0 then mg * mg else 2 * (mg * mg))) acc.1
  let col := qcCol Phi B Cm s
  let rowAbs := (List.range' 0 len).foldl (fun ra i0 =>
    let u := qcEntry Phi B col T1c s i0
    let ra := ra.set! (s + i0) (ra[s + i0]! + u)
    if i0 > 0 then ra.set! s (ra[s]! + u) else ra) acc.2
  (fro, rowAbs)

/-- **stage 2**, pointMinMax staged (Phi: the frame at J0; V: the Eckart-Young vectors; Lam: their values) -/
def pointSt (r : R0) (f : R1) : R2 :=
  let n := r.cf.nS
  let c := r.c
  let V := r.Vm
  let Lam := r.Lam
  let Phi := r.V.map (·[0]!)
  let m := V.size
  let shapeOk := m ≥ 4 && Lam.size == m && V.all (·.size == n) && Phi.size == 4 && Phi.all (·.size == n) &&
    f.mus.size == 4 && f.r0s.size == 4 && f.den0s.size == 4
  let orderOk := decide (Lam[m - 1]! > 0) && (List.range' 0 (m - 1)).all (fun i => decide (Lam[i]! ≥ Lam[i + 1]!))
  let Vv := V.map IVec.ofPoint
  let G := (Array.range m).map (fun k => (Array.range m).map (fun l => (mdot Vv[k]! Vv[l]!).lo))
  let f2 : Nat := (List.range' 0 m).foldl (fun a k => (List.range' 0 m).foldl (fun a l =>
    let d := if k == l then (G[k]!)[l]! - SQ else (G[k]!)[l]!
    a + d.natAbs * d.natAbs) a) 0
  let fQ : Int := (ceilSqrt f2 : Int)
  let trLo := (List.range' 0 m).foldl (fun a k =>
    a + (SI.pt Lam[k]! * mdot Vv[k]! ((applyK r.PT Vv[k]! #[.S] #[0]).1[0]!)[0]!).lo) 0
  let ggUp := (List.range' 0 m).foldl (fun a k => (List.range' 0 m).foldl (fun a l =>
    a + (SI.pt Lam[k]! * SI.pt Lam[l]! * SI.pt (G[k]!)[l]! * SI.pt (G[k]!)[l]!).hi) a) 0
  let Phv := Phi.map IVec.ofPoint
  let B := (Array.range 4).map (fun k => ((applyK r.PT Phv[k]! #[.S] #[1]).1[0]!)[0]!)
  let Cm := (Array.range 4).map (fun k => (Array.range 4).map (fun l =>
    let x := mdot Phv[k]! B[l]!
    (toPlo x, toPhi x)))
  let A1 := A1Of r
  let A2 := A2Of r
  let LA1 := lfamOf A1
  let LA2 := lfamOf A2
  let fr := (List.range' 0 n).foldl (colStep r A1 A2 LA1 LA2 Phi B Cm) (0, Array.replicate n 0)
  let box : IVec := ⟨Array.replicate n (-SP), Array.replicate n SP⟩
  let rT2 := (IVec.divN 2 ((applyK r.PT box #[.S] #[2]).1[0]!)[0]!).absMax
  let rT3 := (IVec.divN 6 ((applyK r.BL box #[.S] #[3]).1[0]!)[0]!).absMax
  let t2P := (List.range' 0 n).foldl (fun a rr => max a (rT2[rr]! + cdQ (rT3[rr]! * c.h))) 0
  let t2 := t2P * SQP
  let q1 := ((fr.2.foldl max 0 : Nat) : Int) * SQ2P
  let e2 := (fr.1 : Int) * SQ2P - 2 * trLo + ggUp
  let eQ := (SI.sqrt (SI.pt (max e2 0))).hi
  let encLo := Lam.map (fun l => (SI.pt l * (SI.one - SI.pt fQ)).lo - eQ)
  let encHi := Lam.map (fun l => (SI.pt l * (SI.one + SI.pt fQ)).hi + eQ)
  let enc5 := if m ≥ 5 then encHi[4]! else eQ
  let enc1 := encHi[0]!
  let dks := (Array.range 4).map (fun k =>
    let x := f.mus[k]!
    (List.range' 0 m).foldl (fun dk j => if j != k then min dk (distI x encLo[j]! encHi[j]!) else dk)
      (if m < n then distI x (-eQ) eQ else SI.BIG))
  let th0 := (Array.range 4).map (fun k => (SI.pt f.r0s[k]! / SI.pt dks[k]! / SI.sqrt (SI.pt f.den0s[k]!)).hi)
  let gapsOk := (List.range' 0 4).all (fun k => decide (dks[k]! > 0) && decide (f.den0s[k]! > 0) && decide (th0[k]! < SQ))
  let s2 := th0.foldl (fun a t => a + umul t t) 0
  { ok := shapeOk && orderOk && decide (2 * fQ < SQ) && gapsOk,
    lam5 := max enc5 0 + umul (max enc1 0) s2 + umul c.h q1 + umul c.H2 t2,
    fQ := fQ, trLo := trLo, ggUp := ggUp, fro := fr.1, rowAbs := fr.2, t2 := t2, q1 := q1, eQ := eQ, encLo := encLo,
    encHi := encHi, enc1 := enc1, enc5 := enc5, dks := dks, th0 := th0 }

/-- the verdict of G2SJ.Stage3 with the staged stage 2 -/
def verdictOfB (iv : IvData) : Bool :=
  let r := setupS iv
  setupOkR iv r && (
  let f := frameS r
  frameOkR r f && (
  let p := pointSt r f
  p.ok && (
  let g := gapsS r f p.lam5
  gapsOkR g && (
  let tc := truncS r
  tc.ok && (
  let s5 := schurS r f p.lam5 g tc
  schurOk1R p.lam5 s5 && schurOk2R s5 && (
  let a := anglesS r f g s5
  angleOkR a && (
  let b := boundS r
  match iterS r a b with
  | none => false
  | some s =>
    match data0S r f a b s with
    | none => false
    | some data0 =>
      let t := classTruncS r tc s5 a b s data0
      truncClassOkR a t && vertNormOkR t && (
      match deepFoldS s5 a t data0 with
      | none => false
      | some (etav, av, amv) =>
        decide (av > 0 && amv > 0) && (
        let dataF := dataFS r s5 a t data0 etav av amv
        let (wF0, wpp, wsame, m0, need) := pairLoopS r.c a dataF
        match c6S r s5 a t dataF av amv need with
        | none => false
        | some c6ok =>
          (s5.orderOk && decide (s5.convLo > 0) && signsOkS r dataF && decide (wpp > 0) && decide (wF0 > 0) &&
            decide (wsame > 0) && (m0 == 0 || c6ok) && negcS r s5 t s == 0 && decide (a.x22_4 < SQ) && decide (m0 ≤ 1)) &&
            parityOkS r a)))))))))

/-- sepOk_SJ: rr_k + lam5 < TM.lower ρ_k for every frame k < 4 -/
def sepOkR (r : R0) (f : R1) (g : R3) (lam5 : Int) : Bool :=
  (List.range' 0 4).all (fun k => decide (g.rr[k]! + lam5 < TM.lower r.c f.rhos[k]!))

/-- the conditions the proofs need that the core's checks do not cover: sepOk_SJ and L ≤ 59 -/
def extraOkOf_SJ (iv : IvData) : Bool :=
  let r := setupS iv
  let f := frameS r
  let p := pointSt r f
  let g := gapsS r f p.lam5
  sepOkR r f g p.lam5 && decide (iv.L ≤ 59)

/-- the staged verdict of the restaged core c: verdictOfB and the fail-safe conjunct -/
def verdictOfC (iv : IvData) : Bool := verdictOfB iv && extraOkOf_SJ iv

/-- the staged verdict computed once per stage: verdictOfB with extraOkOf_SJ's conjunct right after the gaps stage, where
r, f, p and g are at hand (verdictOfB iv && extraOkOf_SJ iv would build stages 0-3 twice); equal to verdictOfC by
G2SJ.BridgeR3.verdictOfCF_eq -/
def verdictOfCF (iv : IvData) : Bool :=
  let r := setupS iv
  setupOkR iv r && (
  let f := frameS r
  frameOkR r f && (
  let p := pointSt r f
  p.ok && (
  let g := gapsS r f p.lam5
  gapsOkR g && ((sepOkR r f g p.lam5 && decide (iv.L ≤ 59)) && (
  let tc := truncS r
  tc.ok && (
  let s5 := schurS r f p.lam5 g tc
  schurOk1R p.lam5 s5 && schurOk2R s5 && (
  let a := anglesS r f g s5
  angleOkR a && (
  let b := boundS r
  match iterS r a b with
  | none => false
  | some s =>
    match data0S r f a b s with
    | none => false
    | some data0 =>
      let t := classTruncS r tc s5 a b s data0
      truncClassOkR a t && vertNormOkR t && (
      match deepFoldS s5 a t data0 with
      | none => false
      | some (etav, av, amv) =>
        decide (av > 0 && amv > 0) && (
        let dataF := dataFS r s5 a t data0 etav av amv
        let (wF0, wpp, wsame, m0, need) := pairLoopS r.c a dataF
        match c6S r s5 a t dataF av amv need with
        | none => false
        | some c6ok =>
          (s5.orderOk && decide (s5.convLo > 0) && signsOkS r dataF && decide (wpp > 0) && decide (wF0 > 0) &&
            decide (wsame > 0) && (m0 == 0 || c6ok) && negcS r s5 t s == 0 && decide (a.x22_4 < SQ) && decide (m0 ≤ 1)) &&
            parityOkS r a))))))))))

/-- **the restaged core c**, the small-J rerun core: the report of the staged verdict (M0 for it: G2SJ.BridgeR3.M0_holds) -/
def checkIntervalC (iv : IvData) : Report :=
  let v := verdictOfCF iv
  { ok := v, stage := if v then "" else "staged verdict" }

end G2Num.CertSJ3Y.RC
