/-
G2Num.CertMirrorS3cc (definitions only; generated from G2Num.CertMirror5cc): the staged mirror of
the small-J core c, part 3: stages 11-14 and the verdict, as the 5c mirror with iv.II = iv.II (s3Of and ok3Of take iv.II), the (C6) step
with the op truncation term (eps_v + c) q_up in place of the Combes-Thomas boundary terms, the (C7) forms with eps_v, dTX, dTXY, and
the stage pointOk in the verdict.
-/
import G2Num.CertMirrorS3cb

namespace G2Num.CertS3c

open G2Num.PilotS3c

/-! ### stage 11: (C3) signs, (C4)/(C5) pair loop -/

def sgnC (x : Int) : Int := if x ≥ 0 then 1 else -1
def findCOf (data : Array CData) (typ pos : Nat) : CData := (data.find? (fun d => d.typ == typ && d.pos == pos)).getD default
def s2Of (data : Array CData) : Int := sgnC (TM.mid (findCOf data 0 0).al[0]!.a0)
def s4Of (data : Array CData) : Int := sgnC (TM.mid (findCOf data 0 0).al[2]!.a0)
def s3Of (II : Nat) (data : Array CData) : Int := sgnC (TM.mid (findCOf data 0 (II + 1)).al[1]!.a0)
def ok2Of (c : Ctx) (data : Array CData) : Bool := data.all (fun d => decide (TM.lower c (TM.smulN (s2Of data) d.al[0]!) > 0))
def ok4Of (c : Ctx) (data : Array CData) : Bool := data.all (fun d => decide (TM.lower c (TM.smulN (s4Of data) d.al[2]!) > 0))
def ok3Of (c : Ctx) (II : Nat) (data : Array CData) : Bool :=
  data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3Of II data * sideOf d.typ) d.al[1]!) > 0))

/-- the m-loop of (C5): the first m ≤ 61 with q55 ra^m + AA rb^m < base (scale 2^Q) -/
def mLoopC (base q55 AA ra rb : Int) : ℕ → Int → Int → ℕ → ℕ
  | 0, _, _, m => m
  | n + 1, pa, pb, m =>
    if base ≤ 0 || umul q55 pa + umul AA pb ≥ base then mLoopC base q55 AA ra rb n (umul pa ra) (umul pb rb) (m + 1) else m

/-- the data of one ordered pair of classes (X, Y): opp, base, F0, pp, q55, AA, ra, rb, m -/
structure PairRes where
  opp : Bool
  base : Int
  F0 : Int
  pp : Int
  q55 : Int
  AA : Int
  ra : Int
  rb : Int
  m : ℕ

def pairOf (iv : IvData) (s : ItSt) (data : Array CData) (dX dY : CData) : PairRes :=
  let c := ctxOf iv
  let p2 := TM.mul c dX.al[0]! dY.al[0]!
  let p4 := TM.mul c dX.al[2]! dY.al[2]!
  let p3 := if dX.typ == 1 || dY.typ == 1 then TM.ofSI 0 else TM.mul c dX.al[1]! dY.al[1]!
  let opp := sideOf dX.typ * sideOf dY.typ < 0
  let q55 := umul dX.q5 dY.q5
  let AA := umul (umul (umul dX.nut dX.neps) dY.nut) dY.neps
  if opp then
    let F0a := TM.lower c (p2 + p4 + p3)
    let pp := TM.lower c (p2 - p4)
    let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
    let nX := dX.nutf
    let nY := dY.nutf
    let FB := TM.lower c FBs - (umul (umul (efBOf iv + thBOf iv) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
    let F0 := max F0a FB
    ⟨true, F0, F0, pp, q55, AA, r51_3Of iv, x22_3Of iv, mLoopC F0 q55 AA (r51_3Of iv) (x22_3Of iv) 61 SQ SQ 0⟩
  else
    let base := TM.lower c (p2 + p4)
    ⟨false, base, 0, 0, q55, AA, r51_4Of iv, x22_4Of iv, mLoopC base q55 AA (r51_4Of iv) (x22_4Of iv) 61 SQ SQ 0⟩

/-- the aggregates of the pair loop: (wF0, wpp, wsame, m0, need) -/
def pairLoopOf (iv : IvData) (s : ItSt) (data : Array CData) : Int × Int × Int × ℕ × Array (ℕ × ℕ × ℕ) :=
  (List.range' 0 data.size).foldl (fun acc iX => (List.range' 0 data.size).foldl (fun acc iY =>
    let pr := pairOf iv s data data[iX]! data[iY]!
    let (wF0, wpp, wsame, m0, need) := acc
    let wF0 := if pr.opp then min wF0 pr.F0 else wF0
    let wpp := if pr.opp then min wpp pr.pp else wpp
    let wsame := if pr.opp then wsame else min wsame pr.base
    (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (iX, iY, if pr.base > 0 then pr.m else 99) else need)) acc)
    (SI.BIG, SI.BIG, SI.BIG, 0, #[])

/-! ### stage 12: (C6) direct evaluation below the dominance threshold -/

def devOf (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) : Int × Int :=
  let d := data[i]!
  let vert := d.typ ≥ 3
  let Sn := lhiOf iv 0
  let base := if vert then dvvOf iv s data0 else (dyOf iv s data0, RdYOf iv s data0)
  let fac := ((SI.one + SI.pt Sn * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv * SI.pt (edvOf iv s data0)).hi
  let ab := if d.pos == iv.II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul (lhiOf iv 0) fac)
       else (base.1 + edOf iv s data0, base.2 + dRyOf iv s data0 av amv))
    else base
  (umul ab.1 (vnorm (ctxOf iv) d.L1), umul ab.2 (vnorm (ctxOf iv) d.L1))

/-- the state of one (C6) evaluation: (r1, rE, n1, nE, d1c, dEc, neg) -/
abbrev C6St := VT × VT × Int × Int × Int × Int × ℕ

def c6StepOf (iv : IvData) (data : Array CData) (iX iY : ℕ) (dX1 dXE : Int) (stt : C6St) (mm : ℕ) : Option C6St :=
  let c := ctxOf iv
  let (r1, rE, n1, nE, d1c, dEc, neg) := stt
  let upd : Option (VT × VT × Int × Int × Int × Int) :=
    if mm > 0 then
      let y1s := (vtmv c (PTOf iv) (BLOf iv) #[Kind.S] r1).1
      let yEs := (vtmv c (PTOf iv) (BLOf iv) #[Kind.S] rE).1
      match qpolyC c (vdot c (phi0Of iv) y1s[0]!) with
      | none => none
      | some ni =>
        let qup := TM.upper c ni
        let g := umul (lhiOf iv 0) qup
        let tr := umul (epsVsOf iv + cQsOf iv) qup
        let r1' := vsmul c ni y1s[0]!
        let rE' := vsmul c ni yEs[0]!
        some (r1', rE', vnorm c r1', vnorm c rE', umul g d1c + umul tr n1, umul g dEc + umul tr nE)
    else some (r1, rE, n1, nE, d1c, dEc)
  match upd with
  | none => none
  | some (r1, rE, n1, nE, d1c, dEc) =>
    if !(mm == 0 && data[iX]!.typ == data[iY]!.typ && data[iX]!.typ ≤ 2) then
      let lX1 := data[iX]!.L1
      let lXE := data[iX]!.LE
      let nl1X := vnorm c lX1
      let nlEX := vnorm c lXE
      let A := TM.addball (vdot c lXE rE) (umul dXE nE + umul nlEX dEc + umul dXE dEc)
      let B := TM.addball (vdot c lXE r1) (umul dXE n1 + umul nlEX d1c + umul dXE d1c)
      let Cc := TM.addball (vdot c lX1 rE) (umul dX1 nE + umul nl1X dEc + umul dX1 dEc)
      let Dd := TM.addball (vdot c lX1 r1) (umul dX1 n1 + umul nl1X d1c + umul dX1 d1c)
      let mn := TM.lower c (TM.mul c A Dd - TM.mul c B Cc)
      some (r1, rE, n1, nE, d1c, dEc, if !(mn > 0) then neg + 1 else neg)
    else some (r1, rE, n1, nE, d1c, dEc, neg)

/-- (C6): none at a failed rescaling (stage "C6 rescaling"), else some c6ok -/
def c6Of (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (need : Array (ℕ × ℕ × ℕ)) : Option Bool :=
  if need.size = 0 then some true else
  if need.any (fun e => e.2.2 > 4) then some false else
  let total := need.toList.foldlM (fun (neg : ℕ) (e : ℕ × ℕ × ℕ) =>
    let (iX, iY, mXY) := e
    let (dX1, dXE) := devOf iv s data0 data etav av amv iX
    let (d1Y, dEY) := devOf iv s data0 data etav av amv iY
    let st0 : C6St := (data[iY]!.L1, data[iY]!.LE, vnorm (ctxOf iv) data[iY]!.L1, vnorm (ctxOf iv) data[iY]!.LE, d1Y, dEY, neg)
    match (List.range' 0 mXY).foldlM (c6StepOf iv data iX iY dX1 dXE) st0 with
    | none => none
    | some stt => some stt.2.2.2.2.2.2) 0
  match total with
  | none => none
  | some neg6 => some (neg6 == 0)

/-! ### stage 13: (C7) same-column pairs -/

def negcOf (iv : IvData) (s : ItSt) (data0 : Array CData) : ℕ :=
  let c := ctxOf iv
  let nl := (Array.range (iv.II + 2)).map (fun i => vnorm c s.1[i]!)
  (List.range' 0 (iv.II + 2)).foldl (fun acc iL => (List.range' 0 (iv.II + 2)).foldl (fun acc iR =>
    let dy := dyOf iv s data0
    let ed := edOf iv s data0
    let dL := umul (dy + (if iL == iv.II + 1 then ed else 0)) nl[iL]!
    let dR := umul (dy + (if iR == iv.II + 1 then ed else 0)) nl[iR]!
    let e := umul (lhiOf iv 0) (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
    let vtl : Array Int := #[epsVsOf iv, dTXsOf iv, dTXsOf iv, dTXYsOf iv]
    let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) (e + umul (umul vtl[k]! nl[iL]!) nl[iR]!)
    let vS := v 0
    let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
    if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0

/-! ### stage 14: (C1) parity of φ3 -/

def parOf (iv : IvData) : Int := TM.upper (ctxOf iv) (vdot (ctxOf iv) (vlnOf iv 2) ((vlnOf iv 2).perm (stOf iv).flip))
def parityOkOf (iv : IvData) : Bool := decide (parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2))

/-! ### the mirrored verdict -/

/-- the verdict of the staged mirror: every stage check passes and closed ∧ parityOk (the dependent stages as Option binds) -/
def verdictOf (iv : IvData) : Bool :=
  setupOk iv && frameOk iv && pointOk iv && gapsOk iv && truncOk iv && schurOk1 iv && schurOk2 iv && angleOk iv &&
    match itOf iv with
    | none => false
    | some s =>
      match data0Of iv s with
      | none => false
      | some data0 =>
        truncClassOk iv s data0 && vertNormOk iv s data0 &&
          match deepFoldOf iv s data0 with
          | none => false
          | some (etav, av, amv) =>
            decide (av > 0 && amv > 0) &&
              let dataF := dataFOf iv s data0 etav av amv
              let c := ctxOf iv
              let (wF0, wpp, wsame, m0, need) := pairLoopOf iv s dataF
              match c6Of iv s data0 dataF etav av amv need with
              | none => false
              | some c6ok =>
                (orderOkOf iv && decide (convLoOf iv > 0) && ok2Of c dataF && ok3Of c iv.II dataF && ok4Of c dataF &&
                  decide (wpp > 0) && decide (wF0 > 0) && decide (wsame > 0) && (m0 == 0 || c6ok) &&
                  negcOf iv s data0 == 0 && decide (x22_4Of iv < SQ) && decide (m0 ≤ 1)) && parityOkOf iv

end G2Num.CertS3c
