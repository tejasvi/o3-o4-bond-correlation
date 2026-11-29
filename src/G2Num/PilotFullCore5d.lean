/-
G2Num.PilotFullCore5d (core 5d, part C and the verdict; namespace G2Num.PilotF5d; core Lean only): stage 11 ((C3) signs, the pair loop
of (C4)/(C5)), stage 12 ((C6) direct evaluation), stage 13 ((C7) same-column pairs), stage 14 ((C1) parity of φ3), and the staged
verdict `verdict5`, which evaluates the mirror's verdict (G2Num.Cert5c.verdictOf) with every shared value computed once. Parts A and B
(G2Num.PilotFullCore5dA, G2Num.PilotFullCore5dB) hold stages 0-10. The replay theorems state `verdict5 iv = true` (native_decide);
M0 (`verdict5 iv = verdictOf iv`) is kernel-only, in a separate module. The arithmetic is core 5c's, so the verdicts are those of
core 5c, and core 5c's fail-safe audit applies unchanged.
-/
import G2Num.PilotFullCore5dB

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c

/-! ### stage 11: (C3) signs, (C4)/(C5) pair loop -/

def sgnC5 (x : Int) : Int := if x ≥ 0 then 1 else -1
def findC5 (data : Array CData) (typ pos : Nat) : CData := (data.find? (fun d => d.typ == typ && d.pos == pos)).getD default
def s2_5 (data : Array CData) : Int := sgnC5 (TM.mid (findC5 data 0 0).al[0]!.a0)
def s4_5 (data : Array CData) : Int := sgnC5 (TM.mid (findC5 data 0 0).al[2]!.a0)
def s3_5 (data : Array CData) : Int := sgnC5 (TM.mid (findC5 data 0 (II + 1)).al[1]!.a0)
def ok2_5 (c : Ctx) (data : Array CData) : Bool := data.all (fun d => decide (TM.lower c (TM.smulN (s2_5 data) d.al[0]!) > 0))
def ok4_5 (c : Ctx) (data : Array CData) : Bool := data.all (fun d => decide (TM.lower c (TM.smulN (s4_5 data) d.al[2]!) > 0))
def ok3_5 (c : Ctx) (data : Array CData) : Bool :=
  data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3_5 data * sideOf d.typ) d.al[1]!) > 0))

def mLoop5 (base q55 AA ra rb : Int) : Nat → Int → Int → Nat → Nat
  | 0, _, _, m => m
  | n + 1, pa, pb, m =>
    if base ≤ 0 || umul q55 pa + umul AA pb ≥ base then mLoop5 base q55 AA ra rb n (umul pa ra) (umul pb rb) (m + 1) else m

structure PairR5 where
  opp : Bool
  base : Int
  F0 : Int
  pp : Int
  q55 : Int
  AA : Int
  ra : Int
  rb : Int
  m : Nat

def pair5 (e : R5) (dX dY : CData) : PairR5 :=
  let c := e.c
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
    let FB := TM.lower c FBs - (umul (umul (e.efB + e.thB) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
    let F0 := max F0a FB
    ⟨true, F0, F0, pp, q55, AA, r51_35 e.p, x22_35 e.p, mLoop5 F0 q55 AA (r51_35 e.p) (x22_35 e.p) 61 SQ SQ 0⟩
  else
    let base := TM.lower c (p2 + p4)
    ⟨false, base, 0, 0, q55, AA, r51_45 e.p, x22_45 e.p, mLoop5 base q55 AA (r51_45 e.p) (x22_45 e.p) 61 SQ SQ 0⟩

def pairLoop5 (e : R5) (data : Array CData) : Int × Int × Int × Nat × Array (Nat × Nat × Nat) :=
  (List.range' 0 data.size).foldl (fun acc iX => (List.range' 0 data.size).foldl (fun acc iY =>
    let pr := pair5 e data[iX]! data[iY]!
    let (wF0, wpp, wsame, m0, need) := acc
    let wF0 := if pr.opp then min wF0 pr.F0 else wF0
    let wpp := if pr.opp then min wpp pr.pp else wpp
    let wsame := if pr.opp then wsame else min wsame pr.base
    (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (iX, iY, if pr.base > 0 then pr.m else 99) else need)) acc)
    (SI.BIG, SI.BIG, SI.BIG, 0, #[])

/-! ### stage 12: (C6) direct evaluation below the dominance threshold -/

def dev5 (f : R6) (data : Array CData) (etav av amv : Int) (i : Nat) : Int × Int :=
  let d := data[i]!
  let vert := d.typ ≥ 3
  let Sn := f.p.lhi0
  let base := if vert then dvv5 f else (f.dy, f.RdY)
  let fac := ((SI.one + SI.pt Sn * SI.pt (yv5 f) / SI.pt av) / SI.pt amv * SI.pt f.edv).hi
  let ab := if d.pos == II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul f.p.lhi0 fac)
       else (base.1 + f.ed, base.2 + dRy5 f av amv))
    else base
  (umul ab.1 (vnorm f.p.c d.L1), umul ab.2 (vnorm f.p.c d.L1))

abbrev C6St5 := VT × VT × Int × Int × Int × Int × Nat

def c6Step5 (e : R5) (data : Array CData) (iX iY : Nat) (dX1 dXE : Int) (stt : C6St5) (mm : Nat) : Option C6St5 :=
  let c := e.c
  let (r1, rE, n1, nE, d1c, dEc, neg) := stt
  let upd : Option (VT × VT × Int × Int × Int × Int) :=
    if mm > 0 then
      let y1s := (vtmv c e.PT e.BL #[Kind.S] r1).1
      let yEs := (vtmv c e.PT e.BL #[Kind.S] rE).1
      match qpoly5 c (vdot c e.phi0 y1s[0]!) with
      | none => none
      | some ni =>
        let qup := TM.upper c ni
        let g := umul e.lhi0 qup
        let b1 := umul (beta e.ct (vrange c r1).absMax) e.sc
        let bE := umul (beta e.ct (vrange c rE).absMax) e.sc
        let r1' := vsmul c ni y1s[0]!
        let rE' := vsmul c ni yEs[0]!
        some (r1', rE', vnorm c r1', vnorm c rE', umul g d1c + umul qup b1, umul g dEc + umul qup bE)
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

def c65 (f : R6) (data : Array CData) (etav av amv : Int) (need : Array (Nat × Nat × Nat)) : Option Bool :=
  if need.size = 0 then some true else
  if need.any (fun e => e.2.2 > 4) then some false else
  let total := need.toList.foldlM (fun (neg : Nat) (e : Nat × Nat × Nat) =>
    let (iX, iY, mXY) := e
    let (dX1, dXE) := dev5 f data etav av amv iX
    let (d1Y, dEY) := dev5 f data etav av amv iY
    let st0 : C6St5 := (data[iY]!.L1, data[iY]!.LE, vnorm f.p.c data[iY]!.L1, vnorm f.p.c data[iY]!.LE, d1Y, dEY, neg)
    match (List.range' 0 mXY).foldlM (c6Step5 f.p data iX iY dX1 dXE) st0 with
    | none => none
    | some stt => some stt.2.2.2.2.2.2) 0
  match total with
  | none => none
  | some neg6 => some (neg6 == 0)

/-! ### stage 13: (C7) same-column pairs; stage 14: (C1) parity of φ3 -/

def negc5 (f : R6) : Nat :=
  let c := f.p.c
  let s := f.s
  let nl := (Array.range (II + 2)).map (fun i => vnorm c s.1[i]!)
  (List.range' 0 (II + 2)).foldl (fun acc iL => (List.range' 0 (II + 2)).foldl (fun acc iR =>
    let dy := f.dy
    let ed := f.ed
    let dL := umul (dy + (if iL == II + 1 then ed else 0)) nl[iL]!
    let dR := umul (dy + (if iR == II + 1 then ed else 0)) nl[iR]!
    let e := umul f.p.lhi0 (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
    let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) e
    let vS := v 0
    let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
    if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0

def par5 (e : R5) : Int := TM.upper e.c (vdot e.c (vlnF e.p 2) ((vlnF e.p 2).perm e.p.p.p.p.p.st.flip))
def parityOk5 (e : R5) : Bool := decide (par5 e < SQ - 2 * umul sq2C5 (thetaF e.p 2))

/-! ### the staged verdict -/

/-- the verdict of core 5d: the mirror's verdict with every shared value computed once -/
def verdict5 (iv : IvData) : Bool :=
  setupOk5 iv && (
    let x := splitOf iv
    let e1 := r1Of (r0Of iv x.1 x.2.1 x.2.2)
    frameOk5 e1 && (
      let e2 := r2Of e1
      gapsOk5 e2 && (
        let e3 := r3Of e2
        truncOk5 e3 && schurOk15 e3 && schurOk25 e3 && (
          let e4 := r4Of e3
          angleOk5 e4 && (
            let e5 := r5Of e4
            match it5 e5 with
            | none => false
            | some s =>
              match data05 e5 s with
              | none => false
              | some data0 =>
                let f := r6Of e5 s data0
                truncClassOk5 f && vertNormOk5 f &&
                  match deepFold5 f with
                  | none => false
                  | some (etav, av, amv) =>
                    decide (av > 0 && amv > 0) &&
                      let dataF := dataF5 f etav av amv
                      let c := e5.c
                      let (wF0, wpp, wsame, m0, need) := pairLoop5 e5 dataF
                      match c65 f dataF etav av amv need with
                      | none => false
                      | some c6ok =>
                        (orderOk5 e3 && decide (convLo5 e3 > 0) && ok2_5 c dataF && ok3_5 c dataF && ok4_5 c dataF &&
                          decide (wpp > 0) && decide (wF0 > 0) && decide (wsame > 0) && (m0 == 0 || c6ok) &&
                          negc5 f == 0 && decide (x22_45 e4 < SQ) && decide (m0 ≤ 1)) && parityOk5 e5)))))

end G2Num.PilotF5d
