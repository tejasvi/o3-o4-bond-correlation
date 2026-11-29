-- G2Num.CertMirror5ccF: N3F copy of G2Num.CertMirror5cc (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.CertMirror5cc), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.CertMirror5cc (definitions only; the cert_of_verdict skeleton for core 5c, part 3 of the mirror): stage 11 ((C3) signs, the
pair loop of (C4) and (C5)), stage 12 ((C6) direct evaluation), stage 13 ((C7) same-column pairs), stage 14 ((C1) parity of φ3), and
the mirrored verdict `verdictOfF` (all stage checks, closed ∧ parityOk) — the core's text, as in parts 1 and 2.
-/
import G2Num.CertMirror5cbF
import G2Num.CertMirror5cc

namespace G2Num.Cert5c

open G2Num.PilotF5c

/-! ### stage 11: (C3) signs, (C4)/(C5) pair loop -/






/-! ### stage 12: (C6) direct evaluation below the dominance threshold -/

def devOfF (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) : Int × Int :=
  let d := data[i]!
  let vert := d.typ ≥ 3
  let Sn := lhiOf iv 0
  let base := if vert then dvvOfF iv s data0 else (dyOfF iv s data0, RdYOfF iv s data0)
  let fac := ((SI.one + SI.pt Sn * SI.pt (yvOfF iv s data0) / SI.pt av) / SI.pt amv * SI.pt (edvOfF iv s data0)).hi
  let ab := if d.pos == II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul (lhiOf iv 0) fac)
       else (base.1 + edOfF iv s data0, base.2 + dRyOfF iv s data0 av amv))
    else base
  (umul ab.1 (vnorm (ctxOf iv) d.L1), umul ab.2 (vnorm (ctxOf iv) d.L1))



/-- (C6): none at a failed rescaling (stage "C6 rescaling"), else some c6ok -/
def c6OfF (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (need : Array (ℕ × ℕ × ℕ)) : Option Bool :=
  if need.size = 0 then some true else
  if need.any (fun e => e.2.2 > 4) then some false else
  let total := need.toList.foldlM (fun (neg : ℕ) (e : ℕ × ℕ × ℕ) =>
    let (iX, iY, mXY) := e
    let (dX1, dXE) := devOfF iv s data0 data etav av amv iX
    let (d1Y, dEY) := devOfF iv s data0 data etav av amv iY
    let st0 : C6St := (data[iY]!.L1, data[iY]!.LE, vnorm (ctxOf iv) data[iY]!.L1, vnorm (ctxOf iv) data[iY]!.LE, d1Y, dEY, neg)
    match (List.range' 0 mXY).foldlM (c6StepOf iv data iX iY dX1 dXE) st0 with
    | none => none
    | some stt => some stt.2.2.2.2.2.2) 0
  match total with
  | none => none
  | some neg6 => some (neg6 == 0)

/-! ### stage 13: (C7) same-column pairs -/

def negcOfF (iv : IvData) (s : ItSt) (data0 : Array CData) : ℕ :=
  let c := ctxOf iv
  let nl := (Array.range (II + 2)).map (fun i => vnorm c s.1[i]!)
  (List.range' 0 (II + 2)).foldl (fun acc iL => (List.range' 0 (II + 2)).foldl (fun acc iR =>
    let dy := dyOfF iv s data0
    let ed := edOfF iv s data0
    let dL := umul (dy + (if iL == II + 1 then ed else 0)) nl[iL]!
    let dR := umul (dy + (if iR == II + 1 then ed else 0)) nl[iR]!
    let e := umul (lhiOf iv 0) (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
    let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) e
    let vS := v 0
    let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
    if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0

/-! ### stage 14: (C1) parity of φ3 -/


/-! ### the mirrored verdict -/

/-- the verdict of the staged mirror: every stage check passes and closed ∧ parityOk (the dependent stages as Option binds) -/
def verdictOfF (iv : IvData) : Bool :=
  setupOk iv && frameOk iv && gapsOk iv && truncOk iv && schurOk1 iv && schurOk2 iv && angleOk iv &&
    match itOfF iv with
    | none => false
    | some s =>
      match data0Of iv s with
      | none => false
      | some data0 =>
        truncClassOkF iv s data0 && vertNormOkF iv s data0 &&
          match deepFoldOfF iv s data0 with
          | none => false
          | some (etav, av, amv) =>
            decide (av > 0 && amv > 0) &&
              let dataF := dataFOfF iv s data0 etav av amv
              let c := ctxOf iv
              let (wF0, wpp, wsame, m0, need) := pairLoopOf iv s dataF
              match c6OfF iv s data0 dataF etav av amv need with
              | none => false
              | some c6ok =>
                (orderOkOf iv && decide (convLoOf iv > 0) && ok2Of c dataF && ok3Of c dataF && ok4Of c dataF &&
                  decide (wpp > 0) && decide (wF0 > 0) && decide (wsame > 0) && (m0 == 0 || c6ok) &&
                  negcOfF iv s data0 == 0 && decide (x22_4Of iv < SQ) && decide (m0 ≤ 1)) && parityOkOf iv

end G2Num.Cert5c
