/- generated from Stage3rx.lean 7f9e0fbb (the model-3 bIt fix; namespace G2Num.CertSJ3Y) -/
/- generated (the N = 3 rules) from the N = 3 file of -/
/-
G2SJ.Stage3rx (executable definitions; Mathlib-free): the small-J rerun core c with the extended check, N = 3
(the ruling 2026-11-28 on the sweep's (c), GapCond). In the rerun core's namespace G2Num.CertSJ3Y.RC: verdictOfCFX is the
text of RC.verdictOfCF (G2SJ.Stage3r) with one more conjunct, the stage "gap condition" gapCondOkR r g s5 (G2SJ.StageGC3, over
the stage-3 and stage-5 records, no new computation), right after schurOk1R and schurOk2R; every function it calls is the rerun
core's (G2SJ.Stage3r, G2SJ.Stage3, imported unchanged). checkIntervalCX: the report, ok := verdictOfCFX iv.
G2SJ.BridgeR3x proves verdictOfCFX iv = (verdictOfCF iv && gapCondOkR at the staged values) and the one-way bridge to the
staged verdict and the extended fail-safe conjunct (stmt_M0 of G2SJ.Spec3h).
-/
import G2SJ.Stage3ry
import G2SJ.StageGC3y

set_option autoImplicit false

namespace G2Num.CertSJ3Y.RC

open G2Num.PilotS3c

def verdictOfCFX (iv : IvData) : Bool :=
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
  schurOk1R p.lam5 s5 && schurOk2R s5 && (gapCondOkR r g s5 && (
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
            parityOkS r a)))))))))))

def checkIntervalCX (iv : IvData) : Report :=
  let v := verdictOfCFX iv
  { ok := v, stage := if v then "" else "staged verdict with the gap condition" }

end G2Num.CertSJ3Y.RC
