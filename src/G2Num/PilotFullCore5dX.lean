/-
G2Num.PilotFullCore5dX (executable; generated; item (2)): the strip core 5d with
the extra fail-safe conjunct extraOk5 on the core's records (no recomputation): verdict5x is verdict5's text with
`&& extraOk5 iv e1 e2 e3 e4 e5 s` as the last conjunct of the innermost scope. extraOk5, from the specification of 
extraOkOf (whose statement-level definition stays the authors'; the equation extraOk5 = extraOkOf / extraOk5 → XOK comes in the M0
module when CertStmts13 lands):
  sepOk     (List.range' 0 4).all (rrOf k + lam5Of < lower (frRho k))          [CertStmtsSep c2033eb6]
  scaleOk   lloOf 0 ≤ SI.BIG
  betaItOk  ∀ j < II + 2, beta ct (vrange c s.1[j]).absMax < SI.BIG               [on the iterates of it5]
  betaFrOk  ∀ l < 4, beta ct (vrange c vln_l).absMax < SI.BIG                      [the beta inside bvOf l]
  !iv.grid.signed
  gapCondOk ∀ l < 4, (0 < l → gap_l ≤ lower(lamT_{l-1} - lamT_l)) ∧ (l < 3 → gap_l ≤ lower(lamT_l - lamT_{l+1})) ∧
            (l = 3 → gap_3 ≤ llo_3 - lam5full) [GapCond,]
-/
import G2Num.PilotFullCore5d

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c

/-- the strip's extra fail-safe checks on the core's records -/
def extraOk5 (iv : IvData) (e1 : R1) (e2 : R2) (e3 : R3) (e4 : R4) (e5 : R5) (s : ItSt5) : Bool :=
  let c := e5.c
  (List.range' 0 4).all (fun k => decide (rrF e2 k + e2.lam5 < TM.lower c (frRhoF e1 k))) &&
  decide (lloF e3 0 ≤ SI.BIG) &&
  (List.range' 0 (II + 2)).all (fun j => decide (beta e3.ct (vrange c s.1[j]!).absMax < SI.BIG)) &&
  (List.range' 0 4).all (fun l => decide (beta e3.ct (vrange c (vlnF e4 l)).absMax < SI.BIG)) &&
  !iv.grid.signed &&
  (List.range' 0 4).all (fun l =>
    (l == 0 || decide (gapF e2 l ≤ TM.lower c (lamTF e3 (l - 1) - lamTF e3 l))) &&
    (decide (3 ≤ l) || decide (gapF e2 l ≤ TM.lower c (lamTF e3 l - lamTF e3 (l + 1)))) &&
    (l != 3 || decide (gapF e2 3 ≤ lloF e3 3 - e3.lam5full)))

def verdict5x (iv : IvData) : Bool :=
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
                          negc5 f == 0 && decide (x22_45 e4 < SQ) && decide (m0 ≤ 1)) && parityOk5 e5 && extraOk5 iv e1 e2 e3 e4 e5 s)))))

end G2Num.PilotF5d
