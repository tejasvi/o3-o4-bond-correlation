-- G2Num.PilotFullCore5dXF: N3F copy of G2Num.PilotFullCore5dX (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.PilotFullCore5dX), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.PilotFullCore5dX (executable; generated; item (2)): the strip core 5d with
the extra fail-safe conjunct extraOk5 on the core's records (no recomputation): verdict5xF is verdict5's text with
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
import G2Num.PilotFullCore5dF
import G2Num.PilotFullCore5dX

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c


def verdict5xF (iv : IvData) : Bool :=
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
            let e5 := r5OfF e4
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
