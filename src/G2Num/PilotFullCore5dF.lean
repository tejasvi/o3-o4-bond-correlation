-- G2Num.PilotFullCore5dF: N3F copy of G2Num.PilotFullCore5d (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.PilotFullCore5d), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.PilotFullCore5d (core 5d, part C and the verdict; namespace G2Num.PilotF5d; core Lean only): stage 11 ((C3) signs, the pair loop
of (C4)/(C5)), stage 12 ((C6) direct evaluation), stage 13 ((C7) same-column pairs), stage 14 ((C1) parity of φ3), and the staged
verdict `verdict5F`, which evaluates the mirror's verdict (G2Num.Cert5c.verdictOfF) with every shared value computed once. Parts A and B
(G2Num.PilotFullCore5dA, G2Num.PilotFullCore5dB) hold stages 0-10. The replay theorems state `verdict5F iv = true` (native_decide);
M0 (`verdict5F iv = verdictOfF iv`) is kernel-only, in a separate module. The arithmetic is core 5c's, so the verdicts are those of
core 5c, and core 5c's fail-safe audit applies unchanged.
-/
import G2Num.PilotFullCore5dBF
import G2Num.PilotFullCore5d

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c

/-! ### stage 11: (C3) signs, (C4)/(C5) pair loop -/






/-! ### stage 12: (C6) direct evaluation below the dominance threshold -/





/-! ### stage 13: (C7) same-column pairs; stage 14: (C1) parity of φ3 -/



/-! ### the staged verdict -/

/-- the verdict of core 5d: the mirror's verdict with every shared value computed once -/
def verdict5F (iv : IvData) : Bool :=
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
                          negc5 f == 0 && decide (x22_45 e4 < SQ) && decide (m0 ≤ 1)) && parityOk5 e5)))))

end G2Num.PilotF5d
