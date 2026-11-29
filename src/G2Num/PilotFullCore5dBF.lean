-- G2Num.PilotFullCore5dBF: N3F copy of G2Num.PilotFullCore5dB (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.PilotFullCore5dB), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.PilotFullCore5dB (core 5d, part B; namespace G2Num.PilotF5d; core Lean only): stage 7 (diagonal Taylor models of r, sup |r|,
the shifted boundary vector), the interval-level values of stages 8-10 (R5), stage 8 (the class iteration, it5), stage 9 (the classes
and their data, data05), and the record of stage 10 for an iteration state and its class data (R6) with the functions of the deep
classes and the final class data. Each body is the mirror's (CertMirror5cb), with the calls of earlier mirror definitions replaced by
the fields and accessors of the records.
-/
import G2Num.PilotFullCore5dA
import G2Num.PilotFullCore5dB

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c

/-! ### stage 7 and the interval-level values of stages 8-10 -/




def bvals5F (e0 : R0) (swl : Array SI) : Array (Array SI) := (Array.range e0.cf.nS).map (fun s =>
  let st := e0.st
  let B0 := e0.B0
  let BI := e0.BI
  let hq := hQ5 e0.iv
  let kb := e0.kb
  let t := st.t[s]!
  let b := st.b[s]!
  let b0 := swl[t]! * swl[st.h[s]!]! * swl[b]! * B0.k[t]! * B0.k[b]! * gS5 e0 t st.h[s]! b
  let rr0 := rbm5 e0 B0.r s - kb
  let rb1 := rbm5 e0 B0.r1 s
  let rrI := rbm5 e0 BI.r s - kb
  let rb1I := rbm5 e0 BI.r1 s
  let rb2I := rbm5 e0 BI.r2 s
  let eh := cdQ (hq * SI.mag rrI)
  let bIt : SI := b0 * ⟨(expPt (-eh)).lo, (expPt eh).hi⟩
  let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
  #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])




def r5OfF (e : R4) : R5 :=
  let e3 := e.p
  let e0 := e3.p.p.p
  let c := e0.c
  let H : SI := SI.pt (hQ5 e0.iv)
  let rt : Array DTM := #[mkDT5 e0 e0.st.t, mkDT5 e0 e0.st.h, mkDT5 e0 e0.st.b]
  let rmax := (Array.range (e0.cf.LL + 1)).foldl (fun a l =>
    max a (SI.magI e0.B0.r[l]! + H * (SI.magI e0.B0.r1[l]! + H * (SI.magI e0.B0.r2[l]! + H * SI.magI e0.BI.r3[l]!))).hi) 0
  let swl := (Array.range (e0.cf.LL + 1)).map (fun l => SI.sqrt e0.B0.W[l]!)
  let bvals := bvals5F e0 swl
  let bvt : VT := ⟨ivecOfSI (bvals.map (·[0]!)), ivecOfSI (bvals.map (·[1]!)), ivecOfSI (bvals.map (·[2]!)),
    ivecOfSI (bvals.map (·[3]!))⟩
  let phi0 := vsmul c (nrm2F e 0) e0.VF[0]!
  let rho := (SI.one + e3.cQ2 / (SI.pt (lloF e3 0) - SI.pt e3.taus) / SI.pt (lloF e3 0)).hi
  let ebs := (expPt (cdQ (SI.mag e0.kb * hQ5 e0.iv))).hi
  let u0b := TM.lower c (vdot c phi0 bvt) - umul (umul sq2C5 (thetaF e 0)) (vnorm c bvt)
  let rQm := max rmax e3.tc.rQ
  let rTf := (SI.pt rQm * (SI.one + (SI.pt e3.cQs + SI.pt e3.taus) / SI.pt (lloF e3 0))).hi
  { p := e, c := c, PT := e0.PT, BL := e0.BL, VF := e0.VF, rt := rt, rmax := rmax, bvt := bvt,
    sq0 := TM.sqrt c (frDenF e3.p.p 0), phi0 := phi0,
    thq := (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => a + umul (thetaF e k) (thetaF e k)) 0)) / s1ef5 e).hi,
    thB := thBDK5 e + thBtr5 e, efB := (SI.pt e.ef * (SI.one + SI.pt e.ef) / (SI.one - SI.pt e.ef)).hi,
    u0b := u0b, rho := rho, ebs := ebs, rQm := rQm, rTf := rTf,
    Rq := (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
      max a (vnorm c (vdm c rt[tau]! (vlnF e l)) + umul (umul rmax sq2C5) (thetaF e l) +
        (SI.pt rQm * (SI.pt e3.cQs + SI.pt e3.taus) / SI.pt (lloF e3 l)).hi)) a) 0,
    Tqa := (List.range' 0 4).foldl (fun a l =>
      let res := (vtmv c e0.PT e0.BL #[Kind.TX, Kind.TY] (vlnF e l)).1
      (List.range' 0 2).foldl (fun a q =>
        max a (vnorm c res[q]! + umul (umul (lhiF e3 0) sq2C5) (thetaF e l) + 2 * e3.cQs)) a) 0,
    thtr0 := (SI.pt (thTrF e 0) / (SI.one - SI.pt (thTrF e 0))).hi, lhi0 := lhiF e3 0, ct := e3.ct, sc := e3.sc }

/-! ### stage 8: the class iteration -/






/-! ### stage 9: the classes and their data -/




/-! ### stage 10: the record of an iteration state and its class data -/
















end G2Num.PilotF5d
