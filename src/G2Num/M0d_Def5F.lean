-- G2Num.M0d_Def5F: N3F copy of G2Num.M0d_Def5 (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.M0d_Def5), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.M0d_Def5 (generated from PilotFullCore5dB and PilotFullCore5d): X_fun5 : X = fun args => body
(rfl, function level) and X_def args : X args = body (from X_fun5 by rw, not an rfl lemma) for the non-recursive, match-free
definitions of core 5d parts B and C. Used by rw in M0, so the kernel never unfolds X against a projection-headed body.
-/
import G2Num.PilotFullCore5dF
import G2Num.M0d_Def5

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.PilotF5d







theorem bvals5_fun5F : bvals5F = fun (e0 : R0) (swl : Array SI) =>
  (Array.range e0.cf.nS).map (fun s =>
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
  := rfl

theorem bvals5_defF (e0 : R0) (swl : Array SI) : bvals5F e0 swl = (
  (Array.range e0.cf.nS).map (fun s =>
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
  ) := by rw [bvals5_fun5F]












































































end G2Num.M0d
