-- G2Num.M0d_FunF: N3F copy of G2Num.M0d_Fun (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.M0d_Fun), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.M0d_Fun (generated from CertMirror5c, 5cb, 5cc): X_fun : X = fun args => body, by rfl, for every
non-recursive definition of the staged mirror (pattern-matching definitions such as mLoopC are skipped; deepFoldOfF and parityOkOf are
skipped too: their re-elaborated bodies differ from the stored ones in a matcher and an instance, and their bodies are not
projection-headed, so their own equation lemmas are kernel-safe).
-/
import G2Num.CertMirror5ccF
import G2Num.M0d_Fun

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c




















































































theorem bvalsOf_funF : bvalsOfF = fun (iv : IvData) =>
  (Array.range (cfOf iv).nS).map (fun s =>
    let st := stOf iv
    let B0 := B0Of iv
    let BI := BIOf iv
    let hq := G2Num.L5.hQ iv
    let kb := kbOf iv
    let t := st.t[s]!
    let b := st.b[s]!
    let b0 := (swlOf iv)[t]! * (swlOf iv)[st.h[s]!]! * (swlOf iv)[b]! * B0.k[t]! * B0.k[b]! * gSOf iv t st.h[s]! b
    let rr0 := rbmOf iv B0.r s - kb
    let rb1 := rbmOf iv B0.r1 s
    let rrI := rbmOf iv BI.r s - kb
    let rb1I := rbmOf iv BI.r1 s
    let rb2I := rbmOf iv BI.r2 s
    let eh := cdQ (hq * SI.mag rrI)
    let bIt : SI := b0 * ⟨(expPt (-eh)).lo, (expPt eh).hi⟩
    let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
    #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])
  := rfl

theorem bvtOf_funF : bvtOfF = fun (iv : IvData) =>
    ⟨ivecOfSI ((bvalsOfF iv).map (·[0]!)), ivecOfSI ((bvalsOfF iv).map (·[1]!)), ivecOfSI ((bvalsOfF iv).map (·[2]!)),
      ivecOfSI ((bvalsOfF iv).map (·[3]!))⟩
  := rfl





theorem itOf_funF : itOfF = fun (iv : IvData) =>
    match qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) with
    | none => none
    | some q0 =>
      match (List.range' 0 (II + 1)).foldlM (iterStep iv)
          ((#[vsmul (ctxOf iv) q0 (bvtOfF iv)], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) with
      | none => none
      | some s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[II + 1]!).1)
  := rfl








theorem u0bOf_funF : u0bOfF = fun (iv : IvData) =>
    TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOfF iv))
  := rfl






theorem trelBOf_funF : trelBOfF = fun (iv : IvData) => (SI.pt (umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)) / SI.pt (u0bOfF iv)).hi := rfl

theorem trelOf_funF : trelOfF = fun (iv : IvData) (s : ItSt) => trelAOf iv s + trelBOfF iv := rfl



theorem dyOf_funF : dyOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (SI.pt (trelOfF iv s) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi
  := rfl



theorem RdLrawOf_funF : RdLrawOfF = fun (iv : IvData) (s : ItSt) =>
    (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv s) +
      SI.pt (max (tcC iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (II + 2))) (tcC iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOfF iv)).hi
  := rfl

theorem RdYOf_funF : RdYOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    ((SI.pt (RdLrawOfF iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOfF iv s)) /
      (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi
  := rfl

theorem eps0fOf_funF : eps0fOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOfF iv s data := rfl

theorem veOf_funF : veOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data) := rfl

theorem deneOf_funF : deneOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOfF iv s data * veOfF iv s data).lo := rfl



theorem geoOf_funF : geoOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) =>
    (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data) +
      SI.pt (thtr0Of iv)).hi
  := rfl

theorem truncClassOk_funF : truncClassOkF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    decide (u0bOfF iv > 0) && decide (2 * (kap0Of iv data - trelOfF iv s) > SQ) && decide (kap0Of iv data > 0) &&
      decide ((veOfF iv s data).lo > 0) && decide (2 * deneOfF iv s data > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)
  := rfl

theorem data1Of_funF : data1OfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    data.map (fun d => { d with neps := min d.neps (geoOfF iv s data d.pos) })
  := rfl



theorem nfzhOf_funF : nfzhOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    umul (RdYOfF iv s data) (SQ + yv0Of iv data + dyOfF iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOfF iv s data)
  := rfl

theorem tfzhOf_funF : tfzhOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    min (nfzhOfF iv s data) (umul (umul (dyOfF iv s data) (RqOf iv)) (SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data))
  := rfl

theorem yvfOf_funF : yvfOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => SQ + geoOfF iv s data 0 + umul sq2C (thetaOf iv 0) := rfl


theorem dAlOf_funF : dAlOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data)) := rfl

theorem aloOf_funF : aloOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOfF iv s data))) / dAlOfF iv s data).lo
  := rfl


theorem d1Of_funF : d1OfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    umul (lhiOf iv 0) (dyOfF iv s data) + (SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi
  := rfl

theorem dEOf_funF : dEOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => umul (lhiOf iv 0) (dyOfF iv s data) + umul (2 * cQsOf iv) (yv0Of iv data) := rfl

theorem amOf_funF : amOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => aloOfF iv s data - d1OfF iv s data := rfl

theorem vertNormOk_funF : vertNormOkF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    decide ((dAlOfF iv s data).lo > 0) && decide (amOfF iv s data > 0) && decide (aloOfF iv s data > 0)
  := rfl

theorem nfzvOf_funF : nfzvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let eabs := umul (TqaOf iv) (yv0Of iv data)
    let Ai := SI.pt (aloOfF iv s data)
    let Mi := SI.pt (amOfF iv s data)
    let D1 := SI.pt (d1OfF iv s data)
    let DE := SI.pt (dEOfF iv s data)
    (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  := rfl

theorem dvvOf_funF : dvvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let Ai := SI.pt (aloOfF iv s data)
    let Mi := SI.pt (amOfF iv s data)
    let D1 := SI.pt (d1OfF iv s data)
    let DE := SI.pt (dEOfF iv s data)
    (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  := rfl

theorem edOf_funF : edOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOfF iv s data) /
      SI.pt (deneOfF iv s data)).hi
  := rfl

theorem edvOf_funF : edvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOfF iv s data) /
      SI.pt (deneOfF iv s data)).hi
  := rfl

theorem yhOf_funF : yhOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => SQ + geoOfF iv s data (II + 1) + umul sq2C (thetaOf iv 0) := rfl

theorem yvOf_funF : yvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => SQ + geoOfF iv s data II + umul sq2C (thetaOf iv 0) := rfl

theorem deepOf_funF : deepOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) =>
    let Sn := lhiOf iv 0
    let yv := yvOfF iv s data
    let edv := edvOfF iv s data
    let dAa := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) yv)
    if !(dAa.lo > 0) then none else
    let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) Sn) yv)) / dAa).lo - umul Sn (dyOfF iv s data)
    let am' := a - umul Sn edv
    if am' ≤ 0 || a ≤ 0 then none else
    let Aa := SI.pt a
    let Ma := SI.pt am'
    let SnI := SI.pt Sn
    let yvI := SI.pt yv
    let edvI := SI.pt edv
    let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma +
      yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
    some (a, am', (SI.pt (lhiOf iv 0) * edvI / Ma * SI.pt br).hi)
  := rfl

theorem dRyOf_funF : dRyOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) =>
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av) *
      SI.pt (edvOfF iv s data)).hi
  := rfl

theorem etahOf_funF : etahOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) =>
    umul (dRyOfF iv s data av amv) (SQ + yhOfF iv s data + edOfF iv s data) +
      (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av * SI.pt (edOfF iv s data)).hi
  := rfl

theorem dataFOf_funF : dataFOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) =>
    let d1 := data1OfF iv s data
    d1.map (fun d =>
      let vert := d.typ ≥ 3
      let etad := if d.pos == II + 1 then (if vert then etav else etahOfF iv s data av amv) else 0
      let tfz := if vert then nfzvOfF iv s data else tfzhOfF iv s data
      let nfz := if vert then nfzvOfF iv s data else nfzhOfF iv s data
      { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
               dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geoOfF iv s data (II + 1) else d.neps) + dyOfF iv s data })
  := rfl











theorem devOf_funF : devOfF = fun (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) =>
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
  := rfl


theorem negcOf_funF : negcOfF = fun (iv : IvData) (s : ItSt) (data0 : Array CData) =>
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
  := rfl


theorem verdictOf_funF : verdictOfF = fun (iv : IvData) =>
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
  := rfl


end G2Num.M0d
