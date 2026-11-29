-- G2Num.M0d_AppF: N3F copy of G2Num.M0d_App (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.M0d_App), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.M0d_App (generated from CertMirror5c, 5cb, 5cc): X_app args : X args = body, proved by
rewriting with X_fun (G2Num.M0d_Fun), for the same definitions as M0d_Fun. These are not rfl lemmas, so simp and rw insert them
as proof terms and the kernel never unfolds X against a projection-headed body. Skipped: iterStep, itOfF, c6StepOf, verdictOfF (their
X_fun bodies carry matchers and non-dependent lets of M0d_Fun that differ from a re-elaboration; they are handled by X_fun directly).
-/
import G2Num.M0d_FunF
import G2Num.M0d_App

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c




















































































theorem bvalsOf_appF (iv : IvData) : bvalsOfF iv = (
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
  ) := by rw [bvalsOf_funF]

theorem bvtOf_appF (iv : IvData) : bvtOfF iv = (
    ⟨ivecOfSI ((bvalsOfF iv).map (·[0]!)), ivecOfSI ((bvalsOfF iv).map (·[1]!)), ivecOfSI ((bvalsOfF iv).map (·[2]!)),
      ivecOfSI ((bvalsOfF iv).map (·[3]!))⟩
  ) := by rw [bvtOf_funF]











theorem u0bOf_appF (iv : IvData) : u0bOfF iv = (
    TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOfF iv))
  ) := by rw [u0bOf_funF]






theorem trelBOf_appF (iv : IvData) : trelBOfF iv = ((SI.pt (umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)) / SI.pt (u0bOfF iv)).hi) := by rw [trelBOf_funF]

theorem trelOf_appF (iv : IvData) (s : ItSt) : trelOfF iv s = (trelAOf iv s + trelBOfF iv) := by rw [trelOf_funF]



theorem dyOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : dyOfF iv s data = (
    (SI.pt (trelOfF iv s) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi
  ) := by rw [dyOf_funF]



theorem RdLrawOf_appF (iv : IvData) (s : ItSt) : RdLrawOfF iv s = (
    (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv s) +
      SI.pt (max (tcC iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (II + 2))) (tcC iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOfF iv)).hi
  ) := by rw [RdLrawOf_funF]

theorem RdYOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : RdYOfF iv s data = (
    ((SI.pt (RdLrawOfF iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOfF iv s)) /
      (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi
  ) := by rw [RdYOf_funF]

theorem eps0fOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : eps0fOfF iv s data = (eps0Of data + dyOfF iv s data) := by rw [eps0fOf_funF]

theorem veOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : veOfF iv s data = (SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data)) := by rw [veOf_funF]

theorem deneOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : deneOfF iv s data = ((veOfF iv s data * veOfF iv s data).lo) := by rw [deneOf_funF]



theorem geoOf_appF (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) : geoOfF iv s data i = (
    (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data) +
      SI.pt (thtr0Of iv)).hi
  ) := by rw [geoOf_funF]

theorem truncClassOk_appF (iv : IvData) (s : ItSt) (data : Array CData) : truncClassOkF iv s data = (
    decide (u0bOfF iv > 0) && decide (2 * (kap0Of iv data - trelOfF iv s) > SQ) && decide (kap0Of iv data > 0) &&
      decide ((veOfF iv s data).lo > 0) && decide (2 * deneOfF iv s data > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)
  ) := by rw [truncClassOk_funF]

theorem data1Of_appF (iv : IvData) (s : ItSt) (data : Array CData) : data1OfF iv s data = (
    data.map (fun d => { d with neps := min d.neps (geoOfF iv s data d.pos) })
  ) := by rw [data1Of_funF]



theorem nfzhOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : nfzhOfF iv s data = (
    umul (RdYOfF iv s data) (SQ + yv0Of iv data + dyOfF iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOfF iv s data)
  ) := by rw [nfzhOf_funF]

theorem tfzhOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : tfzhOfF iv s data = (
    min (nfzhOfF iv s data) (umul (umul (dyOfF iv s data) (RqOf iv)) (SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data))
  ) := by rw [tfzhOf_funF]

theorem yvfOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : yvfOfF iv s data = (SQ + geoOfF iv s data 0 + umul sq2C (thetaOf iv 0)) := by rw [yvfOf_funF]


theorem dAlOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : dAlOfF iv s data = (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data))) := by rw [dAlOf_funF]

theorem aloOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : aloOfF iv s data = (
    ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOfF iv s data))) / dAlOfF iv s data).lo
  ) := by rw [aloOf_funF]


theorem d1Of_appF (iv : IvData) (s : ItSt) (data : Array CData) : d1OfF iv s data = (
    umul (lhiOf iv 0) (dyOfF iv s data) + (SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi
  ) := by rw [d1Of_funF]

theorem dEOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : dEOfF iv s data = (umul (lhiOf iv 0) (dyOfF iv s data) + umul (2 * cQsOf iv) (yv0Of iv data)) := by rw [dEOf_funF]

theorem amOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : amOfF iv s data = (aloOfF iv s data - d1OfF iv s data) := by rw [amOf_funF]

theorem vertNormOk_appF (iv : IvData) (s : ItSt) (data : Array CData) : vertNormOkF iv s data = (
    decide ((dAlOfF iv s data).lo > 0) && decide (amOfF iv s data > 0) && decide (aloOfF iv s data > 0)
  ) := by rw [vertNormOk_funF]

theorem nfzvOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : nfzvOfF iv s data = (
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let eabs := umul (TqaOf iv) (yv0Of iv data)
    let Ai := SI.pt (aloOfF iv s data)
    let Mi := SI.pt (amOfF iv s data)
    let D1 := SI.pt (d1OfF iv s data)
    let DE := SI.pt (dEOfF iv s data)
    (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  ) := by rw [nfzvOf_funF]

theorem dvvOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : dvvOfF iv s data = (
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let Ai := SI.pt (aloOfF iv s data)
    let Mi := SI.pt (amOfF iv s data)
    let D1 := SI.pt (d1OfF iv s data)
    let DE := SI.pt (dEOfF iv s data)
    (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  ) := by rw [dvvOf_funF]

theorem edOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : edOfF iv s data = (
    (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOfF iv s data) /
      SI.pt (deneOfF iv s data)).hi
  ) := by rw [edOf_funF]

theorem edvOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : edvOfF iv s data = (
    (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOfF iv s data) /
      SI.pt (deneOfF iv s data)).hi
  ) := by rw [edvOf_funF]

theorem yhOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : yhOfF iv s data = (SQ + geoOfF iv s data (II + 1) + umul sq2C (thetaOf iv 0)) := by rw [yhOf_funF]

theorem yvOf_appF (iv : IvData) (s : ItSt) (data : Array CData) : yvOfF iv s data = (SQ + geoOfF iv s data II + umul sq2C (thetaOf iv 0)) := by rw [yvOf_funF]

theorem deepOf_appF (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) : deepOfF iv s data arep = (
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
  ) := by rw [deepOf_funF]

theorem dRyOf_appF (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : dRyOfF iv s data av amv = (
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av) *
      SI.pt (edvOfF iv s data)).hi
  ) := by rw [dRyOf_funF]

theorem etahOf_appF (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : etahOfF iv s data av amv = (
    umul (dRyOfF iv s data av amv) (SQ + yhOfF iv s data + edOfF iv s data) +
      (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av * SI.pt (edOfF iv s data)).hi
  ) := by rw [etahOf_funF]

theorem dataFOf_appF (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) : dataFOfF iv s data etav av amv = (
    let d1 := data1OfF iv s data
    d1.map (fun d =>
      let vert := d.typ ≥ 3
      let etad := if d.pos == II + 1 then (if vert then etav else etahOfF iv s data av amv) else 0
      let tfz := if vert then nfzvOfF iv s data else tfzhOfF iv s data
      let nfz := if vert then nfzvOfF iv s data else nfzhOfF iv s data
      { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
               dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geoOfF iv s data (II + 1) else d.neps) + dyOfF iv s data })
  ) := by rw [dataFOf_funF]











theorem devOf_appF (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) : devOfF iv s data0 data etav av amv i = (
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
  ) := by rw [devOf_funF]

theorem negcOf_appF (iv : IvData) (s : ItSt) (data0 : Array CData) : negcOfF iv s data0 = (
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
  ) := by rw [negcOf_funF]



end G2Num.M0d
