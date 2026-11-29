-- G2Num.CertMirror5cbF: N3F copy of G2Num.CertMirror5cb (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.CertMirror5cb), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.CertMirror5cb (definitions only; the cert_of_verdict skeleton for core 5c, part 2 of the mirror): stage 7 (the diagonal Taylor
models of r per row, sup |r|, the shifted boundary vector b~), stage 8 (the class iteration x_{i+1} = q_{i+1} S~ x_i with the four
kinds), stage 9 (the classes and their data), stage 10 (eps(0), u0(b), the label truncation of the class vectors, the geometric decay,
the vertical normalization, the deep vertical radius, the fuzz) — the core's text, as in part 1.
-/
import G2Num.CertMirror5c
import G2Num.CertMirror5cb

namespace G2Num.Cert5c

open G2Num.PilotF5c

/-! ### stage 7: the diagonal Taylor models of r, sup |r|, the shifted boundary vector -/







def bvalsOfF (iv : IvData) : Array (Array SI) := (Array.range (cfOf iv).nS).map (fun s =>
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

def bvtOfF (iv : IvData) : VT :=
  ⟨ivecOfSI ((bvalsOfF iv).map (·[0]!)), ivecOfSI ((bvalsOfF iv).map (·[1]!)), ivecOfSI ((bvalsOfF iv).map (·[2]!)),
    ivecOfSI ((bvalsOfF iv).map (·[3]!))⟩

/-! ### stage 8: the class iteration -/






/-- stages "rescaling polynomial" and "rescaling denominator": the iteration over i ∈ [0, II], then the last product -/
def itOfF (iv : IvData) : Option ItSt :=
  match qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) with
  | none => none
  | some q0 =>
    match (List.range' 0 (II + 1)).foldlM (iterStep iv)
        ((#[vsmul (ctxOf iv) q0 (bvtOfF iv)], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) with
    | none => none
    | some s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[II + 1]!).1)

/-! ### stage 9: the classes and their data -/





/-! ### stage 10: eps(0), u0(b), label truncation, geometric decay, vertical normalization, deep radius, fuzz -/

def u0bOfF (iv : IvData) : Int :=
  TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOfF iv))
def trelBOfF (iv : IvData) : Int := (SI.pt (umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)) / SI.pt (u0bOfF iv)).hi
def trelOfF (iv : IvData) (s : ItSt) : Int := trelAOf iv s + trelBOfF iv
def dyOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.pt (trelOfF iv s) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi
def RdLrawOfF (iv : IvData) (s : ItSt) : Int :=
  (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv s) +
    SI.pt (max (tcC iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (II + 2))) (tcC iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOfF iv)).hi
def RdYOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  ((SI.pt (RdLrawOfF iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOfF iv s)) /
    (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi
def eps0fOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := eps0Of data + dyOfF iv s data
def veOfF (iv : IvData) (s : ItSt) (data : Array CData) : SI := SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data)
def deneOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := (veOfF iv s data * veOfF iv s data).lo
def geoOfF (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data) +
    SI.pt (thtr0Of iv)).hi

/-- stages "u0(b) not positive", "truncation too large", "eps(0) too large for the geometric bound" -/
def truncClassOkF (iv : IvData) (s : ItSt) (data : Array CData) : Bool :=
  decide (u0bOfF iv > 0) && decide (2 * (kap0Of iv data - trelOfF iv s) > SQ) && decide (kap0Of iv data > 0) &&
    decide ((veOfF iv s data).lo > 0) && decide (2 * deneOfF iv s data > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)

/-- the class data with the geometric bound of eps -/
def data1OfF (iv : IvData) (s : ItSt) (data : Array CData) : Array CData :=
  data.map (fun d => { d with neps := min d.neps (geoOfF iv s data d.pos) })

def nfzhOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (RdYOfF iv s data) (SQ + yv0Of iv data + dyOfF iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOfF iv s data)
def tfzhOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  min (nfzhOfF iv s data) (umul (umul (dyOfF iv s data) (RqOf iv)) (SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data))
def yvfOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOfF iv s data 0 + umul sq2C (thetaOf iv 0)
def dAlOfF (iv : IvData) (s : ItSt) (data : Array CData) : SI := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data))
def aloOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOfF iv s data))) / dAlOfF iv s data).lo
def d1OfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (lhiOf iv 0) (dyOfF iv s data) + (SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi
def dEOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := umul (lhiOf iv 0) (dyOfF iv s data) + umul (2 * cQsOf iv) (yv0Of iv data)
def amOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := aloOfF iv s data - d1OfF iv s data

/-- stage "vertical normalization" -/
def vertNormOkF (iv : IvData) (s : ItSt) (data : Array CData) : Bool :=
  decide ((dAlOfF iv s data).lo > 0) && decide (amOfF iv s data > 0) && decide (aloOfF iv s data > 0)

def nfzvOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  let L1n := umul (lhiOf iv 0) (yv0Of iv data)
  let LEn := umul (lhiOf iv 0) (yv0Of iv data)
  let eabs := umul (TqaOf iv) (yv0Of iv data)
  let Ai := SI.pt (aloOfF iv s data)
  let Mi := SI.pt (amOfF iv s data)
  let D1 := SI.pt (d1OfF iv s data)
  let DE := SI.pt (dEOfF iv s data)
  (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
    + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
def dvvOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int × Int :=
  let L1n := umul (lhiOf iv 0) (yv0Of iv data)
  let LEn := umul (lhiOf iv 0) (yv0Of iv data)
  let Ai := SI.pt (aloOfF iv s data)
  let Mi := SI.pt (amOfF iv s data)
  let D1 := SI.pt (d1OfF iv s data)
  let DE := SI.pt (dEOfF iv s data)
  (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
def edOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOfF iv s data) /
    SI.pt (deneOfF iv s data)).hi
def edvOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOfF iv s data) /
    SI.pt (deneOfF iv s data)).hi
def yhOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOfF iv s data (II + 1) + umul sq2C (thetaOf iv 0)
def yvOfF (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOfF iv s data II + umul sq2C (thetaOf iv 0)

/-- one deep vertical class (stage "deep vertical radius"): (a, am', the eta term) -/
def deepOfF (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) : Option (Int × Int × Int) :=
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

/-- the deep loop: (etav, av, amv) over the classes with a representative -/
def deepFoldOfF (iv : IvData) (s : ItSt) (data : Array CData) : Option (Int × Int × Int) :=
  data.toList.foldlM (fun (acc : Int × Int × Int) d =>
    match d.arep with
    | none => some acc
    | some arep =>
      match deepOfF iv s data arep with
      | none => none
      | some (a, am', eta) => some (max acc.1 eta, min acc.2.1 a, min acc.2.2 am')) (0, SI.BIG, SI.BIG)

def dRyOfF (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : Int :=
  (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av) *
    SI.pt (edvOfF iv s data)).hi
def etahOfF (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : Int :=
  umul (dRyOfF iv s data av amv) (SQ + yhOfF iv s data + edOfF iv s data) +
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av * SI.pt (edOfF iv s data)).hi

/-- the final class data (truncation and deep fuzz) -/
def dataFOfF (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) : Array CData :=
  let d1 := data1OfF iv s data
  d1.map (fun d =>
    let vert := d.typ ≥ 3
    let etad := if d.pos == II + 1 then (if vert then etav else etahOfF iv s data av amv) else 0
    let tfz := if vert then nfzvOfF iv s data else tfzhOfF iv s data
    let nfz := if vert then nfzvOfF iv s data else nfzhOfF iv s data
    { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
             dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geoOfF iv s data (II + 1) else d.neps) + dyOfF iv s data })

end G2Num.Cert5c
