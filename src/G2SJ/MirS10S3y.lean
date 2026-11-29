/- generated from G2SJ3.MirS10S 0715ce16 -/
/-
G2SJ3.MirS10S (small-J S10 port, definitions and bridges): the stage-10 objects of the small-J core under the core-5c
mirror names that my N = 3 S10 proofs read (scripted from G2Num.CertMirror5cb, the stage-10 part, over the stage
records: tcOf, (s5Of iv).cQ2, iv.II; the trel of stage 10 depends on the class data through eps0, so trelOf, RdLrawOf and what is
built on them take data), with the small-J formulas of classTruncS where the core differs (no Combes-Thomas terms:
d1 = lhi0 dy + (epsVs + cQs) yv0, dE = lhi0 dy + (dTXs + 2 cQs) yv0, Tq + dTXs, L1n = (lhi0 + epsVs) yv0, LEn = (lhi0 + dTXs) yv0).
The names dyOf, edOf, deepFoldOf, dataFOf, devOf of the small-J world (G2SJ.MirW4H, Spec4h) are the records; the formulas here are
dyF, edF, deepFoldF, dataFF, devF, and the bridges show each record field (s10Of = classTruncS) equal to its formula (rfl).
-/
import G2SJ.S8TrelS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory

/-! ### record getters -/

def rmaxOf (iv : IvData) : Int := (s7Of iv).rmax
/-- (an abbreviation, so that the kernel unfolds it before it reduces the record projection) -/
abbrev thqOf (iv : IvData) : Int := (s6Of iv).thq
def vlnOf (iv : IvData) (l : ℕ) : VT := (s6Of iv).vln[l]!
def rloOf (iv : IvData) (k : ℕ) : Int := (s5Of iv).rlo[k]!
def dTXsOf (iv : IvData) : Int := (s5Of iv).dTXs

/-! ### stage 10 (formulas) -/

def kap0Of (iv : IvData) (data : Array CData) : Int := (SI.one - SI.pt (thTrOf iv 0) * (SI.one + SI.pt (eps0Of data))).lo
def yv0Of (iv : IvData) (data : Array CData) : Int := ((SI.one + SI.pt (eps0Of data)) / SI.pt (kap0Of iv data)).hi
def dyF (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.pt (trelOf iv s data) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s data))).hi
def rQmOf (iv : IvData) : Int := max (rmaxOf iv) (tcOf iv).rQ
def rTfOf (iv : IvData) : Int := (SI.pt (rQmOf iv) * (SI.one + (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv 0))).hi
def RdLrawOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv data) +
    SI.pt (max (tcOf iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))) (tcOf iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOf iv)).hi
def RdYOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  ((SI.pt (RdLrawOf iv s data) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOf iv s data)) /
    (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s data))).hi
def eps0fOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := eps0Of data + dyF iv s data
def veOf (iv : IvData) (s : ItSt) (data : Array CData) : SI := SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data)
def r21POf (iv : IvData) (k : ℕ) : Int := (Array.range k).foldl (fun a _ => umul a (r21Of iv)) SQ
def thtr0Of (iv : IvData) : Int := (SI.pt (thTrOf iv 0) / (SI.one - SI.pt (thTrOf iv 0))).hi
def geoOf (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOf iv s data) / SI.pt ((s10Of iv s data).dene) +
    SI.pt (thtr0Of iv)).hi

/-- stages "u0(b) not positive", "truncation too large", "eps(0) too large for the geometric bound" -/
def truncClassOk (iv : IvData) (s : ItSt) (data : Array CData) : Bool :=
  decide (u0bOf iv > 0) && decide (2 * (kap0Of iv data - trelOf iv s data) > SQ) && decide (kap0Of iv data > 0) &&
    decide ((veOf iv s data).lo > 0) && decide (2 * (s10Of iv s data).dene > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)

/-- the class data with the geometric bound of eps -/
def data1Of (iv : IvData) (s : ItSt) (data : Array CData) : Array CData :=
  data.map (fun d => { d with neps := min d.neps (geoOf iv s data d.pos) })

def RqOf (iv : IvData) : Int :=
  (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
    max a (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[tau]! (vlnOf iv l)) + umul (umul (rmaxOf iv) sq2C) (thetaOf iv l) +
      (SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv l)).hi)) a) 0
def nfzhOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (RdYOf iv s data) (SQ + yv0Of iv data + dyF iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyF iv s data)
def tfzhOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  min (nfzhOf iv s data) (umul (umul (dyF iv s data) (RqOf iv)) (SQ + geoOf iv s data 0 + dyF iv s data + yv0Of iv data))
def yvfOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOf iv s data 0 + umul sq2C (thetaOf iv 0)
def afrOf (iv : IvData) (s : ItSt) : Int :=
  (Array.range (iv.II + 1)).foldl (fun a j => min a (TM.lower (ctxOf iv) s.2.2.1[j + 1]!)) SI.BIG
def dAlOf (iv : IvData) (s : ItSt) (data : Array CData) : SI := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data))
def TqaOf (iv : IvData) : Int :=
  (List.range' 0 4).foldl (fun a l =>
    let res := (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv l)).1
    (List.range' 0 2).foldl (fun a q =>
      max a (vnorm (ctxOf iv) res[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv + dTXsOf iv)) a) 0
def d1Of (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (lhiOf iv 0) (dyF iv s data) + umul (epsVsOf iv + cQsOf iv) (yv0Of iv data)
def dEOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (lhiOf iv 0) (dyF iv s data) + umul (dTXsOf iv + 2 * cQsOf iv) (yv0Of iv data)
def amOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := (s10Of iv s data).alo - d1Of iv s data

/-- stage "vertical normalization" -/
def vertNormOk (iv : IvData) (s : ItSt) (data : Array CData) : Bool :=
  decide ((dAlOf iv s data).lo > 0) && decide (amOf iv s data > 0) && decide ((s10Of iv s data).alo > 0)

def nfzvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  let L1n := umul (lhiOf iv 0 + epsVsOf iv) (yv0Of iv data)
  let LEn := umul (lhiOf iv 0 + dTXsOf iv) (yv0Of iv data)
  let eabs := umul (TqaOf iv) (yv0Of iv data)
  let Ai := SI.pt ((s10Of iv s data).alo)
  let Mi := SI.pt (amOf iv s data)
  let D1 := SI.pt (d1Of iv s data)
  let DE := SI.pt (dEOf iv s data)
  (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
    + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
def dvvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int × Int :=
  let L1n := umul (lhiOf iv 0 + epsVsOf iv) (yv0Of iv data)
  let LEn := umul (lhiOf iv 0 + dTXsOf iv) (yv0Of iv data)
  let Ai := SI.pt ((s10Of iv s data).alo)
  let Mi := SI.pt (amOf iv s data)
  let D1 := SI.pt (d1Of iv s data)
  let DE := SI.pt (dEOf iv s data)
  (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
def yhOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOf iv s data (iv.II + 1) + umul sq2C (thetaOf iv 0)
def yvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOf iv s data iv.II + umul sq2C (thetaOf iv 0)

/-- one deep vertical class (stage "deep vertical radius"): (a, am', the eta term) -/
def deepOf (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) : Option (Int × Int × Int) :=
  let Sn := lhiOf iv 0
  let yv := yvOf iv s data
  let edv := (s10Of iv s data).edv
  let dAa := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) yv)
  if !(dAa.lo > 0) then none else
  let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) Sn) yv)) / dAa).lo - umul Sn (dyF iv s data)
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
def deepFoldF (iv : IvData) (s : ItSt) (data : Array CData) : Option (Int × Int × Int) :=
  data.toList.foldlM (fun (acc : Int × Int × Int) d =>
    match d.arep with
    | none => some acc
    | some arep =>
      match deepOf iv s data arep with
      | none => none
      | some (a, am', eta) => some (max acc.1 eta, min acc.2.1 a, min acc.2.2 am')) (0, SI.BIG, SI.BIG)

def dRyOf (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : Int :=
  (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av) *
    SI.pt ((s10Of iv s data).edv)).hi
def etahOf (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : Int :=
  umul (dRyOf iv s data av amv) (SQ + yhOf iv s data + (s10Of iv s data).ed) +
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av * SI.pt ((s10Of iv s data).ed)).hi

/-- the final class data (truncation and deep fuzz) -/
def dataFF (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) : Array CData :=
  let d1 := data1Of iv s data
  d1.map (fun d =>
    let vert := d.typ ≥ 3
    let etad := if d.pos == iv.II + 1 then (if vert then etav else etahOf iv s data av amv) else 0
    let tfz := if vert then nfzvOf iv s data else tfzhOf iv s data
    let nfz := if vert then nfzvOf iv s data else nfzhOf iv s data
    { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
             dB := d.du + nfz + etad, neps := (if d.pos == iv.II + 1 then geoOf iv s data (iv.II + 1) else d.neps) + dyF iv s data })


/-- the deviation radii of a class (devS's text, formulas) -/
def devF (iv : IvData) (s : ItSt) (data0 data : Array CData) (_etav av amv : Int) (i : ℕ) : Int × Int :=
  let d := data[i]!
  let vert := d.typ ≥ 3
  let Sn := lhiOf iv 0
  let base := if vert then dvvOf iv s data0 else (dyF iv s data0, RdYOf iv s data0)
  let fac := ((SI.one + SI.pt Sn * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv * SI.pt ((s10Of iv s data0).edv)).hi
  let ab := if d.pos == iv.II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul Sn fac) else (base.1 + (s10Of iv s data0).ed, base.2 + dRyOf iv s data0 av amv))
    else base
  (umul ab.1 (vnorm (ctxOf iv) d.L1), umul ab.2 (vnorm (ctxOf iv) d.L1))

/-! ### stage 10 at symbolic arguments (each field through the fields it is built on) -/

section CT
variable {r : R0} {tc : TC} {s5 : R5} {a : R6} {b : R7} {s : ItSt} {data0 : Array CData} {t : R10}

theorem ct_kap0 (ht : t = classTruncS r tc s5 a b s data0) :
    t.kap0 = (SI.one - SI.pt a.thTr[0]! * (SI.one + SI.pt t.eps0)).lo := by subst ht; unfold classTruncS; rfl
theorem ct_rTf (ht : t = classTruncS r tc s5 a b s data0) :
    t.rTf = (SI.pt (max b.rmax tc.rQ) * (SI.one + (SI.pt s5.cQs + SI.pt s5.taus) / SI.pt s5.llo[0]!)).hi := by
  subst ht; unfold classTruncS; rfl
theorem ct_RdY (ht : t = classTruncS r tc s5 a b s data0) :
    t.RdY = ((SI.pt (SI.pt t.rTf * SI.pt (IR.s3_rhoC s5) * SI.pt (SI.smulN ((r.II + 2 : ℕ) : Int)
        (SI.pt (IR.s3_powC (IR.s3_rhoC s5) (r.II + 2 - 1))) * (SI.pt s5.epsVs + SI.pt s5.cQs) / SI.pt s5.llo[0]! *
          (SI.one + SI.pt t.eps0)).hi +
      SI.pt (max tc.RQb (umul (umul t.rTf (IR.s3_powC (IR.s3_rhoC s5) (r.II + 2))) tc.Qb)) *
        SI.pt (expPt (cdQ (SI.mag r.kb * r.hq))).hi / SI.pt t.u0b).hi + SI.pt b.rmax * SI.pt t.yv0 * SI.pt t.trel) /
      (SI.pt t.kap0 - SI.pt t.trel)).hi := by subst ht; unfold classTruncS; rfl
theorem ct_ve (ht : t = classTruncS r tc s5 a b s data0) : t.ve = SI.one - SI.pt a.theta[0]! - SI.pt t.eps0f := by
  subst ht; unfold classTruncS; rfl
theorem ct_dene (ht : t = classTruncS r tc s5 a b s data0) : t.dene = (t.ve * t.ve).lo := by subst ht; unfold classTruncS; rfl
theorem ct_thtr0 (ht : t = classTruncS r tc s5 a b s data0) :
    t.thtr0 = (SI.pt a.thTr[0]! / (SI.one - SI.pt a.thTr[0]!)).hi := by subst ht; unfold classTruncS; rfl
theorem ct_rq (ht : t = classTruncS r tc s5 a b s data0) :
    t.rq = (List.range' 0 4).foldl (fun x l => (List.range' 0 3).foldl (fun x tau =>
      max x (vnorm r.c (vdm r.c b.rt[tau]! a.vln[l]!) + umul (umul b.rmax sq2C) a.theta[l]! +
        (SI.pt (max b.rmax tc.rQ) * (SI.pt s5.cQs + SI.pt s5.taus) / SI.pt s5.llo[l]!).hi)) x) 0 := by
  subst ht; unfold classTruncS; rfl
theorem ct_tq (ht : t = classTruncS r tc s5 a b s data0) :
    t.tq = (List.range' 0 4).foldl (fun x l =>
      (List.range' 0 2).foldl (fun x q =>
        max x (vnorm r.c ((vtmv r.c r.PT r.BL #[Kind.TX, Kind.TY] a.vln[l]!).1)[q]! +
          umul (umul s5.lhi[0]! sq2C) a.theta[l]! + 2 * s5.cQs + s5.dTXs)) x) 0 := by
  subst ht; unfold classTruncS; rfl
theorem ct_nfzh (ht : t = classTruncS r tc s5 a b s data0) :
    t.nfzh = umul t.RdY (SQ + t.yv0 + t.dy) + umul (umul t.rq t.yv0) t.dy := by subst ht; unfold classTruncS; rfl
theorem ct_tfzh (ht : t = classTruncS r tc s5 a b s data0) :
    t.tfzh = min t.nfzh (umul (umul t.dy t.rq) (SQ + geoG a t.eps0f t.dene t.thtr0 0 + t.dy + t.yv0)) := by
  subst ht; unfold classTruncS; rfl
theorem ct_dAl (ht : t = classTruncS r tc s5 a b s data0) :
    t.dAl = SI.one + SI.pt (umul (umul sq2C a.theta[0]!) (SQ + geoG a t.eps0f t.dene t.thtr0 0 + umul sq2C a.theta[0]!)) := by
  subst ht; unfold classTruncS; rfl
theorem ct_alo (ht : t = classTruncS r tc s5 a b s data0) :
    t.alo = ((SI.pt ((Array.range (r.II + 1)).foldl (fun x j => min x (TM.lower r.c s.2.2.1[j + 1]!)) SI.BIG) -
      SI.pt (umul (umul (umul sq2C a.theta[0]!) s5.lhi[0]!) (SQ + geoG a t.eps0f t.dene t.thtr0 0 + umul sq2C a.theta[0]!))) /
        t.dAl).lo := by subst ht; unfold classTruncS; rfl
theorem ct_am (ht : t = classTruncS r tc s5 a b s data0) :
    t.am = t.alo - (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) := by subst ht; unfold classTruncS; rfl
theorem ct_nfzv (ht : t = classTruncS r tc s5 a b s data0) :
    t.nfzv = (SI.pt (umul s5.lhi[0]! t.dy + umul (s5.dTXs + 2 * s5.cQs) t.yv0) / SI.pt t.am +
      SI.pt (umul (s5.lhi[0]! + s5.dTXs) t.yv0) * SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) /
        SI.pt t.alo / SI.pt t.am +
      SI.pt (umul s5.lhi[0]! t.dy + umul (s5.dTXs + 2 * s5.cQs) t.yv0) * (SI.pt (umul (s5.lhi[0]! + s5.epsVs) t.yv0) +
        SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0)) / SI.pt t.am / SI.pt t.am +
      SI.pt (umul t.tq t.yv0) * SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) / SI.pt t.am / SI.pt t.am +
      SI.pt (umul t.tq t.yv0) * SI.pt (umul (s5.lhi[0]! + s5.epsVs) t.yv0) *
        SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) *
        (SI.smulN 2 (SI.pt t.alo) + SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0)) /
        SI.pt t.alo / SI.pt t.alo / SI.pt t.am / SI.pt t.am).hi := by subst ht; unfold classTruncS; rfl
theorem ct_dvv (ht : t = classTruncS r tc s5 a b s data0) :
    t.dvv = (((SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) +
        SI.pt (umul (s5.lhi[0]! + s5.epsVs) t.yv0) * SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) /
          SI.pt t.alo) / SI.pt t.am).hi,
      ((SI.pt (umul s5.lhi[0]! t.dy + umul (s5.dTXs + 2 * s5.cQs) t.yv0) +
        SI.pt (umul (s5.lhi[0]! + s5.dTXs) t.yv0) * SI.pt (umul s5.lhi[0]! t.dy + umul (s5.epsVs + s5.cQs) t.yv0) /
          SI.pt t.alo) / SI.pt t.am).hi) := by subst ht; unfold classTruncS; rfl
theorem ct_edv (ht : t = classTruncS r tc s5 a b s data0) :
    t.edv = (SI.smulN 2 (SI.one + SI.pt t.eps0f) * SI.pt (r21PS a r.II + r21PS a (r.II + 1)) * SI.pt t.eps0f /
      SI.pt t.dene).hi := by subst ht; unfold classTruncS; rfl
theorem ct_yh (ht : t = classTruncS r tc s5 a b s data0) :
    t.yh = SQ + geoG a t.eps0f t.dene t.thtr0 (r.II + 1) + umul sq2C a.theta[0]! := by subst ht; unfold classTruncS; rfl
theorem ct_yv (ht : t = classTruncS r tc s5 a b s data0) :
    t.yv = SQ + geoG a t.eps0f t.dene t.thtr0 r.II + umul sq2C a.theta[0]! := by subst ht; unfold classTruncS; rfl

end CT

/-! ### the records are the formulas -/

theorem s10_def (iv : IvData) (s : ItSt) (d : Array CData) :
    s10Of iv s d = classTruncS (s0Of iv) (tcOf iv) (s5Of iv) (s6Of iv) (s7Of iv) s d := rfl

theorem kap0_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).kap0 = kap0Of iv d := by
  rw [ct_kap0 (s10_def iv s d), s3_eps0_eq]; rfl
theorem yv0_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).yv0 = yv0Of iv d := by
  rw [(IR.s3_ct_fields (s10_def iv s d)).2.1, s3_eps0_eq, kap0_eq]; rfl
theorem dy_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).dy = dyF iv s d := by
  rw [(IR.s3_ct_fields (s10_def iv s d)).2.2.1, trel_eq, yv0_eq, kap0_eq]; rfl
theorem eps0f_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).eps0f = eps0fOf iv s d := by
  rw [(IR.s3_ct_fields (s10_def iv s d)).2.2.2.1, s3_eps0_eq, dy_eq]; rfl
theorem rTf_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).rTf = rTfOf iv := by
  rw [ct_rTf (s10_def iv s d)]; rfl
theorem RdY_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).RdY = RdYOf iv s d := by
  rw [ct_RdY (s10_def iv s d), rTf_eq, s3_eps0_eq, s3_u0b_eq, yv0_eq, trel_eq, kap0_eq]; rfl
theorem ve_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).ve = veOf iv s d := by
  rw [ct_ve (s10_def iv s d), eps0f_eq]; rfl
theorem thtr0_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).thtr0 = thtr0Of iv := by
  rw [ct_thtr0 (s10_def iv s d)]; rfl
theorem rq_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).rq = RqOf iv := by
  rw [ct_rq (s10_def iv s d)]; rfl
theorem tq_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).tq = TqaOf iv := by
  rw [ct_tq (s10_def iv s d)]; rfl
theorem nfzh_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).nfzh = nfzhOf iv s d := by
  rw [ct_nfzh (s10_def iv s d), RdY_eq, yv0_eq, dy_eq, rq_eq]; rfl
theorem geo_eq (iv : IvData) (s : ItSt) (d : Array CData) :
    geoG (s6Of iv) (s10Of iv s d).eps0f (s10Of iv s d).dene (s10Of iv s d).thtr0 = geoOf iv s d := by
  rw [eps0f_eq, thtr0_eq]; rfl
theorem tfzh_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).tfzh = tfzhOf iv s d := by
  rw [ct_tfzh (s10_def iv s d), geo_eq, nfzh_eq, dy_eq, rq_eq, yv0_eq]; rfl
theorem dAl_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).dAl = dAlOf iv s d := by
  rw [ct_dAl (s10_def iv s d), geo_eq]; rfl
theorem dene_def (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).dene = (veOf iv s d * veOf iv s d).lo :=
  (ct_dene (s10_def iv s d)).trans (congrArg (fun x : SI => (x * x).lo) (ve_eq iv s d))
theorem alo_def (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).alo =
    ((SI.pt ((Array.range ((s0Of iv).II + 1)).foldl (fun x j => min x (TM.lower (s0Of iv).c s.2.2.1[j + 1]!)) SI.BIG) -
      SI.pt (umul (umul (umul sq2C (s6Of iv).theta[0]!) (s5Of iv).lhi[0]!) (SQ + geoOf iv s d 0 + umul sq2C (s6Of iv).theta[0]!))) /
        dAlOf iv s d).lo :=
  (ct_alo (s10_def iv s d)).trans (congrArg₂ (fun (g : ℕ → Int) (D : SI) =>
    ((SI.pt ((Array.range ((s0Of iv).II + 1)).foldl (fun x j => min x (TM.lower (s0Of iv).c s.2.2.1[j + 1]!)) SI.BIG) -
      SI.pt (umul (umul (umul sq2C (s6Of iv).theta[0]!) (s5Of iv).lhi[0]!) (SQ + g 0 + umul sq2C (s6Of iv).theta[0]!))) / D).lo)
    (geo_eq iv s d) (dAl_eq iv s d))
theorem ed_def (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).ed =
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s d)) * SI.pt (r21PS (s6Of iv) ((s0Of iv).II + 1) + r21PS (s6Of iv) ((s0Of iv).II + 2)) *
      SI.pt (eps0fOf iv s d) / SI.pt (s10Of iv s d).dene).hi :=
  (IR.s3_ct_fields (s10_def iv s d)).2.2.2.2.1.trans (congrArg (fun e : Int =>
    (SI.smulN 2 (SI.one + SI.pt e) * SI.pt (r21PS (s6Of iv) ((s0Of iv).II + 1) + r21PS (s6Of iv) ((s0Of iv).II + 2)) *
      SI.pt e / SI.pt (s10Of iv s d).dene).hi) (eps0f_eq iv s d))
theorem edv_def (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).edv =
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s d)) * SI.pt (r21PS (s6Of iv) (s0Of iv).II + r21PS (s6Of iv) ((s0Of iv).II + 1)) *
      SI.pt (eps0fOf iv s d) / SI.pt (s10Of iv s d).dene).hi :=
  (ct_edv (s10_def iv s d)).trans (congrArg (fun e : Int =>
    (SI.smulN 2 (SI.one + SI.pt e) * SI.pt (r21PS (s6Of iv) (s0Of iv).II + r21PS (s6Of iv) ((s0Of iv).II + 1)) *
      SI.pt e / SI.pt (s10Of iv s d).dene).hi) (eps0f_eq iv s d))
theorem am_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).am = amOf iv s d := by
  rw [ct_am (s10_def iv s d), dy_eq, yv0_eq]; rfl
theorem nfzv_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).nfzv = nfzvOf iv s d := by
  rw [ct_nfzv (s10_def iv s d), dy_eq, yv0_eq, am_eq, tq_eq]; rfl
theorem dvv_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).dvv = dvvOf iv s d := by
  rw [ct_dvv (s10_def iv s d), dy_eq, yv0_eq, am_eq]; rfl
theorem yh_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).yh = yhOf iv s d := by
  rw [ct_yh (s10_def iv s d), geo_eq]; rfl
theorem yv_eq (iv : IvData) (s : ItSt) (d : Array CData) : (s10Of iv s d).yv = yvOf iv s d := by
  rw [ct_yv (s10_def iv s d), geo_eq]; rfl

end G2Num.CertSJ3Y.S10
