-- G2Num.CertMirrorS3yb: generated from G2Num.CertMirrorS3cb (sha256 a45468e3), namespace G2Num.CertS3c -> G2Num.CertS3y, import CertMirrorS3c -> CertMirrorS3y, and the model-3 bIt fix (the authors form, as in the authors Stage3y via gen_sj3y_v1): part 2 (stages 7-10) of the small-J N = 3 mirror over the fixed core.
/-
G2Num.CertMirrorS3cb (definitions only; generated from G2Num.CertMirror5cb): the staged mirror of
the small-J core c, part 2: stages 7-10, as the 5c mirror with iv.II = iv.II, rho with eps_v, the op-form trelA (from eps(0), no
Combes-Thomas boundary terms bx), Tqa with dTX, d1 and dE with eps_v and dTX, the class norms L1n, LEn with eps_v and dTX.
-/
import G2Num.CertMirrorS3y

namespace G2Num.CertS3y

open G2Num.PilotS3c

/-! ### stage 7: the diagonal Taylor models of r, sup |r|, the shifted boundary vector -/

def mkDTOf (iv : IvData) (lab : Array Nat) : DTM :=
  let B0 := B0Of iv
  let BI := BIOf iv
  let c := ctxOf iv
  let hq := G2Num.L5S3.hQs3 iv
  let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
  let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
  let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
  let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
  let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
  ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩

def rtOf (iv : IvData) : Array DTM := #[mkDTOf iv (stOf iv).t, mkDTOf iv (stOf iv).h, mkDTOf iv (stOf iv).b]

def rmaxOf (iv : IvData) : Int :=
  let H : SI := SI.pt (G2Num.L5S3.hQs3 iv)
  (Array.range ((cfOf iv).LL + 1)).foldl (fun a l =>
    max a (SI.magI (B0Of iv).r[l]! + H * (SI.magI (B0Of iv).r1[l]! + H * (SI.magI (B0Of iv).r2[l]! + H * SI.magI (BIOf iv).r3[l]!))).hi) 0

def swlOf (iv : IvData) : Array SI := (Array.range ((cfOf iv).LL + 1)).map (fun l => SI.sqrt (B0Of iv).W[l]!)

def gSOf (iv : IvData) (x y z : Nat) : SI :=
  if iv.model == 3 then (let g := G2Num.SixJ.gFacP (G2Num.SixJ.factTable (3 * (cfOf iv).LL + 2)) Q x y z; ⟨g.1, g.2⟩) else SI.one

def rbmOf (iv : IvData) (x : Array SI) (s : Nat) : SI :=
  (SI.smulN 3 x[(stOf iv).t[s]!]! + x[(stOf iv).h[s]!]! + SI.smulN 3 x[(stOf iv).b[s]!]!).divN 2

def bvalsOf (iv : IvData) : Array (Array SI) := (Array.range (cfOf iv).nS).map (fun s =>
  let st := stOf iv
  let B0 := B0Of iv
  let BI := BIOf iv
  let hq := G2Num.L5S3.hQs3 iv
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

def bvtOf (iv : IvData) : VT :=
  ⟨ivecOfSI ((bvalsOf iv).map (·[0]!)), ivecOfSI ((bvalsOf iv).map (·[1]!)), ivecOfSI ((bvalsOf iv).map (·[2]!)),
    ivecOfSI ((bvalsOf iv).map (·[3]!))⟩

/-! ### stage 8: the class iteration -/

def sq0Of (iv : IvData) : TM := TM.sqrt (ctxOf iv) (frDen iv 0)
def phi0Of (iv : IvData) : VT := vsmul (ctxOf iv) (nrm2Of iv 0) (VFOf iv)[0]!

def qpolyC (c : Ctx) (nn : TM) : Option TM :=
  if !(TM.rangeNZ c nn) then none else
  let iv' := TM.inv c nn
  let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
  if TM.lower c q > 0 then some q else none

def kinds4 : Array Kind := #[.S, .TX, .TY, .TXY]

/-- the iteration state (xs, qst, nst, MV) -/
abbrev ItSt := Array VT × Array TM × Array TM × Array (Array VT)

def iterStep (iv : IvData) (s : ItSt) (i : ℕ) : Option ItSt :=
  let c := ctxOf iv
  let res := (vtmv c (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1
  let y := res[0]!
  let pd := vdot c (phi0Of iv) y
  match qpolyC c pd with
  | none => none
  | some qj =>
    if !(TM.rangeNZ c (vdot c (phi0Of iv) s.1[i]!)) then none else
    some (s.1.push (vsmul c qj y), s.2.1.push qj, s.2.2.1.push (TM.mul c pd (TM.inv c (vdot c (phi0Of iv) s.1[i]!))),
      s.2.2.2.push res)

/-- stages "rescaling polynomial" and "rescaling denominator": the iteration over i ∈ [0, iv.II], then the last product -/
def itOf (iv : IvData) : Option ItSt :=
  match qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) with
  | none => none
  | some q0 =>
    match (List.range' 0 (iv.II + 1)).foldlM (iterStep iv)
        ((#[vsmul (ctxOf iv) q0 (bvtOf iv)], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) with
    | none => none
    | some s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[iv.II + 1]!).1)

/-! ### stage 9: the classes and their data -/

def clsOf (iv : IvData) (s : ItSt) : Array (Nat × Nat × VT × VT) :=
  ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (iv.II + 2)).map (fun i =>
      (tau, i, s.1[i]!, vdm (ctxOf iv) (rtOf iv)[tau]! s.1[i]!))) ++
    [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (iv.II + 1)).map (fun j =>
      (vk.1, j, s.1[j]!, vsmul (ctxOf iv) s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray

def sq2C : Int := (SI.sqrt (2 : SI)).hi
def thqOf (iv : IvData) : Int :=
  (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => a + umul (thetaOf iv k) (thetaOf iv k)) 0)) / s1efOf iv).hi
def thBOf (iv : IvData) : Int := thBDKOf iv + thBtrOf iv
def efBOf (iv : IvData) : Int := (SI.pt (efOf iv) * (SI.one + SI.pt (efOf iv)) / (SI.one - SI.pt (efOf iv))).hi

/-- the data of one class (stages "class …: U range" and "class …: vacuum rotation too large") -/
def classDataOf (iv : IvData) (s : ItSt) (cl : Nat × Nat × VT × VT) : Option CData :=
  let c := ctxOf iv
  let VF := VFOf iv
  let (typ, pos, L1, LE) := cl
  let U := vdot c VF[0]! L1
  if !(TM.rangeNZ c U) then none else
  let Ui := TM.inv c U
  let E1 := vdot c VF[0]! LE
  let ce := TM.mul c E1 Ui
  let iu0 := TM.mul c (sq0Of iv) Ui
  let ut := vsmul c iu0 (LE.sub (vsmul c ce L1))
  let cl := (Array.range 4).map (fun l => TM.mul c (vdot c VF[l]! ut) (nrm2Of iv l))
  let alf := #[cl[1]!, cl[2]!, cl[3]!]
  let eps := (vsmul c iu0 L1).sub (vsmul c (nrm2Of iv 0) VF[0]!)
  let proj := (Array.range 4).foldl (fun p l => p.sub (vsmul c (TM.mul c cl[l]! (nrm2Of iv l)) VF[l]!)) ut
  let nutf := vnorm c ut
  let nepsf := vnorm c eps
  let q5f := vnorm c proj
  let nL1 := vnorm c L1
  let nLE := vnorm c LE
  let uUn := TM.lower c (TM.mul c U (nrm2Of iv 0))
  let EN := TM.mul c E1 (nrm2Of iv 0)
  let eU : Int := ((max (TM.lower c EN).natAbs (TM.upper c EN).natAbs : Nat) : Int)
  let dU := umul (umul sq2C (thetaOf iv 0)) nL1
  let dE := umul (umul sq2C (thetaOf iv 0)) nLE
  if !(uUn > dU && dU ≥ 0) then none else
  let u := SI.pt uUn
  let dUi := SI.pt dU
  let w := u - dUi
  let dinv := (dUi / u / w).hi
  let dq := (SI.pt dE / w / w + SI.pt eU * dUi * (SI.smulN 2 u + dUi) / u / u / w / w).hi
  let du := umul nLE dinv + umul nL1 dq
  let rot := (Array.range 3).map (fun l => umul (umul sq2C (thetaOf iv (l + 1))) (nutf + du) + du)
  let al := (Array.range 3).map (fun l => TM.addball alf[l]! rot[l]!)
  let neps := nepsf + umul nL1 dinv + umul sq2C (thetaOf iv 0)
  let arep := if typ ≥ 3 && pos == iv.II + 1 then some (TM.lower c s.2.2.1[pos]!) else none
  some ⟨typ, pos, al, alf, nutf + du, neps, q5f + umul (thqOf iv) nutf + du, nutf, du, 0, arep, L1, LE⟩

def data0Of (iv : IvData) (s : ItSt) : Option (Array CData) := (clsOf iv s).mapM (classDataOf iv s)

/-! ### stage 10: eps(0), u0(b), label truncation, geometric decay, vertical normalization, deep radius, fuzz -/

def eps0Of (data : Array CData) : Int := data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0
def u0bOf (iv : IvData) : Int :=
  TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOf iv))
def rhoOf (iv : IvData) : Int :=
  (SI.one + (SI.pt (epsVsOf iv) + cQ2Of iv / (SI.pt (lloOf iv 0) - SI.pt (tausOf iv))) / SI.pt (lloOf iv 0)).hi
def rhoPowOf (iv : IvData) (k : ℕ) : Int := (Array.range k).foldl (fun a _ => umul a (rhoOf iv)) SQ
def trelAOf (iv : IvData) (data : Array CData) : Int :=
  (SI.smulN ((iv.II + 2 : Nat) : Int) (SI.pt (rhoPowOf iv (iv.II + 2 - 1))) * (SI.pt (epsVsOf iv) + SI.pt (cQsOf iv)) / SI.pt (lloOf iv 0) *
    (SI.one + SI.pt (eps0Of data))).hi
def ebsOf (iv : IvData) : Int := (expPt (cdQ (SI.mag (kbOf iv) * G2Num.L5S3.hQs3 iv))).hi
def trelBOf (iv : IvData) : Int := (SI.pt (umul (umul (rhoPowOf iv (iv.II + 2)) (tcC iv).Qb) (ebsOf iv)) / SI.pt (u0bOf iv)).hi
def trelOf (iv : IvData) (data : Array CData) : Int := trelAOf iv data + trelBOf iv
def kap0Of (iv : IvData) (data : Array CData) : Int := (SI.one - SI.pt (thTrOf iv 0) * (SI.one + SI.pt (eps0Of data))).lo
def yv0Of (iv : IvData) (data : Array CData) : Int := ((SI.one + SI.pt (eps0Of data)) / SI.pt (kap0Of iv data)).hi
def dyOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.pt (trelOf iv data) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOf iv data))).hi
def rQmOf (iv : IvData) : Int := max (rmaxOf iv) (tcC iv).rQ
def rTfOf (iv : IvData) : Int := (SI.pt (rQmOf iv) * (SI.one + (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv 0))).hi
def RdLrawOf (iv : IvData) (data : Array CData) : Int :=
  (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv data) +
    SI.pt (max (tcC iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))) (tcC iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOf iv)).hi
def RdYOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  ((SI.pt (RdLrawOf iv data) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOf iv data)) /
    (SI.pt (kap0Of iv data) - SI.pt (trelOf iv data))).hi
def eps0fOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := eps0Of data + dyOf iv s data
def veOf (iv : IvData) (s : ItSt) (data : Array CData) : SI := SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data)
def deneOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := (veOf iv s data * veOf iv s data).lo
def r21POf (iv : IvData) (k : ℕ) : Int := (Array.range k).foldl (fun a _ => umul a (r21Of iv)) SQ
def thtr0Of (iv : IvData) : Int := (SI.pt (thTrOf iv 0) / (SI.one - SI.pt (thTrOf iv 0))).hi
def geoOf (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data) +
    SI.pt (thtr0Of iv)).hi

/-- stages "u0(b) not positive", "truncation too large", "eps(0) too large for the geometric bound" -/
def truncClassOk (iv : IvData) (s : ItSt) (data : Array CData) : Bool :=
  decide (u0bOf iv > 0) && decide (2 * (kap0Of iv data - trelOf iv data) > SQ) && decide (kap0Of iv data > 0) &&
    decide ((veOf iv s data).lo > 0) && decide (2 * deneOf iv s data > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)

/-- the class data with the geometric bound of eps -/
def data1Of (iv : IvData) (s : ItSt) (data : Array CData) : Array CData :=
  data.map (fun d => { d with neps := min d.neps (geoOf iv s data d.pos) })

def RqOf (iv : IvData) : Int :=
  (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
    max a (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[tau]! (vlnOf iv l)) + umul (umul (rmaxOf iv) sq2C) (thetaOf iv l) +
      (SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv l)).hi)) a) 0
def TqaOf (iv : IvData) : Int :=
  (List.range' 0 4).foldl (fun a l =>
    let res := (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv l)).1
    (List.range' 0 2).foldl (fun a q =>
      max a (vnorm (ctxOf iv) res[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv + dTXsOf iv)) a) 0
def nfzhOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (RdYOf iv s data) (SQ + yv0Of iv data + dyOf iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOf iv s data)
def tfzhOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  min (nfzhOf iv s data) (umul (umul (dyOf iv s data) (RqOf iv)) (SQ + geoOf iv s data 0 + dyOf iv s data + yv0Of iv data))
def yvfOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOf iv s data 0 + umul sq2C (thetaOf iv 0)
def afrOf (iv : IvData) (s : ItSt) : Int :=
  (Array.range (iv.II + 1)).foldl (fun a j => min a (TM.lower (ctxOf iv) s.2.2.1[j + 1]!)) SI.BIG
def dAlOf (iv : IvData) (s : ItSt) (data : Array CData) : SI := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data))
def aloOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOf iv s data))) / dAlOf iv s data).lo
def d1Of (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (lhiOf iv 0) (dyOf iv s data) + umul (epsVsOf iv + cQsOf iv) (yv0Of iv data)
def dEOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  umul (lhiOf iv 0) (dyOf iv s data) + umul (dTXsOf iv + 2 * cQsOf iv) (yv0Of iv data)
def amOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := aloOf iv s data - d1Of iv s data

/-- stage "vertical normalization" -/
def vertNormOk (iv : IvData) (s : ItSt) (data : Array CData) : Bool :=
  decide ((dAlOf iv s data).lo > 0) && decide (amOf iv s data > 0) && decide (aloOf iv s data > 0)

def nfzvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  let L1n := umul (lhiOf iv 0 + epsVsOf iv) (yv0Of iv data)
  let LEn := umul (lhiOf iv 0 + dTXsOf iv) (yv0Of iv data)
  let eabs := umul (TqaOf iv) (yv0Of iv data)
  let Ai := SI.pt (aloOf iv s data)
  let Mi := SI.pt (amOf iv s data)
  let D1 := SI.pt (d1Of iv s data)
  let DE := SI.pt (dEOf iv s data)
  (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
    + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
def dvvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int × Int :=
  let L1n := umul (lhiOf iv 0 + epsVsOf iv) (yv0Of iv data)
  let LEn := umul (lhiOf iv 0 + dTXsOf iv) (yv0Of iv data)
  let Ai := SI.pt (aloOf iv s data)
  let Mi := SI.pt (amOf iv s data)
  let D1 := SI.pt (d1Of iv s data)
  let DE := SI.pt (dEOf iv s data)
  (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
def edOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv (iv.II + 1) + r21POf iv (iv.II + 2)) * SI.pt (eps0fOf iv s data) /
    SI.pt (deneOf iv s data)).hi
def edvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int :=
  (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv iv.II + r21POf iv (iv.II + 1)) * SI.pt (eps0fOf iv s data) /
    SI.pt (deneOf iv s data)).hi
def yhOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOf iv s data (iv.II + 1) + umul sq2C (thetaOf iv 0)
def yvOf (iv : IvData) (s : ItSt) (data : Array CData) : Int := SQ + geoOf iv s data iv.II + umul sq2C (thetaOf iv 0)

/-- one deep vertical class (stage "deep vertical radius"): (a, am', the eta term) -/
def deepOf (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) : Option (Int × Int × Int) :=
  let Sn := lhiOf iv 0
  let yv := yvOf iv s data
  let edv := edvOf iv s data
  let dAa := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) yv)
  if !(dAa.lo > 0) then none else
  let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) Sn) yv)) / dAa).lo - umul Sn (dyOf iv s data)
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
def deepFoldOf (iv : IvData) (s : ItSt) (data : Array CData) : Option (Int × Int × Int) :=
  data.toList.foldlM (fun (acc : Int × Int × Int) d =>
    match d.arep with
    | none => some acc
    | some arep =>
      match deepOf iv s data arep with
      | none => none
      | some (a, am', eta) => some (max acc.1 eta, min acc.2.1 a, min acc.2.2 am')) (0, SI.BIG, SI.BIG)

def dRyOf (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : Int :=
  (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av) *
    SI.pt (edvOf iv s data)).hi
def etahOf (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : Int :=
  umul (dRyOf iv s data av amv) (SQ + yhOf iv s data + edOf iv s data) +
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av * SI.pt (edOf iv s data)).hi

/-- the final class data (truncation and deep fuzz) -/
def dataFOf (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) : Array CData :=
  let d1 := data1Of iv s data
  d1.map (fun d =>
    let vert := d.typ ≥ 3
    let etad := if d.pos == iv.II + 1 then (if vert then etav else etahOf iv s data av amv) else 0
    let tfz := if vert then nfzvOf iv s data else tfzhOf iv s data
    let nfz := if vert then nfzvOf iv s data else nfzhOf iv s data
    { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
             dB := d.du + nfz + etad, neps := (if d.pos == iv.II + 1 then geoOf iv s data (iv.II + 1) else d.neps) + dyOf iv s data })

end G2Num.CertS3y
