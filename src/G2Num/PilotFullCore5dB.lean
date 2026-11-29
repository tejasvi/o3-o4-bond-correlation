/-
G2Num.PilotFullCore5dB (core 5d, part B; namespace G2Num.PilotF5d; core Lean only): stage 7 (diagonal Taylor models of r, sup |r|,
the shifted boundary vector), the interval-level values of stages 8-10 (R5), stage 8 (the class iteration, it5), stage 9 (the classes
and their data, data05), and the record of stage 10 for an iteration state and its class data (R6) with the functions of the deep
classes and the final class data. Each body is the mirror's (CertMirror5cb), with the calls of earlier mirror definitions replaced by
the fields and accessors of the records.
-/
import G2Num.PilotFullCore5dA

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c

/-! ### stage 7 and the interval-level values of stages 8-10 -/

def mkDT5 (e0 : R0) (lab : Array Nat) : DTM :=
  let B0 := e0.B0
  let BI := e0.BI
  let c := e0.c
  let hq := hQ5 e0.iv
  let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
  let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
  let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
  let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
  let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
  ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩

def gS5 (e0 : R0) (x y z : Nat) : SI :=
  if e0.iv.model == 3 then (let g := G2Num.SixJ.gFacP (G2Num.SixJ.factTable (3 * e0.cf.LL + 2)) Q x y z; ⟨g.1, g.2⟩) else SI.one

def rbm5 (e0 : R0) (x : Array SI) (s : Nat) : SI :=
  (SI.smulN 3 x[e0.st.t[s]!]! + x[e0.st.h[s]!]! + SI.smulN 3 x[e0.st.b[s]!]!).divN 2

def bvals5 (e0 : R0) (swl : Array SI) : Array (Array SI) := (Array.range e0.cf.nS).map (fun s =>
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
  let bIt : SI := ⟨(SI.pt b0.lo * expPt (-eh)).lo, (SI.pt b0.hi * expPt eh).hi⟩
  let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
  #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])

def sq2C5 : Int := (SI.sqrt (2 : SI)).hi

structure R5 where
  p : R4
  c : Ctx
  PT : OpFam
  BL : OpFam
  VF : Array VT
  rt : Array DTM
  rmax : Int
  bvt : VT
  sq0 : TM
  phi0 : VT
  thq : Int
  thB : Int
  efB : Int
  u0b : Int
  rho : Int
  ebs : Int
  rQm : Int
  rTf : Int
  Rq : Int
  Tqa : Int
  thtr0 : Int
  lhi0 : Int
  ct : CTd
  sc : Int

def rhoPow5 (rho : Int) (k : Nat) : Int := (Array.range k).foldl (fun a _ => umul a rho) SQ

def r5Of (e : R4) : R5 :=
  let e3 := e.p
  let e0 := e3.p.p.p
  let c := e0.c
  let H : SI := SI.pt (hQ5 e0.iv)
  let rt : Array DTM := #[mkDT5 e0 e0.st.t, mkDT5 e0 e0.st.h, mkDT5 e0 e0.st.b]
  let rmax := (Array.range (e0.cf.LL + 1)).foldl (fun a l =>
    max a (SI.magI e0.B0.r[l]! + H * (SI.magI e0.B0.r1[l]! + H * (SI.magI e0.B0.r2[l]! + H * SI.magI e0.BI.r3[l]!))).hi) 0
  let swl := (Array.range (e0.cf.LL + 1)).map (fun l => SI.sqrt e0.B0.W[l]!)
  let bvals := bvals5 e0 swl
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

def qpoly5 (c : Ctx) (nn : TM) : Option TM :=
  if !(TM.rangeNZ c nn) then none else
  let iv' := TM.inv c nn
  let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
  if TM.lower c q > 0 then some q else none

def kinds45 : Array Kind := #[.S, .TX, .TY, .TXY]

/-- the iteration state (xs, qst, nst, MV) -/
abbrev ItSt5 := Array VT × Array TM × Array TM × Array (Array VT)

def iterStep5 (e : R5) (s : ItSt5) (i : Nat) : Option ItSt5 :=
  let c := e.c
  let res := (vtmv c e.PT e.BL kinds45 s.1[i]!).1
  let y := res[0]!
  let pd := vdot c e.phi0 y
  match qpoly5 c pd with
  | none => none
  | some qj =>
    if !(TM.rangeNZ c (vdot c e.phi0 s.1[i]!)) then none else
    some (s.1.push (vsmul c qj y), s.2.1.push qj, s.2.2.1.push (TM.mul c pd (TM.inv c (vdot c e.phi0 s.1[i]!))),
      s.2.2.2.push res)

/-- stages "rescaling polynomial" and "rescaling denominator" -/
def it5 (e : R5) : Option ItSt5 :=
  match qpoly5 e.c (vdot e.c e.phi0 e.bvt) with
  | none => none
  | some q0 =>
    match (List.range' 0 (II + 1)).foldlM (iterStep5 e)
        ((#[vsmul e.c q0 e.bvt], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt5) with
    | none => none
    | some s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.push (vtmv e.c e.PT e.BL kinds45 s.1[II + 1]!).1)

/-! ### stage 9: the classes and their data -/

def cls5 (e : R5) (s : ItSt5) : Array (Nat × Nat × VT × VT) :=
  ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (II + 2)).map (fun i =>
      (tau, i, s.1[i]!, vdm e.c e.rt[tau]! s.1[i]!))) ++
    [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (II + 1)).map (fun j =>
      (vk.1, j, s.1[j]!, vsmul e.c s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray

def classData5 (e : R5) (s : ItSt5) (cl : Nat × Nat × VT × VT) : Option CData :=
  let c := e.c
  let VF := e.VF
  let (typ, pos, L1, LE) := cl
  let U := vdot c VF[0]! L1
  if !(TM.rangeNZ c U) then none else
  let Ui := TM.inv c U
  let E1 := vdot c VF[0]! LE
  let ce := TM.mul c E1 Ui
  let iu0 := TM.mul c e.sq0 Ui
  let ut := vsmul c iu0 (LE.sub (vsmul c ce L1))
  let cl := (Array.range 4).map (fun l => TM.mul c (vdot c VF[l]! ut) (nrm2F e.p l))
  let alf := #[cl[1]!, cl[2]!, cl[3]!]
  let eps := (vsmul c iu0 L1).sub (vsmul c (nrm2F e.p 0) VF[0]!)
  let proj := (Array.range 4).foldl (fun p l => p.sub (vsmul c (TM.mul c cl[l]! (nrm2F e.p l)) VF[l]!)) ut
  let nutf := vnorm c ut
  let nepsf := vnorm c eps
  let q5f := vnorm c proj
  let nL1 := vnorm c L1
  let nLE := vnorm c LE
  let uUn := TM.lower c (TM.mul c U (nrm2F e.p 0))
  let EN := TM.mul c E1 (nrm2F e.p 0)
  let eU : Int := ((max (TM.lower c EN).natAbs (TM.upper c EN).natAbs : Nat) : Int)
  let dU := umul (umul sq2C5 (thetaF e.p 0)) nL1
  let dE := umul (umul sq2C5 (thetaF e.p 0)) nLE
  if !(uUn > dU && dU ≥ 0) then none else
  let u := SI.pt uUn
  let dUi := SI.pt dU
  let w := u - dUi
  let dinv := (dUi / u / w).hi
  let dq := (SI.pt dE / w / w + SI.pt eU * dUi * (SI.smulN 2 u + dUi) / u / u / w / w).hi
  let du := umul nLE dinv + umul nL1 dq
  let rot := (Array.range 3).map (fun l => umul (umul sq2C5 (thetaF e.p (l + 1))) (nutf + du) + du)
  let al := (Array.range 3).map (fun l => TM.addball alf[l]! rot[l]!)
  let neps := nepsf + umul nL1 dinv + umul sq2C5 (thetaF e.p 0)
  let arep := if typ ≥ 3 && pos == II + 1 then some (TM.lower c s.2.2.1[pos]!) else none
  some ⟨typ, pos, al, alf, nutf + du, neps, q5f + umul e.thq nutf + du, nutf, du, 0, arep, L1, LE⟩

def data05 (e : R5) (s : ItSt5) : Option (Array CData) := (cls5 e s).mapM (classData5 e s)

/-! ### stage 10: the record of an iteration state and its class data -/

def eps05 (data : Array CData) : Int := data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0

def bx5 (e : R5) (s : ItSt5) (j : Nat) : Int :=
  let c := e.c
  let cxl := TM.lower c (vdot c e.phi0 s.1[j]!) - umul (umul sq2C5 (thetaF e.p 0)) (vnorm c s.1[j]!)
  if cxl > 0 then (SI.pt (umul (beta e.ct (vrange c s.1[j]!).absMax) e.sc) / SI.pt cxl).hi else SI.BIG

def r21P5 (r21 : Int) (k : Nat) : Int := (Array.range k).foldl (fun a _ => umul a r21) SQ

structure R6 where
  p : R5
  s : ItSt5
  data : Array CData
  bxA : Array Int
  trelA : Int
  trel : Int
  kap0 : Int
  yv0 : Int
  dy : Int
  RdY : Int
  eps0f : Int
  dene : Int
  ed : Int
  edv : Int
  alo : Int
  am : Int
  d1 : Int
  dE : Int

def r6Of (e : R5) (s : ItSt5) (data : Array CData) : R6 :=
  let e4 := e.p
  let e3 := e4.p
  let bx := (Array.range (II + 2)).map (fun j => bx5 e s j)
  let trelA := (SI.pt ((Array.range (II + 2)).foldl (fun a j => a + umul (rhoPow5 e.rho (II + 2 - 1 - j))
      (if j < II + 2 then bx[j]! else bx5 e s j)) 0) /
    SI.pt (lloF e3 0)).hi
  let trelB := (SI.pt (umul (umul (rhoPow5 e.rho (II + 2)) e3.tc.Qb) e.ebs) / SI.pt e.u0b).hi
  let trel := trelA + trelB
  let kap0 := (SI.one - SI.pt (thTrF e4 0) * (SI.one + SI.pt (eps05 data))).lo
  let yv0 := ((SI.one + SI.pt (eps05 data)) / SI.pt kap0).hi
  let dy := (SI.pt trel * (SI.one + SI.pt yv0) / (SI.pt kap0 - SI.pt trel)).hi
  let RdLraw := (SI.pt e.rTf * SI.pt e.rho * SI.pt trelA +
    SI.pt (max e3.tc.RQb (umul (umul e.rTf (rhoPow5 e.rho (II + 2))) e3.tc.Qb)) * SI.pt e.ebs / SI.pt e.u0b).hi
  let RdY := ((SI.pt RdLraw + SI.pt e.rmax * SI.pt yv0 * SI.pt trel) / (SI.pt kap0 - SI.pt trel)).hi
  let eps0f := eps05 data + dy
  let ve := SI.one - SI.pt (thetaF e4 0) - SI.pt eps0f
  let dene := (ve * ve).lo
  let r21 := r215 e4
  let geo (i : Nat) : Int :=
    (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21P5 r21 i) * SI.pt eps0f / SI.pt dene + SI.pt e.thtr0).hi
  let yvf := SQ + geo 0 + umul sq2C5 (thetaF e4 0)
  let afr := (Array.range (II + 1)).foldl (fun a j => min a (TM.lower e.c s.2.2.1[j + 1]!)) SI.BIG
  let dAl := SI.one + SI.pt (umul (umul sq2C5 (thetaF e4 0)) yvf)
  let alo := ((SI.pt afr - SI.pt (umul (umul (umul sq2C5 (thetaF e4 0)) e.lhi0) yvf)) / dAl).lo
  let bxmax := (Array.range (II + 1)).foldl (fun a j => max a (if j < II + 2 then bx[j]! else bx5 e s j)) 0
  let d1 := umul e.lhi0 dy + (SI.pt bxmax / SI.pt kap0).hi
  { p := e, s := s, data := data, bxA := bx, trelA := trelA, trel := trel, kap0 := kap0, yv0 := yv0, dy := dy, RdY := RdY,
    eps0f := eps0f, dene := dene,
    ed := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21P5 r21 (II + 1) + r21P5 r21 (II + 2)) * SI.pt eps0f / SI.pt dene).hi,
    edv := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21P5 r21 II + r21P5 r21 (II + 1)) * SI.pt eps0f / SI.pt dene).hi,
    alo := alo, am := alo - d1, d1 := d1, dE := umul e.lhi0 dy + umul (2 * e3.cQs) yv0 }

def geo5 (f : R6) (i : Nat) : Int :=
  (SI.smulN 2 (SI.one + SI.pt f.eps0f) * SI.pt (r21P5 (r215 f.p.p) i) * SI.pt f.eps0f / SI.pt f.dene + SI.pt f.p.thtr0).hi
def ve5 (f : R6) : SI := SI.one - SI.pt (thetaF f.p.p 0) - SI.pt f.eps0f
def yvf5 (f : R6) : Int := SQ + geo5 f 0 + umul sq2C5 (thetaF f.p.p 0)
def dAl5 (f : R6) : SI := SI.one + SI.pt (umul (umul sq2C5 (thetaF f.p.p 0)) (yvf5 f))

/-- stages "u0(b) not positive", "truncation too large", "eps(0) too large for the geometric bound" -/
def truncClassOk5 (f : R6) : Bool :=
  decide (f.p.u0b > 0) && decide (2 * (f.kap0 - f.trel) > SQ) && decide (f.kap0 > 0) &&
    decide ((ve5 f).lo > 0) && decide (2 * f.dene > SQ) && decide ((SI.one - SI.pt (thTrF f.p.p 0)).lo > 0)

def data15 (f : R6) : Array CData := f.data.map (fun d => { d with neps := min d.neps (geo5 f d.pos) })

def nfzh5 (f : R6) : Int := umul f.RdY (SQ + f.yv0 + f.dy) + umul (umul f.p.Rq f.yv0) f.dy
def tfzh5 (f : R6) : Int := min (nfzh5 f) (umul (umul f.dy f.p.Rq) (SQ + geo5 f 0 + f.dy + f.yv0))

/-- stage "vertical normalization" -/
def vertNormOk5 (f : R6) : Bool := decide ((dAl5 f).lo > 0) && decide (f.am > 0) && decide (f.alo > 0)

def nfzv5 (f : R6) : Int :=
  let L1n := umul f.p.lhi0 f.yv0
  let LEn := umul f.p.lhi0 f.yv0
  let eabs := umul f.p.Tqa f.yv0
  let Ai := SI.pt f.alo
  let Mi := SI.pt f.am
  let D1 := SI.pt f.d1
  let DE := SI.pt f.dE
  (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
    + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
def dvv5 (f : R6) : Int × Int :=
  let L1n := umul f.p.lhi0 f.yv0
  let LEn := umul f.p.lhi0 f.yv0
  let Ai := SI.pt f.alo
  let Mi := SI.pt f.am
  let D1 := SI.pt f.d1
  let DE := SI.pt f.dE
  (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
def yh5 (f : R6) : Int := SQ + geo5 f (II + 1) + umul sq2C5 (thetaF f.p.p 0)
def yv5 (f : R6) : Int := SQ + geo5 f II + umul sq2C5 (thetaF f.p.p 0)

/-- one deep vertical class (stage "deep vertical radius"): (a, am', the eta term) -/
def deep5 (f : R6) (arep : Int) : Option (Int × Int × Int) :=
  let Sn := f.p.lhi0
  let yv := yv5 f
  let edv := f.edv
  let dAa := SI.one + SI.pt (umul (umul sq2C5 (thetaF f.p.p 0)) yv)
  if !(dAa.lo > 0) then none else
  let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C5 (thetaF f.p.p 0)) Sn) yv)) / dAa).lo - umul Sn f.dy
  let am' := a - umul Sn edv
  if am' ≤ 0 || a ≤ 0 then none else
  let Aa := SI.pt a
  let Ma := SI.pt am'
  let SnI := SI.pt Sn
  let yvI := SI.pt yv
  let edvI := SI.pt edv
  let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma +
    yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
  some (a, am', (SI.pt f.p.lhi0 * edvI / Ma * SI.pt br).hi)

/-- the deep loop: (etav, av, amv) over the classes with a representative -/
def deepFold5 (f : R6) : Option (Int × Int × Int) :=
  f.data.toList.foldlM (fun (acc : Int × Int × Int) d =>
    match d.arep with
    | none => some acc
    | some arep =>
      match deep5 f arep with
      | none => none
      | some (a, am', eta) => some (max acc.1 eta, min acc.2.1 a, min acc.2.2 am')) (0, SI.BIG, SI.BIG)

def dRy5 (f : R6) (av amv : Int) : Int :=
  (SI.pt f.p.rTf * SI.pt f.p.lhi0 / SI.pt amv * (SI.one + SI.pt f.p.lhi0 * SI.pt (yv5 f) / SI.pt av) * SI.pt f.edv).hi
def etah5 (f : R6) (av amv : Int) : Int :=
  umul (dRy5 f av amv) (SQ + yh5 f + f.ed) + (SI.pt f.p.rTf * SI.pt f.p.lhi0 * SI.pt (yv5 f) / SI.pt av * SI.pt f.ed).hi

/-- the final class data (truncation and deep fuzz) -/
def dataF5 (f : R6) (etav av amv : Int) : Array CData :=
  let d1 := data15 f
  d1.map (fun d =>
    let vert := d.typ ≥ 3
    let etad := if d.pos == II + 1 then (if vert then etav else etah5 f av amv) else 0
    let tfz := if vert then nfzv5 f else tfzh5 f
    let nfz := if vert then nfzv5 f else nfzh5 f
    { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
             dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geo5 f (II + 1) else d.neps) + f.dy })

end G2Num.PilotF5d
