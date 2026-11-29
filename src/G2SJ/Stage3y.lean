/- generated from Stage3.lean 62b37e39 (the model-3 bIt fix; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.Stage3 (executable definitions; the staged small-J core c, N = 3, for the cert_of_verdict skeleton). The check of
G2Num.PilotSmallJ3c (namespace G2Num.PilotS3c, 3c5cee4c) cut into stages: each stage is one function from the records of the
earlier stages to its own record (every quantity computed once, as the core's lets), plus one Bool check per stage boundary.
Written so that these functions can be the stage functions of the restaged core (the ruling 2026-11-28: M0 by
construction); the composition is `verdictOf`. Imports only the core. The text of every formula is the core's.
Stages (record, check): 0 setup (R0, setupOkR: "model", "data size", "data not positive"); 1 frame (R1, frameOkR); 2 λ5
(pointMinMax's PointRes, .ok: the four "point ..." stages); 3 gaps (R3, gapsOkR: "frame norms", "gaps"); 4 truncation
(truncConstsOp's TC, .ok); 5 Schur (R5, schurOk1R, schurOk2R); 6 angles (R6, angleOkR: "block separation", "frame Gram
deviation"); 7 boundary vector (R7); 8 iteration (iterS: Option ItSt, "rescaling ..."); 9 classes (data0S: Option, "class ...");
10 class truncation (R10, truncClassOkR, vertNormOkR; deepFoldS: Option, "deep vertical radius"; dataFS); 11 pairs
(pairLoopS, signs); 12 (C6) (c6S: Option Bool, "C6 rescaling"); 13 (C7) (negcS); 14 parity (parS). Verdict: closed ∧ parityOk.
-/
import G2Num.PilotSmallJ3c

set_option autoImplicit false

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-! ### stage 0: setup -/

/-- the packed data as intervals (the core's pairsSI) -/
def pairsSI (d : PackedData) : Array SI :=
  let a := unpackI d
  (Array.range (a.size / 2)).map (fun i => (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI))

/-- record of stage 0: structure, tables, operator families, frame and Eckart-Young data -/
structure R0 where
  SL : G2Num.StripS3.StructL3
  cf : Cfg
  st : States
  S : Struct
  c : Ctx
  J0 : Int
  hq : Int
  kap : SI
  cw : SI
  kb : SI
  Ilo : Array SI
  Ihi : Array SI
  Imid : Array SI
  B0 : BTab
  BI : BTab
  Ja : SI
  Jl : SI
  ks : Array SI
  PT : OpFam
  BL : OpFam
  V : Array (Array (Array Int))
  VF : Array VT
  Vm : Array (Array Int)
  Lam : Array Int
  II : Nat
  model : Nat

def setupS (iv : IvData) : R0 :=
  let SL := G2Num.StripS3v.buildStruct3V iv.L iv.L P
  let cf : Cfg := ⟨iv.L, SL.nS, SL.nH⟩
  let st := statesOf3 SL
  let S := structOf3 SL
  let swp := iv.model == 3
  let J0 : Int := (iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int)
  let hq : Int := (iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int)
  let c := mkCtx hq
  let kap := SI.pt iv.kapQ
  let cw := SI.pt iv.cwQ
  let Ilo := pairsSI iv.iLo
  let Ihi := pairsSI iv.iHi
  let Imid := pairsSI iv.iMid
  let B0 := besselTab iv.model J0 J0 Imid Imid cf.LV
  let B0s : BTab := { B0 with W := B0.W.map (fun x => x * cw) }
  let BI := besselTab iv.model (J0 - hq) (J0 + hq) Ilo Ihi cf.AE
  let Ja := SI.pt (J0 + hq)
  let fr := unpackI iv.frames
  let V : Array (Array (Array Int)) := (Array.range 4).map (fun k =>
    (Array.range 3).map (fun b => fr.extract ((3 * k + b) * cf.nS) ((3 * k + b + 1) * cf.nS)))
  let vA := unpackI iv.vecs
  { SL := SL, cf := cf, st := st, S := S, c := c, J0 := J0, hq := hq, kap := kap, cw := cw, kb := SI.pt iv.kbQ,
    Ilo := Ilo, Ihi := Ihi, Imid := Imid, B0 := B0, BI := BI, Ja := Ja, Jl := SI.pt (J0 - hq),
    ks := (Array.range (cf.AE + 2)).map (fun l => Ihi[l]!),
    PT := buildPT cf S st B0s kap SI.one swp, BL := buildBL cf S st c B0s BI kap SI.one swp, V := V,
    VF := V.map (fun vk => ⟨IVec.ofPoint vk[0]!, IVec.ofPoint vk[1]!, IVec.ofPoint vk[2]!, IVec.zero cf.nS⟩),
    Vm := (Array.range iv.m).map (fun k => vA.extract (k * cf.nS) ((k + 1) * cf.nS)), Lam := unpackI iv.lamv,
    II := iv.II, model := iv.model }

/-- stages "model", "data size" and "data not positive" -/
def setupOkR (iv : IvData) (r : R0) : Bool :=
  (iv.model == 3 && iv.II ≥ 1) &&
    (r.Ilo.size ≥ r.cf.AE + 3 && r.Ihi.size ≥ r.cf.AE + 3 && r.Imid.size ≥ r.cf.LV + 3 && iv.j0Exp ≤ Q && iv.hExp ≤ Q &&
      (unpackI iv.frames).size == 12 * r.cf.nS) &&
    (r.Ilo.all (fun x => decide (x.lo > 0)) && r.Ihi.all (fun x => decide (x.lo > 0)) &&
      r.Imid.all (fun x => decide (x.lo > 0)) && decide (r.J0 - r.hq > 0))

/-! ### stage 1: frame -/

/-- record of stage 1: Rayleigh quotients, norms, residual polynomials and bounds, and the point data of pointMinMax -/
structure R1 where
  rhos : Array TM
  dens : Array TM
  res : Array VT
  rkh : Array Int
  mus : Array Int
  r0s : Array Int
  den0s : Array Int

def frameS (r : R0) : R1 :=
  let c := r.c
  let one (k : Nat) : TM × TM × VT :=
    let Sv := (vtmv c r.PT r.BL #[Kind.S] r.VF[k]!).1[0]!
    let den := vdot c r.VF[k]! r.VF[k]!
    let rho := TM.mul c (vdot c r.VF[k]! Sv) (TM.inv c den)
    (rho, den, Sv.sub (vsmul c (TM.midTM rho) r.VF[k]!))
  let fs := (Array.range 4).map one
  let res := fs.map (·.2.2)
  { rhos := fs.map (·.1), dens := fs.map (·.2.1), res := res,
    rkh := res.map (fun x => normUpQ x.c0 + umul c.h (normUpQ x.c1) + umul c.H2 (normUpQ x.c2) + umul c.H3 (normUpQ x.R)),
    mus := fs.map (fun x => TM.mid x.1.a0), r0s := res.map (fun x => normUpQ x.c0), den0s := fs.map (fun x => x.2.1.a0.lo) }

/-- stage "frame norm range" -/
def frameOkR (r : R0) (f : R1) : Bool := f.dens.all (TM.rangePos r.c)

/-! ### stage 2: λ5 by pointMinMax -/

def pointS (r : R0) (f : R1) : PointRes :=
  pointMinMax r.cf r.c r.PT r.BL (r.V.map (·[0]!)) r.Vm r.Lam f.mus f.r0s f.den0s

/-! ### stage 3: gaps -/

def sepfC (c : Ctx) (a b : TM) : Int :=
  let d := a - b
  let lo := TM.lower c d
  let hi := TM.upper c d
  if (lo > 0 && hi > 0) || (lo < 0 && hi < 0) then ((min lo.natAbs hi.natAbs : Nat) : Int) else 0

/-- record of stage 3 -/
structure R3 where
  denlo : Array Int
  sqd : Array SI
  rr : Array Int
  gaps : Array Int
  disjoint : Bool

def gapsS (r : R0) (f : R1) (lam5 : Int) : R3 :=
  let c := r.c
  let denlo := f.dens.map (TM.lower c)
  let sqd := denlo.map (fun d => SI.sqrt (SI.pt d))
  let rr := (Array.range 4).map (fun k => (SI.pt f.rkh[k]! / sqd[k]!).hi)
  { denlo := denlo, sqd := sqd, rr := rr,
    gaps := (Array.range 4).map (fun k =>
      min ((List.range' 0 4).foldl (fun g j => if j != k then min g (sepfC c f.rhos[k]! f.rhos[j]! - rr[j]!) else g) SI.BIG)
        (TM.lower c f.rhos[k]! - f.rkh[k]! - lam5)),
    disjoint := (List.range' 0 4).all (fun k => (List.range' (k + 1) (3 - k)).all (fun j =>
      decide (sepfC c f.rhos[k]! f.rhos[j]! > rr[k]! + rr[j]!))) }

/-- stages "frame norms" and "gaps" -/
def gapsOkR (g : R3) : Bool := g.denlo.all (fun d => decide (d > 0)) && g.gaps.all (fun x => decide (x > 0)) && g.disjoint

/-! ### stage 4: truncation constants (op mode) -/

def truncS (r : R0) : TC := truncConstsOp3 r.cf r.ks r.BI r.Ja r.Jl

/-! ### stage 5: Schur transfer -/

/-- record of stage 5 -/
structure R5 where
  sc : Int
  taus : Int
  epsVs : Int
  dTXs : Int
  dTXYs : Int
  rlo : Array Int
  cQs : Int
  cQ2 : SI
  lamT : Array TM
  lam5full : Int
  convLo : Int
  llo : Array Int
  lhi : Array Int
  orderOk : Bool

def schurS (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) : R5 :=
  let c := r.c
  let eEup := (expPt (cdQ (SI.mag r.kap * r.hq))).hi
  let sc : Int := (r.cw * r.cw * r.cw * r.cw * r.cw * SI.pt eEup).hi
  let taus := umul tc.tauInf sc
  let epsVs := umul tc.epsV sc
  let rlo := f.rhos.map (TM.lower c)
  let lam1Sup := (SI.pt (TM.upper c f.rhos[0]!) + SI.pt f.rkh[0]! * SI.pt f.rkh[0]! / SI.pt g.gaps[0]! / SI.pt g.denlo[0]!).hi
  let cQs := min (umul tc.cQ sc) (SI.sqrt (SI.pt (lam1Sup + epsVs) * SI.pt taus)).hi
  let cQ2 := SI.pt cQs * SI.pt cQs
  let lamT := (Array.range 4).map (fun k =>
    let kt := SI.pt f.rkh[k]! * SI.pt f.rkh[k]! / SI.pt g.gaps[k]! / SI.pt g.denlo[k]!
    let tr := SI.pt epsVs + cQ2 / (SI.pt rlo[k]! - SI.pt taus)
    TM.addball f.rhos[k]! (kt + tr).hi)
  let lam5full := max (SI.pt lam5 + SI.pt epsVs + cQ2 / (SI.pt lam5 - SI.pt taus)).hi taus
  let llo := lamT.map (TM.lower c)
  { sc := sc, taus := taus, epsVs := epsVs, dTXs := umul tc.dTX sc, dTXYs := umul tc.dTXY sc, rlo := rlo, cQs := cQs,
    cQ2 := cQ2, lamT := lamT, lam5full := lam5full, convLo := TM.lower c (lamT[1]! + lamT[3]! - TM.smulN 2 lamT[2]!),
    llo := llo, lhi := lamT.map (TM.upper c),
    orderOk := decide (TM.lower c (lamT[0]! - lamT[1]!) > 0) && decide (TM.lower c (lamT[1]! - lamT[2]!) > 0) &&
      decide (TM.lower c (lamT[2]! - lamT[3]!) > 0) && decide (llo[3]! > lam5full) }

/-- stage "lam^S not above tau_inf" -/
def schurOk1R (lam5 : Int) (s : R5) : Bool :=
  s.rlo.all (fun x => decide (x > s.taus)) && decide (lam5 > s.taus) && decide (s.taus ≥ 0)
/-- stage "lamT not above tau_inf" -/
def schurOk2R (s : R5) : Bool := s.llo.all (fun x => decide (x > s.taus))

/-! ### stage 6: frame normalization, Gram deviation, rotation and block angles (op form) -/

/-- record of stage 6 -/
structure R6 where
  nrm2 : Array TM
  ef : Int
  vln : Array VT
  thTr : Array Int
  theta : Array Int
  deltaB : Int
  s1ef : SI
  thB : Int
  efB : Int
  thq : Int
  r21 : Int
  r51_4 : Int
  r51_3 : Int
  x22_4 : Int
  x22_3 : Int

def anglesS (r : R0) (f : R1) (g : R3) (s : R5) : R6 :=
  let c := r.c
  let nrm2 := f.dens.map (TM.invsqrt c)
  let ef2 := (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
    let g0 := TM.mul c (TM.mul c (vdot c r.VF[k]! r.VF[l]!) nrm2[k]!) nrm2[l]!
    let gg := if k == l then g0 - TM.ofSI 1 else g0
    let mg : Int := ((max (TM.lower c gg).natAbs (TM.upper c gg).natAbs : Nat) : Int)
    a + umul mg mg) a) 0
  let ef := (SI.sqrt (SI.pt ef2)).hi
  let thDK := (Array.range 4).map (fun k => (SI.pt f.rkh[k]! / SI.pt g.gaps[k]! / g.sqd[k]!).hi)
  let schur := (Array.range 4).map (fun k => ((SI.pt s.epsVs + s.cQ2 / (SI.pt s.llo[k]! - SI.pt s.taus)) / SI.pt g.gaps[k]!).hi)
  let thTr := (Array.range 4).map (fun k => (SI.pt s.cQs / (SI.pt s.llo[k]! - SI.pt s.taus) + SI.pt schur[k]!).hi)
  let theta := (Array.range 4).map (fun k => thDK[k]! + thTr[k]!)
  let resB := (SI.sqrt (SI.pt ((Array.range 3).foldl (fun a i => a + umul g.rr[i + 1]! g.rr[i + 1]!) 0))).hi
  let deltaB := min (TM.lower c (s.lamT[0]! - s.lamT[1]!)) (s.llo[3]! - s.lam5full) - 2 * resB
  let s1ef := SI.sqrt (SI.one - SI.pt ef)
  let thBDK := (SI.pt resB / s1ef / SI.pt deltaB).hi
  let schurB := ((SI.pt s.epsVs + s.cQ2 / (SI.pt s.llo[3]! - SI.pt s.taus)) / SI.pt deltaB).hi
  let thBtr := (SI.pt s.cQs / (SI.pt s.llo[3]! - SI.pt s.taus) + SI.pt schurB).hi
  { nrm2 := nrm2, ef := ef, vln := (Array.range 4).map (fun l => vsmul c nrm2[l]! r.VF[l]!), thTr := thTr, theta := theta,
    deltaB := deltaB, s1ef := s1ef, thB := thBDK + thBtr, efB := (SI.pt ef * (SI.one + SI.pt ef) / (SI.one - SI.pt ef)).hi,
    thq := (SI.sqrt (SI.pt (theta.foldl (fun a x => a + umul x x) 0)) / s1ef).hi,
    r21 := (SI.pt s.lhi[1]! / SI.pt s.llo[0]!).hi, r51_4 := (SI.pt s.lam5full / SI.pt s.llo[3]!).hi,
    r51_3 := (SI.pt s.lam5full / SI.pt s.llo[2]!).hi,
    x22_4 := (SI.pt s.lhi[1]! * SI.pt s.lhi[1]! / SI.pt s.llo[0]! / SI.pt s.llo[3]!).hi,
    x22_3 := (SI.pt s.lhi[1]! * SI.pt s.lhi[1]! / SI.pt s.llo[0]! / SI.pt s.llo[2]!).hi }

/-- stages "block separation" and "frame Gram deviation" -/
def angleOkR (a : R6) : Bool := decide (a.deltaB > 0) && decide (2 * a.ef < SQ)

/-! ### stage 7: the diagonal Taylor models of r, sup |r|, the shifted boundary vector -/

/-- record of stage 7 -/
structure R7 where
  rt : Array DTM
  rmax : Int
  bvt : VT

def boundS (r : R0) : R7 :=
  let B0 := r.B0
  let BI := r.BI
  let c := r.c
  let hq := r.hq
  let st := r.st
  let kb := r.kb
  let mkDT (lab : Array Nat) : DTM :=
    let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
    let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
    let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
    let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
    let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
    ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩
  let H : SI := SI.pt hq
  let swl := (Array.range (r.cf.LL + 1)).map (fun l => SI.sqrt B0.W[l]!)
  let Fg3 := G2Num.SixJ.factTable (3 * r.cf.LL + 2)
  let gS (x y z : Nat) : SI := if r.model == 3 then (let g := G2Num.SixJ.gFacP Fg3 Q x y z; ⟨g.1, g.2⟩) else SI.one
  let rbm (x : Array SI) (s : Nat) : SI := (SI.smulN 3 x[st.t[s]!]! + x[st.h[s]!]! + SI.smulN 3 x[st.b[s]!]!).divN 2
  let bvals := (Array.range r.cf.nS).map (fun s =>
    let t := st.t[s]!
    let b := st.b[s]!
    let b0 := swl[t]! * swl[st.h[s]!]! * swl[b]! * B0.k[t]! * B0.k[b]! * gS t st.h[s]! b
    let rr0 := rbm B0.r s - kb
    let rb1 := rbm B0.r1 s
    let rrI := rbm BI.r s - kb
    let rb1I := rbm BI.r1 s
    let rb2I := rbm BI.r2 s
    let eh := cdQ (hq * SI.mag rrI)
    let bIt : SI := b0 * ⟨(expPt (-eh)).lo, (expPt eh).hi⟩
    let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
    #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])
  { rt := #[mkDT st.t, mkDT st.h, mkDT st.b],
    rmax := (Array.range (r.cf.LL + 1)).foldl (fun a l =>
      max a (SI.magI B0.r[l]! + H * (SI.magI B0.r1[l]! + H * (SI.magI B0.r2[l]! + H * SI.magI BI.r3[l]!))).hi) 0,
    bvt := ⟨ivecOfSI (bvals.map (·[0]!)), ivecOfSI (bvals.map (·[1]!)), ivecOfSI (bvals.map (·[2]!)),
      ivecOfSI (bvals.map (·[3]!))⟩ }

/-! ### stage 8: the class iteration x_{i+1} = q_{i+1} S~ x_i with the four kinds -/

def qpolyC (c : Ctx) (nn : TM) : Option TM :=
  if !(TM.rangeNZ c nn) then none else
  let iv' := TM.inv c nn
  let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
  if TM.lower c q > 0 then some q else none

def kinds4 : Array Kind := #[.S, .TX, .TY, .TXY]

/-- the iteration state (xs, qst, nst, MV) -/
abbrev ItSt := Array VT × Array TM × Array TM × Array (Array VT)

def phi0S (r : R0) (a : R6) : VT := vsmul r.c a.nrm2[0]! r.VF[0]!

def iterStep (r : R0) (phi0 : VT) (s : ItSt) (i : Nat) : Option ItSt :=
  let c := r.c
  let res := (vtmv c r.PT r.BL kinds4 s.1[i]!).1
  let y := res[0]!
  let pd := vdot c phi0 y
  match qpolyC c pd with
  | none => none
  | some qj =>
    if !(TM.rangeNZ c (vdot c phi0 s.1[i]!)) then none else
    some (s.1.push (vsmul c qj y), s.2.1.push qj, s.2.2.1.push (TM.mul c pd (TM.inv c (vdot c phi0 s.1[i]!))), s.2.2.2.push res)

/-- stages "rescaling polynomial" and "rescaling denominator": the iteration over i ∈ [0, II], then the last product -/
def iterS (r : R0) (a : R6) (b : R7) : Option ItSt :=
  match qpolyC r.c (vdot r.c (phi0S r a) b.bvt) with
  | none => none
  | some q0 =>
    match (List.range' 0 (r.II + 1)).foldlM (iterStep r (phi0S r a))
        ((#[vsmul r.c q0 b.bvt], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) with
    | none => none
    | some s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.push (vtmv r.c r.PT r.BL kinds4 s.1[r.II + 1]!).1)

/-! ### stage 9: the classes and their data -/

def clsS (r : R0) (b : R7) (s : ItSt) : Array (Nat × Nat × VT × VT) :=
  ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (r.II + 2)).map (fun i =>
      (tau, i, s.1[i]!, vdm r.c b.rt[tau]! s.1[i]!))) ++
    [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (r.II + 1)).map (fun j =>
      (vk.1, j, s.1[j]!, vsmul r.c s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray

def sq2C : Int := (SI.sqrt (2 : SI)).hi

/-- the data of one class (stages "class …: U range" and "class …: vacuum rotation too large") -/
def classDataS (r : R0) (f : R1) (a : R6) (s : ItSt) (cl : Nat × Nat × VT × VT) : Option CData :=
  let c := r.c
  let VF := r.VF
  let (typ, pos, L1, LE) := cl
  let U := vdot c VF[0]! L1
  if !(TM.rangeNZ c U) then none else
  let Ui := TM.inv c U
  let E1 := vdot c VF[0]! LE
  let ce := TM.mul c E1 Ui
  let iu0 := TM.mul c (TM.sqrt c f.dens[0]!) Ui
  let ut := vsmul c iu0 (LE.sub (vsmul c ce L1))
  let cl := (Array.range 4).map (fun l => TM.mul c (vdot c VF[l]! ut) a.nrm2[l]!)
  let alf := #[cl[1]!, cl[2]!, cl[3]!]
  let eps := (vsmul c iu0 L1).sub (vsmul c a.nrm2[0]! VF[0]!)
  let proj := (Array.range 4).foldl (fun p l => p.sub (vsmul c (TM.mul c cl[l]! a.nrm2[l]!) VF[l]!)) ut
  let nutf := vnorm c ut
  let nepsf := vnorm c eps
  let q5f := vnorm c proj
  let nL1 := vnorm c L1
  let nLE := vnorm c LE
  let uUn := TM.lower c (TM.mul c U a.nrm2[0]!)
  let EN := TM.mul c E1 a.nrm2[0]!
  let eU : Int := ((max (TM.lower c EN).natAbs (TM.upper c EN).natAbs : Nat) : Int)
  let dU := umul (umul sq2C a.theta[0]!) nL1
  let dE := umul (umul sq2C a.theta[0]!) nLE
  if !(uUn > dU && dU ≥ 0) then none else
  let u := SI.pt uUn
  let dUi := SI.pt dU
  let w := u - dUi
  let dinv := (dUi / u / w).hi
  let dq := (SI.pt dE / w / w + SI.pt eU * dUi * (SI.smulN 2 u + dUi) / u / u / w / w).hi
  let du := umul nLE dinv + umul nL1 dq
  let rot := (Array.range 3).map (fun l => umul (umul sq2C a.theta[l + 1]!) (nutf + du) + du)
  let al := (Array.range 3).map (fun l => TM.addball alf[l]! rot[l]!)
  let neps := nepsf + umul nL1 dinv + umul sq2C a.theta[0]!
  let arep := if typ ≥ 3 && pos == r.II + 1 then some (TM.lower c s.2.2.1[pos]!) else none
  some ⟨typ, pos, al, alf, nutf + du, neps, q5f + umul a.thq nutf + du, nutf, du, 0, arep, L1, LE⟩

def data0S (r : R0) (f : R1) (a : R6) (b : R7) (s : ItSt) : Option (Array CData) :=
  (clsS r b s).mapM (classDataS r f a s)

/-! ### stage 10: eps(0), u0(b), label truncation (op form), geometric decay, vertical normalization, deep radius, fuzz -/

/-- record of stage 10 (before the deep loop) -/
structure R10 where
  eps0 : Int
  u0b : Int
  trel : Int
  kap0 : Int
  yv0 : Int
  dy : Int
  rTf : Int
  RdY : Int
  eps0f : Int
  ve : SI
  dene : Int
  thtr0 : Int
  rq : Int
  tq : Int
  nfzh : Int
  tfzh : Int
  dAl : SI
  alo : Int
  am : Int
  nfzv : Int
  dvv : Int × Int
  ed : Int
  edv : Int
  yh : Int
  yv : Int

/-- r21^k (scale 2^Q) -/
def r21PS (a : R6) (k : Nat) : Int := (Array.range k).foldl (fun x _ => umul x a.r21) SQ

/-- the geometric bound of eps at position i -/
def geoG (a : R6) (eps0f dene thtr0 : Int) (i : Nat) : Int :=
  (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21PS a i) * SI.pt eps0f / SI.pt dene + SI.pt thtr0).hi

def classTruncS (r : R0) (tc : TC) (s5 : R5) (a : R6) (b : R7) (s : ItSt) (data0 : Array CData) : R10 :=
  let c := r.c
  let lhi0 := s5.lhi[0]!
  let llo0 := s5.llo[0]!
  let eps0 := data0.foldl (fun x d => if d.pos == 0 then max x d.neps else x) 0
  let phi0 := phi0S r a
  let u0b := TM.lower c (vdot c phi0 b.bvt) - umul (umul sq2C a.theta[0]!) (vnorm c b.bvt)
  let rho := (SI.one + (SI.pt s5.epsVs + s5.cQ2 / (SI.pt llo0 - SI.pt s5.taus)) / SI.pt llo0).hi
  let ii := r.II + 2
  let rhoPow (k : Nat) : Int := (Array.range k).foldl (fun x _ => umul x rho) SQ
  let trelA := (SI.smulN (ii : Int) (SI.pt (rhoPow (ii - 1))) * (SI.pt s5.epsVs + SI.pt s5.cQs) / SI.pt llo0 *
    (SI.one + SI.pt eps0)).hi
  let ebs := (expPt (cdQ (SI.mag r.kb * r.hq))).hi
  let trel := trelA + (SI.pt (umul (umul (rhoPow ii) tc.Qb) ebs) / SI.pt u0b).hi
  let kap0 := (SI.one - SI.pt a.thTr[0]! * (SI.one + SI.pt eps0)).lo
  let yv0 := ((SI.one + SI.pt eps0) / SI.pt kap0).hi
  let dy := (SI.pt trel * (SI.one + SI.pt yv0) / (SI.pt kap0 - SI.pt trel)).hi
  let rmax := b.rmax
  let rQm := max rmax tc.rQ
  let rTf := (SI.pt rQm * (SI.one + (SI.pt s5.cQs + SI.pt s5.taus) / SI.pt llo0)).hi
  let RdLraw := (SI.pt rTf * SI.pt rho * SI.pt trelA + SI.pt (max tc.RQb (umul (umul rTf (rhoPow ii)) tc.Qb)) * SI.pt ebs /
    SI.pt u0b).hi
  let RdY := ((SI.pt RdLraw + SI.pt rmax * SI.pt yv0 * SI.pt trel) / (SI.pt kap0 - SI.pt trel)).hi
  let eps0f := eps0 + dy
  let ve := SI.one - SI.pt a.theta[0]! - SI.pt eps0f
  let dene := (ve * ve).lo
  let thtr0 := (SI.pt a.thTr[0]! / (SI.one - SI.pt a.thTr[0]!)).hi
  let geo := geoG a eps0f dene thtr0
  let Rq := (List.range' 0 4).foldl (fun x l => (List.range' 0 3).foldl (fun x tau =>
    max x (vnorm c (vdm c b.rt[tau]! a.vln[l]!) + umul (umul rmax sq2C) a.theta[l]! +
      (SI.pt rQm * (SI.pt s5.cQs + SI.pt s5.taus) / SI.pt s5.llo[l]!).hi)) x) 0
  let Tqa := (List.range' 0 4).foldl (fun x l =>
    let res := (vtmv c r.PT r.BL #[Kind.TX, Kind.TY] a.vln[l]!).1
    (List.range' 0 2).foldl (fun x q =>
      max x (vnorm c res[q]! + umul (umul lhi0 sq2C) a.theta[l]! + 2 * s5.cQs + s5.dTXs)) x) 0
  let nfzh := umul RdY (SQ + yv0 + dy) + umul (umul Rq yv0) dy
  let yvf := SQ + geo 0 + umul sq2C a.theta[0]!
  let afr := (Array.range (r.II + 1)).foldl (fun x j => min x (TM.lower c s.2.2.1[j + 1]!)) SI.BIG
  let dAl := SI.one + SI.pt (umul (umul sq2C a.theta[0]!) yvf)
  let alo := ((SI.pt afr - SI.pt (umul (umul (umul sq2C a.theta[0]!) lhi0) yvf)) / dAl).lo
  let d1 := umul lhi0 dy + umul (s5.epsVs + s5.cQs) yv0
  let dE := umul lhi0 dy + umul (s5.dTXs + 2 * s5.cQs) yv0
  let am := alo - d1
  let L1n := umul (lhi0 + s5.epsVs) yv0
  let LEn := umul (lhi0 + s5.dTXs) yv0
  let eabs := umul Tqa yv0
  let Ai := SI.pt alo
  let Mi := SI.pt am
  let D1 := SI.pt d1
  let DE := SI.pt dE
  { eps0 := eps0, u0b := u0b, trel := trel, kap0 := kap0, yv0 := yv0, dy := dy, rTf := rTf, RdY := RdY, eps0f := eps0f, ve := ve,
    dene := dene, thtr0 := thtr0, rq := Rq, tq := Tqa, nfzh := nfzh,
    tfzh := min nfzh (umul (umul dy Rq) (SQ + geo 0 + dy + yv0)), dAl := dAl, alo := alo, am := am,
    nfzv := (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi,
    dvv := (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi),
    ed := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21PS a (r.II + 1) + r21PS a (r.II + 2)) * SI.pt eps0f / SI.pt dene).hi,
    edv := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21PS a r.II + r21PS a (r.II + 1)) * SI.pt eps0f / SI.pt dene).hi,
    yh := SQ + geo (r.II + 1) + umul sq2C a.theta[0]!, yv := SQ + geo r.II + umul sq2C a.theta[0]! }

/-- stages "u0(b) not positive", "truncation too large", "eps(0) too large for the geometric bound" -/
def truncClassOkR (a : R6) (t : R10) : Bool :=
  decide (t.u0b > 0) && decide (2 * (t.kap0 - t.trel) > SQ) && decide (t.kap0 > 0) && decide (t.ve.lo > 0) &&
    decide (2 * t.dene > SQ) && decide ((SI.one - SI.pt a.thTr[0]!).lo > 0)

/-- stage "vertical normalization" -/
def vertNormOkR (t : R10) : Bool := decide (t.dAl.lo > 0) && decide (t.am > 0) && decide (t.alo > 0)

/-- one deep vertical class (stage "deep vertical radius"): (a, am', the eta term) -/
def deepS (s5 : R5) (a : R6) (t : R10) (arep : Int) : Option (Int × Int × Int) :=
  let Sn := s5.lhi[0]!
  let dAa := SI.one + SI.pt (umul (umul sq2C a.theta[0]!) t.yv)
  if !(dAa.lo > 0) then none else
  let x := ((SI.pt arep - SI.pt (umul (umul (umul sq2C a.theta[0]!) Sn) t.yv)) / dAa).lo - umul Sn t.dy
  let am' := x - umul Sn t.edv
  if am' ≤ 0 || x ≤ 0 then none else
  let Aa := SI.pt x
  let Ma := SI.pt am'
  let SnI := SI.pt Sn
  let yvI := SI.pt t.yv
  let edvI := SI.pt t.edv
  let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma +
    yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
  some (x, am', (SI.pt Sn * edvI / Ma * SI.pt br).hi)

/-- the deep loop: (etav, av, amv) over the classes with a representative -/
def deepFoldS (s5 : R5) (a : R6) (t : R10) (data0 : Array CData) : Option (Int × Int × Int) :=
  data0.toList.foldlM (fun (acc : Int × Int × Int) d =>
    match d.arep with
    | none => some acc
    | some arep =>
      match deepS s5 a t arep with
      | none => none
      | some (x, am', eta) => some (max acc.1 eta, min acc.2.1 x, min acc.2.2 am')) (0, SI.BIG, SI.BIG)

def dRyS (s5 : R5) (t : R10) (av amv : Int) : Int :=
  (SI.pt t.rTf * SI.pt s5.lhi[0]! / SI.pt amv * (SI.one + SI.pt s5.lhi[0]! * SI.pt t.yv / SI.pt av) * SI.pt t.edv).hi

/-- the final class data (geometric eps, truncation and deep fuzz) -/
def dataFS (r : R0) (s5 : R5) (a : R6) (t : R10) (data0 : Array CData) (etav av amv : Int) : Array CData :=
  let geo := geoG a t.eps0f t.dene t.thtr0
  let etah := umul (dRyS s5 t av amv) (SQ + t.yh + t.ed) +
    (SI.pt t.rTf * SI.pt s5.lhi[0]! * SI.pt t.yv / SI.pt av * SI.pt t.ed).hi
  (data0.map (fun d => { d with neps := min d.neps (geo d.pos) })).map (fun d =>
    let vert := d.typ ≥ 3
    let etad := if d.pos == r.II + 1 then (if vert then etav else etah) else 0
    let tfz := if vert then t.nfzv else t.tfzh
    let nfz := if vert then t.nfzv else t.nfzh
    { d with al := d.al.map (fun x => TM.addball x (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
             dB := d.du + nfz + etad, neps := (if d.pos == r.II + 1 then geo (r.II + 1) else d.neps) + t.dy })

/-! ### stage 11: (C3) signs, (C4)/(C5) pair loop -/

def sgnC (x : Int) : Int := if x ≥ 0 then 1 else -1
def findCOf (data : Array CData) (typ pos : Nat) : CData := (data.find? (fun d => d.typ == typ && d.pos == pos)).getD default

/-- the m-loop of (C5): the first m ≤ 61 with q55 ra^m + AA rb^m < base (scale 2^Q) -/
def mLoopC (base q55 AA ra rb : Int) : Nat → Int → Int → Nat → Nat
  | 0, _, _, m => m
  | n + 1, pa, pb, m =>
    if base ≤ 0 || umul q55 pa + umul AA pb ≥ base then mLoopC base q55 AA ra rb n (umul pa ra) (umul pb rb) (m + 1) else m

/-- the data of one ordered pair of classes (X, Y): opp, base, F0, pp, q55, AA, ra, rb, m -/
structure PairRes where
  opp : Bool
  base : Int
  F0 : Int
  pp : Int
  q55 : Int
  AA : Int
  ra : Int
  rb : Int
  m : Nat

def pairS (c : Ctx) (a : R6) (dX dY : CData) : PairRes :=
  let p2 := TM.mul c dX.al[0]! dY.al[0]!
  let p4 := TM.mul c dX.al[2]! dY.al[2]!
  let p3 := if dX.typ == 1 || dY.typ == 1 then TM.ofSI 0 else TM.mul c dX.al[1]! dY.al[1]!
  let opp := sideOf dX.typ * sideOf dY.typ < 0
  let q55 := umul dX.q5 dY.q5
  let AA := umul (umul (umul dX.nut dX.neps) dY.nut) dY.neps
  if opp then
    let F0a := TM.lower c (p2 + p4 + p3)
    let pp := TM.lower c (p2 - p4)
    let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
    let nX := dX.nutf
    let nY := dY.nutf
    let FB := TM.lower c FBs - (umul (umul (a.efB + a.thB) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
    let F0 := max F0a FB
    ⟨true, F0, F0, pp, q55, AA, a.r51_3, a.x22_3, mLoopC F0 q55 AA a.r51_3 a.x22_3 61 SQ SQ 0⟩
  else
    let base := TM.lower c (p2 + p4)
    ⟨false, base, 0, 0, q55, AA, a.r51_4, a.x22_4, mLoopC base q55 AA a.r51_4 a.x22_4 61 SQ SQ 0⟩

/-- the aggregates of the pair loop: (wF0, wpp, wsame, m0, need) -/
def pairLoopS (c : Ctx) (a : R6) (data : Array CData) : Int × Int × Int × Nat × Array (Nat × Nat × Nat) :=
  (List.range' 0 data.size).foldl (fun acc iX => (List.range' 0 data.size).foldl (fun acc iY =>
    let pr := pairS c a data[iX]! data[iY]!
    let (wF0, wpp, wsame, m0, need) := acc
    let wF0 := if pr.opp then min wF0 pr.F0 else wF0
    let wpp := if pr.opp then min wpp pr.pp else wpp
    let wsame := if pr.opp then wsame else min wsame pr.base
    (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (iX, iY, if pr.base > 0 then pr.m else 99) else need)) acc)
    (SI.BIG, SI.BIG, SI.BIG, 0, #[])

/-- (C3): the signs and the one-signed checks -/
def signsOkS (r : R0) (data : Array CData) : Bool :=
  let c := r.c
  let dt0 := findCOf data 0 0
  let s2 := sgnC (TM.mid dt0.al[0]!.a0)
  let s4 := sgnC (TM.mid dt0.al[2]!.a0)
  let s3 := sgnC (TM.mid (findCOf data 0 (r.II + 1)).al[1]!.a0)
  data.all (fun d => decide (TM.lower c (TM.smulN s2 d.al[0]!) > 0)) &&
    data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3 * sideOf d.typ) d.al[1]!) > 0)) &&
    data.all (fun d => decide (TM.lower c (TM.smulN s4 d.al[2]!) > 0))

/-! ### stage 12: (C6) direct evaluation below the dominance threshold (op form of the transfer term) -/

def devS (r : R0) (s5 : R5) (t : R10) (data : Array CData) (av amv : Int) (i : Nat) : Int × Int :=
  let d := data[i]!
  let vert := d.typ ≥ 3
  let Sn := s5.lhi[0]!
  let base := if vert then t.dvv else (t.dy, t.RdY)
  let fac := ((SI.one + SI.pt Sn * SI.pt t.yv / SI.pt av) / SI.pt amv * SI.pt t.edv).hi
  let ab := if d.pos == r.II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul Sn fac) else (base.1 + t.ed, base.2 + dRyS s5 t av amv))
    else base
  (umul ab.1 (vnorm r.c d.L1), umul ab.2 (vnorm r.c d.L1))

/-- the state of one (C6) evaluation: (r1, rE, n1, nE, d1c, dEc, neg) -/
abbrev C6St := VT × VT × Int × Int × Int × Int × Nat

def c6StepS (r : R0) (s5 : R5) (phi0 : VT) (data : Array CData) (iX iY : Nat) (dX1 dXE : Int) (stt : C6St) (mm : Nat) :
    Option C6St :=
  let c := r.c
  let (r1, rE, n1, nE, d1c, dEc, neg) := stt
  let upd : Option (VT × VT × Int × Int × Int × Int) :=
    if mm > 0 then
      let y1s := (vtmv c r.PT r.BL #[Kind.S] r1).1
      let yEs := (vtmv c r.PT r.BL #[Kind.S] rE).1
      match qpolyC c (vdot c phi0 y1s[0]!) with
      | none => none
      | some ni =>
        let qup := TM.upper c ni
        let g := umul s5.lhi[0]! qup
        let tr := umul (s5.epsVs + s5.cQs) qup
        let r1' := vsmul c ni y1s[0]!
        let rE' := vsmul c ni yEs[0]!
        some (r1', rE', vnorm c r1', vnorm c rE', umul g d1c + umul tr n1, umul g dEc + umul tr nE)
    else some (r1, rE, n1, nE, d1c, dEc)
  match upd with
  | none => none
  | some (r1, rE, n1, nE, d1c, dEc) =>
    if !(mm == 0 && data[iX]!.typ == data[iY]!.typ && data[iX]!.typ ≤ 2) then
      let lX1 := data[iX]!.L1
      let lXE := data[iX]!.LE
      let nl1X := vnorm c lX1
      let nlEX := vnorm c lXE
      let A := TM.addball (vdot c lXE rE) (umul dXE nE + umul nlEX dEc + umul dXE dEc)
      let B := TM.addball (vdot c lXE r1) (umul dXE n1 + umul nlEX d1c + umul dXE d1c)
      let Cc := TM.addball (vdot c lX1 rE) (umul dX1 nE + umul nl1X dEc + umul dX1 dEc)
      let Dd := TM.addball (vdot c lX1 r1) (umul dX1 n1 + umul nl1X d1c + umul dX1 d1c)
      let mn := TM.lower c (TM.mul c A Dd - TM.mul c B Cc)
      some (r1, rE, n1, nE, d1c, dEc, if !(mn > 0) then neg + 1 else neg)
    else some (r1, rE, n1, nE, d1c, dEc, neg)

/-- (C6): none at a failed rescaling (stage "C6 rescaling"), else some c6ok -/
def c6S (r : R0) (s5 : R5) (a : R6) (t : R10) (data : Array CData) (av amv : Int) (need : Array (Nat × Nat × Nat)) :
    Option Bool :=
  if need.size = 0 then some true else
  if need.any (fun e => e.2.2 > 4) then some false else
  let total := need.toList.foldlM (fun (neg : Nat) (e : Nat × Nat × Nat) =>
    let (iX, iY, mXY) := e
    let (dX1, dXE) := devS r s5 t data av amv iX
    let (d1Y, dEY) := devS r s5 t data av amv iY
    let st0 : C6St := (data[iY]!.L1, data[iY]!.LE, vnorm r.c data[iY]!.L1, vnorm r.c data[iY]!.LE, d1Y, dEY, neg)
    match (List.range' 0 mXY).foldlM (c6StepS r s5 (phi0S r a) data iX iY dX1 dXE) st0 with
    | none => none
    | some stt => some stt.2.2.2.2.2.2) 0
  match total with
  | none => none
  | some neg6 => some (neg6 == 0)

/-! ### stage 13: (C7) same-column pairs (op form) -/

def negcS (r : R0) (s5 : R5) (t : R10) (s : ItSt) : Nat :=
  let c := r.c
  let nl := (Array.range (r.II + 2)).map (fun i => vnorm c s.1[i]!)
  (List.range' 0 (r.II + 2)).foldl (fun acc iL => (List.range' 0 (r.II + 2)).foldl (fun acc iR =>
    let dL := umul (t.dy + (if iL == r.II + 1 then t.ed else 0)) nl[iL]!
    let dR := umul (t.dy + (if iR == r.II + 1 then t.ed else 0)) nl[iR]!
    let e := umul s5.lhi[0]! (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
    let vtl : Array Int := #[s5.epsVs, s5.dTXs, s5.dTXs, s5.dTXYs]
    let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) (e + umul (umul vtl[k]! nl[iL]!) nl[iR]!)
    let vS := v 0
    let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
    if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0

/-! ### stage 14: (C1) parity of φ3 -/

def parS (r : R0) (a : R6) : Int := TM.upper r.c (vdot r.c a.vln[2]! (a.vln[2]!.perm r.st.flip))
def parityOkS (r : R0) (a : R6) : Bool := decide (parS r a < SQ - 2 * umul sq2C a.theta[2]!)

/-! ### the staged verdict -/

/-- the verdict: the stages in the core's order, each check before the next stage (closed ∧ parityOk at the end) -/
def verdictOf (iv : IvData) : Bool :=
  let r := setupS iv
  setupOkR iv r && (
  let f := frameS r
  frameOkR r f && (
  let p := pointS r f
  p.ok && (
  let g := gapsS r f p.lam5
  gapsOkR g && (
  let tc := truncS r
  tc.ok && (
  let s5 := schurS r f p.lam5 g tc
  schurOk1R p.lam5 s5 && schurOk2R s5 && (
  let a := anglesS r f g s5
  angleOkR a && (
  let b := boundS r
  match iterS r a b with
  | none => false
  | some s =>
    match data0S r f a b s with
    | none => false
    | some data0 =>
      let t := classTruncS r tc s5 a b s data0
      truncClassOkR a t && vertNormOkR t && (
      match deepFoldS s5 a t data0 with
      | none => false
      | some (etav, av, amv) =>
        decide (av > 0 && amv > 0) && (
        let dataF := dataFS r s5 a t data0 etav av amv
        let (wF0, wpp, wsame, m0, need) := pairLoopS r.c a dataF
        match c6S r s5 a t dataF av amv need with
        | none => false
        | some c6ok =>
          (s5.orderOk && decide (s5.convLo > 0) && signsOkS r dataF && decide (wpp > 0) && decide (wF0 > 0) &&
            decide (wsame > 0) && (m0 == 0 || c6ok) && negcS r s5 t s == 0 && decide (a.x22_4 < SQ) && decide (m0 ≤ 1)) &&
            parityOkS r a)))))))))

end G2Num.CertSJ3Y
