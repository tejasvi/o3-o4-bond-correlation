/-
G2Num.PilotFullCore5dA (core 5d, part A; namespace G2Num.PilotF5d; core Lean only, no Mathlib, no proofs). Core 5d is the staged form
of core 5c (the approval 2026-11-28, option 1 after the M0 measurement): the verdict of the staged mirror G2Num.Cert5c.verdictOf
(CertMirror5c / 5cb / 5cc, which restate core 5c's checkInterval stage by stage), evaluated with every shared value computed once.
Each stage is a function from the previous stage's record to the next record; each field is the body of the mirror definition of the
same name, with the mirror's calls of earlier definitions replaced by the fields (or accessors) of earlier records. Values indexed by
k < 4 (frames) are arrays with accessor functions whose branch k ≥ 4 recomputes the body, so that an accessor equals the mirror
definition for every k. The arithmetic is core 5c's (G2Num.PilotFullCore5c, unchanged and imported for its types and operations), so
the verdicts are those of core 5c; the fail-safe audit of core 5c carries over unchanged. M0 (the staged verdict equals verdictOf) is
proved in a separate kernel-only module.
Part A: the L5 helpers (copies of G2Num.L5's J0Q, hQ, pairsSI, B0of, BIof, ksOf, tcOf, same bodies), stage 0 (setup), stage 1 (frame),
stage 2 (λ5), stage 3 (gaps), stage 4 (truncation, CT grid), stage 5 (Schur transfer), stage 6 (angles).
-/
import G2Num.PilotFullCore5c

set_option autoImplicit false

namespace G2Num.PilotF5d

open G2Num.PilotF5c

/-! ### copies of the L5 helpers -/

def J0Q5 (iv : IvData) : Int := (iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int)
def hQ5 (iv : IvData) : Int := (iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int)
def pairsSI5 (d : PackedData) : Array SI :=
  let a := unpackI d
  (Array.range (a.size / 2)).map (fun i => (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI))
def B0of5 (iv : IvData) (cf : Cfg) : BTab := besselTab iv.model (J0Q5 iv) (J0Q5 iv) (pairsSI5 iv.iMid) (pairsSI5 iv.iMid) cf.LV
def BIof5 (iv : IvData) (cf : Cfg) : BTab :=
  besselTab iv.model (J0Q5 iv - hQ5 iv) (J0Q5 iv + hQ5 iv) (pairsSI5 iv.iLo) (pairsSI5 iv.iHi) cf.AE
def ksOf5 (iv : IvData) (cf : Cfg) : Array SI :=
  (Array.range (cf.AEX + 1)).map (fun l => if iv.model == 3 then (pairsSI5 iv.iHi)[l]! else
    (2 : SI) * (pairsSI5 iv.iHi)[l + 1]! / SI.pt (J0Q5 iv + hQ5 iv))
def tcOf5 (iv : IvData) (cf : Cfg) : TC :=
  truncConsts iv.model cf (ksOf5 iv cf) (BIof5 iv cf) (SI.pt (J0Q5 iv + hQ5 iv)) (SI.pt (J0Q5 iv - hQ5 iv))

/-! ### stage 0: setup -/

/-- stages "model" and "data not positive" (mirror setupOk) -/
def setupOk5 (iv : IvData) : Bool :=
  (iv.model == 3 || iv.model == 4) &&
    ((pairsSI5 iv.iLo).all (fun x => decide (x.lo > 0)) && (pairsSI5 iv.iHi).all (fun x => decide (x.lo > 0)) &&
      (pairsSI5 iv.iMid).all (fun x => decide (x.lo > 0)) && decide (J0Q5 iv - hQ5 iv > 0))

/-- the structure data, built once (mirror cfOf, stOf, SOf) -/
def splitOf (iv : IvData) : Cfg × States × Struct :=
  if iv.model == 3 then
    let SL := G2Num.StripS3.buildStruct3 iv.L P
    (⟨iv.L, SL.nS, SL.nH⟩, statesOf3 SL, structOf3 SL)
  else
    let SL := G2Num.StripS.buildStruct iv.L P
    (⟨iv.L, SL.nS, SL.nH⟩, statesOf SL, structOf SL)

structure R0 where
  iv : IvData
  c : Ctx
  cf : Cfg
  st : States
  S : Struct
  swp : Bool
  kap : SI
  cw : SI
  kb : SI
  B0 : BTab
  B0s : BTab
  BI : BTab
  Ja : SI
  Jl : SI
  ks : Array SI
  PT : OpFam
  BL : OpFam
  V : Array (Array (Array Int))
  VF : Array VT

def r0Of (iv : IvData) (cf : Cfg) (st : States) (S : Struct) : R0 :=
  let c := mkCtx (hQ5 iv)
  let swp := iv.model == 3
  let kap := SI.pt iv.kapQ
  let cw := SI.pt iv.cwQ
  let kb := SI.pt iv.kbQ
  let B0 := B0of5 iv cf
  let B0s : BTab := { B0 with W := B0.W.map (fun x => x * cw) }
  let BI := BIof5 iv cf
  let V := (let fr := unpackI iv.frames
    (Array.range 4).map (fun k => (Array.range 3).map (fun b => fr.extract ((3 * k + b) * cf.nS) ((3 * k + b + 1) * cf.nS))))
  { iv := iv, c := c, cf := cf, st := st, S := S, swp := swp, kap := kap, cw := cw, kb := kb, B0 := B0, B0s := B0s, BI := BI,
    Ja := SI.pt (J0Q5 iv + hQ5 iv), Jl := SI.pt (J0Q5 iv - hQ5 iv), ks := ksOf5 iv cf,
    PT := buildPT cf S st B0s kap SI.one swp, BL := buildBL cf S st c B0s BI kap SI.one swp, V := V,
    VF := V.map (fun vk => ⟨IVec.ofPoint vk[0]!, IVec.ofPoint vk[1]!, IVec.ofPoint vk[2]!, IVec.zero cf.nS⟩) }

/-! ### stage 1: frame -/

structure R1 where
  p : R0
  frSvA : Array VT
  frNumA : Array TM
  frDenA : Array TM
  frRhoA : Array TM
  frRkA : Array Int

/-- the residual bound of a frame vector from its S-image and Rayleigh quotient (mirror frRk's body) -/
def rkOf (c : Ctx) (Sv : VT) (rho : TM) (v : VT) : Int :=
  let r := Sv.sub (vsmul c (TM.midTM rho) v)
  normUpQ r.c0 + umul c.h (normUpQ r.c1) + umul c.H2 (normUpQ r.c2) + umul c.H3 (normUpQ r.R)

def r1Of (e : R0) : R1 :=
  let c := e.c
  let sv := (Array.range 4).map (fun k => (vtmv c e.PT e.BL #[Kind.S] e.VF[k]!).1[0]!)
  let nu := (Array.range 4).map (fun k => vdot c e.VF[k]! sv[k]!)
  let de := (Array.range 4).map (fun k => vdot c e.VF[k]! e.VF[k]!)
  let rh := (Array.range 4).map (fun k => TM.mul c nu[k]! (TM.inv c de[k]!))
  { p := e, frSvA := sv, frNumA := nu, frDenA := de, frRhoA := rh,
    frRkA := (Array.range 4).map (fun k => rkOf c sv[k]! rh[k]! e.VF[k]!) }

def frSvF (e : R1) (k : Nat) : VT := if k < 4 then e.frSvA[k]! else (vtmv e.p.c e.p.PT e.p.BL #[Kind.S] e.p.VF[k]!).1[0]!
def frNumF (e : R1) (k : Nat) : TM := if k < 4 then e.frNumA[k]! else vdot e.p.c e.p.VF[k]! (frSvF e k)
def frDenF (e : R1) (k : Nat) : TM := if k < 4 then e.frDenA[k]! else vdot e.p.c e.p.VF[k]! e.p.VF[k]!
def frRhoF (e : R1) (k : Nat) : TM :=
  if k < 4 then e.frRhoA[k]! else TM.mul e.p.c (frNumF e k) (TM.inv e.p.c (frDenF e k))
def frRkF (e : R1) (k : Nat) : Int := if k < 4 then e.frRkA[k]! else rkOf e.p.c (frSvF e k) (frRhoF e k) e.p.VF[k]!

/-- stage "frame norm range" -/
def frameOk5 (e : R1) : Bool := (List.range' 0 4).all (fun k => TM.rangePos e.p.c (frDenF e k))

/-! ### stage 2: λ5; stage 3: gaps -/

structure R2 where
  p : R1
  lam5 : Int
  denloA : Array Int
  sqdA : Array SI
  rrA : Array Int
  gapA : Array Int

def sepf5 (c : Ctx) (a b : TM) : Int :=
  let d := a - b
  let lo := TM.lower c d
  let hi := TM.upper c d
  if (lo > 0 && hi > 0) || (lo < 0 && hi < 0) then ((min lo.natAbs hi.natAbs : Nat) : Int) else 0

def gapBody (e : R1) (rr : Nat → Int) (lam5 : Int) (k : Nat) : Int :=
  min ((List.range' 0 4).foldl (fun g j => if j != k then min g (sepf5 e.p.c (frRhoF e k) (frRhoF e j) - rr j) else g) SI.BIG)
    (TM.lower e.p.c (frRhoF e k) - frRkF e k - lam5)

def r2Of (e : R1) : R2 :=
  let c := e.p.c
  let Cf := (Array.range 4).map (fun k =>
    let ck := TM.mul c (frRhoF e k) (TM.inv c (frDenF e k))
    #[fdiv (TM.mid ck.a0) SQP, fdiv (TM.mid ck.a1) SQP, fdiv (TM.mid ck.a2) SQP])
  let lam5 := (lam5Frob e.p.cf c e.p.PT e.p.BL e.p.V Cf).1
  let dl := (Array.range 4).map (fun k => TM.lower c (frDenF e k))
  let sq := (Array.range 4).map (fun k => SI.sqrt (SI.pt dl[k]!))
  let rr := (Array.range 4).map (fun k => (SI.pt (frRkF e k) / sq[k]!).hi)
  let rrL : Nat → Int := fun k => if k < 4 then rr[k]! else (SI.pt (frRkF e k) / SI.sqrt (SI.pt (TM.lower c (frDenF e k)))).hi
  { p := e, lam5 := lam5, denloA := dl, sqdA := sq, rrA := rr, gapA := (Array.range 4).map (fun k => gapBody e rrL lam5 k) }

def denloF (e : R2) (k : Nat) : Int := if k < 4 then e.denloA[k]! else TM.lower e.p.p.c (frDenF e.p k)
def sqdF (e : R2) (k : Nat) : SI := if k < 4 then e.sqdA[k]! else SI.sqrt (SI.pt (denloF e k))
def rrF (e : R2) (k : Nat) : Int := if k < 4 then e.rrA[k]! else (SI.pt (frRkF e.p k) / sqdF e k).hi
def gapF (e : R2) (k : Nat) : Int := if k < 4 then e.gapA[k]! else gapBody e.p (rrF e) e.lam5 k

def disjoint5 (e : R2) : Bool :=
  (List.range' 0 4).all (fun k => (List.range' (k + 1) (3 - k)).all (fun j =>
    decide (sepf5 e.p.p.c (frRhoF e.p k) (frRhoF e.p j) > rrF e k + rrF e j)))

/-- stages "frame norms" and "gaps" -/
def gapsOk5 (e : R2) : Bool :=
  (List.range' 0 4).all (fun k => decide (denloF e k > 0)) && (List.range' 0 4).all (fun k => decide (gapF e k > 0)) &&
    disjoint5 e

/-! ### stage 4: truncation constants and the CT grid; stage 5: Schur transfer -/

structure R3 where
  p : R2
  tc : TC
  ct : CTd
  sc : Int
  taus : Int
  lam1Sup : Int
  cQs : Int
  cQ2 : SI
  lamTA : Array TM
  lam5full : Int

def lamTBody (e : R2) (taus : Int) (cQ2 : SI) (k : Nat) : TM :=
  let kt := SI.pt (frRkF e.p k) * SI.pt (frRkF e.p k) / SI.pt (gapF e k) / SI.pt (denloF e k)
  let tr := cQ2 / (SI.pt (TM.lower e.p.p.c (frRhoF e.p k)) - SI.pt taus)
  TM.addball (frRhoF e.p k) (kt + tr).hi

def r3Of (e : R2) : R3 :=
  let e0 := e.p.p
  let tc := tcOf5 e0.iv e0.cf
  let ct := mkCT e0.iv.model e0.cf e0.ks tc.kapt e0.Ja (unpackI e0.iv.grid) e0.st
  let eEup := (expPt (cdQ (SI.mag e0.kap * hQ5 e0.iv))).hi
  let sc : Int := (e0.cw * e0.cw * e0.cw * e0.cw * e0.cw * SI.pt eEup).hi
  let taus := umul tc.tauInf sc
  let lam1Sup := (SI.pt (TM.upper e0.c (frRhoF e.p 0)) + SI.pt (frRkF e.p 0) * SI.pt (frRkF e.p 0) / SI.pt (gapF e 0) /
    SI.pt (denloF e 0)).hi
  let cQs := min (umul tc.cQ sc) (SI.sqrt (SI.pt lam1Sup * SI.pt taus)).hi
  let cQ2 := SI.pt cQs * SI.pt cQs
  { p := e, tc := tc, ct := ct, sc := sc, taus := taus, lam1Sup := lam1Sup, cQs := cQs, cQ2 := cQ2,
    lamTA := (Array.range 4).map (fun k => lamTBody e taus cQ2 k),
    lam5full := max (SI.pt e.lam5 + cQ2 / (SI.pt e.lam5 - SI.pt taus)).hi taus }

def lamTF (e : R3) (k : Nat) : TM := if k < 4 then e.lamTA[k]! else lamTBody e.p e.taus e.cQ2 k
def rloF (e : R3) (k : Nat) : Int := TM.lower e.p.p.p.c (frRhoF e.p.p k)
def lloF (e : R3) (k : Nat) : Int := TM.lower e.p.p.p.c (lamTF e k)
def lhiF (e : R3) (k : Nat) : Int := TM.upper e.p.p.p.c (lamTF e k)
def convLo5 (e : R3) : Int := TM.lower e.p.p.p.c (lamTF e 1 + lamTF e 3 - TM.smulN 2 (lamTF e 2))

/-- stages "truncation tail ratios" and "CT grid" -/
def truncOk5 (e : R3) : Bool := e.tc.ok && e.ct.ok

/-- stage "lam^S not above tau_inf" -/
def schurOk15 (e : R3) : Bool :=
  (List.range' 0 4).all (fun k => decide (rloF e k > e.taus)) && decide (e.p.lam5 > e.taus) && decide (e.taus ≥ 0)

/-- stage "lamT not above tau_inf" -/
def schurOk25 (e : R3) : Bool := (List.range' 0 4).all (fun k => decide (lloF e k > e.taus))

/-- (C1) ordering of the verdict -/
def orderOk5 (e : R3) : Bool :=
  decide (TM.lower e.p.p.p.c (lamTF e 0 - lamTF e 1) > 0) && decide (TM.lower e.p.p.p.c (lamTF e 1 - lamTF e 2) > 0) &&
    decide (TM.lower e.p.p.p.c (lamTF e 2 - lamTF e 3) > 0) && decide (lloF e 3 > e.lam5full)

/-! ### stage 6: frame normalization, Gram deviation, CT leak, rotation and block angles -/

structure R4 where
  p : R3
  nrm2A : Array TM
  ef : Int
  vlnA : Array VT
  bvA : Array Int
  thDKA : Array Int
  schurA : Array Int
  thTrA : Array Int
  resB : Int
  deltaB : Int

def thDKBody (e : R3) (k : Nat) : Int := (SI.pt (frRkF e.p.p k) / SI.pt (gapF e.p k) / sqdF e.p k).hi
def schurBody (e : R3) (k : Nat) : Int := (e.cQ2 / (SI.pt (lloF e k) - SI.pt e.taus) / SI.pt (gapF e.p k)).hi
def thTrBody (e : R3) (bv : Int) (k : Nat) : Int :=
  ((SI.pt bv + SI.pt e.cQs * (SI.pt (thDKBody e k) + SI.pt (schurBody e k))) / (SI.pt (lloF e k) - SI.pt e.taus) +
    SI.pt (schurBody e k)).hi

def r4Of (e : R3) : R4 :=
  let e0 := e.p.p.p
  let c := e0.c
  let nrm2 := (Array.range 4).map (fun k => TM.invsqrt c (frDenF e.p.p k))
  let nrm2L : Nat → TM := fun k => if k < 4 then nrm2[k]! else TM.invsqrt c (frDenF e.p.p k)
  let ef2 := (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
    let g0 := TM.mul c (TM.mul c (vdot c e0.VF[k]! e0.VF[l]!) (nrm2L k)) (nrm2L l)
    let g := if k == l then g0 - TM.ofSI 1 else g0
    let mg : Int := ((max (TM.lower c g).natAbs (TM.upper c g).natAbs : Nat) : Int)
    a + umul mg mg) a) 0
  let vln := (Array.range 4).map (fun l => vsmul c (nrm2L l) e0.VF[l]!)
  let bv := (Array.range 4).map (fun l => umul (beta e.ct (vrange c vln[l]!).absMax) e.sc)
  let rrS := (List.range' 0 3).foldl (fun a i => a + umul (rrF e.p (i + 1)) (rrF e.p (i + 1))) 0
  let resB := (SI.sqrt (SI.pt rrS)).hi
  { p := e, nrm2A := nrm2, ef := (SI.sqrt (SI.pt ef2)).hi, vlnA := vln, bvA := bv,
    thDKA := (Array.range 4).map (fun k => thDKBody e k), schurA := (Array.range 4).map (fun k => schurBody e k),
    thTrA := (Array.range 4).map (fun k => thTrBody e bv[k]! k), resB := resB,
    deltaB := min (TM.lower c (lamTF e 0 - lamTF e 1)) (lloF e 3 - e.lam5full) - 2 * resB }

def nrm2F (e : R4) (k : Nat) : TM := if k < 4 then e.nrm2A[k]! else TM.invsqrt e.p.p.p.p.c (frDenF e.p.p.p k)
def vlnF (e : R4) (l : Nat) : VT := if l < 4 then e.vlnA[l]! else vsmul e.p.p.p.p.c (nrm2F e l) e.p.p.p.p.VF[l]!
def bvF (e : R4) (l : Nat) : Int :=
  if l < 4 then e.bvA[l]! else umul (beta e.p.ct (vrange e.p.p.p.p.c (vlnF e l)).absMax) e.p.sc
def thDKF (e : R4) (k : Nat) : Int := if k < 4 then e.thDKA[k]! else thDKBody e.p k
def schurF (e : R4) (k : Nat) : Int := if k < 4 then e.schurA[k]! else schurBody e.p k
def thTrF (e : R4) (k : Nat) : Int := if k < 4 then e.thTrA[k]! else thTrBody e.p (bvF e k) k
def thetaF (e : R4) (k : Nat) : Int := thDKF e k + thTrF e k

/-- stages "block separation" and "frame Gram deviation" -/
def angleOk5 (e : R4) : Bool := decide (e.deltaB > 0) && decide (2 * e.ef < SQ)

def s1ef5 (e : R4) : SI := SI.sqrt (SI.one - SI.pt e.ef)
def thBDK5 (e : R4) : Int := (SI.pt e.resB / s1ef5 e / SI.pt e.deltaB).hi
def schurB5 (e : R4) : Int := (e.p.cQ2 / (SI.pt (lloF e.p 3) - SI.pt e.p.taus) / SI.pt e.deltaB).hi
def bB5 (e : R4) : Int :=
  (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvF e (i + 1)) (bvF e (i + 1))) 0)) / s1ef5 e).hi
def thBtr5 (e : R4) : Int :=
  ((SI.pt (bB5 e) + SI.pt e.p.cQs * (SI.pt (thBDK5 e) + SI.pt (schurB5 e))) / (SI.pt (lloF e.p 3) - SI.pt e.p.taus) +
    SI.pt (schurB5 e)).hi
def r215 (e : R4) : Int := (SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0)).hi
def r51_45 (e : R4) : Int := (SI.pt e.p.lam5full / SI.pt (lloF e.p 3)).hi
def r51_35 (e : R4) : Int := (SI.pt e.p.lam5full / SI.pt (lloF e.p 2)).hi
def x22_45 (e : R4) : Int := (SI.pt (lhiF e.p 1) * SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0) / SI.pt (lloF e.p 3)).hi
def x22_35 (e : R4) : Int := (SI.pt (lhiF e.p 1) * SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0) / SI.pt (lloF e.p 2)).hi

end G2Num.PilotF5d
