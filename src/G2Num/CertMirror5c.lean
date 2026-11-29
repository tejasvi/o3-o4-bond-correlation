/-
G2Num.CertMirror5c (definitions only; the cert_of_verdict skeleton for core 5c, part 1 of the mirror): checkInterval of core 5c
(G2Num.PilotF5c) restated as named stage values, so that the statements of cert_of_verdict (G2Num.CertStmts5c) can name every
quantity the verdict computes. Each definition copies the core's text: the lets become definitions of iv, the loops over a fixed
range become maps or folds over List.range', and the early exits become Bool stage checks. Stage M0 of the skeleton (the mirror
lemma) relates these definitions to checkInterval.
Part 1: stage 0 (setup: structure, tables, operator families, frame data), stage 1 (frame: Rayleigh quotients and residuals),
stage 2 (λ5), stage 3 (gaps), stage 4 (truncation constants and CT grid), stage 5 (Schur transfer), stage 6 (frame normalization,
Gram deviation, CT leak, rotation and block angles, ratios).
-/
import G2Num.L5Stmts

namespace G2Num.Cert5c

open G2Num.PilotF5c

/-! ### stage 0: setup -/

def cfOf (iv : IvData) : Cfg :=
  if iv.model == 3 then
    (let SL := G2Num.StripS3.buildStruct3 iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg))
  else
    (let SL := G2Num.StripS.buildStruct iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg))

def stOf (iv : IvData) : States :=
  if iv.model == 3 then statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) else statesOf (G2Num.StripS.buildStruct iv.L P)

def SOf (iv : IvData) : Struct :=
  if iv.model == 3 then structOf3 (G2Num.StripS3.buildStruct3 iv.L P) else structOf (G2Num.StripS.buildStruct iv.L P)

def swpOf (iv : IvData) : Bool := iv.model == 3
def ctxOf (iv : IvData) : Ctx := mkCtx (G2Num.L5.hQ iv)
def kapOf (iv : IvData) : SI := SI.pt iv.kapQ
def cwOf (iv : IvData) : SI := SI.pt iv.cwQ
def kbOf (iv : IvData) : SI := SI.pt iv.kbQ
def IloOf (iv : IvData) : Array SI := G2Num.L5.pairsSI iv.iLo
def IhiOf (iv : IvData) : Array SI := G2Num.L5.pairsSI iv.iHi
def ImidOf (iv : IvData) : Array SI := G2Num.L5.pairsSI iv.iMid

/-- stages "model" and "data not positive" -/
def setupOk (iv : IvData) : Bool :=
  (iv.model == 3 || iv.model == 4) &&
    ((IloOf iv).all (fun x => decide (x.lo > 0)) && (IhiOf iv).all (fun x => decide (x.lo > 0)) &&
      (ImidOf iv).all (fun x => decide (x.lo > 0)) && decide (G2Num.L5.J0Q iv - G2Num.L5.hQ iv > 0))

def B0Of (iv : IvData) : BTab := G2Num.L5.B0of iv (cfOf iv)
def B0sOf (iv : IvData) : BTab := { B0Of iv with W := (B0Of iv).W.map (fun x => x * cwOf iv) }
def BIOf (iv : IvData) : BTab := G2Num.L5.BIof iv (cfOf iv)
def JaOf (iv : IvData) : SI := SI.pt (G2Num.L5.J0Q iv + G2Num.L5.hQ iv)
def JlOf (iv : IvData) : SI := SI.pt (G2Num.L5.J0Q iv - G2Num.L5.hQ iv)
def ksOfC (iv : IvData) : Array SI := G2Num.L5.ksOf iv (cfOf iv)
def PTOf (iv : IvData) : OpFam := buildPT (cfOf iv) (SOf iv) (stOf iv) (B0sOf iv) (kapOf iv) SI.one (swpOf iv)
def BLOf (iv : IvData) : OpFam :=
  buildBL (cfOf iv) (SOf iv) (stOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv) SI.one (swpOf iv)

/-- the frame data v_k(t) = V[k][0] + t V[k][1] + t² V[k][2] (scale 2^P) -/
def VOf (iv : IvData) : Array (Array (Array Int)) :=
  let fr := unpackI iv.frames
  (Array.range 4).map (fun k =>
    (Array.range 3).map (fun b => fr.extract ((3 * k + b) * (cfOf iv).nS) ((3 * k + b + 1) * (cfOf iv).nS)))

def VFOf (iv : IvData) : Array VT :=
  (VOf iv).map (fun vk => ⟨IVec.ofPoint vk[0]!, IVec.ofPoint vk[1]!, IVec.ofPoint vk[2]!, IVec.zero (cfOf iv).nS⟩)

/-! ### stage 1: frame (Rayleigh quotients, residuals) -/

def frSv (iv : IvData) (k : ℕ) : VT := (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.S] (VFOf iv)[k]!).1[0]!
def frNum (iv : IvData) (k : ℕ) : TM := vdot (ctxOf iv) (VFOf iv)[k]! (frSv iv k)
def frDen (iv : IvData) (k : ℕ) : TM := vdot (ctxOf iv) (VFOf iv)[k]! (VFOf iv)[k]!
def frRho (iv : IvData) (k : ℕ) : TM := TM.mul (ctxOf iv) (frNum iv k) (TM.inv (ctxOf iv) (frDen iv k))
def frRk (iv : IvData) (k : ℕ) : Int :=
  let c := ctxOf iv
  let r := (frSv iv k).sub (vsmul c (TM.midTM (frRho iv k)) (VFOf iv)[k]!)
  normUpQ r.c0 + umul c.h (normUpQ r.c1) + umul c.H2 (normUpQ r.c2) + umul c.H3 (normUpQ r.R)

/-- stage "frame norm range" -/
def frameOk (iv : IvData) : Bool := (List.range' 0 4).all (fun k => TM.rangePos (ctxOf iv) (frDen iv k))

/-! ### stage 2: λ5 (Eckart-Young) -/

def CfOf (iv : IvData) : Array (Array Int) := (Array.range 4).map (fun k =>
  let ck := TM.mul (ctxOf iv) (frRho iv k) (TM.inv (ctxOf iv) (frDen iv k))
  #[fdiv (TM.mid ck.a0) SQP, fdiv (TM.mid ck.a1) SQP, fdiv (TM.mid ck.a2) SQP])

def lam5Of (iv : IvData) : Int := (lam5Frob (cfOf iv) (ctxOf iv) (PTOf iv) (BLOf iv) (VOf iv) (CfOf iv)).1

/-! ### stage 3: gaps -/

def denloOf (iv : IvData) (k : ℕ) : Int := TM.lower (ctxOf iv) (frDen iv k)
def sqdOf (iv : IvData) (k : ℕ) : SI := SI.sqrt (SI.pt (denloOf iv k))
def rrOf (iv : IvData) (k : ℕ) : Int := (SI.pt (frRk iv k) / sqdOf iv k).hi

def sepfC (c : Ctx) (a b : TM) : Int :=
  let d := a - b
  let lo := TM.lower c d
  let hi := TM.upper c d
  if (lo > 0 && hi > 0) || (lo < 0 && hi < 0) then ((min lo.natAbs hi.natAbs : Nat) : Int) else 0

def gapOf (iv : IvData) (k : ℕ) : Int :=
  min ((List.range' 0 4).foldl (fun g j => if j != k then min g (sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j) else g)
    SI.BIG) (TM.lower (ctxOf iv) (frRho iv k) - frRk iv k - lam5Of iv)

def disjointOf (iv : IvData) : Bool :=
  (List.range' 0 4).all (fun k => (List.range' (k + 1) (3 - k)).all (fun j =>
    decide (sepfC (ctxOf iv) (frRho iv k) (frRho iv j) > rrOf iv k + rrOf iv j)))

/-- stages "frame norms" and "gaps" -/
def gapsOk (iv : IvData) : Bool :=
  (List.range' 0 4).all (fun k => decide (denloOf iv k > 0)) && (List.range' 0 4).all (fun k => decide (gapOf iv k > 0)) &&
    disjointOf iv

/-! ### stage 4: truncation constants and the CT grid -/

def tcC (iv : IvData) : TC := G2Num.L5.tcOf iv (cfOf iv)
def ctOf (iv : IvData) : CTd := mkCT iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv)

/-- stages "truncation tail ratios" and "CT grid" -/
def truncOk (iv : IvData) : Bool := (tcC iv).ok && (ctOf iv).ok

/-! ### stage 5: Schur transfer -/

def eEupOf (iv : IvData) : Int := (expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))).hi
def scOf (iv : IvData) : Int := (cwOf iv * cwOf iv * cwOf iv * cwOf iv * cwOf iv * SI.pt (eEupOf iv)).hi
def tausOf (iv : IvData) : Int := umul (tcC iv).tauInf (scOf iv)
def rloOf (iv : IvData) (k : ℕ) : Int := TM.lower (ctxOf iv) (frRho iv k)

/-- stage "lam^S not above tau_inf" -/
def schurOk1 (iv : IvData) : Bool :=
  (List.range' 0 4).all (fun k => decide (rloOf iv k > tausOf iv)) && decide (lam5Of iv > tausOf iv) && decide (tausOf iv ≥ 0)

def lam1SupOf (iv : IvData) : Int :=
  (SI.pt (TM.upper (ctxOf iv) (frRho iv 0)) + SI.pt (frRk iv 0) * SI.pt (frRk iv 0) / SI.pt (gapOf iv 0) / SI.pt (denloOf iv 0)).hi
def cQsOf (iv : IvData) : Int := min (umul (tcC iv).cQ (scOf iv)) (SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi
def cQ2Of (iv : IvData) : SI := SI.pt (cQsOf iv) * SI.pt (cQsOf iv)
def lamTOf (iv : IvData) (k : ℕ) : TM :=
  let kt := SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k)
  let tr := cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))
  TM.addball (frRho iv k) (kt + tr).hi
def lam5fullOf (iv : IvData) : Int := max (SI.pt (lam5Of iv) + cQ2Of iv / (SI.pt (lam5Of iv) - SI.pt (tausOf iv))).hi (tausOf iv)
def convLoOf (iv : IvData) : Int := TM.lower (ctxOf iv) (lamTOf iv 1 + lamTOf iv 3 - TM.smulN 2 (lamTOf iv 2))
def lloOf (iv : IvData) (k : ℕ) : Int := TM.lower (ctxOf iv) (lamTOf iv k)
def lhiOf (iv : IvData) (k : ℕ) : Int := TM.upper (ctxOf iv) (lamTOf iv k)

/-- stage "lamT not above tau_inf" -/
def schurOk2 (iv : IvData) : Bool := (List.range' 0 4).all (fun k => decide (lloOf iv k > tausOf iv))

/-- (C1) ordering of the verdict -/
def orderOkOf (iv : IvData) : Bool :=
  decide (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) > 0) && decide (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) > 0) &&
    decide (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) > 0) && decide (lloOf iv 3 > lam5fullOf iv)

/-! ### stage 6: frame normalization, Gram deviation, CT leak, rotation and block angles -/

def nrm2Of (iv : IvData) (k : ℕ) : TM := TM.invsqrt (ctxOf iv) (frDen iv k)

def ef2Of (iv : IvData) : Int :=
  (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
    let c := ctxOf iv
    let g0 := TM.mul c (TM.mul c (vdot c (VFOf iv)[k]! (VFOf iv)[l]!) (nrm2Of iv k)) (nrm2Of iv l)
    let g := if k == l then g0 - TM.ofSI 1 else g0
    let mg : Int := ((max (TM.lower c g).natAbs (TM.upper c g).natAbs : Nat) : Int)
    a + umul mg mg) a) 0

def efOf (iv : IvData) : Int := (SI.sqrt (SI.pt (ef2Of iv))).hi
def vlnOf (iv : IvData) (l : ℕ) : VT := vsmul (ctxOf iv) (nrm2Of iv l) (VFOf iv)[l]!
def bvOf (iv : IvData) (l : ℕ) : Int := umul (beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax) (scOf iv)
def thDKOf (iv : IvData) (k : ℕ) : Int := (SI.pt (frRk iv k) / SI.pt (gapOf iv k) / sqdOf iv k).hi
def schurOf (iv : IvData) (k : ℕ) : Int := (cQ2Of iv / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) / SI.pt (gapOf iv k)).hi
def thTrOf (iv : IvData) (k : ℕ) : Int :=
  ((SI.pt (bvOf iv k) + SI.pt (cQsOf iv) * (SI.pt (thDKOf iv k) + SI.pt (schurOf iv k))) / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) +
    SI.pt (schurOf iv k)).hi
def thetaOf (iv : IvData) (k : ℕ) : Int := thDKOf iv k + thTrOf iv k
def resBOf (iv : IvData) : Int :=
  (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0))).hi
def deltaBOf (iv : IvData) : Int :=
  min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) - 2 * resBOf iv

/-- stages "block separation" and "frame Gram deviation" -/
def angleOk (iv : IvData) : Bool := decide (deltaBOf iv > 0) && decide (2 * efOf iv < SQ)

def s1efOf (iv : IvData) : SI := SI.sqrt (SI.one - SI.pt (efOf iv))
def thBDKOf (iv : IvData) : Int := (SI.pt (resBOf iv) / s1efOf iv / SI.pt (deltaBOf iv)).hi
def schurBOf (iv : IvData) : Int := (cQ2Of iv / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) / SI.pt (deltaBOf iv)).hi
def bBOf (iv : IvData) : Int :=
  (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1)) (bvOf iv (i + 1))) 0)) / s1efOf iv).hi
def thBtrOf (iv : IvData) : Int :=
  ((SI.pt (bBOf iv) + SI.pt (cQsOf iv) * (SI.pt (thBDKOf iv) + SI.pt (schurBOf iv))) / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) +
    SI.pt (schurBOf iv)).hi
def r21Of (iv : IvData) : Int := (SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0)).hi
def r51_4Of (iv : IvData) : Int := (SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 3)).hi
def r51_3Of (iv : IvData) : Int := (SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 2)).hi
def x22_4Of (iv : IvData) : Int := (SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 3)).hi
def x22_3Of (iv : IvData) : Int := (SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 2)).hi

end G2Num.Cert5c
