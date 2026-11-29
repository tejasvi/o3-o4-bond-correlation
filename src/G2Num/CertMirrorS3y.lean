-- G2Num.CertMirrorS3y: generated from G2Num.CertMirrorS3c (sha256 66a5cb50), namespace G2Num.CertS3c -> G2Num.CertS3y: part 1 (stages 0-6) of the small-J N = 3 mirror over the fixed core (part 1 has no bIt).
/-
G2Num.CertMirrorS3c (definitions only; generated from G2Num.CertMirror5c): the staged mirror of the
small-J core c (G2Num.PilotSmallJ3c, namespace PilotS3c, N = 3, op mode), part 1: checkInterval restated as named stage values, as
the 5c mirror does for core 5c. Differences from the 5c mirror (those of the small-J checkInterval): the structure buildStructV L L P,
model 4 with iv.II >= 1 and the stage "data size"; the frame point data mu, r0, den0; lambda_5 by pointMinMax (stage pointOk);
the op-mode truncation constants (L5S.tcOfS) and no Combes-Thomas grid; eps_v, dTX, dTXY (scaled) where the small-J core adds them.
Part 1: stages 0-6.
-/
import G2Num.L5StmtsS3c

namespace G2Num.CertS3y

open G2Num.PilotS3c

/-! ### stage 0: setup -/

def cfOf (iv : IvData) : Cfg := let SL := G2Num.StripS3v.buildStruct3V iv.L iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg)
def stOf (iv : IvData) : States := statesOf3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P)
def SOf (iv : IvData) : Struct := structOf3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P)

def swpOf (iv : IvData) : Bool := iv.model == 3
def ctxOf (iv : IvData) : Ctx := mkCtx (G2Num.L5S3.hQs3 iv)
def kapOf (iv : IvData) : SI := SI.pt iv.kapQ
def cwOf (iv : IvData) : SI := SI.pt iv.cwQ
def kbOf (iv : IvData) : SI := SI.pt iv.kbQ
def IloOf (iv : IvData) : Array SI := G2Num.L5S3.pairsSIs3 iv.iLo
def IhiOf (iv : IvData) : Array SI := G2Num.L5S3.pairsSIs3 iv.iHi
def ImidOf (iv : IvData) : Array SI := G2Num.L5S3.pairsSIs3 iv.iMid

/-- stages "model", "data size" and "data not positive" -/
def setupOk (iv : IvData) : Bool :=
  (iv.model == 3 && decide (iv.II ≥ 1)) &&
    ((decide ((IloOf iv).size ≥ (cfOf iv).AE + 3) && decide ((IhiOf iv).size ≥ (cfOf iv).AE + 3) &&
        decide ((ImidOf iv).size ≥ (cfOf iv).LV + 3) && decide (iv.j0Exp ≤ Q) && decide (iv.hExp ≤ Q) &&
        (unpackI iv.frames).size == 12 * (cfOf iv).nS) &&
      ((IloOf iv).all (fun x => decide (x.lo > 0)) && (IhiOf iv).all (fun x => decide (x.lo > 0)) &&
        (ImidOf iv).all (fun x => decide (x.lo > 0)) && decide (G2Num.L5S3.J0Qs3 iv - G2Num.L5S3.hQs3 iv > 0)))

def B0Of (iv : IvData) : BTab := G2Num.L5S3.B0ofS3 iv (cfOf iv)
def B0sOf (iv : IvData) : BTab := { B0Of iv with W := (B0Of iv).W.map (fun x => x * cwOf iv) }
def BIOf (iv : IvData) : BTab := G2Num.L5S3.BIofS3 iv (cfOf iv)
def JaOf (iv : IvData) : SI := SI.pt (G2Num.L5S3.J0Qs3 iv + G2Num.L5S3.hQs3 iv)
def JlOf (iv : IvData) : SI := SI.pt (G2Num.L5S3.J0Qs3 iv - G2Num.L5S3.hQs3 iv)
def ksOfC (iv : IvData) : Array SI := G2Num.L5S3.ksOfS3 iv (cfOf iv)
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

/-! ### stage 1b: the frame point data at J0 (shift mu_k, residual bound r0_k, |p_k|^2 lower end) -/

def musOf (iv : IvData) : Array Int := (Array.range 4).map (fun k => TM.mid (frRho iv k).a0)
def r0sOf (iv : IvData) : Array Int := (Array.range 4).map (fun k =>
  normUpQ ((frSv iv k).sub (vsmul (ctxOf iv) (TM.midTM (frRho iv k)) (VFOf iv)[k]!)).c0)
def den0sOf (iv : IvData) : Array Int := (Array.range 4).map (fun k => (frDen iv k).a0.lo)

/-! ### stage 2: λ5 over I by min-max on the frame complement, rank-m Eckart-Young point enclosures (pointMinMax) -/

def VmOf (iv : IvData) : Array (Array Int) :=
  let vA := unpackI iv.vecs
  (Array.range iv.m).map (fun k => vA.extract (k * (cfOf iv).nS) ((k + 1) * (cfOf iv).nS))
def LamOf (iv : IvData) : Array Int := unpackI iv.lamv
def prOf (iv : IvData) : PointRes :=
  pointMinMax (cfOf iv) (ctxOf iv) (PTOf iv) (BLOf iv) ((VOf iv).map (·[0]!)) (VmOf iv) (LamOf iv) (musOf iv) (r0sOf iv) (den0sOf iv)

/-- the stages of pointMinMax (point data shape and order, point Gram deviation, point gaps, ...) -/
def pointOk (iv : IvData) : Bool := (prOf iv).ok

def lam5Of (iv : IvData) : Int := (prOf iv).lam5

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

/-! ### stage 4: truncation constants (op mode) -/

def tcC (iv : IvData) : TC := G2Num.L5S3.tcOfS3 iv (cfOf iv)

/-- stage "truncation tail ratios" -/
def truncOk (iv : IvData) : Bool := (tcC iv).ok

/-! ### stage 5: Schur transfer -/

def eEupOf (iv : IvData) : Int := (expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5S3.hQs3 iv))).hi
def scOf (iv : IvData) : Int := (cwOf iv * cwOf iv * cwOf iv * cwOf iv * cwOf iv * SI.pt (eEupOf iv)).hi
def tausOf (iv : IvData) : Int := umul (tcC iv).tauInf (scOf iv)
def epsVsOf (iv : IvData) : Int := umul (tcC iv).epsV (scOf iv)
def dTXsOf (iv : IvData) : Int := umul (tcC iv).dTX (scOf iv)
def dTXYsOf (iv : IvData) : Int := umul (tcC iv).dTXY (scOf iv)
def rloOf (iv : IvData) (k : ℕ) : Int := TM.lower (ctxOf iv) (frRho iv k)

/-- stage "lam^S not above tau_inf" -/
def schurOk1 (iv : IvData) : Bool :=
  (List.range' 0 4).all (fun k => decide (rloOf iv k > tausOf iv)) && decide (lam5Of iv > tausOf iv) && decide (tausOf iv ≥ 0)

def lam1SupOf (iv : IvData) : Int :=
  (SI.pt (TM.upper (ctxOf iv) (frRho iv 0)) + SI.pt (frRk iv 0) * SI.pt (frRk iv 0) / SI.pt (gapOf iv 0) / SI.pt (denloOf iv 0)).hi
def cQsOf (iv : IvData) : Int := min (umul (tcC iv).cQ (scOf iv)) (SI.sqrt (SI.pt (lam1SupOf iv + epsVsOf iv) * SI.pt (tausOf iv))).hi
def cQ2Of (iv : IvData) : SI := SI.pt (cQsOf iv) * SI.pt (cQsOf iv)
def lamTOf (iv : IvData) (k : ℕ) : TM :=
  let kt := SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k)
  let tr := SI.pt (epsVsOf iv) + cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))
  TM.addball (frRho iv k) (kt + tr).hi
def lam5fullOf (iv : IvData) : Int :=
  max (SI.pt (lam5Of iv) + SI.pt (epsVsOf iv) + cQ2Of iv / (SI.pt (lam5Of iv) - SI.pt (tausOf iv))).hi (tausOf iv)
def convLoOf (iv : IvData) : Int := TM.lower (ctxOf iv) (lamTOf iv 1 + lamTOf iv 3 - TM.smulN 2 (lamTOf iv 2))
def lloOf (iv : IvData) (k : ℕ) : Int := TM.lower (ctxOf iv) (lamTOf iv k)
def lhiOf (iv : IvData) (k : ℕ) : Int := TM.upper (ctxOf iv) (lamTOf iv k)

/-- stage "lamT not above tau_inf" -/
def schurOk2 (iv : IvData) : Bool := (List.range' 0 4).all (fun k => decide (lloOf iv k > tausOf iv))

/-- (C1) ordering of the verdict -/
def orderOkOf (iv : IvData) : Bool :=
  decide (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) > 0) && decide (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) > 0) &&
    decide (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) > 0) && decide (lloOf iv 3 > lam5fullOf iv)

/-! ### stage 6: frame normalization, Gram deviation, rotation and block angles (op form, no Combes-Thomas leak) -/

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
def thDKOf (iv : IvData) (k : ℕ) : Int := (SI.pt (frRk iv k) / SI.pt (gapOf iv k) / sqdOf iv k).hi
def schurOf (iv : IvData) (k : ℕ) : Int :=
  ((SI.pt (epsVsOf iv) + cQ2Of iv / (SI.pt (lloOf iv k) - SI.pt (tausOf iv))) / SI.pt (gapOf iv k)).hi
def thTrOf (iv : IvData) (k : ℕ) : Int := (SI.pt (cQsOf iv) / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) + SI.pt (schurOf iv k)).hi
def thetaOf (iv : IvData) (k : ℕ) : Int := thDKOf iv k + thTrOf iv k
def resBOf (iv : IvData) : Int :=
  (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0))).hi
def deltaBOf (iv : IvData) : Int :=
  min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) - 2 * resBOf iv

/-- stages "block separation" and "frame Gram deviation" -/
def angleOk (iv : IvData) : Bool := decide (deltaBOf iv > 0) && decide (2 * efOf iv < SQ)

def s1efOf (iv : IvData) : SI := SI.sqrt (SI.one - SI.pt (efOf iv))
def thBDKOf (iv : IvData) : Int := (SI.pt (resBOf iv) / s1efOf iv / SI.pt (deltaBOf iv)).hi
def schurBOf (iv : IvData) : Int :=
  ((SI.pt (epsVsOf iv) + cQ2Of iv / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv))) / SI.pt (deltaBOf iv)).hi
def thBtrOf (iv : IvData) : Int := (SI.pt (cQsOf iv) / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) + SI.pt (schurBOf iv)).hi
def r21Of (iv : IvData) : Int := (SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0)).hi
def r51_4Of (iv : IvData) : Int := (SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 3)).hi
def r51_3Of (iv : IvData) : Int := (SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 2)).hi
def x22_4Of (iv : IvData) : Int := (SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 3)).hi
def x22_3Of (iv : IvData) : Int := (SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 2)).hi

end G2Num.CertS3y
