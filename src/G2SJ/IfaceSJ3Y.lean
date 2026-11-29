/-
G2SJ.IfaceSJ3Y (statements only; the approval 2026-11-28,: the two T3 facts that the
N = 3 port of the N = 4 stage proofs (T1) takes as named hypotheses beyond the stage statements of G2SJ.Spec3y (stmt_S0_vtmv,
stmt_S0_applyK, stmt_S0_dense, stmt_S1_frame, stmt_flip_SJ3, taken as they are). the authors prove them (T3: S0, S1 and flip at
N = 3), so the two halves join by name.
- stmt_VF_encl3 (N = 4: G2Num.SJ4.CertS14H VF_encl, from G2Num.SJ4.S3S1Frame frame_encl): the frame Taylor vectors VF_k of
  stage 0 enclose the frame vectors v_k(t) = (V0 + t V1 + t² V2)/2^P on the interval.
- stmt_stE_isEnum3 (N = 4: G2Num.SJ4.CertS14H stE_isEnum, from G2Num.Link.stmt_stRep_isEnum with the structure facts
  S0b.nSt_eq and S0b.stE_eq of G2SJ.S0bAH): the cut states of the check enumerate admBox L.
-/
import G2SJ.Spec3yi
import G2Num.VTSoundS3c

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory

/-- the frame vector v_k(t), indexed by ℕ (vFr iv k t i = vFrN iv k t i.val) -/
def vFrN (iv : IvData) (k : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  ((((((s0Of iv).V)[k]!)[0]!)[i]! : ℝ) + (((((s0Of iv).V)[k]!)[1]!)[i]! : ℝ) * t + (((((s0Of iv).V)[k]!)[2]!)[i]! : ℝ) * t ^ 2) / 2 ^ P

/-- **T3** (N = 4: CertS14H VF_encl): the frame Taylor vectors of stage 0 enclose the frame vectors on the interval -/
def stmt_VF_encl3 : Prop :=
  ∀ iv : IvData, HypSJ iv → ∀ k < 4, VT.Encl (s0Of iv).hq (s0Of iv).VF[k]! (nSt iv) (vFrN iv k)

/-- **T3** (N = 4: CertS14H stE_isEnum): the cut states of the check (stE, the states of buildStruct3V L L) enumerate
admBox L -/
def stmt_stE_isEnum3 : Prop := ∀ iv : IvData, IsEnum iv.L (stE iv)

end G2Num.CertSJ3Y
