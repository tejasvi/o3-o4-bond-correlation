/-
G2Num.L5StmtsF3 (statements only; rows in, section "L5.3 analogues"): L5.3 for the
N = 3 strip structure G2Num.StripS3.buildStruct3 (core 5c types, model 3) and the state equality that transfers enumeration
(stmt_stRep_isEnum). The N = 3 tuples carry one signed class each (structOf3: A1 classes from offset 0, A2 from offset n1), so facAct,
TupWF and ClassEncl of G2Num.L5StmtsF apply unchanged; the replay inner sum is replayM3 (G2S4a.Recoupling) with sixjR and
three0R (G2Num.LinkStmts), without its two √k factors.
-/
import G2Num.L5StmtsF
import G2Num.LinkStmts
import G2Num.StripStructN3

set_option autoImplicit false

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- g(x, y, z) = √((2x+1)(2y+1)(2z+1)) (x y z; 0 0 0) with the signed 3j symbol three0R (g3 three0R) -/
def g3R (x y z : ℕ) : ℝ :=
  Real.sqrt ((2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1)) * G2Num.Link.three0R x y z

/-- the N = 3 replay inner sum between the states i (output s') and j (input s): replayM3 without its two √k factors, the
vertical labels p, q ≤ Lv, the hub label b2 ≤ 2L -/
def replayInner3 (SL : G2Num.StripS3.StructL3) (Lv : ℕ) (wP wQ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ b2 ∈ Finset.range (2 * SL.L + 1), ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1),
    ((-1 : ℝ) ^ (SL.ts[j]! + SL.hs[i]!) * g3R SL.ts[i]! p SL.ts[j]! * g3R SL.hs[i]! p b2 *
        G2Num.Link.sixjR SL.ts[i]! SL.hs[i]! SL.bs[i]! b2 SL.ts[j]! p * wP p) *
      ((-1 : ℝ) ^ (SL.ts[j]! + SL.bs[j]! + SL.bs[i]!) * g3R b2 q SL.hs[j]! * g3R SL.bs[i]! q SL.bs[j]! *
        G2Num.Link.sixjR b2 SL.bs[i]! SL.ts[j]! SL.bs[j]! SL.hs[j]! q * wQ q)

/-- **L5.3 at N = 3**: for L ≤ 63 the two tuple factors of the N = 3 strip structure are well formed, their per-tuple signed classes
enclose exact coefficients κ, and A2(wP) A1(wQ) is the N = 3 replay inner sum for all label weights -/
def stmt_L53_struct3 : Prop :=
  ∀ L : ℕ, L ≤ 63 →
    let SL := G2Num.StripS3.buildStruct3 L P
    SL.L = L ∧ TupWF (tupOf SL.t1) SL.nH SL.nS (2 * L) ∧ TupWF (tupOf SL.t2) SL.nS SL.nH (2 * L) ∧
    ∃ κ : ℕ → ℝ, ClassEncl (tupOf SL.t1) (structOf3 SL) 0 κ ∧ ClassEncl (tupOf SL.t2) (structOf3 SL) SL.n1 κ ∧
      ∀ (wP wQ y : ℕ → ℝ) (i : ℕ), i < SL.nS →
        facAct (tupOf SL.t2) SL.n1 κ wP (facAct (tupOf SL.t1) 0 κ wQ y) i =
          ∑ j ∈ Finset.range SL.nS, replayInner3 SL (2 * L) wP wQ i j * y j

/-- the N = 3 strip has the N = 4 strip's cut states (same loop and admissibility), so stmt_stRep_isEnum transfers -/
def stmt_states3_eq : Prop :=
  ∀ L P' : ℕ, (G2Num.StripS3.buildStruct3 L P').nS = (G2Num.StripS.buildStruct L 0).nS ∧
    (G2Num.StripS3.buildStruct3 L P').ts = (G2Num.StripS.buildStruct L 0).ts ∧
    (G2Num.StripS3.buildStruct3 L P').hs = (G2Num.StripS.buildStruct L 0).hs ∧
    (G2Num.StripS3.buildStruct3 L P').bs = (G2Num.StripS.buildStruct L 0).bs

end G2Num.L5
