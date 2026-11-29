/-
G2NumX.CertStmtsN3 (statements only; the order of 2026-11-28): the N = 3 analogues of FlipFacts and
KindNormFacts (G2NumX.CertS8bStmts d4529fde l.51, l.58), single definitions for N = 3 generator.
- FlipFacts3 iv: the structure's flip array (stOf iv; at model 3 the states of G2Num.StripS3.buildStruct3) is a permutation of
  the cut states that realizes flipL 3 on the signed basis embS3.
- KindNormFacts3: ‖T‖, ‖T_X‖, ‖T_Y‖, ‖T_XY‖ ≤ λ1 at N = 3 for every J > 0.
-/
import G2NumX.CertS8bStmts

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- **FlipFacts3** (N = 3): the structure's flip array is a permutation of the cut states that realizes flipL 3 on embS3 -/
def FlipFacts3 (iv : IvData) : Prop :=
  (stOf iv).flip.size = nSt iv ∧ (∀ i < nSt iv, (stOf iv).flip[i]! < nSt iv) ∧
    ∀ y : EuclideanSpace ℝ (Fin (nSt iv)), flipL 3 (embS3 (stE iv) y) =
      embS3 (stE iv) (WithLp.toLp 2 (fun i => if h : (stOf iv).flip[i.val]! < nSt iv then y ⟨_, h⟩ else 0))

/-- **KindNormFacts3** (N = 3): Top and the kinds TX, TY, TXY have operator norm at most λ1 -/
def KindNormFacts3 : Prop :=
  ∀ J : ℝ, 0 < J → ‖Top 3 J‖ ≤ lam 3 J 1 ∧ ‖TX 3 J‖ ≤ lam 3 J 1 ∧ ‖TY 3 J‖ ≤ lam 3 J 1 ∧ ‖TXY 3 J‖ ≤ lam 3 J 1

end G2Num.Cert5c

#check @G2Num.Cert5c.FlipFacts3
#check @G2Num.Cert5c.KindNormFacts3
