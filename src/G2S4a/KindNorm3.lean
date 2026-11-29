/-
G2S4a.KindNorm3 (kernel-only;: KindNormFacts3 (G2NumX/CertStmtsN3) from M1 and ‖T‖ = λ1 at N = 3
(G2S4a.KindNorm1, generic in N ≥ 2); KindNorm2's proof with 2 ≤ 3.
-/
import G2S4a.KindNorm1
import G2NumX.CertStmtsN3

set_option autoImplicit false

noncomputable section

namespace G2S4a

/-- ★ KindNormFacts3: ‖T‖, ‖T_X‖, ‖T_Y‖, ‖T_XY‖ ≤ λ1 for every J > 0 (N = 3) -/
theorem kindNormFacts3_holds : G2Num.Cert5c.KindNormFacts3 := by
  intro J hJ
  have hN : 2 ≤ 3 := by norm_num
  have hT := norm_Top_eq_lam1 hN hJ
  refine ⟨le_of_eq hT, ?_, ?_, ?_⟩
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TX hN hJ)
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TY hN hJ)
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TXY hN hJ)

end G2S4a

#check @G2S4a.kindNormFacts3_holds
#print axioms G2S4a.kindNormFacts3_holds
