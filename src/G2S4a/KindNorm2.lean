/-
G2S4a.KindNorm2 (post-freeze; (b)): KindNormFacts (G2NumX/CertS8bStmts d4529fde l.58), from M1
and ‖T‖ = λ1 on all of L² (G2S4a.KindNorm1).
-/
import G2S4a.KindNorm1
import G2NumX.CertS8bStmts

set_option autoImplicit false

noncomputable section

namespace G2S4a

/-- ★ KindNormFacts: ‖T‖, ‖T_X‖, ‖T_Y‖, ‖T_XY‖ ≤ λ1 for every J > 0 (N = 4) -/
theorem KindNormFacts_holds : G2Num.Cert5c.KindNormFacts := by
  intro J hJ
  have hN : 2 ≤ 4 := by norm_num
  have hT := norm_Top_eq_lam1 hN hJ
  refine ⟨le_of_eq hT, ?_, ?_, ?_⟩
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TX hN hJ)
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TY hN hJ)
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TXY hN hJ)

end G2S4a
