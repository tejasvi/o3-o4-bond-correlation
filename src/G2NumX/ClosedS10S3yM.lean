/- generated from G2SJ3.ClosedS10S 9160de4a -/
/-
G2SJ3.ClosedS10S: S10 for the small-J side at N = 3 with no hypotheses. stmt_S10_classes3
(G2SJ.Spec4h) from my s3_classes3_SJ3 (the frozen set) over closed rows (pins v4): the S4 rows
BL3.S4_L5_holds (S4L5BrH), S5i ((P5.S5i_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full BL3.S4_L5_holds)) and S6i ((P6.S6i_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full BL3.S4_L5_holds)), and the three SJ statements of StmtsS10a proved in this
port: D8-SJ (CertS5VS), the block pair (S10BlkS) and the horizontal classes (S10HzWS, with H2-SJ of CertS5RS).
-/
import G2NumX.S10HzWS3yM
import G2NumX.S10BlkS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

/-- ★★★ **S10 (small J, N = 3), closed**: stmt_S10_classes3 of Spec4h with no hypotheses -/
theorem stmt_S10_classes3_SJ3_closed : stmt_S10_classes3 :=
  s3_classes3_SJ3 BL3.S4_L5_holds (P5.S5i_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full BL3.S4_L5_holds) (P6.S6i_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full BL3.S4_L5_holds) stmt_S5_vertLeak_SJ3_holds stmt_S10_blockPair_SJ3_holds
    stmt_S10_horiz_SJ3_holds

end G2Num.CertSJ3Y.S10
