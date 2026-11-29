/- generated (mode x2h) from ClosedSJ4.lean 1853631b -/
/-
G2SJ.ClosedSJ4 (kernel-only, the small-J core c, N = 4): the stage statements of G2SJ.Spec4g proved so far, with the
named hypotheses of the S0 chain discharged: the enumeration of the cut states (G2S4a.L53.stmt_stRep_isEnum_holds,
L53a 1e3881a5) and the small-J L5.3 at Lv = L (G2SJ.L53VBr, from frozen stmt_L53V_struct_holds), and KindNormFacts
(G2S4a.KindNormFacts_holds, KindNorm2 c2e6e576): S0a, S0b, S0c, S1, the FlipFacts provider and S12 outright; S11, S13
and S14 from the stage statements still owed (S5, S6, S10 and stmt_iter_rad) and the S4 rows.
-/
import G2SJ.S0c4H
import G2SJ.Flip4H
import G2SJ.L53VBr
import G2Num.SJ4.CertS13H

set_option autoImplicit false

namespace G2Num.CertSJ4.CL

theorem S0a_closed : stmt_S0_vtmv := BS0.S0a_holds G2S4a.L53.stmt_stRep_isEnum_holds BL53.L53V_holds
theorem S0b_closed : stmt_S0_applyK := BS0.S0b_holds G2S4a.L53.stmt_stRep_isEnum_holds BL53.L53V_holds
theorem S0c_closed : stmt_S0_dense := S0c.S0c_holds G2S4a.L53.stmt_stRep_isEnum_holds BL53.L53V_holds
theorem S1_closed : stmt_S1_frame := BS1.S1_holds G2S4a.L53.stmt_stRep_isEnum_holds BL53.L53V_holds
theorem flip_closed : stmt_flip_SJ4 := FL.flip_SJ4_holds
theorem S12_closed : stmt_S12_c6 := P14.S12_holds G2S4a.L53.stmt_stRep_isEnum_holds

theorem S11_of (h5 : stmt_S5_schur4) : stmt_S11_pairs4 := P14.S11_holds h5

theorem S14_of (h6 : stmt_S6_angles4) : stmt_S14_parity :=
  P14.S14_holds S1_closed h6 G2S4a.L53.stmt_stRep_isEnum_holds

theorem S13_of (hrad : P14.stmt_iter_rad) (h4 : stmt_S4_L5) (h5 : stmt_S5_schur4) (h10 : stmt_S10_classes3) :
    stmt_S13_c7 :=
  P14.S13_holds G2S4a.KindNormFacts_holds hrad G2S4a.L53.stmt_stRep_isEnum_holds S0a_closed h4 h5 h10

end G2Num.CertSJ4.CL
