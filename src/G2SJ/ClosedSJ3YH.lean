/- patched from ClosedSJ3YH.lean 660a3dc6 with (3 replacements) -/
/- generated from G2SJ.ClosedSJ4H 47d9396e (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from ClosedSJ4.lean 1853631b -/
/-
G2SJ.ClosedSJ4 (kernel-only, the small-J core c, N = 4): the stage statements of G2SJ.Spec4g proved so far, with the
named hypotheses of the S0 chain discharged: the enumeration of the cut states (G2S4a.L53.stmt_stRep_isEnum_holds,
L53a 1e3881a5) and the small-J L5.3 at Lv = L (G2SJ.L53VBr, from frozen stmt_L53V_struct_holds), and KindNormFacts
(G2S4a.KindNormFacts_holds, KindNorm2 c2e6e576): S0a, S0b, S0c, S1, the FlipFacts provider and S12 outright; S11, S13
and S14 from the stage statements still owed (S5, S6, S10 and stmt_iter_rad) and the S4 rows.
-/
import G2SJ.BaseSJ3Y
-- (import G2SJ.BaseSJ3Y repeated: G2SJ.Flip4H)
-- (import G2SJ.BaseSJ3Y repeated: G2SJ.L53VBr)
import G2Num.SJ3Y.CertS13H

set_option autoImplicit false

namespace G2Num.CertSJ3Y.CL

-- N = 3: the closures of the T3 statements (S0a, S0b, S0c, S1, FlipFacts) are and are named hypotheses here
--, with the enumeration of the cut states stmt_stE_isEnum3
theorem S12_of (hE : stmt_stE_isEnum3) : stmt_S12_c6 := P14.S12_holds hE

theorem S11_of (h5 : stmt_S5_schur4) : stmt_S11_pairs4 := P14.S11_holds h5

theorem S14_of [T3Iso] (h1 : stmt_S1_frame) (h6 : stmt_S6_angles4) : stmt_S14_parity :=
  P14.S14_holds h1 h6 T3Iso.enum

theorem S13_of (hE : stmt_stE_isEnum3) (h0a : stmt_S0_vtmv) (hrad : P14.stmt_iter_rad) (h4 : stmt_S4_L5)
    (h5 : stmt_S5_schur4) (h10 : stmt_S10_classes3) : stmt_S13_c7 :=
  P14.S13_holds KindNormFacts3_holds hrad hE h0a h4 h5 h10

end G2Num.CertSJ3Y.CL
