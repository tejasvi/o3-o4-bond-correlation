/- patched from ClosedSJ3YiH.lean 935fca6c with (5 replacements) -/
/- generated from G2SJ.ClosedSJ4iH 3983cb99 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2SJ.ClosedSJ4iH (route (A)): the closures over G2SJ.Spec4i. S5 is closed in its matrix form (P5.S5i_closed);
S11 follows from it; S13 needs S10 (port) and S14 needs S6 (matrix form), with the other hypotheses discharged as in
G2SJ.ClosedSJ4H and ClosedSJ4bH (the enumeration of the cut states, KindNormFacts, S0a, the S4 rows, stmt_iter_rad).
-/
import G2Num.SJ3Y.CertS5iH
import G2Num.SJ3Y.CertS1xI

set_option autoImplicit false

namespace G2Num.CertSJ3Y.CLI

theorem S5i_of [T3Iso] (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S5_schur4i :=
  P5.S5i_of h0b h0c h1 h4

theorem S11_of_i [T3Iso] (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S11_pairs4 :=
  P14.S11_holds_i (P5.S5i_of h0b h0c h1 h4)

theorem S13_of_i [T3Iso] (h0a : stmt_S0_vtmv) (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame)
    (h4 : stmt_S4_L5) (h10 : stmt_S10_classes3) : stmt_S13_c7 :=
  P14.S13_holds_i KindNormFacts3_holds (CL2.iter_rad_of h1 h4) T3Iso.enum h0a h4 (P5.S5i_of h0b h0c h1 h4) h10

theorem S14_of_i [T3Iso] (h1 : stmt_S1_frame) (h6 : stmt_S6_angles4i) : stmt_S14_parity :=
  P14.S14_holds_i h1 h6 T3Iso.enum

end G2Num.CertSJ3Y.CLI

#print axioms G2Num.CertSJ3Y.CLI.S11_of_i
#print axioms G2Num.CertSJ3Y.CLI.S13_of_i
#print axioms G2Num.CertSJ3Y.CLI.S14_of_i
