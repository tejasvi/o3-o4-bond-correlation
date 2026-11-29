/-
G2SJ.ClosedSJ4iH (route (A)): the closures over G2SJ.Spec4i. S5 is closed in its matrix form (P5.S5i_closed);
S11 follows from it; S13 needs S10 (port) and S14 needs S6 (matrix form), with the other hypotheses discharged as in
G2SJ.ClosedSJ4H and ClosedSJ4bH (the enumeration of the cut states, KindNormFacts, S0a, the S4 rows, stmt_iter_rad).
-/
import G2Num.SJ4.CertS5iH
import G2Num.SJ4.CertS1xI

set_option autoImplicit false

namespace G2Num.CertSJ4.CLI

theorem S5i_closed : stmt_S5_schur4i := P5.S5i_closed

theorem S11_closed_i : stmt_S11_pairs4 := P14.S11_holds_i P5.S5i_closed

theorem S13_of_i (h10 : stmt_S10_classes3) : stmt_S13_c7 :=
  P14.S13_holds_i G2S4a.KindNormFacts_holds CL2.iter_rad_closed G2S4a.L53.stmt_stRep_isEnum_holds CL.S0a_closed
    CL2.S4_L5_closed P5.S5i_closed h10

theorem S14_of_i (h6 : stmt_S6_angles4i) : stmt_S14_parity :=
  P14.S14_holds_i CL.S1_closed h6 G2S4a.L53.stmt_stRep_isEnum_holds

end G2Num.CertSJ4.CLI

#print axioms G2Num.CertSJ4.CLI.S11_closed_i
#print axioms G2Num.CertSJ4.CLI.S13_of_i
#print axioms G2Num.CertSJ4.CLI.S14_of_i
