/-
G2SJ.ClosedSJ4jH (route (A)): S6 closed over G2SJ.Spec4i (P6.S6i_closed), and with it S14 (CLI.S14_of_i has no
hypothesis left). With ClosedSJ4iH: S5 and S11 closed; S13 needs only S10 (port).
-/
import G2Num.SJ4.CertS6fH
import G2SJ.ClosedSJ4iH

set_option autoImplicit false

namespace G2Num.CertSJ4.CLJ

theorem S6i_closed : stmt_S6_angles4i := P6.S6i_closed

theorem S14_closed_i : stmt_S14_parity := CLI.S14_of_i P6.S6i_closed

end G2Num.CertSJ4.CLJ

#print axioms G2Num.CertSJ4.CLJ.S6i_closed
#print axioms G2Num.CertSJ4.CLJ.S14_closed_i
