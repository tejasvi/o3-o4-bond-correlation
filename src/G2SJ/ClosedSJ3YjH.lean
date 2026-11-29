/- patched from ClosedSJ3YjH.lean 0672dfa7 with (4 replacements) -/
/- generated from G2SJ.ClosedSJ4jH f44e52f6 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2SJ.ClosedSJ4jH (route (A)): S6 closed over G2SJ.Spec4i (P6.S6i_closed), and with it S14 (CLI.S14_of_i has no
hypothesis left). With ClosedSJ4iH: S5 and S11 closed; S13 needs only S10 (port).
-/
import G2Num.SJ3Y.CertS6fH
import G2SJ.ClosedSJ3YiH

set_option autoImplicit false

namespace G2Num.CertSJ3Y.CLJ

theorem S6i_of [T3Iso] (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S6_angles4i :=
  P6.S6i_of h0b h0c h1 h4

theorem S14_of_j [T3Iso] (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S14_parity :=
  CLI.S14_of_i h1 (P6.S6i_of h0b h0c h1 h4)

end G2Num.CertSJ3Y.CLJ

#print axioms G2Num.CertSJ3Y.CLJ.S6i_of
#print axioms G2Num.CertSJ3Y.CLJ.S14_of_j
