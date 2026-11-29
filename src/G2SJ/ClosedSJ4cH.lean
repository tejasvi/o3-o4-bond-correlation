/- generated (mode x2h) from ClosedSJ4c.lean 329eba13 -/
/-
G2SJ.ClosedSJ4c : S2 closed. G2SJ.S2nG (the S2 chain re-pointed to G2SJ.Spec4g by mode
c2g, import lines only) gives S2_holds over S0b, S0c and S1, which G2SJ.ClosedSJ4 closes.
-/
import G2SJ.ClosedSJ4bH
import G2SJ.S2nH

set_option autoImplicit false

namespace G2Num.CertSJ4.CL3

theorem S2_closed : stmt_S2_lam5 := S2_holds CL.S0b_closed CL.S0c_closed CL.S1_closed

end G2Num.CertSJ4.CL3
