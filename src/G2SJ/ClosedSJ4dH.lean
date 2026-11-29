/- generated (mode x2h) from ClosedSJ4d.lean 215bf58a -/
/-
G2SJ.ClosedSJ4d : S3 closed. G2Num.SJ4.CertS3a (core-5c S3, ported: mode
s4a2sj4) gives S3_holds over S0b, S1, S2 and the S4 rows, all closed.
-/
import G2SJ.ClosedSJ4cH
import G2Num.SJ4.CertS3aH

set_option autoImplicit false

namespace G2Num.CertSJ4.CL4

theorem S3_closed : stmt_S3_gaps :=
  P3.S3_holds CL.S0b_closed CL.S1_closed CL3.S2_closed CL2.S4_L5_closed

end G2Num.CertSJ4.CL4
