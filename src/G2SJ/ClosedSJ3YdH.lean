/- patched from ClosedSJ3YdH.lean b347fc30 with (1 replacements) -/
/- generated from G2SJ.ClosedSJ4dH 94805aa3 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from ClosedSJ4d.lean 215bf58a -/
/-
G2SJ.ClosedSJ4d : S3 closed. G2Num.SJ4.CertS3a (core-5c S3, ported: mode
s4a2sj4) gives S3_holds over S0b, S1, S2 and the S4 rows, all closed.
-/
import G2SJ.ClosedSJ3YcH
import G2Num.SJ3Y.CertS3aH

set_option autoImplicit false

namespace G2Num.CertSJ3Y.CL4

theorem S3_of (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S3_gaps :=
  P3.S3_holds h0b h1 (CL3.S2_of h0b h0c h1) h4

end G2Num.CertSJ3Y.CL4
