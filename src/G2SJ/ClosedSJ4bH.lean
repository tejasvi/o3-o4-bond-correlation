/- generated (mode x2h) from ClosedSJ4b.lean 44de711f -/
/-
G2SJ.ClosedSJ4b : the closed forms after stmt_iter_rad (G2Num.SJ4.S3S10Sign) and stmt_S4_L5 (G2SJ.S4L5Br):
the S4 rows outright, stmt_iter_rad outright, and S13 up to S5 and S10. The closed forms of G2SJ.ClosedSJ4 stand.
-/
import G2SJ.ClosedSJ4H
import G2SJ.S4L5BrH
import G2Num.SJ4.S3S10SignH

set_option autoImplicit false

namespace G2Num.CertSJ4.CL2

theorem S4_L5_closed : stmt_S4_L5 := BL4.S4_L5_holds

theorem iter_rad_closed : P14.stmt_iter_rad := IR.iter_rad_closed BL4.S4_L5_holds

theorem S13_of (h5 : stmt_S5_schur4) (h10 : stmt_S10_classes3) : stmt_S13_c7 :=
  IR.S13_of_rows BL4.S4_L5_holds h5 h10

end G2Num.CertSJ4.CL2
