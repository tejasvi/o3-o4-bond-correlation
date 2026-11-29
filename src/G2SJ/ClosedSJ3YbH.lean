/- patched from ClosedSJ3YbH.lean 0328818e with (4 replacements) -/
/- generated from G2SJ.ClosedSJ4bH 51a04336 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from ClosedSJ4b.lean 44de711f -/
/-
G2SJ.ClosedSJ4b : the closed forms after stmt_iter_rad (G2Num.SJ4.S3S10Sign) and stmt_S4_L5 (G2SJ.S4L5Br):
the S4 rows outright, stmt_iter_rad outright, and S13 up to S5 and S10. The closed forms of G2SJ.ClosedSJ4 stand.
-/
import G2SJ.ClosedSJ3YH
import G2Num.SJ3Y.S3S10SignH

set_option autoImplicit false

namespace G2Num.CertSJ3Y.CL2

-- (S4_L5_closed: S3c rows, the frozen set, byte copy pending; S4_L5 is a named hypothesis below)

theorem iter_rad_of (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) : P14.stmt_iter_rad := IR.iter_rad_closed h1 h4

theorem S13_of (hE : stmt_stE_isEnum3) (h0a : stmt_S0_vtmv) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5)
    (h5 : stmt_S5_schur4) (h10 : stmt_S10_classes3) : stmt_S13_c7 :=
  IR.S13_of_rows hE h0a h1 h4 h5 h10

end G2Num.CertSJ3Y.CL2
