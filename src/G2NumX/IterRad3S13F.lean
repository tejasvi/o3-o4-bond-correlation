/-
G2NumX.IterRad3S13 (kernel-only): S13 at N = 3 with stmt_iter_rad_3F discharged by iter_rad_3_ofF,
theorem 6). Importing G2NumX.CertXOKN3 and G2NumX.IterRad3 together also checks that the two have no name clash.
-/
import G2NumX.CertXOKN3F
import G2NumX.IterRad3F

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

/-- **S13 at N = 3 from S1**, theorem 6): S13_c74_3_ofF with stmt_iter_rad_3F from iter_rad_3_ofF -/
theorem S13_c74_3_of_S1F (hK : KindNormFacts3) (h1 : stmt_S1_frame2_3) (hEnum : G2Num.Link.stmt_stRep_isEnum)
    (hS0 : stmt_S0_vtmv2_3) (hS5 : stmt_S5_schur5_3F) (hS10 : stmt_S10_classes4_3F) : stmt_S13_c74_3F :=
  S13_c74_3_ofF hK (iter_rad_3_ofF h1) hEnum hS0 hS5 hS10

end G2Num.Cert5c
