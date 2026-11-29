/-
G2NumX.IterRad3V (kernel-only): stmt_iter_rad_3 from stmt_S0_vtmv2_3 through S1 at N = 3
(G2S4a.Cert.S1_frame2_of_vtmv2N3, the frozen set), and S13 at N = 3 with no input beyond S13_c74_3_of's others
, theorems 7 and 8). Importing module beside the package also checks that the two have no name clash.
-/
import G2NumX.IterRad3S13
import G2S4a.S3S1Frame2N3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

/-- **stmt_iter_rad_3 from S0**, theorem 7): iter_rad_3_of after S1_frame2_of_vtmv2N3 -/
theorem iter_rad_3_of_vtmv2 (h0 : stmt_S0_vtmv2_3) : stmt_iter_rad_3 :=
  iter_rad_3_of (G2S4a.Cert.S1_frame2_of_vtmv2N3 h0)

/-- **S13 at N = 3 without stmt_iter_rad_3**, theorem 8): S13_c74_3_of with stmt_iter_rad_3 from
iter_rad_3_of_vtmv2; the inputs are S13_c74_3_of's others -/
theorem S13_c74_3_of_S0 (hK : KindNormFacts3) (hEnum : G2Num.Link.stmt_stRep_isEnum) (hS0 : stmt_S0_vtmv2_3)
    (hS5 : stmt_S5_schur5_3) (hS10 : stmt_S10_classes4_3) : stmt_S13_c74_3 :=
  S13_c74_3_of hK (iter_rad_3_of_vtmv2 hS0) hEnum hS0 hS5 hS10

end G2Num.Cert5c
