/-
G2NumX.IRMS13 (kernel-only): S13 at N = 4 without stmt_iter_rad (3)): S13_c74_of (G2NumX/CertXOK,
the frozen set) with stmt_iter_rad from s3_iter_rad_of in the merged copy G2NumX.S3S10SignM, imported side by side.
-/
import G2NumX.S3S10SignM
import G2NumX.CertXOK

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

/-- **S13 at N = 4 from S0** (3)): S13_c74_of with stmt_iter_rad from s3_iter_rad_of; the inputs are
S13_c74_of's others -/
theorem S13_c74_of_S0 (hK : KindNormFacts) (hEnum : G2Num.Link.stmt_stRep_isEnum) (hS0 : stmt_S0_vtmv2)
    (hS5 : stmt_S5_schur5) (hS10 : stmt_S10_classes4) : stmt_S13_c74 :=
  S13_c74_of hK (s3_iter_rad_of hS0) hEnum hS0 hS5 hS10

end G2Num.Cert5c
