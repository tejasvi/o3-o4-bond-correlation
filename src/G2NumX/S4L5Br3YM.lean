/- G2SJ.S4L5Br3Y (kernel-only): stmt_S4_L5 of G2SJ.Spec3y, the twelve L5 rows of the small-J N = 3 core
(G2Num.L5StmtsS3c 597359bf), from frozen proofs (the frozen set: G2NumX.S3cQb dab199af and its closure, byte
copies pinned in COPIES_SJ_v12_S3C.sha256). -/
import G2SJ.Spec3y
import G2NumX.S3cQbM

set_option autoImplicit false

namespace G2Num.CertSJ3Y.BL3

theorem S4_L5_holds : stmt_S4_L5 :=
  ⟨G2Num.L5S3.bessel_kS3_holds, G2Num.L5S3.bessel_rS3_holds, G2Num.L5S3.bessel_J0S3_holds, G2Num.L5S3.ksS3_holds,
    G2Num.L5S3.epsVS3_holds, G2Num.L5S3.dTXS3_holds, G2Num.L5S3.dTXYS3_holds, G2Num.L5S3.tauInfS3_holds,
    G2Num.L5S3.cQS3_holds, G2Num.L5S3.QbS3_holds, G2Num.L5S3.RQbS3_holds, G2Num.L5S3.rQS3_holds⟩

end G2Num.CertSJ3Y.BL3

#print axioms G2Num.CertSJ3Y.BL3.S4_L5_holds
