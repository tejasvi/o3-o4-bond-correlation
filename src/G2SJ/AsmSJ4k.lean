/- G2SJ.AsmSJ4k (kernel-only,: the small-J per-core statement at N = 4 with no hypotheses:
ASM.cert_SJ4_of_S10 (G2SJ.AsmSJ4i 3abb584c) applied to G2Num.CertSJ4.S10.stmt_S10_classes3_SJ_closed (G2SJ3.ClosedS10S
9160de4a, the frozen set; byte copies pinned in COPIES_SJ_v13_S10.sha256). Both sides name
G2Num.CertSJ4.stmt_S10_classes3 of the same G2SJ.Spec4h (dcd81205). -/
import G2SJ.AsmSJ4i
import G2SJ3.ClosedS10S

set_option autoImplicit false

namespace G2Num.CertSJ4.ASM

theorem cert_SJ4_closed : stmt_cert_SJ4 := cert_SJ4_of_S10 G2Num.CertSJ4.S10.stmt_S10_classes3_SJ_closed

end G2Num.CertSJ4.ASM

#check @G2Num.CertSJ4.ASM.cert_SJ4_closed
#print axioms G2Num.CertSJ4.ASM.cert_SJ4_closed
