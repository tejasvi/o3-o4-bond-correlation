/-
G2SJ.T3ClashTest3y (kernel-only): G2SJ.BaseSJ3Y and G2SJ.AsmSJ3Yk build together with T3 v2 (T3Full3y2,
whose internal helpers carry the suffix 3; the approval 2026-11-28). The seven interface theorems are applied in 
assembly, so the per-core certificate of the small-J check at N = 3 follows from S10 alone.
-/
import G2SJ.BaseSJ3Y
import G2NumX.AsmSJ3YkM
import G2SJ.T3Full3y2

set_option autoImplicit false

namespace G2Num.CertSJ3Y.T3

/-- the small-J per-core certificate at N = 3 from S10 alone: ASM.cert_SJ3_of_T3S with the seven T3 theorems -/
theorem cert_SJ3_of_S10 (h10 : stmt_S10_classes3) : stmt_cert_SJ3 :=
  ASM.cert_SJ3_of_T3S S0_vtmv_full S0_applyK_full S0_dense_full S1_frame_full flip_full stE_isEnum3_full VF_encl3_full h10

end G2Num.CertSJ3Y.T3

#check @G2Num.CertSJ3Y.T3.cert_SJ3_of_S10
#print axioms G2Num.CertSJ3Y.T3.S0_vtmv_full
#print axioms G2Num.CertSJ3Y.T3.S0_applyK_full
#print axioms G2Num.CertSJ3Y.T3.S0_dense_full
#print axioms G2Num.CertSJ3Y.T3.S1_frame_full
#print axioms G2Num.CertSJ3Y.T3.flip_full
#print axioms G2Num.CertSJ3Y.T3.stE_isEnum3_full
#print axioms G2Num.CertSJ3Y.T3.VF_encl3_full
#print axioms G2Num.CertSJ3Y.T3.cert_SJ3_of_S10
