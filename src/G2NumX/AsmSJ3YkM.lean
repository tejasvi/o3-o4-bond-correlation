/- G2SJ.AsmSJ3Yk (kernel-only): the small-J per-core statement at N = 3 over the fixed core CertSJ3Y with the S4
rows closed (BL3.S4_L5_holds, the frozen set): what remains are S10 and the T3 statements of
, as named hypotheses. -/
import G2SJ.AsmSJ3Yi
import G2NumX.S4L5Br3YM

set_option autoImplicit false

namespace G2Num.CertSJ3Y.ASM

theorem cert_SJ3_of_T3S (h0a : stmt_S0_vtmv) (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame)
    (hFl : stmt_flip_SJ3) (hE : stmt_stE_isEnum3) (hVF : stmt_VF_encl3) (h10 : stmt_S10_classes3) : stmt_cert_SJ3 :=
  cert_SJ3_of_T3 h0a h0b h0c h1 hFl hE hVF BL3.S4_L5_holds h10

end G2Num.CertSJ3Y.ASM

#check @G2Num.CertSJ3Y.ASM.cert_SJ3_of_T3S
#print axioms G2Num.CertSJ3Y.ASM.cert_SJ3_of_T3S
