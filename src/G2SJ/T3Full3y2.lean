/-
G2SJ.T3Full3y2 (v2 of T3Full3y 4c3453e5 over the renamed helpers; kernel-only): the seven statements of (4f5dab6a) without hypotheses. The
last T3 hypothesis, stmt_L53V3_struct (L5.3 for buildStruct3V L L), is G2Num.L53x.stmt_L53V3_struct_holds (G2NumX/L53xF,
the frozen set, over the same G2Num/L5StmtsFSJ 524842ed as T3).
-/
import G2SJ.T3Closed3y2
import G2SJ.T3Iface3y2
import G2NumX.L53xF

set_option autoImplicit false

namespace G2Num.CertSJ3Y.T3

theorem S0_vtmv_full : stmt_S0_vtmv := S0a_holds3 G2Num.L53x.stmt_L53V3_struct_holds
theorem S0_applyK_full : stmt_S0_applyK := S0b_holds3 G2Num.L53x.stmt_L53V3_struct_holds
theorem S0_dense_full : stmt_S0_dense := S0c_holds3 G2Num.L53x.stmt_L53V3_struct_holds
theorem S1_frame_full : stmt_S1_frame := S1_holds3 G2Num.L53x.stmt_L53V3_struct_holds
theorem flip_full : stmt_flip_SJ3 := flip_holds3
theorem stE_isEnum3_full : stmt_stE_isEnum3 := stE_isEnum3_holds
theorem VF_encl3_full : stmt_VF_encl3 := VF_encl3_holds

end G2Num.CertSJ3Y.T3

#print axioms G2Num.CertSJ3Y.T3.S0_vtmv_full
#print axioms G2Num.CertSJ3Y.T3.S0_applyK_full
#print axioms G2Num.CertSJ3Y.T3.S0_dense_full
#print axioms G2Num.CertSJ3Y.T3.S1_frame_full
#print axioms G2Num.CertSJ3Y.T3.flip_full
#print axioms G2Num.CertSJ3Y.T3.stE_isEnum3_full
#print axioms G2Num.CertSJ3Y.T3.VF_encl3_full
