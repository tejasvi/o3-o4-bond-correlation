/-
G2SJ.T3Closed3y2 (v2 of T3Closed3y ad559cc2 over the renamed helpers; kernel-only): the T3 stage statements of the small-J N = 3 port over G2Num.CertSJ3Y (Spec3y), with
enumeration G2S4a.L53.stmt_stRep_isEnum_holds discharged. The one named hypothesis left is stmt_L53V3_struct
(L5.3 for buildStruct3V L L, G2Num.L5SV3 in L5StmtsFSJ), which enters through SJ3N vtmv2_3_of_enum / l53_at3.
-/
import G2SJ.Flip3y
import G2SJ.BridgeS03y2
import G2SJ.S0c3y2
import G2SJ.BridgeS13y2
import G2S4a.L53a

set_option autoImplicit false

namespace G2Num.CertSJ3Y.T3

theorem flip_holds3 : stmt_flip_SJ3 := FL.flip_SJ3_holds

theorem S0a_holds3 (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S0_vtmv :=
  BS0.S0a_holds G2S4a.L53.stmt_stRep_isEnum_holds hL53

theorem S0b_holds3 (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S0_applyK :=
  BS0.S0b_holds G2S4a.L53.stmt_stRep_isEnum_holds hL53

theorem S0c_holds3 (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S0_dense :=
  S0c.S0c_holds G2S4a.L53.stmt_stRep_isEnum_holds hL53

theorem S1_holds3 (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S1_frame :=
  BS1.S1_holds G2S4a.L53.stmt_stRep_isEnum_holds hL53

end G2Num.CertSJ3Y.T3

#print axioms G2Num.CertSJ3Y.T3.flip_holds3
#print axioms G2Num.CertSJ3Y.T3.S0a_holds3
#print axioms G2Num.CertSJ3Y.T3.S0b_holds3
#print axioms G2Num.CertSJ3Y.T3.S0c_holds3
#print axioms G2Num.CertSJ3Y.T3.S1_holds3
