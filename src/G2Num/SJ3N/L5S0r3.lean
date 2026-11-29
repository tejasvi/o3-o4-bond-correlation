/- G2Num.SJ3N.L5S0r3 (generated from G2Num.L5S0r3; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.S3Leib3b
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

theorem vtmv2_3_of_enum (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) (hst : G2Num.L5SV3.stmt_states3V_eq) : stmt_S0_vtmv2_3 :=
  vtmv2_3_of_parts (ptEncl2_3_of_enum hE hst) (blEncl3_3_of_enum hE hst) (G2Num.CertSJ3N.S3L.leibniz3_3_of_states hst) hL53 hst

end G2Num.CertSJ3N.M
