/-
G2Num.L5S0r3 (kernel-only; S0_3.d closing, generated
): the strip's N = 3 S0 chain closes up to enumeration of the cut states (stmt_stRep_isEnum),
L5.3 at N = 3 (stmt_L53_struct3) and the state identity of the two strips (stmt_states3_eq): S0.1 and S0.2 at N = 3 (L5S0p3, L5S0q3),
S0.3 at N = 3 (S3Leib3b) and the vtmv assembly (L5S0j3).
-/
import G2Num.L5S0q3
import G2Num.S3Leib3b

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5

/-- **S0 at N = 3 (strip)**: vtmv encloses X~ (model 3) of its kinds on enclosed vector polynomials, for L ≤ 59 and cw ≥ 0 -/
theorem vtmv2_3_of_enum (hE : stmt_stRep_isEnum) (hL53 : stmt_L53_struct3) (hst : stmt_states3_eq) : stmt_S0_vtmv2_3 :=
  vtmv2_3_of_parts (ptEncl2_3_of_enum hE hst) (blEncl3_3_of_enum hE hst) (G2Num.S3L.leibniz3_3_of_states hst) hL53 hst

end G2Num.Cert5c

#print axioms G2Num.Cert5c.vtmv2_3_of_enum
