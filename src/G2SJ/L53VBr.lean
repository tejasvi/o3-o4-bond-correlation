/-
G2SJ.L53VBr (kernel-only, the small-J core c, N = 4): the small-J L5.3 at Lv = L, the named hypothesis
L5.stmt_L53V of the transported S0 chain (G2SJ.MStmt4), from frozen proof G2S4a.L53.stmt_L53V_struct_holds
(the frozen set, G2S4a.L53Vi b9ef6016, copied byte for byte with its closure: COPIES_SJ_v6_L53V.sha256). The two
statements have the same text, G2Num.L5SV4.stmt_L53V_struct over its copy G2Num.L5StmtsFSJ of the L5.3 objects and
mine over G2Num.SJ4.L5StmtsF, so the bridge is the definitional unfolding of the two copies.
-/
import G2SJ.MStmt4
import G2S4a.L53Vi

set_option autoImplicit false

namespace G2Num.CertSJ4.BL53

/-- the small-J L5.3 (Lv = L) of the S0 chain, proved -/
theorem L53V_holds : L5.stmt_L53V := G2S4a.L53.stmt_L53V_struct_holds

end G2Num.CertSJ4.BL53
