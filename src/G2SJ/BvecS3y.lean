/-
G2SJ.BvecS3y (kernel-only): the staged boundary vector at small-J N = 3, bvt_encl_S (G2SJ3.BvecM l.474 at N = 4,
whose proof used the N = 4 bvt_encl), from the sign-aware G2SJ.BvecF3y.bvt_enclN3F over fixed mirror G2Num.CertS3y.
-/
import G2SJ.BvecF3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertS3y
open scoped InnerProductSpace

/-- **the staged boundary vector**: the stage-7 bvt of the staged record encloses bFnS over the staged cut states (s7Of = boundS
gives fixed mirror bvtOf by rfl; hq = hQs3 by rfl) -/
theorem bvt_encl_S (iv : IvData) (hH : G2Num.CertSJ3Y.HypSJ iv) :
    VT.Encl (G2Num.CertSJ3Y.s0Of iv).hq (G2Num.CertSJ3Y.s7Of iv).bvt (G2Num.CertSJ3Y.nSt iv) (bFnS iv) := by
  rw [bFnS_eq, G2Num.CertSJ3Y.BS0.nSt_eqM]
  exact bvt_enclN3F iv (G2Num.CertSJ3Y.BS0.hypC_of3 iv hH)

end G2Num.CertSJ3N.M.S10

#print axioms G2Num.CertSJ3N.M.S10.bvt_encl_S
