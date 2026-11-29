/-
G2Num.FinalLinkBase (kernel-only):
pairsOkB5c from the kernel-cheap data size and the three pair checks (checker), for the final per-interval links.
-/
import G2Num.DataSizeKSpec
import G2NumX.PairsB

set_option autoImplicit false

namespace G2Num.FinalB

open G2Num.PilotF5c G2Num.PairsB

theorem pairsOkB5c_ofK (iv : IvData) (hds : dataSizeK iv = true)
    (hp : (pairsOkArr iv.model (unpackI iv.iLo) (jLoD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
      pairsOkArr iv.model (unpackI iv.iHi) (jHiD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
      pairsOkArr iv.model (unpackI iv.iMid) (iv.j0Num : Int) iv.j0Exp) = true) : pairsOkB5c iv = true := by
  unfold pairsOkB5c
  rw [← dataSizeK_eq, hds, Bool.true_and]
  exact hp

/-- DataOK of a core-5c interval from the kernel-cheap data size and the pair checks -/
theorem dataOK_ofK (iv : IvData) (hds : dataSizeK iv = true)
    (hp : (pairsOkArr iv.model (unpackI iv.iLo) (jLoD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
      pairsOkArr iv.model (unpackI iv.iHi) (jHiD iv.j0Num iv.j0Exp iv.hNum iv.hExp) (iv.j0Exp + iv.hExp) &&
      pairsOkArr iv.model (unpackI iv.iMid) (iv.j0Num : Int) iv.j0Exp) = true) : G2Num.Link5c.DataOK iv :=
  pairsOkB5c_spec iv (pairsOkB5c_ofK iv hds hp)

end G2Num.FinalB

#print axioms G2Num.FinalB.dataOK_ofK
