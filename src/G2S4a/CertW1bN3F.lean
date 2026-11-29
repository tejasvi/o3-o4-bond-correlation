/- N = 3 port of G2S4a.CertW1 generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertW1 (kernel-only): the cascade wrappers over G2NumX.CertStmts13 (final bundle XOKF iv := extraOkOfF iv = true).
- xok_partsN3F reads the six components off XOKF; betaFr_ofN3 and gapCond_ofN3 decode betaFrOkOf and gapCondOkOf (gapCondOkOf is
  G2S4a.Cert.GapCondN3 as a Bool).
- stmt_S5_schur5_holdsN3F: S5_atN3 (CertS5b) with sepOkOf from XOKF.
- stmt_S5_eigs3_holdsN3F: S5_atN3 at the verdict's checks, then the proof text of CertS5E2's stmt_S5_eigs2_of_conclN3 at one iv.
- stmt_S6_angles5_holdsN3F: S6_coreN3 (CertS6n) with sepOkOf, grid unsigned, GapCondN3 and the frame betas from XOKF.
-/
import G2S4a.CertS6nN3
import G2S4a.CertW1aN3F
import G2NumX.CertStmts13F
import G2S4a.CertW1bN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.Cert5c MeasureTheory

/-! ### Reading the bundle -/


/-! ### The wrappers -/

/-- ★ stmt_S6_angles5 -/
theorem stmt_S6_angles5_holdsN3F (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3)
    (hcq : G2Num.L5.stmt_cQ3) (hbV : G2Num.L5.stmt_betaV3) : stmt_S6_angles5_3F := by
  intro iv hC2 hX hfr hgp htr hs1 hs2 hang hord t ht
  obtain ⟨hsep, _, _, hbf, hgrid, hgc⟩ := xok_partsN3F hX
  exact S6_coreN3 h1 h2 htau hcq hbV hC2 hsep hgrid (gapCond_ofN3 hgc) (betaFr_ofN3 hbf) hfr hgp htr hs1 hs2 hang hord ht

end G2S4a.Cert

#check @G2S4a.Cert.stmt_S6_angles5_holdsN3F
#print axioms G2S4a.Cert.stmt_S6_angles5_holdsN3F
