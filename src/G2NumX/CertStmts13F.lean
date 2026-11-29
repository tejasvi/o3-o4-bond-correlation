/-
G2NumX.CertStmts13 (statements only; the rulings of 2026-11-28 on STOP 2, STOP 3 and STOP 4, and
the final bundle after condition sweep): the restaged forms.
- STOP 2 (accepted): the order ρ_0 > ρ_1 > ρ_2 > ρ_3 that the S3 matching needs follows from orderOkOf only with schurOk1
  (rlo_k > τ_s keeps the lamT radii ≥ 0); stmt_S3_gaps5 := stmt_S3_gaps4 (G2NumX.CertStmtsSep c2033eb6) + schurOk1 iv = true.
- The bundle: extraOkOfF iv := sepOkOf (G2NumX.CertStmtsSep) && scaleOkOf (lloOf iv 0 ≤ BIG; it replaces cxl > 0) &&
  betaItOkOfF (the beta of the core's iterates below BIG; form) && betaFrOkOf (the beta inside bvOf l below BIG for
  the four frames l < 4) && !iv.grid.signed && gapCondOkOf (STOP 4: the Davis-Kahan gaps of the compression P_L S0 P_L,
  G2S4a.Cert.GapCond as a Bool); XOKF iv := extraOkOfF iv = true.
- STOP 3 (cascade): every form resting on the S3 matching gains the one hypothesis XOKF iv right after HypC2, body unchanged:
  stmt_S5_schur5 (schur4, G2NumX.CertStmts12 be88a4d3), stmt_S6_angles5 (angles4, G2NumX.CertStmts11 b865a305),
  stmt_S5_eigs3 (eigs2, G2Num.CertStmts5e 388b7d9c), stmt_S10_classes4 and stmt_S11_pairs5 (classes3 and pairs4,
  G2NumX.CertStmts10 7a8c6f8d), stmt_S13_c74 and stmt_S14_parity3 (c73 and parity2, G2NumX.CertS8bStmts2 ceeec0f5; written
  in a section with that file's opens).
-/
import G2NumX.CertStmtsSep
import G2NumX.CertStmts12
import G2NumX.CertS8bStmts2
import G2NumX.CertStmts13
import G2Num.CertMirror5cbF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

section CertStmts13A

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace


/-! ### The bundle -/


/-- the beta of every iterate s.1[j], j < II + 2, of the core's iteration is below BIG (form) -/
def betaItOkOfF (iv : IvData) : Bool :=
  match itOfF iv with
  | none => true
  | some s => (List.range' 0 (II + 2)).all fun j => decide (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)



/-- the extra checks of the restaged chain, one Bool -/
def extraOkOfF (iv : IvData) : Bool :=
  sepOkOf iv && scaleOkOf iv && betaItOkOfF iv && betaFrOkOf iv && !iv.grid.signed && gapCondOkOf iv

/-- the cascade hypothesis -/
def XOKF (iv : IvData) : Prop := extraOkOfF iv = true

/-! ### The cascade forms (predecessor + XOKF iv after HypC2, body unchanged) -/






end CertStmts13A

section CertStmts13B

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace



end CertStmts13B

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S3_gaps5
#check @G2Num.Cert5c.scaleOkOf
#check @G2Num.Cert5c.betaItOkOfF
#check @G2Num.Cert5c.betaFrOkOf
#check @G2Num.Cert5c.gapCondOkOf
#check @G2Num.Cert5c.extraOkOfF
#check @G2Num.Cert5c.XOKF
#check @G2Num.Cert5c.stmt_S5_schur5
#check @G2Num.Cert5c.stmt_S6_angles5
#check @G2Num.Cert5c.stmt_S5_eigs3
#check @G2Num.Cert5c.stmt_S10_classes4
#check @G2Num.Cert5c.stmt_S11_pairs5
#check @G2Num.Cert5c.stmt_S13_c74
#check @G2Num.Cert5c.stmt_S14_parity3
