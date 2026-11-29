/- generated from G2SJ.Stage3c 6a5513c4 (re-pointed to the fixed core; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.Stage3c (executable definitions; the staged small-J core c, N = 3): G2SJ.Stage3b 88dfca0a (unchanged, imported) plus one
fail-safe verdict conjunct, extraOkOf_SJ, that holds the conditions the proofs need and the core's own checks do not cover
('s sweep of stages 3 and 7-10 of 2026-11-28, the request):
- sepOk_SJ (sepOkR): λ5 lies strictly below every frame's Weinstein interval, rr_k + lam5 < TM.lower ρ_k for k < 4, with the
  Weinstein radius rr_k = frRk_k/√denlo_k of R3 and the stage-2 lam5 of pointSt; the core's gap check uses frRk_k in place of
  rr_k (the mirror of the strip's sepOkOf, G2NumX.CertStmtsSep c2033eb6);
- the data condition L ≤ 59 (so far a hypothesis of the link, HypSJ): the transported S0 (S0.2 and vtmv) carries it, and the
  small-J L5.3 needs L ≤ 63; every certified small-J interval has L between 10 and 30.
The sweep found no other unchecked condition in stages 7-10: every division and square root there is guarded by a verdict
check (u0b, κ0, κ0 - trel, ve, dene, 1 - thTr_0, dAl, alo, am, av, amv, llo_k - τs, gaps, denlo, deltaB, 1 - ef); the SI.BIG
values are identities of min-folds (afr, the deep fold, the pair loop, gapsS), never fallbacks for a failed bound; the op-mode
core has no Combes-Thomas leak (no bxOf, no beta, no grid).
-/
import G2SJ.Stage3by

set_option autoImplicit false

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- sepOk_SJ: rr_k + lam5 < TM.lower ρ_k for every frame k < 4 -/
def sepOkR (r : R0) (f : R1) (g : R3) (lam5 : Int) : Bool :=
  (List.range' 0 4).all (fun k => decide (g.rr[k]! + lam5 < TM.lower r.c f.rhos[k]!))

/-- the conditions the proofs need that the core's checks do not cover: sepOk_SJ and L ≤ 59 -/
def extraOkOf_SJ (iv : IvData) : Bool :=
  let r := setupS iv
  let f := frameS r
  let p := pointSt r f
  let g := gapsS r f p.lam5
  sepOkR r f g p.lam5 && decide (iv.L ≤ 59)

/-- the staged verdict of the restaged core c: verdictOfB and the fail-safe conjunct -/
def verdictOfC (iv : IvData) : Bool := verdictOfB iv && extraOkOf_SJ iv

end G2Num.CertSJ3Y
