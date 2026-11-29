/- patched from CertStmtsS0e.lean 0a72a653 with (1 replacements) -/
/- generated (mode m2s4c) from CertStmtsS0e.lean 8791e522 -/
/-
G2Num.SJ4.CertStmtsS0e (statements only; supersedes G2Num.CertStmtsS0d ef82a07c entirely, which is moved to num/trash and never imported:
its stmt_S0_leibniz3 duplicated declaration and lacked 0 ≤ iv.cwQ). stmt_S0_vtmv2: the vtmv statement of G2Num.CertStmts5c
with the data conditions iv.L ≤ 59 (S0.2, stmt_S0_blEncl3 of G2Num.CertStmtsS0c) and 0 ≤ iv.cwQ (S0.3, stmt_S0_leibniz3 in
G2Num.S3StmtsS0 a58edf44, copied byte for byte).
-/
import G2Num.SJ4.CertStmtsS0c
import G2Num.SJ4.S3StmtsS0

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-- S0 (revised): vtmv encloses X~ of its kinds on enclosed vector polynomials, for L ≤ 59 and cw ≥ 0 -/
def stmt_S0_vtmv2 : Prop :=
  ∀ iv : IvData, HypC iv → iv.L ≤ 59 → ∀ (kinds : Array Kind) (v : VT) (φ : ℝ → ℕ → ℝ),
    VT.Encl (G2Num.L5S.hQs iv) v (nSt iv) φ →
    ∀ q < kinds.size, VT.Encl (G2Num.L5S.hQs iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds v).1[q]!) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)

end G2Num.CertSJ4.M
