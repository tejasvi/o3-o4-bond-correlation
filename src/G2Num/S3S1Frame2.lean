/-
G2Num.S3S1Frame2 (stage S1 for main;: revised frame stage stmt_S1_frame2
(G2Num.CertStmts5e 388b7d9c, l.33; HypC2 = HypC ∧ DataCond5c, DataCond5c iv = iv.L ≤ 59 ∧ 0 ≤ iv.cwQ) from the revised S0 stage
statement stmt_S0_vtmv2 (G2Num.CertStmtsS0e 8791e522, l.19), taken as a hypothesis, by the core lemma S1_core of S3S1Frame.
-/
import G2Num.S3S1Frame
import G2Num.CertStmts5e
import G2Num.CertStmtsS0e

set_option autoImplicit false

noncomputable section

namespace G2Num.S3L

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

/-- **S1 (stmt_S1_frame2 of CertStmts5e)** from the S0 stage statement stmt_S0_vtmv2 -/
theorem S1_frame2_of_vtmv2 (h0 : stmt_S0_vtmv2) : stmt_S1_frame2 := by
  intro iv hC2 hF k hk
  obtain ⟨hC, hL, hc⟩ := hC2
  exact S1_core iv hC hF k hk
    (h0 iv hC hL hc #[Kind.S] ((VFOf iv)[k]!) (vFn iv k) (frame_encl iv hC k hk) 0 (by simp))

end G2Num.S3L
