/-
G2Num.CertStmtsAsm3 (statements only; generated
): the strip's per-core statement for core 5d at N = 3 and its replay link,
stmt_cert_5d4 and stmt_replay_link_5d4 (G2Num.Asm5dC, G2Num.LinkStmts5d) with model 3, Faithful 3 and Crit 3. The theorems
cert_5d3_of_topF and link_5d3_of_partsF follow after the review of the N = 3 forms.
-/
import G2Num.LinkStmts5d
import G2Num.CertStmtsSt3F
import G2Num.CertStmtsAsm3
import G2Num.PilotFullCore5dXF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5

/-- the per-core statement for the strip core 5d at N = 3 (model 3) with the extra conjunct -/
def stmt_cert_5d3F : Prop :=
  ∀ iv : IvData, iv.model = 3 → DataOK iv → DataCond5c iv → G2Num.PilotF5d.verdict5xF iv = true →
    0 < J0F iv - hF iv ∧ ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ (c : CertR) (m0 : ℕ), Faithful 3 J c ∧ Checklist c m0

/-- the replay link, strip core 5d with the extra conjunct, model 3 -/
def stmt_replay_link_5d3F : Prop :=
  ∀ iv : IvData, iv.model = 3 → G2Num.PilotF5d.verdict5xF iv = true → DataOK iv → DataCond5c iv →
    ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit 3 J m0

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_cert_5d3F
#check @G2Num.Cert5c.stmt_replay_link_5d3F
