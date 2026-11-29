/-
G2Num.LinkSJ4X (kernel-only, written
before this module): the small-J replay link at N = 4 over the report of extended rerun core RC.checkIntervalCX. From the
structural facts and per-core statement G2Num.CertSJ4.stmt_cert_SJ4 (G2SJ.Spec4h), an interval whose run report is ok and
whose Bessel data enclose the true values gives the criterion on [J0 - h, J0 + h]. As link_smallJc_of_parts (LinkStmts5c), with the
recoupling hypothesis of the statement discharged by G2Num.Link.hRecoupling4_link.
-/
import G2SJ.Spec4h
import G2Num.LinkStmts5c
import G2Num.SixjLinkProps

set_option autoImplicit false

noncomputable section

namespace G2Num.LinkSJ4X

open G2S4a G2Kernel G2Num.Link G2Num.L7

/-- **the small-J replay link at N = 4** (restaged core, run report RC.checkIntervalCX) -/
theorem link_SJ4X_of_parts (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ iv : G2Num.PilotS4c.IvData, (G2Num.CertSJ4.RC.checkIntervalCX iv).ok = true → G2Num.Link5c.DataOKS4 iv →
      ∀ J ∈ Set.Icc (G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv),
        ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 := by
  intro iv hok hD J hJ
  obtain ⟨hpos, hc⟩ := hcert iv hok hD G2Num.Link.hRecoupling4_link
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 4 J c m0 (hst 4 (Or.inr rfl) J hJ0) hF hC⟩

end G2Num.LinkSJ4X

#print axioms G2Num.LinkSJ4X.link_SJ4X_of_parts
