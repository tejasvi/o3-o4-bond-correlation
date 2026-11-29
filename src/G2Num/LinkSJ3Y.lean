/-
G2Num.LinkSJ3Y (kernel-only, written
before this module): the small-J replay link at N = 3 over the report of extended rerun core on the sign-fixed core,
G2Num.CertSJ3Y.RC.checkIntervalCX. From the structural facts and per-core statement G2Num.CertSJ3Y.stmt_cert_SJ3 (G2SJ.Spec3y), an
interval whose run report is ok and whose Bessel data enclose the true values gives the criterion at N = 3 on [J0 - h, J0 + h]. As
link_SJ4X_of_parts (LinkSJ4X), with the recoupling hypothesis at N = 3 discharged by G2Num.Cert5c.hRec3_proved.
-/
import G2SJ.Spec3y
import G2Num.LinkStmtsS3c
import G2Num.Asm5d3

set_option autoImplicit false

noncomputable section

namespace G2Num.LinkSJ3Y

open G2S4a G2Kernel G2Num.Link G2Num.L7

/-- **the small-J replay link at N = 3** (restaged sign-fixed core, run report RC.checkIntervalCX) -/
theorem link_SJ3Y_of_parts (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ iv : G2Num.PilotS3c.IvData, (G2Num.CertSJ3Y.RC.checkIntervalCX iv).ok = true → G2Num.LinkS3c.DataOKS3 iv →
      ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 iv - G2Num.LinkS3c.hS3 iv) (G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv),
        ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 := by
  intro iv hok hD J hJ
  obtain ⟨hpos, hc⟩ := hcert iv hok hD G2Num.Cert5c.hRec3_proved
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 3 J c m0 (hst 3 (Or.inl rfl) J hJ0) hF hC⟩

end G2Num.LinkSJ3Y

#print axioms G2Num.LinkSJ3Y.link_SJ3Y_of_parts
