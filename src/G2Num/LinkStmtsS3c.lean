/-
G2Num.LinkStmtsS3c (statements, and the one-line assembly): the replay link for the small-J N = 3 core (G2Num.PilotSmallJ3c, N = 3
on [1/100, 3]; the approval 2026-11-28 of the plan), split along the generic L7 theorem as G2Num.LinkStmts5c
splits the small-J core c's link:
- DataOKS3: the data enclose i_l(J) at J0 - h, J0 + h and J0 (the core checks the sizes and exponents itself, stage "data size");
- stmt_cert_of_verdict_smallJ3c: the per-core part (L4-L6 and the refinement of the verdict);
- stmt_replay_link_smallJ3c: Theorem 6.6 at N = 3 on one certified interval;
- link_smallJ3c_of_parts: proved here from G2Num.L7.crit_of_cert and G2Num.Link5c.stmt_structural.
The small-J core has no Combes-Thomas grid, so no grid-sign condition enters.
-/
import G2Num.PilotSmallJ3c
import G2Num.LinkStmts5c

set_option autoImplicit false

noncomputable section

namespace G2Num.LinkS3c

open G2S4a G2Kernel G2Num.Link G2Num.L7 G2Num.Link5c

/-- J0 and h of a small-J N = 3 interval (exact binary values) -/
def J0S3 (iv : G2Num.PilotS3c.IvData) : ℝ := (iv.j0Num : ℝ) / 2 ^ iv.j0Exp
def hS3 (iv : G2Num.PilotS3c.IvData) : ℝ := (iv.hNum : ℝ) / 2 ^ iv.hExp

/-- the data hypothesis of a small-J N = 3 interval: i_l(J) at index l -/
def DataOKS3 (iv : G2Num.PilotS3c.IvData) : Prop :=
  PairsEncl 3 (G2Num.PilotS3c.unpackI iv.iLo) (J0S3 iv - hS3 iv) ∧
  PairsEncl 3 (G2Num.PilotS3c.unpackI iv.iHi) (J0S3 iv + hS3 iv) ∧
  PairsEncl 3 (G2Num.PilotS3c.unpackI iv.iMid) (J0S3 iv)

/-- the per-core part, small-J N = 3 core -/
def stmt_cert_of_verdict_smallJ3c : Prop :=
  ∀ iv : G2Num.PilotS3c.IvData, (G2Num.PilotS3c.checkInterval iv).ok = true → DataOKS3 iv → (∀ L, hRecoupling3 sixjR three0R L) →
    0 < J0S3 iv - hS3 iv ∧
    ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv), ∃ (c : CertR) (m0 : ℕ), Faithful 3 J c ∧ Checklist c m0

/-- **the replay link, small-J N = 3 core** -/
def stmt_replay_link_smallJ3c : Prop :=
  ∀ iv : G2Num.PilotS3c.IvData, (G2Num.PilotS3c.checkInterval iv).ok = true → DataOKS3 iv → (∀ L, hRecoupling3 sixjR three0R L) →
    ∀ J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit 3 J m0

/-- the small-J N = 3 link from its parts -/
theorem link_smallJ3c_of_parts (hst : stmt_structural) (hcv : stmt_cert_of_verdict_smallJ3c) : stmt_replay_link_smallJ3c := by
  intro iv hok hD h3 J hJ
  obtain ⟨hpos, hc⟩ := hcv iv hok hD h3
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 3 J c m0 (hst 3 (Or.inl rfl) J hJ0) hF hC⟩

#print axioms link_smallJ3c_of_parts

end G2Num.LinkS3c
