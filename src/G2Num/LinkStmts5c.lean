/-
G2Num.LinkStmts5c (statements, and the one-line assembly): the replay link for core 5c (G2Num.PilotFullCore5c, both strips on
[3, 20]) and the small-J core c (G2Num.PilotSmallJ4c, N = 4 on [1/100, 3]), the fail-safe cores of the ruling 2026-11-27, split
along the generic L7 theorem (G2Num.L7.crit_of_cert):
- stmt_structural: the structural facts of the model (G2Num.L7.Structural) at every J > 0, N = 3, 4;
- stmt_cert_of_verdict_5c / stmt_cert_of_verdict_smallJc: a certified interval and its data give, at every J of the interval,
  certified reals that are faithful and pass the checklist (the per-core part: L4-L6 and the refinement of the verdict);
- link_5c_of_parts / link_smallJc_of_parts: the links follow (proved here from crit_of_cert).
-/
import G2Num.PilotFullCore5c
import G2Num.PilotSmallJ4c
import G2Num.L7Generic
import G2Num.LinkStmts

noncomputable section

namespace G2Num.Link5c

open G2S4a G2Kernel G2Num.Link G2Num.L7

/-- J0 and h of a core-5c interval (exact binary values) -/
def J0F (iv : G2Num.PilotF5c.IvData) : ℝ := (iv.j0Num : ℝ) / 2 ^ iv.j0Exp
def hF (iv : G2Num.PilotF5c.IvData) : ℝ := (iv.hNum : ℝ) / 2 ^ iv.hExp

/-- J0 and h of a small-J-core-c interval -/
def J0S (iv : G2Num.PilotS4c.IvData) : ℝ := (iv.j0Num : ℝ) / 2 ^ iv.j0Exp
def hS (iv : G2Num.PilotS4c.IvData) : ℝ := (iv.hNum : ℝ) / 2 ^ iv.hExp

/-- the number of cut states of a core-5c interval (the structure the check builds) -/
def nSF (iv : G2Num.PilotF5c.IvData) : ℕ :=
  if iv.model = 3 then (G2Num.StripS3.buildStruct3 iv.L G2Num.PilotF5c.P).nS else (G2Num.StripS.buildStruct iv.L G2Num.PilotF5c.P).nS

/-- the sizes and exponents of a core-5c interval's data (core 5c reads them without a check; the small-J core checks them,
stage "data size"): the Bessel pairs reach the indices the check reads, the frame has 4 · 3 · nS entries, the exponents are at most Q -/
def DataSize (iv : G2Num.PilotF5c.IvData) : Prop :=
  iv.j0Exp ≤ G2Num.PilotF5c.Q ∧ iv.hExp ≤ G2Num.PilotF5c.Q ∧
  (G2Num.PilotF5c.unpackI iv.frames).size = 12 * nSF iv ∧
  (if iv.model = 3 then
      2 * (iv.L + 59 + 2) ≤ (G2Num.PilotF5c.unpackI iv.iLo).size ∧ 2 * (iv.L + 89 + 1) ≤ (G2Num.PilotF5c.unpackI iv.iHi).size ∧
        2 * (2 * iv.L + 2) ≤ (G2Num.PilotF5c.unpackI iv.iMid).size
    else
      2 * (iv.L + 59 + 3) ≤ (G2Num.PilotF5c.unpackI iv.iLo).size ∧ 2 * (iv.L + 89 + 2) ≤ (G2Num.PilotF5c.unpackI iv.iHi).size ∧
        2 * (2 * iv.L + 3) ≤ (G2Num.PilotF5c.unpackI iv.iMid).size)

/-- the data hypothesis of a core-5c interval: G2Num.Link.DataOK's enclosures and the sizes of DataSize -/
def DataOK (iv : G2Num.PilotF5c.IvData) : Prop :=
  DataSize iv ∧
  PairsEncl iv.model (G2Num.PilotF5c.unpackI iv.iLo) (J0F iv - hF iv) ∧
  PairsEncl iv.model (G2Num.PilotF5c.unpackI iv.iHi) (J0F iv + hF iv) ∧
  PairsEncl iv.model (G2Num.PilotF5c.unpackI iv.iMid) (J0F iv)

/-- the data hypothesis of a small-J-core-c interval (N = 4) -/
def DataOKS4 (iv : G2Num.PilotS4c.IvData) : Prop :=
  PairsEncl 4 (G2Num.PilotS4c.unpackI iv.iLo) (J0S iv - hS iv) ∧
  PairsEncl 4 (G2Num.PilotS4c.unpackI iv.iHi) (J0S iv + hS iv) ∧
  PairsEncl 4 (G2Num.PilotS4c.unpackI iv.iMid) (J0S iv)

/-- the structural facts of the model at every J > 0 (N = 3, 4) -/
def stmt_structural : Prop := ∀ N : ℕ, (N = 3 ∨ N = 4) → ∀ J : ℝ, 0 < J → Structural N J

/-- the per-core part, core 5c: certified reals, faithful and passing the checklist, at every J of a certified interval -/
def stmt_cert_of_verdict_5c : Prop :=
  ∀ iv : G2Num.PilotF5c.IvData, (G2Num.PilotF5c.checkInterval iv).ok = true → DataOK iv →
    (iv.model = 4 → ∀ L, hRecoupling4 sixjSqR L) → (iv.model = 3 → ∀ L, hRecoupling3 sixjR three0R L) →
    (iv.model = 3 ∨ iv.model = 4) ∧ 0 < J0F iv - hF iv ∧
    ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ (c : CertR) (m0 : ℕ), Faithful iv.model J c ∧ Checklist c m0

/-- the per-core part, small-J core c -/
def stmt_cert_of_verdict_smallJc : Prop :=
  ∀ iv : G2Num.PilotS4c.IvData, (G2Num.PilotS4c.checkInterval iv).ok = true → DataOKS4 iv → (∀ L, hRecoupling4 sixjSqR L) →
    0 < J0S iv - hS iv ∧
    ∀ J ∈ Set.Icc (J0S iv - hS iv) (J0S iv + hS iv), ∃ (c : CertR) (m0 : ℕ), Faithful 4 J c ∧ Checklist c m0

/-- **the replay link, core 5c** -/
def stmt_replay_link_5c : Prop :=
  ∀ iv : G2Num.PilotF5c.IvData, (G2Num.PilotF5c.checkInterval iv).ok = true → DataOK iv →
    (iv.model = 4 → ∀ L, hRecoupling4 sixjSqR L) → (iv.model = 3 → ∀ L, hRecoupling3 sixjR three0R L) →
    ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit iv.model J m0

/-- **the replay link, small-J core c** -/
def stmt_replay_link_smallJc : Prop :=
  ∀ iv : G2Num.PilotS4c.IvData, (G2Num.PilotS4c.checkInterval iv).ok = true → DataOKS4 iv → (∀ L, hRecoupling4 sixjSqR L) →
    ∀ J ∈ Set.Icc (J0S iv - hS iv) (J0S iv + hS iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit 4 J m0

/-- the core-5c link from its parts (crit_of_cert) -/
theorem link_5c_of_parts (hst : stmt_structural) (hcv : stmt_cert_of_verdict_5c) : stmt_replay_link_5c := by
  intro iv hok hD h4 h3 J hJ
  obtain ⟨hmod, hpos, hc⟩ := hcv iv hok hD h4 h3
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert iv.model J c m0 (hst iv.model hmod J hJ0) hF hC⟩

/-- the small-J-core-c link from its parts -/
theorem link_smallJc_of_parts (hst : stmt_structural) (hcv : stmt_cert_of_verdict_smallJc) : stmt_replay_link_smallJc := by
  intro iv hok hD h4 J hJ
  obtain ⟨hpos, hc⟩ := hcv iv hok hD h4
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 4 J c m0 (hst 4 (Or.inr rfl) J hJ0) hF hC⟩

end G2Num.Link5c
