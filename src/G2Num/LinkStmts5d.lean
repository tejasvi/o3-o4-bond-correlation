/-
G2Num.LinkStmts5d (statements first
): the replay link for the strip rerun core 5d with the extra conjunct (model 4).
The replayed function is G2Num.PilotF5d.verdict5x (the v2 strip run files prove `verdict5x ivK = true` per interval); the data
conditions are DataOK (Link5c: the Bessel pairs enclose the data at J0 - h, J0 + h, J0, and the sizes) and DataCond5c (L ≤ 59 and
0 ≤ cwQ, decided per interval); the grid sign is checked inside verdict5x. link_5d4_of_parts is link_5c_of_parts on stmt_cert_5d4.
-/
import G2Num.Asm5dC

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5

/-- **the replay link, strip core 5d with the extra conjunct (model 4)** -/
def stmt_replay_link_5d4 : Prop :=
  ∀ iv : IvData, iv.model = 4 → G2Num.PilotF5d.verdict5x iv = true → DataOK iv → DataCond5c iv →
    ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit 4 J m0

/-- the link from its parts (crit_of_cert) -/
theorem link_5d4_of_parts (hst : stmt_structural) (hcv : stmt_cert_5d4) : stmt_replay_link_5d4 := by
  intro iv hm hv hD hDC J hJ
  obtain ⟨hpos, hc⟩ := hcv iv hm hD hDC hv
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 4 J c m0 (hst 4 (Or.inr rfl) J hJ0) hF hC⟩

end G2Num.Cert5c

#print axioms G2Num.Cert5c.link_5d4_of_parts
