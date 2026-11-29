/-
G2Num.Asm5dA (kernel-only; rows in "Strip top assembly"): the parts of the
strip top assembly (DRAFT_num_strip_assembly_v1 1b64a20d §3, approved) that do not depend on CertStmts13's XOKF forms: the verdict's setup
check and witnesses, HypC2 from the data conditions (hRecoupling4 by hRecoupling4_proved), 0 < J0F - hF, and the assembly of
the certificate from the stage conclusions (pure reals: c' = S11's c with d12..x22, par, det and c7 := c7det replaced; m0 = 1).
-/
import G2Num.L5S0a
import G2S4a.RacD
import G2Num.CertStmts5e
import G2Num.Asm5dA
import G2Num.CertMirror5cbF
import G2Num.CertMirror5ccF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem verdictOf_setupOkF {iv : IvData} (h : verdictOfF iv = true) : setupOk iv = true := by
  unfold verdictOfF at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem verdictOf_witF {iv : IvData} (h : verdictOfF iv = true) :
    ∃ s, itOfF iv = some s ∧ ∃ data0, data0Of iv s = some data0 ∧
      ∃ etav av amv : Int, deepFoldOfF iv s data0 = some (etav, av, amv) := by
  unfold verdictOfF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hm⟩ := h
  split at hm
  · exact absurd hm (by simp)
  · rename_i s hs
    refine ⟨s, hs, ?_⟩
    split at hm
    · exact absurd hm (by simp)
    · rename_i data0 hd
      refine ⟨data0, hd, ?_⟩
      simp only [Bool.and_eq_true] at hm
      obtain ⟨-, hm2⟩ := hm
      split at hm2
      · exact absurd hm2 (by simp)
      · rename_i etav av amv hf
        exact ⟨etav, av, amv, hf⟩




end G2Num.Cert5c

#print axioms G2Num.Cert5c.verdictOf_setupOkF
#print axioms G2Num.Cert5c.verdictOf_witF
#print axioms G2Num.Cert5c.hypC2_of
#print axioms G2Num.Cert5c.pos_of_hypC
#print axioms G2Num.Cert5c.cert_assemble4
