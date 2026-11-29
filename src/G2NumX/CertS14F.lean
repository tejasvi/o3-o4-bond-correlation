/-
G2NumX.CertS14 (kernel-only): stage 14 of cert_of_verdict for core 5c, model 4, the (C1) parity of φ3, from the stage
statements it uses, taken as hypotheses:
  S14_parity2_of : stmt_S1_frame2 → stmt_S6_angles2 → (∀ iv, HypC iv → FlipFacts iv) → stmt_stRep_isEnum → stmt_S14_parity2
(the revised stages of G2Num.CertStmts5e, under HypC2), and the same for the statements of G2Num.CertStmts5c:
  S14_parity_of : stmt_S1_frame → stmt_S6_angles → (∀ iv, HypC iv → FlipFacts iv) → stmt_stRep_isEnum → stmt_S14_parity.
Route. The verdict gives every stage check, orderOkOf and parityOkOf (verdict_partsF). The frame data enclose the frame vector v_2
exactly (VF_encl; the frame has 12 nS entries by DataSize); S1's enclosure of |v_2|², the margin of frameOk and encl_invsqrt
enclose vln_2 = |v_2|⁻¹ v_2 (vln_encl). FlipFacts turns flipL on the embedded vector into the core's permutation, so ⟨v̂_2, F v̂_2⟩
is the enclosed dot product of vln_2 and its permutation, at most parOf/2^Q (inner_vhat_flip_le). With a = ±φ3 and b = v̂_2:
⟨a, Fa⟩ ≤ ⟨b, Fb⟩ + 2‖a - b‖ for ‖a‖, ‖b‖ ≤ 1 and F an isometry (inner_flip_le), and S6 at l = 2 bounds ‖a - b‖. The margin
follows from parityOkOf, sq2C ≥ √2 2^Q and θ_2 ≥ 0 (S6 bounds a norm by √2 θ_2/2^Q).
-/
import G2NumX.CertS8bStmts2
import G2S4a.Flip3
import G2S4a.Link4
import G2S4a.Spec
import G2S4a.ModesA
import G2NumX.CertS14
import G2Num.CertMirror5ccF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### the stage checks of the verdict -/

theorem verdict_partsF {iv : IvData} (h : verdictOfF iv = true) :
    frameOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧
      angleOk iv = true ∧ orderOkOf iv = true ∧ parityOkOf iv = true := by
  unfold verdictOfF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hm⟩ := h
  refine ⟨h2, h3, h4, h5, h6, h7, ?_⟩
  split at hm
  · exact absurd hm Bool.false_ne_true
  · split at hm
    · exact absurd hm Bool.false_ne_true
    · simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · simp only [Bool.and_eq_true] at hm
        obtain ⟨_, hm⟩ := hm
        split at hm
        · exact absurd hm Bool.false_ne_true
        · simp only [Bool.and_eq_true] at hm
          exact ⟨hm.1.1.1.1.1.1.1.1.1.1.1.1, hm.2⟩
/-! ### the interval -/




/-! ### the frame data enclose the frame vectors -/












/-! ### the model side -/








/-! ### the parity reading -/


/-! ### the margin of the parity check -/







/-! ### stage 14 -/






end G2Num.Cert5c

#check @G2Num.Cert5c.S14_parity2_of
#check @G2Num.Cert5c.S14_parity_of
#print axioms G2Num.Cert5c.S14_parity2_of
#print axioms G2Num.Cert5c.S14_parity_of
