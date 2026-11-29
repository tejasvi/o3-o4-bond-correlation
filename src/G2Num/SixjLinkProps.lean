/-
G2Num.SixjLinkProps (kernel-only): the three hypotheses on the N = 4 6j parameter that VecMode2 (norm_QL_Top_vec) and
L5StmtsV's stmt_betaV take, discharged for the link's parameter G2Num.Link.sixjSqR: nonnegativity (G2Num.SixJ.sixjSq_nonneg), zero
off the four triads (the definition of sixjSq), and hRecoupling4 for every L (hRecoupling4_proved, through the equality
of G2Num.Link.sixjSqR with G2S4a.sixjSqR, both the rational sixjSq cast to ℝ).
-/
import G2Num.LinkStmts
import G2S4a.RacD

set_option autoImplicit false

namespace G2Num.Link

theorem sixjSqR_eq_S4a : G2Num.Link.sixjSqR = G2S4a.sixjSqR := by
  funext a b c d e f
  rfl

theorem sixjSqR_nonneg_link (a b c d e f : ℕ) : 0 ≤ G2Num.Link.sixjSqR a b c d e f := by
  unfold G2Num.Link.sixjSqR
  exact Rat.cast_nonneg.mpr (G2Num.SixJ.sixjSq_nonneg a b c d e f)

theorem adm_of_triad {a b c : ℕ} (h : G2Num.SixJ.triad a b c) : G2S4a.adm a b c := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨Nat.even_iff.mpr h0, h1, h2, h3⟩

theorem sixjSqR_tri_link (a b c d e f : ℕ) (h : G2Num.Link.sixjSqR a b c d e f ≠ 0) :
    G2S4a.adm a b c ∧ G2S4a.adm a e f ∧ G2S4a.adm d b f ∧ G2S4a.adm d e c := by
  unfold G2Num.Link.sixjSqR G2Num.SixJ.sixjSq at h
  by_cases hT : G2Num.SixJ.triad a b c ∧ G2Num.SixJ.triad a e f ∧ G2Num.SixJ.triad d b f ∧ G2Num.SixJ.triad d e c
  · exact ⟨adm_of_triad hT.1, adm_of_triad hT.2.1, adm_of_triad hT.2.2.1, adm_of_triad hT.2.2.2⟩
  · rw [if_neg hT, Rat.cast_zero] at h
    exact absurd rfl h

theorem hRecoupling4_link (L : ℕ) : G2S4a.hRecoupling4 G2Num.Link.sixjSqR L := by
  rw [sixjSqR_eq_S4a]
  exact G2S4a.hRecoupling4_proved L

end G2Num.Link

#print axioms G2Num.Link.sixjSqR_nonneg_link
#print axioms G2Num.Link.sixjSqR_tri_link
#print axioms G2Num.Link.hRecoupling4_link
