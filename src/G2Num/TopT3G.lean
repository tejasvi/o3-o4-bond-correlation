/-
G2Num.TopT3G (
; the plan): T3 (Theorem 1.4 (ii)) at N = 3 and N = 4, in exactly the form of the conclusion of G2S4a.stripD_S4a, as
G2Num.TopT3.T3_of but with the N = 3 half on the FIXED core: the N = 3 stage statements are their F versions (G2Num.CertStmtsSt3F),
the N = 3 assembly is cert_5d3_of_topF (G2Num.Asm5d3F) and Theorem 6.6 at N = 3 is hThm66_3_ofF (G2Num.CoverAsmStripF, links
G2Num.FinalN3F over the run theorems R5xN3F.okK of the fixed core). The N = 4 half is unchanged.
-/
import G2Num.CoverAsmN4
import G2Num.CoverAsmN3F
import G2Num.Asm5dC
import G2Num.Asm5d3F

set_option autoImplicit false

noncomputable section

namespace G2Num.TopT3G

open G2Kernel G2S4a G2Num.Cover G2Num.Cert5c

/-- **T3 (Theorem 1.4 (ii)) at N = 3 and N = 4**, N = 3 on the fixed core, from the open inputs -/
theorem T3_ofG
    (hW3 : hWeak 3) (hW4 : hWeak 4) (hCP3 : hCornerPair 3) (hCP4 : hCornerPair 4)
    (hE4 : stmt_S5_eigs3) (hC4 : stmt_S10_classes4) (hP4 : stmt_S11_pairs5) (h12_4 : stmt_S12_c62) (h13_4 : stmt_S13_c74)
    (h14_4 : stmt_S14_parity3)
    (hE3 : stmt_S5_eigs3_3F) (hC3 : stmt_S10_classes4_3F) (hP3 : stmt_S11_pairs5_3F) (h12_3 : stmt_S12_c62_3F)
    (h13_3 : stmt_S13_c74_3F) (h14_3 : stmt_S14_parity3_3F)
    (hsj4 : ∀ p ∈ G2Num.CoverAsm.sjCov4.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0)
    (hsj3 : ∀ p ∈ G2Num.CoverAsm.sjCov3.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0) :
    ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) := by
  intro N hN
  rcases hN with rfl | rfl
  · exact G2S4a.stripD_S4a 3 (Or.inl rfl) hW3
      (G2Num.CoverAsm.hThm66_3_ofF (cert_5d3_of_topF hE3 hC3 hP3 h12_3 h13_3 h14_3) hsj3) hCP3
  · exact G2S4a.stripD_S4a 4 (Or.inr rfl) hW4
      (G2Num.CoverAsm.hThm66_4_of (cert_5d4_of_top hE4 hC4 hP4 h12_4 h13_4 h14_4) hsj4) hCP4

end G2Num.TopT3G

#print axioms G2Num.TopT3G.T3_ofG
