/-
G2Num.T3FinalE:
 Imports T3FinalD (n4_stages, T3_N4_final, T3_final_D unchanged) and adds the
N = 3 side on the fixed core. n3_stages: every N = 3 F stage statement of G2Num.TopT3G.T3_ofG from the frozen provers (the frozen
provers) and the N = 3 leaves of T3FinalC. T3_N3_final: Theorem 1.4 (ii)
at N = 3, only the small-J cover hsj3 open. T3_final_E: T3 at N = 3, 4 from T3_ofG, only hsj4 and hsj3 open. Builds only in a
merged tree.
-/
import G2Num.T3FinalD
import G2S4a.CertW1aN3F
import G2S4a.CertW1bN3F
import G2S4a.CertS5VRN3F
import G2S4a.S10BlkN3
import G2S4a.S10HzWN3F
import G2NumX.S3S10As4N3F
import G2NumX.CertXOKN3F
import G2NumX.CertS12bN3F
import G2NumX.IterRad3VF
import G2S4a.CertS2kN3
import G2S4a.S3S1Frame2N3
import G2S4a.KindNorm3
import G2S4a.FlipStrip3
import G2S4a.L53Va
import G2NumX.L53xF
import G2Num.L5CTc3
import G2NumX.N3Trunc
import G2Num.L5S0r3
import G2Num.L5S0p3
import G2Num.L5S0q3
import G2Num.S3Leib3b

set_option autoImplicit false

noncomputable section

namespace G2Num.T3Final

open G2Kernel G2S4a G2Num.Cover G2Num.Cert5c

/-- every N = 3 F strip stage statement, from the frozen provers (the authors) and the N = 3 leaves -/
theorem n3_stages : stmt_S5_eigs3_3F ∧ stmt_S10_classes4_3F ∧ stmt_S11_pairs5_3F ∧ stmt_S12_c62_3F ∧ stmt_S13_c74_3F ∧
    stmt_S14_parity3_3F := by
  have hE := G2S4a.L53.stmt_stRep_isEnum_holds
  have hst3 := G2S4a.L53V.stmt_states3_eq_holds
  have hL3 := G2Num.L53x.stmt_L53_struct3_holds
  have hv3 : stmt_S0_vtmv2_3 := vtmv2_3_of_enum hE hL3 hst3
  have hf3 : stmt_S1_frame2_3 := G2S4a.Cert.S1_frame2_of_vtmv2N3 hv3
  have hl3 : stmt_S2_lam5_2_3 := G2S4a.Cert.stmt_S2_lam5_2_holdsN3 hL3 (ptEncl2_3_of_enum hE hst3)
    (blEncl3_3_of_enum hE hst3) (G2Num.S3L.leibniz3_3_of_states hst3) (G2Num.S3L.leibniz3pt_3_of_states hst3)
    G2Num.L5.applyK_holds
  have hs53 : stmt_S5_schur5_3F :=
    G2S4a.Cert.stmt_S5_schur5_holdsN3F hf3 hl3 G2Num.L5.tauInf3_holds G2Num.L5.cQ3_holds
  have he53 : stmt_S5_eigs3_3F :=
    G2S4a.Cert.stmt_S5_eigs3_holdsN3F hf3 hl3 G2Num.L5.tauInf3_holds G2Num.L5.cQ3_holds
  have ha63 : stmt_S6_angles5_3F :=
    G2S4a.Cert.stmt_S6_angles5_holdsN3F hf3 hl3 G2Num.L5.tauInf3_holds G2Num.L5.cQ3_holds G2Num.L5.betaV3_holds
  have hvL3 : stmt_S5_vertLeak_3F :=
    G2S4a.Cert.stmt_S5_vertLeak_holdsN3F hf3 hl3 G2Num.L5.tauInf3_holds G2Num.L5.cQ3_holds
  have hrL3 : stmt_S5_rLeakH_3F :=
    G2S4a.Cert.stmt_S5_rLeakH_holdsN3F hf3 hl3 G2Num.L5.tauInf3_holds G2Num.L5.cQ3_holds
  have hhz3 : stmt_S10_horiz_3F := G2Num.Cert5c.stmt_S10_horiz_holdsN3F hv3 hs53 ha63 hvL3 hrL3
  have hC3 : stmt_S10_classes4_3F :=
    G2Num.Cert5c.s3_classes4N3F hv3 hs53 ha63 hvL3 G2S4a.Cert.stmt_S10_blockPair_holdsN3 hhz3
  exact ⟨he53, hC3, G2Num.Cert5c.S11_pairs5_3_ofF hs53, G2Num.Cert5c.S12_c62_3_ofF hE,
    G2Num.Cert5c.S13_c74_3_of_S0F G2S4a.kindNormFacts3_holds hE hv3 hs53 hC3,
    G2Num.Cert5c.S14_parity3_3_ofF hf3 ha63 G2S4a.flipFacts3_holds hE⟩

/-- **T3 (Theorem 1.4 (ii)) at N = 3** on the fixed core with no open strip input: only the small-J side -/
theorem T3_N3_final
    (hsj3 : ∀ p ∈ G2Num.CoverAsm.sjCov3.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0) :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov 3 (strip n) (uniform J) (bond e) (bond f) := by
  obtain ⟨hE3, hC3, hP3, h12_3, h13_3, h14_3⟩ := n3_stages
  exact G2S4a.stripD_S4a 3 (Or.inl rfl) (G2S1W.hWeak_holds (Or.inl rfl))
    (G2Num.CoverAsm.hThm66_3_ofF (G2Num.Cert5c.cert_5d3_of_topF hE3 hC3 hP3 h12_3 h13_3 h14_3) hsj3)
    (G2S3.hCornerPair_holds 3 (Or.inl rfl))

/-- **T3 (Theorem 1.4 (ii)) at N = 3 and N = 4** with no open strip input: only the small-J sides -/
theorem T3_final_E
    (hsj4 : ∀ p ∈ G2Num.CoverAsm.sjCov4.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0)
    (hsj3 : ∀ p ∈ G2Num.CoverAsm.sjCov3.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0) :
    ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) := by
  obtain ⟨he5, hC4, hP4, h12, h13, h14⟩ := n4_stages
  obtain ⟨hE3, hC3, hP3, h12_3, h13_3, h14_3⟩ := n3_stages
  exact G2Num.TopT3G.T3_ofG (G2S1W.hWeak_holds (Or.inl rfl)) (G2S1W.hWeak_holds (Or.inr rfl))
    (G2S3.hCornerPair_holds 3 (Or.inl rfl)) (G2S3.hCornerPair_holds 4 (Or.inr rfl))
    he5 hC4 hP4 h12 h13 h14 hE3 hC3 hP3 h12_3 h13_3 h14_3 hsj4 hsj3

end G2Num.T3Final

#print axioms G2Num.T3Final.n3_stages
#print axioms G2Num.T3Final.T3_N3_final
#print axioms G2Num.T3Final.T3_final_E
