/-
G2Num.T3FinalD:
 T3_N4_final: Theorem 1.4 (ii) at N = 4 with every strip input discharged by its owner's frozen theorem
(S10 by s3_classes4 in the M copy G2NumX.S3S10As4M, from stmt_S10_blockPair_holds and stmt_S10_horiz_holds; S13 by
S13_c74_of_S0, IRMS13); only the small-J side is open. T3_final_D: T3 at N = 3, 4 from G2Num.TopT3G.T3_ofG with the same
N = 4 discharges; the N = 3 F stage statements stay hypotheses until the F provers land. Builds only in a merged tree.
-/
import G2Num.TopT3G
import G2S1.W3Tb
import G2S3.Corner
import G2S4a.CertW1
import G2S4a.CertS2k
import G2S4a.CertS5V
import G2S4a.CertS5R
import G2S4a.S10Blk
import G2NumX.S10HzWM
import G2S4a.KindNorm2
import G2S4a.FlipStrip
import G2S4a.L53a
import G2S4a.L53i
import G2Num.S3S1Frame2
import G2Num.L5S0j
import G2Num.L5S0b
import G2Num.L5S0d
import G2Num.S3Leib
import G2Num.L5AK5
import G2Num.L5Trunc
import G2Num.L5CTc
import G2NumX.CertXOK
import G2NumX.CertS12b
import G2NumX.IRMS13
import G2NumX.S3S10As4M

set_option autoImplicit false

noncomputable section

namespace G2Num.T3Final

open G2Kernel G2S4a G2Num.Cover G2Num.Cert5c

/-- every N = 4 strip stage statement, from the frozen provers (the authors and the S0 leaves) -/
theorem n4_stages : stmt_S5_eigs3 ∧ stmt_S10_classes4 ∧ stmt_S11_pairs5 ∧ stmt_S12_c62 ∧ stmt_S13_c74 ∧ stmt_S14_parity3 := by
  have hE := G2S4a.L53.stmt_stRep_isEnum_holds
  have hv4 : stmt_S0_vtmv2 := vtmv2_of_parts hE G2Num.S3L.leibniz3 G2S4a.L53.stmt_L53_struct_holds
  have hf4 : stmt_S1_frame2 := G2Num.S3L.S1_frame2_of_vtmv2 hv4
  have hl4 : stmt_S2_lam5_2 := G2S4a.Cert.stmt_S2_lam5_2_holds (ptEncl2_of_enum hE) (blEncl3_of_enum hE)
    G2Num.S3L.leibniz3 G2Num.S3L.leibniz3_pt G2Num.L5.applyK_holds
  have hs5 : stmt_S5_schur5 :=
    G2S4a.Cert.stmt_S5_schur5_holds hf4 hl4 G2Num.L5.tauInf_holds G2Num.L5.cQ_holds
  have he5 : stmt_S5_eigs3 :=
    G2S4a.Cert.stmt_S5_eigs3_holds hf4 hl4 G2Num.L5.tauInf_holds G2Num.L5.cQ_holds
  have ha6 : stmt_S6_angles5 :=
    G2S4a.Cert.stmt_S6_angles5_holds hf4 hl4 G2Num.L5.tauInf_holds G2Num.L5.cQ_holds G2Num.L5.betaV_holds
  have hvL : stmt_S5_vertLeak :=
    G2S4a.Cert.stmt_S5_vertLeak_holds hf4 hl4 G2Num.L5.tauInf_holds G2Num.L5.cQ_holds
  have hrL : stmt_S5_rLeakH :=
    G2S4a.Cert.stmt_S5_rLeakH_holds hf4 hl4 G2Num.L5.tauInf_holds G2Num.L5.cQ_holds
  have hhz : stmt_S10_horiz := stmt_S10_horiz_holds hv4 hs5 ha6 hvL hrL
  have hC4 : stmt_S10_classes4 := s3_classes4 hv4 hs5 ha6 hvL G2S4a.Cert.stmt_S10_blockPair_holds hhz
  exact ⟨he5, hC4, S11_pairs5_of hs5, S12_c62_of hE, S13_c74_of_S0 G2S4a.KindNormFacts_holds hE hv4 hs5 hC4,
    S14_parity3_of hf4 ha6 G2S4a.flipFacts_holds hE⟩

/-- **T3 (Theorem 1.4 (ii)) at N = 4** with no open strip input: only the small-J side -/
theorem T3_N4_final
    (hsj4 : ∀ p ∈ G2Num.CoverAsm.sjCov4.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0) :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov 4 (strip n) (uniform J) (bond e) (bond f) := by
  obtain ⟨he5, hC4, hP4, h12, h13, h14⟩ := n4_stages
  exact G2S4a.stripD_S4a 4 (Or.inr rfl) (G2S1W.hWeak_holds (Or.inr rfl))
    (G2Num.CoverAsm.hThm66_4_of (cert_5d4_of_top he5 hC4 hP4 h12 h13 h14) hsj4) (G2S3.hCornerPair_holds 4 (Or.inr rfl))

/-- **T3 (Theorem 1.4 (ii)) at N = 3 and N = 4**: N = 4 fully discharged, N = 3 on the fixed core from its F stage statements -/
theorem T3_final_D (hE3 : stmt_S5_eigs3_3F) (hC3 : stmt_S10_classes4_3F) (hP3 : stmt_S11_pairs5_3F)
    (h12_3 : stmt_S12_c62_3F) (h13_3 : stmt_S13_c74_3F) (h14_3 : stmt_S14_parity3_3F)
    (hsj4 : ∀ p ∈ G2Num.CoverAsm.sjCov4.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0)
    (hsj3 : ∀ p ∈ G2Num.CoverAsm.sjCov3.map IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0) :
    ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) := by
  obtain ⟨he5, hC4, hP4, h12, h13, h14⟩ := n4_stages
  exact G2Num.TopT3G.T3_ofG (G2S1W.hWeak_holds (Or.inl rfl)) (G2S1W.hWeak_holds (Or.inr rfl))
    (G2S3.hCornerPair_holds 3 (Or.inl rfl)) (G2S3.hCornerPair_holds 4 (Or.inr rfl))
    he5 hC4 hP4 h12 h13 h14 hE3 hC3 hP3 h12_3 h13_3 h14_3 hsj4 hsj3

end G2Num.T3Final

#print axioms G2Num.T3Final.n4_stages
#print axioms G2Num.T3Final.T3_N4_final
#print axioms G2Num.T3Final.T3_final_D
