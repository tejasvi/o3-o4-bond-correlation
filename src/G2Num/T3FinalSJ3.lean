/-
G2Num.T3FinalSJ3:

 T3 at N = 3 closed on the strip side (T3FinalE.T3_N3_final) with the small-J side from the replay link (FinalLinkSJ3Y.hsj3_of,
the 115 R3Y intervals of the cover sjCov3), and T3 at N = 3, 4 together with T3FinalSJ4.T3_N4_closed. T3_N3_closed_of and
T3_final_closed_of keep the per-core statement as an input; T3_N3_closed and T3_final_closed supply closed proof
G2Num.CertSJ3Y.cert_SJ3_closed (G2SJ.CertSJ3Closed3y 285028e8), imported through its M copy G2NumX.CertSJ3Closed3yM (the merge re-point
G2NumX.N3RQb -> G2NumX.N3RQbF; the M copies differ from their sources in import lines only).
Builds only in a merged tree.
-/
import G2Num.T3FinalE
import G2Num.T3FinalSJ4
import G2Num.FinalLinkSJ3Y
import G2NumX.CertSJ3Closed3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.T3Final

open G2Kernel G2S4a G2Num.Cover G2Num.Cert5c

/-- T3 (Theorem 1.4 (ii)) at N = 3 from the per-core small-J statement at N = 3: no other open input -/
theorem T3_N3_closed_of (hcert3 : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov 3 (strip n) (uniform J) (bond e) (bond f) :=
  T3_N3_final (G2Num.FinalSJ3Y.hsj3_of G2Num.L7.structural_holds hcert3)

/-- T3 (Theorem 1.4 (ii)) at N = 3 and N = 4 from the per-core small-J statement at N = 3 (N = 4 closed) -/
theorem T3_final_closed_of (hcert3 : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) := by
  intro N hN
  rcases hN with rfl | rfl
  · exact T3_N3_closed_of hcert3
  · exact T3_N4_closed

/-- **T3 (Theorem 1.4 (ii)) at N = 3**, no hypothesis -/
theorem T3_N3_closed :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov 3 (strip n) (uniform J) (bond e) (bond f) :=
  T3_N3_closed_of G2Num.CertSJ3Y.cert_SJ3_closed

/-- **T3 (Theorem 1.4 (ii)) at N = 3 and N = 4**, no hypothesis -/
theorem T3_final_closed :
    ∀ N : ℕ, N = 3 ∨ N = 4 → ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) :=
  T3_final_closed_of G2Num.CertSJ3Y.cert_SJ3_closed

end G2Num.T3Final

#print axioms G2Num.T3Final.T3_N3_closed_of
#print axioms G2Num.T3Final.T3_final_closed_of
#print axioms G2Num.T3Final.T3_N3_closed
#print axioms G2Num.T3Final.T3_final_closed
