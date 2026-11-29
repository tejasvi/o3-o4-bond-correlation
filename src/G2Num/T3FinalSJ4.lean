/-
G2Num.T3FinalSJ4:

 T3 at N = 4 closed on the strip side (T3FinalD.T3_N4_final) with the small-J side from the replay link (FinalLinkSJ4X.hsj4_of,
the 116 R4X intervals of the cover sjCov4). T3_N4_closed_of keeps per-core statement stmt_cert_SJ4 as an input; T3_N4_closed
supplies it by closed proof G2Num.CertSJ4.ASM.cert_SJ4_closed (G2SJ.AsmSJ4k 3ac5824c). Builds only in a merged tree.
-/
import G2Num.T3FinalD
import G2Num.FinalLinkSJ4X
import G2SJ.AsmSJ4k

set_option autoImplicit false

noncomputable section

namespace G2Num.T3Final

open G2Kernel G2S4a G2Num.Cover G2Num.Cert5c

/-- T3 (Theorem 1.4 (ii)) at N = 4 from per-core small-J statement: no other open input -/
theorem T3_N4_closed_of (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov 4 (strip n) (uniform J) (bond e) (bond f) :=
  T3_N4_final (G2Num.FinalSJ4X.hsj4_of G2Num.L7.structural_holds hcert)

/-- **T3 (Theorem 1.4 (ii)) at N = 4**, no hypothesis -/
theorem T3_N4_closed :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov 4 (strip n) (uniform J) (bond e) (bond f) :=
  T3_N4_closed_of G2Num.CertSJ4.ASM.cert_SJ4_closed

end G2Num.T3Final

#print axioms G2Num.T3Final.T3_N4_closed_of
#print axioms G2Num.T3Final.T3_N4_closed
