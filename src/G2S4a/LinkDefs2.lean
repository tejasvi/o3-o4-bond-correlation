/-
G2S4a.LinkDefs2 (post-freeze): a correction to LinkDefs (unchanged, cited 32c00511). `stmt_vecWeight_embS3` as recorded
there omits hRecoupling3; at N = 3 the vectors e_s have norm 1 only when Θ(s) ≠ 0 (hRecoupling3 (i)), so the identity
fails without it. The corrected statement adds that hypothesis; it is proved in Link3 as `vecWeight_embS3_v2_holds`.
-/
import G2S4a.LinkDefs

noncomputable section
open MeasureTheory Filter Topology Set Module
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-- N = 3: the vec-mode weight of x = embS3 y in coordinates (corrected: with hRecoupling3) -/
def stmt_vecWeight_embS3_v2 : Prop :=
  ∀ (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ), hRecoupling3 sixj three0 L →
    ∀ {m : ℕ} (st : Fin m → Fin 3 → ℕ), IsEnum L st → ∀ (J δ : ℝ) (y : EuclideanSpace ℝ (Fin m)),
      ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, embS3 st y⟫_ℝ ^ 2 =
        ∑ i, Real.exp (2 * δ * Psi (st i)) * kS 3 J (st i) * y i ^ 2

end G2S4a
