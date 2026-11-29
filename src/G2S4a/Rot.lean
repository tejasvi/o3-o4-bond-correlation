/-
G2S4a.Rot: composition with a measure-preserving map commutes with integral operators whose kernels are invariant,
and with multiplication by invariant functions. Used for the O(N)-invariance of the transfer operator (Section 6.3:
"T ... preserves the subspace H of functions invariant under the diagonal action of O(N)").
-/
import G2S4a.Jentzsch

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace G2S4a

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- composition with a measure-preserving map, as a continuous linear map of L² -/
def compL (φ : X → X) (hφ : MeasurePreserving φ μ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap

theorem compL_ae (φ : X → X) (hφ : MeasurePreserving φ μ μ) (f : Lp ℝ 2 μ) :
    (compL μ φ hφ f : X → ℝ) =ᵐ[μ] (f : X → ℝ) ∘ φ :=
  Lp.coeFn_compMeasurePreserving f hφ

theorem integral_comp_mp (φ : X → X) (hφ : MeasurePreserving φ μ μ) (g : X → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ y, g (φ y) ∂μ = ∫ y, g y ∂μ := by
  have h := integral_map (μ := μ) hφ.measurable.aemeasurable (f := g) (by rw [hφ.map_eq]; exact hg)
  rw [hφ.map_eq] at h
  exact h.symm

theorem kop_comm_comp (φ : X → X) (hφ : MeasurePreserving φ μ μ) (k : C(X × X, ℝ))
    (hk : ∀ x y, k (φ x, φ y) = k (x, y)) (f : Lp ℝ 2 μ) :
    compL μ φ hφ (kop μ k f) = kop μ k (compL μ φ hφ f) := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (kop μ k f : X → ℝ) (φ x)) =ᵐ[μ] fun x => ∫ y, k (φ x, y) * f y ∂μ :=
    hφ.quasiMeasurePreserving.ae_eq_comp (kop_ae μ k f)
  filter_upwards [compL_ae μ φ hφ (kop μ k f), h1, kop_ae μ k (compL μ φ hφ f)] with x a1 a2 a3
  rw [a1, Function.comp_apply, a2, a3]
  have e1 : ∫ y, k (x, y) * (compL μ φ hφ f) y ∂μ = ∫ y, k (x, y) * f (φ y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [compL_ae μ φ hφ f] with y hy
    rw [hy, Function.comp_apply]
  rw [e1]
  have hmeas : AEStronglyMeasurable (fun y => k (φ x, y) * f y) μ :=
    ((k.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  rw [← integral_comp_mp μ φ hφ _ hmeas]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hk]

theorem mop_comm_comp (φ : X → X) (hφ : MeasurePreserving φ μ μ) (v : C(X, ℝ)) (hv : ∀ x, v (φ x) = v x)
    (f : Lp ℝ 2 μ) : compL μ φ hφ (mop μ v f) = mop μ v (compL μ φ hφ f) := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (mop μ v f : X → ℝ) (φ x)) =ᵐ[μ] fun x => v (φ x) * f (φ x) :=
    hφ.quasiMeasurePreserving.ae_eq_comp (mop_ae μ v f)
  filter_upwards [compL_ae μ φ hφ (mop μ v f), h1, mop_ae μ v (compL μ φ hφ f), compL_ae μ φ hφ f]
    with x a1 a2 a3 a4
  rw [a1, Function.comp_apply, a2, a3, a4, Function.comp_apply, hv]

theorem compL_abs (φ : X → X) (hφ : MeasurePreserving φ μ μ) (f : Lp ℝ 2 μ) :
    compL μ φ hφ |f| = |compL μ φ hφ f| := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (|f| : Lp ℝ 2 μ) (φ x)) =ᵐ[μ] fun x => |f (φ x)| :=
    hφ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_abs f)
  filter_upwards [compL_ae μ φ hφ |f|, h1, Lp.coeFn_abs (compL μ φ hφ f), compL_ae μ φ hφ f] with x a1 a2 a3 a4
  rw [a1, Function.comp_apply, a2, a3, a4, Function.comp_apply]

end G2S4a
