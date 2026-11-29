/-
G2S4a.KOpCompact: every integral operator with a continuous kernel on a compact metric space with a finite Borel
measure is compact (Stone-Weierstrass: the separated kernels a(x) b(y) span a point-separating subalgebra of
C(X × X); each gives a rank-one operator; the compact operators form a closed set).
-/
import G2S4a.KOp

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

namespace G2S4a

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- the separated kernel a(x) b(y) -/
def ksep (a b : C(X, ℝ)) : C(X × X, ℝ) := ⟨fun p => a p.1 * b p.2, by fun_prop⟩

theorem kint_ksep (a b : C(X, ℝ)) (f : Lp ℝ 2 μ) : kint μ (ksep a b) f = ⟪toL2 μ b, f⟫_ℝ • a := by
  ext x
  rw [kint_apply, ContinuousMap.smul_apply, smul_eq_mul, inner_toL2_left, ← integral_mul_const]
  congr 1
  funext y
  simp only [ksep, ContinuousMap.coe_mk]
  ring

theorem kop_ksep (a b : C(X, ℝ)) :
    kop μ (ksep a b) = (ContinuousLinearMap.smulRight (innerSL ℝ (toL2 μ b)) (toL2 μ a)) := by
  ext1 f
  rw [kop_apply, kint_ksep, map_smul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem isCompactOperator_kop_ksep (a b : C(X, ℝ)) : IsCompactOperator (kop μ (ksep a b)) := by
  rw [kop_ksep]
  have h1 : IsCompactOperator (innerSL ℝ (toL2 μ b)) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (toL2 μ b))
  have h2 : Continuous fun c : ℝ => c • toL2 μ a := continuous_id.smul continuous_const
  exact h1.continuous_comp h2

/-- the set of separated kernels -/
def sepSet : Set C(X × X, ℝ) := { k | ∃ a b : C(X, ℝ), k = ksep a b }

theorem sepSet_mul : (sepSet : Set C(X × X, ℝ)) * (sepSet : Set C(X × X, ℝ)) ⊆ (sepSet : Set C(X × X, ℝ)) := by
  rintro k ⟨k₁, ⟨a, b, rfl⟩, k₂, ⟨a', b', rfl⟩, rfl⟩
  refine ⟨a * a', b * b', ?_⟩
  ext p
  simp only [ksep, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  ring

theorem one_mem_span_sepSet : (1 : C(X × X, ℝ)) ∈ Submodule.span ℝ (sepSet : Set C(X × X, ℝ)) := by
  refine Submodule.subset_span ⟨1, 1, ?_⟩
  ext p
  simp [ksep]

/-- the subalgebra spanned by the separated kernels -/
def sepAlg : Subalgebra ℝ C(X × X, ℝ) :=
  (Submodule.span ℝ (sepSet : Set C(X × X, ℝ))).toSubalgebra one_mem_span_sepSet fun x y hx hy => by
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono sepSet_mul h

theorem sepAlg_separatesPoints : (sepAlg : Subalgebra ℝ C(X × X, ℝ)).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
    let b : C(X, ℝ) := ⟨fun y => dist y p.2, by fun_prop⟩
    refine ⟨_, ⟨ksep 1 b, Submodule.subset_span ⟨1, b, rfl⟩, rfl⟩, ?_⟩
    simp only [ksep, ContinuousMap.coe_mk, ContinuousMap.one_apply, one_mul, b, dist_self]
    exact fun h => h2 (dist_eq_zero.mp h.symm).symm
  · let a : C(X, ℝ) := ⟨fun y => dist y p.1, by fun_prop⟩
    refine ⟨_, ⟨ksep a 1, Submodule.subset_span ⟨a, 1, rfl⟩, rfl⟩, ?_⟩
    simp only [ksep, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one, a, dist_self]
    exact fun h => h1 (dist_eq_zero.mp h.symm).symm

theorem isCompactOperator_kop_of_mem_span (k : C(X × X, ℝ))
    (hk : k ∈ Submodule.span ℝ (sepSet : Set C(X × X, ℝ))) : IsCompactOperator (kop μ k) := by
  induction hk using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact isCompactOperator_kop_ksep μ a b
  | zero =>
    have : kop μ (0 : C(X × X, ℝ)) = 0 := by
      rw [← kopL_apply]
      exact map_zero _
    rw [this]
    exact isCompactOperator_zero
  | add x y _ _ hx hy =>
    rw [kop_add]
    exact hx.add hy
  | smul c x _ hx =>
    rw [kop_smul]
    exact hx.smul c

/-- **every integral operator with a continuous kernel is compact** -/
theorem isCompactOperator_kop (k : C(X × X, ℝ)) : IsCompactOperator (kop μ k) := by
  have hcl : IsClosed { k : C(X × X, ℝ) | IsCompactOperator (kop μ k) } := by
    have h := (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (M₁ := Lp ℝ 2 μ) (M₂ := Lp ℝ 2 μ)).preimage (kopL μ).continuous
    exact h
  have hsub : ((sepAlg : Subalgebra ℝ C(X × X, ℝ)) : Set C(X × X, ℝ)) ⊆
      { k : C(X × X, ℝ) | IsCompactOperator (kop μ k) } :=
    fun k hk => isCompactOperator_kop_of_mem_span μ k hk
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (sepAlg : Subalgebra ℝ C(X × X, ℝ)) sepAlg_separatesPoints
  have hk : k ∈ (sepAlg : Subalgebra ℝ C(X × X, ℝ)).topologicalClosure := by
    rw [htop]
    exact Algebra.mem_top
  exact closure_minimal hsub hcl hk

end G2S4a
