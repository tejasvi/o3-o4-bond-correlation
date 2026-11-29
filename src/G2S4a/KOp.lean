/-
G2S4a.KOp: integral operators with continuous kernels and multiplication operators on L²(μ), for a compact space X
with a finite Borel measure μ. These carry the transfer operator of Section 6.3 of the paper "Positive correlation of
bond energies in the O(3) and O(4) models" (T = K^{1/2} V K^{1/2} on L²(ω^{⊗3})).
- `kint k f x = ⟪k(x, ·), f⟫ = ∫ k(x, y) f(y) dμ(y)` is continuous in x (the curried kernel is continuous into C(X)),
  `kop k f` is its class in L²; `‖kop k‖ ≤ cL² ‖k‖` with cL the norm of C(X) → L².
- composition of kernels, symmetric kernels give self-adjoint operators, multiplication operators `mop`.
-/
import Mathlib

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace G2S4a

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- the inclusion C(X) → L²(μ) -/
abbrev toL2 : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ

/-- the norm of the inclusion C(X) → L²(μ) -/
def cL : ℝ := ‖toL2 μ‖

theorem cL_nonneg : 0 ≤ cL μ := norm_nonneg (toL2 μ)

theorem norm_toL2_le (g : C(X, ℝ)) : ‖toL2 μ g‖ ≤ cL μ * ‖g‖ := (toL2 μ).le_opNorm g

theorem toL2_ae (g : C(X, ℝ)) : (toL2 μ g : X → ℝ) =ᵐ[μ] g := ContinuousMap.coeFn_toLp μ g

/-- the inner product of L² as an integral -/
theorem inner_L2_eq (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  congr 1
  funext x
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem inner_toL2_left (g : C(X, ℝ)) (f : Lp ℝ 2 μ) : ⟪toL2 μ g, f⟫_ℝ = ∫ x, g x * f x ∂μ := by
  rw [inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae μ g] with x hx
  rw [hx]

/-! ### The integral operator -/

/-- `kint k f x = ⟪k(x, ·), f⟫`, continuous in x -/
def kint (k : C(X × X, ℝ)) (f : Lp ℝ 2 μ) : C(X, ℝ) :=
  ⟨fun x => ⟪toL2 μ (k.curry x), f⟫_ℝ, by
    have h1 : Continuous fun x => toL2 μ (k.curry x) := (toL2 μ).continuous.comp k.curry.continuous
    exact h1.inner continuous_const⟩

theorem kint_apply (k : C(X × X, ℝ)) (f : Lp ℝ 2 μ) (x : X) :
    kint μ k f x = ∫ y, k (x, y) * f y ∂μ := by
  show ⟪toL2 μ (k.curry x), f⟫_ℝ = _
  rw [inner_toL2_left]
  rfl

theorem norm_curry_le (k : C(X × X, ℝ)) (x : X) : ‖k.curry x‖ ≤ ‖k‖ :=
  ContinuousMap.norm_le _ (norm_nonneg k) |>.mpr fun y => by
    rw [ContinuousMap.curry_apply]
    exact k.norm_coe_le_norm (x, y)

theorem norm_kint_le (k : C(X × X, ℝ)) (f : Lp ℝ 2 μ) : ‖kint μ k f‖ ≤ cL μ * ‖k‖ * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (by have := cL_nonneg μ; positivity)).mpr fun x => ?_
  show ‖⟪toL2 μ (k.curry x), f⟫_ℝ‖ ≤ _
  calc ‖⟪toL2 μ (k.curry x), f⟫_ℝ‖ ≤ ‖toL2 μ (k.curry x)‖ * ‖f‖ := norm_inner_le_norm _ _
    _ ≤ (cL μ * ‖k‖) * ‖f‖ := by
        gcongr
        exact (norm_toL2_le μ _).trans (mul_le_mul_of_nonneg_left (norm_curry_le k x) (cL_nonneg μ))

theorem kint_add (k : C(X × X, ℝ)) (f g : Lp ℝ 2 μ) : kint μ k (f + g) = kint μ k f + kint μ k g := by
  ext x
  simp only [kint, ContinuousMap.coe_mk, ContinuousMap.add_apply, inner_add_right]

theorem kint_smul (k : C(X × X, ℝ)) (c : ℝ) (f : Lp ℝ 2 μ) : kint μ k (c • f) = c • kint μ k f := by
  ext x
  simp only [kint, ContinuousMap.coe_mk, ContinuousMap.smul_apply, inner_smul_right, smul_eq_mul]

/-- the integral operator with kernel k, as a linear map -/
def kopLin (k : C(X × X, ℝ)) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := toL2 μ (kint μ k f)
  map_add' f g := by rw [kint_add, map_add]
  map_smul' c f := by rw [kint_smul, map_smul]; rfl

/-- the integral operator with kernel k on L²(μ): `(kop k f)(x) = ∫ k(x, y) f(y) dμ(y)` -/
def kop (k : C(X × X, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (kopLin μ k).mkContinuous (cL μ * (cL μ * ‖k‖)) fun f => by
    show ‖toL2 μ (kint μ k f)‖ ≤ _
    calc ‖toL2 μ (kint μ k f)‖ ≤ cL μ * ‖kint μ k f‖ := norm_toL2_le μ _
      _ ≤ cL μ * (cL μ * ‖k‖ * ‖f‖) := mul_le_mul_of_nonneg_left (norm_kint_le μ k f) (cL_nonneg μ)
      _ = cL μ * (cL μ * ‖k‖) * ‖f‖ := by ring

theorem kop_apply (k : C(X × X, ℝ)) (f : Lp ℝ 2 μ) : kop μ k f = toL2 μ (kint μ k f) := rfl

theorem kop_ae (k : C(X × X, ℝ)) (f : Lp ℝ 2 μ) :
    (kop μ k f : X → ℝ) =ᵐ[μ] fun x => ∫ y, k (x, y) * f y ∂μ := by
  rw [kop_apply]
  filter_upwards [toL2_ae μ (kint μ k f)] with x hx
  rw [hx, kint_apply]

theorem norm_kop_le (k : C(X × X, ℝ)) : ‖kop μ k‖ ≤ cL μ * (cL μ * ‖k‖) :=
  LinearMap.mkContinuous_norm_le _ (by have := cL_nonneg μ; positivity) _

theorem kint_kadd (k₁ k₂ : C(X × X, ℝ)) (f : Lp ℝ 2 μ) : kint μ (k₁ + k₂) f = kint μ k₁ f + kint μ k₂ f := by
  ext x
  simp only [kint, ContinuousMap.coe_mk, ContinuousMap.add_apply]
  rw [← inner_add_left, ← map_add]
  rfl

theorem kint_ksmul (c : ℝ) (k : C(X × X, ℝ)) (f : Lp ℝ 2 μ) : kint μ (c • k) f = c • kint μ k f := by
  ext x
  simp only [kint, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← real_inner_smul_left, ← map_smul]
  rfl

theorem kop_add (k₁ k₂ : C(X × X, ℝ)) : kop μ (k₁ + k₂) = kop μ k₁ + kop μ k₂ := by
  ext1 f
  simp only [kop_apply, ContinuousLinearMap.add_apply, kint_kadd, map_add]

theorem kop_smul (c : ℝ) (k : C(X × X, ℝ)) : kop μ (c • k) = c • kop μ k := by
  ext1 f
  simp only [kop_apply, ContinuousLinearMap.smul_apply, kint_ksmul, map_smul]

/-- k ↦ kop k as a continuous linear map (sums of kernels in the sup norm give sums of operators) -/
def kopL : C(X × X, ℝ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := kop μ
      map_add' := kop_add μ
      map_smul' := kop_smul μ }
    (cL μ * cL μ) fun k => by
      show ‖kop μ k‖ ≤ _
      calc ‖kop μ k‖ ≤ cL μ * (cL μ * ‖k‖) := norm_kop_le μ k
        _ = cL μ * cL μ * ‖k‖ := by ring

theorem kopL_apply (k : C(X × X, ℝ)) : kopL μ k = kop μ k := rfl

/-! ### Inner products, composition, symmetry -/

theorem inner_kop (g f : Lp ℝ 2 μ) (k : C(X × X, ℝ)) :
    ⟪g, kop μ k f⟫_ℝ = ∫ x, g x * ∫ y, k (x, y) * f y ∂μ ∂μ := by
  rw [inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [kop_ae μ k f] with x hx
  rw [hx]

/-- the swapped kernel k(y, x) -/
def kswap (k : C(X × X, ℝ)) : C(X × X, ℝ) := k.comp ⟨Prod.swap, continuous_swap⟩

theorem kswap_apply (k : C(X × X, ℝ)) (x y : X) : kswap k (x, y) = k (y, x) := rfl

/-- the composed kernel ∫ k₁(x, z) k₂(z, y) dμ(z), continuous through the inner product of L² -/
def kcomp (k₁ k₂ : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => ⟪toL2 μ (k₁.curry p.1), toL2 μ ((kswap k₂).curry p.2)⟫_ℝ, by
    have h1 : Continuous fun p : X × X => toL2 μ (k₁.curry p.1) :=
      (toL2 μ).continuous.comp (k₁.curry.continuous.comp continuous_fst)
    have h2 : Continuous fun p : X × X => toL2 μ ((kswap k₂).curry p.2) :=
      (toL2 μ).continuous.comp ((kswap k₂).curry.continuous.comp continuous_snd)
    exact h1.inner h2⟩

theorem kcomp_apply (k₁ k₂ : C(X × X, ℝ)) (x y : X) :
    kcomp μ k₁ k₂ (x, y) = ∫ z, k₁ (x, z) * k₂ (z, y) ∂μ := by
  show ⟪toL2 μ (k₁.curry x), toL2 μ ((kswap k₂).curry y)⟫_ℝ = _
  rw [inner_toL2_left]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae μ ((kswap k₂).curry y)] with z hz
  rw [hz]
  rfl

/-- an L² function is integrable (finite measure) -/
theorem L2_integrable (f : Lp ℝ 2 μ) : Integrable (f : X → ℝ) μ :=
  (Lp.memLp f).integrable (by norm_num)

/-- a bounded continuous kernel times an integrable function of the second variable is integrable on μ × μ -/
theorem integrable_kernel_mul (h : C(X × X, ℝ)) (f : Lp ℝ 2 μ) :
    Integrable (fun p : X × X => h p * f p.2) (μ.prod μ) := by
  have hf : Integrable (fun p : X × X => (1 : ℝ) * f p.2) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod (L2_integrable μ f)
  simp only [one_mul] at hf
  refine hf.bdd_mul (c := ‖h‖) h.continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => h.norm_coe_le_norm p

theorem kop_comp (k₁ k₂ : C(X × X, ℝ)) : kop μ k₁ ∘L kop μ k₂ = kop μ (kcomp μ k₁ k₂) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, kop_apply]
  congr 1
  ext x
  rw [kint_apply, kint_apply]
  have e1 : ∫ z, k₁ (x, z) * (toL2 μ (kint μ k₂ f)) z ∂μ = ∫ z, ∫ y, k₁ (x, z) * (k₂ (z, y) * f y) ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae μ (kint μ k₂ f)] with z hz
    rw [hz, kint_apply, ← integral_const_mul]
  rw [e1]
  have hint : Integrable (Function.uncurry fun z y => k₁ (x, z) * (k₂ (z, y) * f y)) (μ.prod μ) := by
    have h0 := integrable_kernel_mul μ
      (⟨fun p : X × X => k₁ (x, p.1) * k₂ p, by fun_prop⟩ : C(X × X, ℝ)) f
    refine h0.congr (Eventually.of_forall fun p => ?_)
    simp only [ContinuousMap.coe_mk, Function.uncurry]
    ring
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [kcomp_apply, ← integral_mul_const]
  congr 1
  funext z
  ring

/-- a symmetric kernel gives a self-adjoint operator -/
theorem kop_isSelfAdjoint (k : C(X × X, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x)) : IsSelfAdjoint (kop μ k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_kop, inner_kop]
  have h1 : ∫ x, g x * ∫ y, k (x, y) * f y ∂μ ∂μ = ∫ x, ∫ y, k (x, y) * f y * g x ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  have h2 : ∫ x, f x * ∫ y, k (x, y) * g y ∂μ ∂μ = ∫ x, ∫ y, k (y, x) * g y * f x ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [hk x y]
    ring
  rw [h1, h2]
  have hint : Integrable (Function.uncurry fun x y => k (x, y) * f y * g x) (μ.prod μ) := by
    have hfg : Integrable (fun p : X × X => g p.1 * f p.2) (μ.prod μ) :=
      (L2_integrable μ g).mul_prod (L2_integrable μ f)
    refine (hfg.bdd_mul (c := ‖k‖) k.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => k.norm_coe_le_norm p)).congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-! ### Multiplication operators -/

theorem memLp_mul (v : C(X, ℝ)) (f : Lp ℝ 2 μ) : MemLp (fun x => v x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (c := ‖v‖)
    (v.continuous.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _))

/-- multiplication by a continuous function, as a linear map -/
def mopLin (v : C(X, ℝ)) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_mul μ v f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [Pi.add_apply, hx]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul]
    ring

/-- multiplication by a continuous function on L²(μ) -/
def mop (v : C(X, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (mopLin μ v).mkContinuous ‖v‖ fun f => by
    show ‖(memLp_mul μ v f).toLp _‖ ≤ _
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_mul μ v f)] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _)

theorem mop_ae (v : C(X, ℝ)) (f : Lp ℝ 2 μ) : (mop μ v f : X → ℝ) =ᵐ[μ] fun x => v x * f x :=
  MemLp.coeFn_toLp (memLp_mul μ v f)

theorem inner_mop (g f : Lp ℝ 2 μ) (v : C(X, ℝ)) : ⟪g, mop μ v f⟫_ℝ = ∫ x, g x * (v x * f x) ∂μ := by
  rw [inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [mop_ae μ v f] with x hx
  rw [hx]

theorem mop_isSelfAdjoint (v : C(X, ℝ)) : IsSelfAdjoint (mop μ v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_mop, inner_mop]
  congr 1
  funext x
  ring

theorem mop_nonneg (v : C(X, ℝ)) (hv : ∀ x, 0 ≤ v x) (f : Lp ℝ 2 μ) : 0 ≤ ⟪f, mop μ v f⟫_ℝ := by
  rw [inner_mop]
  refine integral_nonneg fun x => ?_
  show (0 : ℝ) ≤ f x * (v x * f x)
  have e : f x * (v x * f x) = v x * (f x * f x) := by ring
  rw [e]
  exact mul_nonneg (hv x) (mul_self_nonneg _)

/-- the kernel v(x) k(x, y) -/
def kmulL (v : C(X, ℝ)) (k : C(X × X, ℝ)) : C(X × X, ℝ) := ⟨fun p => v p.1 * k p, by fun_prop⟩
/-- the kernel k(x, y) v(y) -/
def kmulR (k : C(X × X, ℝ)) (v : C(X, ℝ)) : C(X × X, ℝ) := ⟨fun p => k p * v p.2, by fun_prop⟩

theorem mop_comp_kop (v : C(X, ℝ)) (k : C(X × X, ℝ)) : mop μ v ∘L kop μ k = kop μ (kmulL v k) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [mop_ae μ v (kop μ k f), kop_ae μ k f, kop_ae μ (kmulL v k) f] with x h1 h2 h3
  rw [h1, h2, h3, ← integral_const_mul]
  congr 1
  funext y
  simp only [kmulL, ContinuousMap.coe_mk]
  ring

theorem kop_comp_mop (k : C(X × X, ℝ)) (v : C(X, ℝ)) : kop μ k ∘L mop μ v = kop μ (kmulR k v) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [kop_ae μ k (mop μ v f), kop_ae μ (kmulR k v) f] with x h1 h3
  rw [h1, h3]
  refine integral_congr_ae ?_
  filter_upwards [mop_ae μ v f] with y hy
  rw [hy]
  simp only [kmulR, ContinuousMap.coe_mk]
  ring

theorem mop_comp_mop (v w : C(X, ℝ)) : mop μ v ∘L mop μ w = mop μ (v * w) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [mop_ae μ v (mop μ w f), mop_ae μ w f, mop_ae μ (v * w) f] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply]
  ring

end G2S4a
