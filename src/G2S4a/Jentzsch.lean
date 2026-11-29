/-
G2S4a.Jentzsch: Jentzsch's theorem in the form Section 6.3 uses ("φ_1 positive"): for an integral operator A with a
continuous kernel a > 0 on a compact metric space, and a closed subspace W invariant under A and under f ↦ |f|, every
top eigenvector ψ ∈ W of A on W (A ψ = ‖A P_W‖ ψ, ψ ≠ 0) is one-signed: ψ > 0 a.e. or ψ < 0 a.e.
Proof: ⟪|ψ|, A|ψ|⟫ ≥ ⟪ψ, Aψ⟫, so |ψ| is again a top eigenvector; ψ± = (|ψ| ± ψ)/2 ≥ 0 are eigenvectors, each is 0 or
> 0 a.e. (A f ≥ (min a) ∫ f), and ψ+ ψ- = 0.
-/
import G2S4a.Spec

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace G2S4a

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem inner_L2_self_eq (f : Lp ℝ 2 μ) : ⟪f, f⟫_ℝ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

/-- an integrable function times a bounded continuous function is integrable -/
theorem integrable_mul_cont (f : Lp ℝ 2 μ) (h : C(X, ℝ)) : Integrable (fun x => f x * h x) μ :=
  (L2_integrable μ f).mul_bdd (c := ‖h‖) h.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => h.norm_coe_le_norm x)

theorem eq_zero_of_measure_zero (f : Lp ℝ 2 μ) (h0 : μ = 0) : f = 0 := by
  refine Lp.ext_iff.mpr ?_
  have h : ae μ = ⊥ := ae_eq_bot.mpr h0
  unfold Filter.EventuallyEq
  rw [h]
  exact Filter.eventually_bot

/-- for f ≥ 0 a.e., f ≠ 0 with A f = λ f and a > 0: f > 0 a.e. and λ > 0 -/
theorem pos_of_eig (a : C(X × X, ℝ)) (ha : ∀ p, 0 < a p) (f : Lp ℝ 2 μ) (hf0 : 0 ≤ᵐ[μ] f) (hf : f ≠ 0)
    (l : ℝ) (hl : kop μ a f = l • f) : 0 < l ∧ ∀ᵐ x ∂μ, 0 < f x := by
  -- μ ≠ 0 and X nonempty
  have hμ : μ ≠ 0 := fun h0 => hf (eq_zero_of_measure_zero μ f h0)
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hμ (Measure.eq_zero_of_isEmpty μ)
  -- the minimum of a
  obtain ⟨p0, -, hp0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty a.continuous.continuousOn
  set c := a p0
  have hc : 0 < c := ha p0
  have hcle : ∀ p, c ≤ a p := fun p => hp0 (Set.mem_univ p)
  -- ∫ f > 0
  have hint : Integrable (f : X → ℝ) μ := L2_integrable μ f
  have hI : 0 < ∫ y, f y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hf0 hint]
    by_contra h
    push Not at h
    have h0 : μ (Function.support (f : X → ℝ)) = 0 := le_antisymm h (by positivity)
    apply hf
    refine Lp.ext_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0, Lp.coeFn_zero ℝ 2 μ] with x hx hx0
    rw [hx0]
    simpa [Function.mem_support] using hx
  -- A f ≥ c ∫ f a.e.
  have hAf : ∀ᵐ x ∂μ, c * ∫ y, f y ∂μ ≤ (kop μ a f) x := by
    filter_upwards [kop_ae μ a f] with x hx
    rw [hx, ← integral_const_mul]
    refine integral_mono_ae (hint.const_mul c) ?_ ?_
    · have := integrable_mul_cont μ f (a.curry x)
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [ContinuousMap.curry_apply]
      ring
    · filter_upwards [hf0] with y hy
      exact mul_le_mul_of_nonneg_right (hcle (x, y)) hy
  have hAf' : ∀ᵐ x ∂μ, c * ∫ y, f y ∂μ ≤ l * f x := by
    filter_upwards [hAf, Lp.coeFn_smul l f] with x h1 h2
    rw [hl] at h1
    rw [h2] at h1
    simpa [smul_eq_mul] using h1
  have hpos : 0 < c * ∫ y, f y ∂μ := mul_pos hc hI
  have hl0 : 0 < l := by
    by_contra hl0
    push Not at hl0
    have : ∀ᵐ x ∂μ, False := by
      filter_upwards [hAf', hf0] with x h1 h2
      have : l * f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl0 h2
      linarith
    exact hμ (ae_eq_bot.mp (by simpa using this))
  refine ⟨hl0, ?_⟩
  filter_upwards [hAf'] with x hx
  by_contra h
  push Not at h
  have : l * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0.le h
  linarith

/-- ⟪|ψ|, A|ψ|⟫ ≥ ⟪ψ, Aψ⟫ for a nonnegative kernel -/
theorem inner_abs_ge (a : C(X × X, ℝ)) (ha : ∀ p, 0 ≤ a p) (ψ : Lp ℝ 2 μ) :
    ⟪ψ, kop μ a ψ⟫_ℝ ≤ ⟪|ψ|, kop μ a |ψ|⟫_ℝ := by
  rw [inner_kop, inner_kop]
  have e1 : ∀ g : Lp ℝ 2 μ, ∀ x, ∫ y, a (x, y) * g y ∂μ = kint μ a g x := fun g x => (kint_apply μ a g x).symm
  simp_rw [e1]
  refine integral_mono_ae (integrable_mul_cont μ ψ _) (integrable_mul_cont μ |ψ| _) ?_
  filter_upwards [Lp.coeFn_abs ψ] with x hx
  rw [hx]
  have h1 : |kint μ a ψ x| ≤ kint μ a |ψ| x := by
    rw [kint_apply, kint_apply]
    calc |∫ y, a (x, y) * ψ y ∂μ| ≤ ∫ y, |a (x, y) * ψ y| ∂μ := abs_integral_le_integral_abs
      _ = ∫ y, a (x, y) * (|ψ| : Lp ℝ 2 μ) y ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_abs ψ] with y hy
          rw [hy, abs_mul, abs_of_nonneg (ha (x, y))]
  calc ψ x * kint μ a ψ x ≤ |ψ x * kint μ a ψ x| := le_abs_self _
    _ = |ψ x| * |kint μ a ψ x| := abs_mul _ _
    _ ≤ |ψ x| * kint μ a |ψ| x := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- **Jentzsch**: a top eigenvector in W of an integral operator with a positive continuous kernel is one-signed -/
theorem jentzsch_sign (a : C(X × X, ℝ)) (ha : ∀ p, 0 < a p) (W : Submodule ℝ (Lp ℝ 2 μ))
    [W.HasOrthogonalProjection] (hWabs : ∀ f ∈ W, |f| ∈ W) (ψ : Lp ℝ 2 μ) (hψW : ψ ∈ W) (hψ0 : ψ ≠ 0)
    (hψ : kop μ a ψ = ‖kop μ a ∘L W.starProjection‖ • ψ) :
    (∀ᵐ x ∂μ, 0 < ψ x) ∨ (∀ᵐ x ∂μ, ψ x < 0) := by
  set A := kop μ a
  set S := A ∘L W.starProjection
  set l := ‖S‖
  have hl0 : 0 ≤ l := norm_nonneg _
  have hSW : ∀ f ∈ W, S f = A f := by
    intro f hf
    simp only [S, ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hf]
  -- |ψ| is again a top eigenvector
  have habsW : |ψ| ∈ W := hWabs ψ hψW
  have hnabs : ‖|ψ|‖ = ‖ψ‖ := norm_abs_eq_norm ψ
  have hge : l * ‖|ψ|‖ ^ 2 ≤ ⟪|ψ|, S |ψ|⟫_ℝ := by
    rw [hSW _ habsW, hnabs]
    have h1 := inner_abs_ge μ a (fun p => (ha p).le) ψ
    have h2 : ⟪ψ, A ψ⟫_ℝ = l * ‖ψ‖ ^ 2 := by
      rw [hψ, inner_smul_right, inner_L2_self_eq]
    linarith
  have hle : ‖S |ψ|‖ ≤ l * ‖|ψ|‖ := S.le_opNorm _
  have habs_eig : A |ψ| = l • |ψ| := by
    have h : ‖S |ψ| - l • |ψ|‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hl0]
      have h3 : ‖S |ψ|‖ ^ 2 ≤ (l * ‖|ψ|‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have h4 : ⟪S |ψ|, |ψ|⟫_ℝ = ⟪|ψ|, S |ψ|⟫_ℝ := real_inner_comm _ _
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left hge hl0]
    have h0 : ‖S |ψ| - l • |ψ|‖ = 0 := by
      have := sq_nonneg ‖S |ψ| - l • |ψ|‖
      have h5 : ‖S |ψ| - l • |ψ|‖ ^ 2 = 0 := le_antisymm h this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h5
    rw [← hSW _ habsW]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  -- the positive and negative parts
  set pp : Lp ℝ 2 μ := (1 / 2 : ℝ) • (|ψ| + ψ)
  set nn : Lp ℝ 2 μ := (1 / 2 : ℝ) • (|ψ| - ψ)
  have hpp_eig : A pp = l • pp := by
    simp only [pp, map_smul, map_add, habs_eig, hψ]
    module
  have hnn_eig : A nn = l • nn := by
    simp only [nn, map_smul, map_sub, habs_eig, hψ]
    module
  have hpp_ae : ∀ᵐ x ∂μ, pp x = (|ψ x| + ψ x) / 2 := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (|ψ| + ψ), Lp.coeFn_add |ψ| ψ, Lp.coeFn_abs ψ] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, smul_eq_mul]
    ring
  have hnn_ae : ∀ᵐ x ∂μ, nn x = (|ψ x| - ψ x) / 2 := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (|ψ| - ψ), Lp.coeFn_sub |ψ| ψ, Lp.coeFn_abs ψ] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, smul_eq_mul]
    ring
  have hpp0 : 0 ≤ᵐ[μ] pp := by
    filter_upwards [hpp_ae] with x hx
    rw [hx, Pi.zero_apply]
    have := neg_abs_le (ψ x)
    linarith
  have hnn0 : 0 ≤ᵐ[μ] nn := by
    filter_upwards [hnn_ae] with x hx
    rw [hx, Pi.zero_apply]
    have := le_abs_self (ψ x)
    linarith
  have hψpn : ψ = pp - nn := by
    simp only [pp, nn]
    rw [← smul_sub]
    have : |ψ| + ψ - (|ψ| - ψ) = (2 : ℝ) • ψ := by rw [two_smul]; abel
    rw [this, smul_smul]
    norm_num
  have hμ : μ ≠ 0 := fun h0 => hψ0 (eq_zero_of_measure_zero μ ψ h0)
  by_cases hp : pp = 0
  · -- ψ = -nn with nn > 0 a.e.
    have hn : nn ≠ 0 := by
      intro hn
      apply hψ0
      rw [hψpn, hp, hn, sub_zero]
    have := (pos_of_eig μ a ha nn hnn0 hn l hnn_eig).2
    right
    have hψ' : ∀ᵐ x ∂μ, ψ x = -nn x := by
      have e : ψ = -nn := by rw [hψpn, hp, zero_sub]
      filter_upwards [Lp.coeFn_neg nn] with x hx
      rw [e, hx, Pi.neg_apply]
    filter_upwards [this, hψ'] with x h1 h2
    rw [h2]
    linarith
  · by_cases hn : nn = 0
    · left
      have := (pos_of_eig μ a ha pp hpp0 hp l hpp_eig).2
      have hψ' : ψ = pp := by rw [hψpn, hn, sub_zero]
      rw [hψ']
      exact this
    · exfalso
      have h1 := (pos_of_eig μ a ha pp hpp0 hp l hpp_eig).2
      have h2 := (pos_of_eig μ a ha nn hnn0 hn l hnn_eig).2
      have : ∀ᵐ x ∂μ, False := by
        filter_upwards [h1, h2, hpp_ae, hnn_ae] with x a1 a2 a3 a4
        rw [a3] at a1
        rw [a4] at a2
        rcases le_total 0 (ψ x) with h | h
        · rw [abs_of_nonneg h] at a2; linarith
        · rw [abs_of_nonpos h] at a1; linarith
      exact hμ (ae_eq_bot.mp (by simpa using this))

/-- a one-signed nonzero function pairs nonzero with any a.e. positive function -/
theorem inner_ne_zero_of_sign (ψ g : Lp ℝ 2 μ) (hμ : μ ≠ 0)
    (hψ : (∀ᵐ x ∂μ, 0 < ψ x) ∨ (∀ᵐ x ∂μ, ψ x < 0)) (hg : ∀ᵐ x ∂μ, 0 < g x) : ⟪ψ, g⟫_ℝ ≠ 0 := by
  rw [inner_L2_eq]
  have hint : Integrable (fun x => ψ x * g x) μ := by
    have := L2.integrable_inner (𝕜 := ℝ) ψ g
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hpos : ∀ h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 < h x) → 0 < ∫ x, h x * g x ∂μ := by
    intro h hh
    have hint' : Integrable (fun x => h x * g x) μ := by
      have := L2.integrable_inner (𝕜 := ℝ) h g
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have h0 : 0 ≤ᵐ[μ] fun x => h x * g x := by
      filter_upwards [hh, hg] with x a1 a2
      exact (mul_pos a1 a2).le
    rw [integral_pos_iff_support_of_nonneg_ae h0 hint']
    have hsupp : ∀ᵐ x ∂μ, x ∈ Function.support (fun x => h x * g x) := by
      filter_upwards [hh, hg] with x a1 a2
      exact (mul_pos a1 a2).ne'
    have hfull : μ (Function.support (fun x => h x * g x))ᶜ = 0 := ae_iff.mp hsupp
    have huniv : μ Set.univ ≤ μ (Function.support (fun x => h x * g x)) := by
      have := measure_union_le (μ := μ) (Function.support (fun x => h x * g x))
        (Function.support (fun x => h x * g x))ᶜ
      rw [Set.union_compl_self, hfull, add_zero] at this
      exact this
    exact lt_of_lt_of_le (Measure.measure_univ_pos.mpr hμ) huniv
  rcases hψ with h | h
  · exact (hpos ψ h).ne'
  · have hneg : ∀ᵐ x ∂μ, 0 < (-ψ) x := by
      filter_upwards [h, Lp.coeFn_neg ψ] with x a1 a2
      rw [a2, Pi.neg_apply]
      linarith
    have := hpos (-ψ) hneg
    have e : ∫ x, (-ψ) x * g x ∂μ = -∫ x, ψ x * g x ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg ψ] with x hx
      rw [hx, Pi.neg_apply]
      ring
    rw [e] at this
    linarith

end G2S4a
