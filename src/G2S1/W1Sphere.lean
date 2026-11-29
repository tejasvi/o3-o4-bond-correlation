/-
G2S1.W1Sphere (W1 of the Theorem 6.5 assembly): moments of ω against a function of σ·m, tools).
- `sph_indep`: ∫ f(σ·m) dω(σ) does not depend on m (a reflection maps m' to m and preserves ω, S0's hSphereIso_holds).
- `sph_vec`: ∫ (σ·a) f(σ·m) dω = (a·m) ∫ (σ·m) f(σ·m) dω (the reflection through the line ℝm).
- `sph_mat`: ∫ (σ·a)(σ·b) f(σ·m) dω = α (a·b) + β (a·m)(b·m), α = (I_0 - I_2)/(N-1), β = (N I_2 - I_0)/(N-1), I_p = ∫ (σ·m)^p f(σ·m);
  at m = e_0 by the coordinate reflections and transpositions, then at every m by a reflection.
-/
import G2S4a.Trunc1
import G2Kernel.Proofs.CornerProof
import G2S0.SphereIso

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Basic facts -/

theorem w1_integrable (hN : 0 < N) {F : Sph N → ℝ} (hF : Continuous F) : Integrable F (omega N) := by
  have := omega_isProbabilityMeasure N hN
  exact integrable_of_continuous_compact (omega N) hF

theorem w1_coe_cont : Continuous fun σ : Sph N => (σ : Amb N) := continuous_subtype_val

theorem w1_inner_cont (a : Amb N) : Continuous fun σ : Sph N => ⟪(σ : Amb N), a⟫_ℝ :=
  continuous_subtype_val.inner continuous_const

theorem w1_dot_cont (m : Sph N) : Continuous fun σ : Sph N => dot σ m :=
  continuous_subtype_val.inner continuous_const

theorem w1_coord_cont (i : Fin N) : Continuous fun σ : Sph N => (σ : Amb N) i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

theorem w1_norm (σ : Sph N) : ‖(σ : Amb N)‖ = 1 := norm_eq_of_mem_sphere σ

theorem w1_inner_self (σ : Sph N) : ⟪(σ : Amb N), (σ : Amb N)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, w1_norm, one_pow]

/-- integration against ω is invariant under a linear isometry -/
theorem int_iso (hN : 0 < N) (R : Amb N ≃ₗᵢ[ℝ] Amb N) {F : Sph N → ℝ} (hF : Continuous F) :
    ∫ σ, F (sphMap R σ) ∂(omega N) = ∫ σ, F σ ∂(omega N) := by
  have := omega_isProbabilityMeasure N hN
  have hmp : MeasurePreserving (sphMap R) (omega N) (omega N) := hSphereIso_holds N R
  rw [← integral_map hmp.measurable.aemeasurable hF.measurable.aestronglyMeasurable, hmp.map_eq]

theorem refl_inner (K : Submodule ℝ (Amb N)) [K.HasOrthogonalProjection] (x y : Amb N) :
    ⟪K.reflection x, y⟫_ℝ = ⟪x, K.reflection y⟫_ℝ := by
  calc ⟪K.reflection x, y⟫_ℝ = ⟪K.reflection x, K.reflection (K.reflection y)⟫_ℝ := by
        rw [Submodule.reflection_reflection]
    _ = ⟪x, K.reflection y⟫_ℝ := LinearIsometryEquiv.inner_map_map _ _ _

/-! ### Independence of the base point -/

theorem sph_indep (hN : 0 < N) {f : ℝ → ℝ} (hf : Continuous f) (m m' : Sph N) :
    ∫ σ, f (dot σ m) ∂(omega N) = ∫ σ, f (dot σ m') ∂(omega N) := by
  set R := Submodule.reflection (ℝ ∙ ((m' : Amb N) - (m : Amb N)))ᗮ with hR
  have hRm' : R m' = m := Submodule.reflection_sub (by rw [w1_norm, w1_norm])
  have key : ∀ σ : Sph N, dot (sphMap R σ) m' = dot σ m := by
    intro σ
    show ⟪R (σ : Amb N), (m' : Amb N)⟫_ℝ = ⟪(σ : Amb N), (m : Amb N)⟫_ℝ
    rw [hR, refl_inner, ← hR, hRm']
  have h := int_iso hN R (F := fun σ => f (dot σ m')) (hf.comp (w1_dot_cont m'))
  simp only [key] at h
  exact h

/-! ### First moments -/

theorem sph_vec (hN : 0 < N) {f : ℝ → ℝ} (hf : Continuous f) (m : Sph N) (a : Amb N) :
    ∫ σ, ⟪(σ : Amb N), a⟫_ℝ * f (dot σ m) ∂(omega N)
      = ⟪a, (m : Amb N)⟫_ℝ * ∫ σ, dot σ m * f (dot σ m) ∂(omega N) := by
  set K : Submodule ℝ (Amb N) := ℝ ∙ (m : Amb N) with hK
  set ap : Amb N := a - ⟪a, (m : Amb N)⟫_ℝ • (m : Amb N) with hap
  have hm1 : ⟪(m : Amb N), (m : Amb N)⟫_ℝ = 1 := w1_inner_self m
  have hapo : ap ∈ Kᗮ := by
    rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right, hap, inner_sub_right, inner_smul_right, hm1,
      real_inner_comm]
    ring
  have hRap : K.reflection ap = -ap := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hapo
  have hRm : K.reflection (m : Amb N) = m := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hcF : Continuous fun σ : Sph N => ⟪(σ : Amb N), ap⟫_ℝ * f (dot σ m) :=
    (w1_inner_cont ap).mul (hf.comp (w1_dot_cont m))
  have h0 : ∫ σ, ⟪(σ : Amb N), ap⟫_ℝ * f (dot σ m) ∂(omega N) = 0 := by
    have h := int_iso hN K.reflection hcF
    have e : ∀ σ : Sph N, ⟪((sphMap K.reflection σ : Sph N) : Amb N), ap⟫_ℝ * f (dot (sphMap K.reflection σ) m)
        = -(⟪(σ : Amb N), ap⟫_ℝ * f (dot σ m)) := by
      intro σ
      show ⟪K.reflection (σ : Amb N), ap⟫_ℝ * f ⟪K.reflection (σ : Amb N), (m : Amb N)⟫_ℝ = _
      rw [refl_inner, hRap, refl_inner, hRm, inner_neg_right]
      simp only [dot, neg_mul]
    simp only [e, integral_neg] at h
    linarith
  have hsplit : ∀ σ : Sph N, ⟪(σ : Amb N), a⟫_ℝ * f (dot σ m)
      = ⟪a, (m : Amb N)⟫_ℝ * (dot σ m * f (dot σ m)) + ⟪(σ : Amb N), ap⟫_ℝ * f (dot σ m) := by
    intro σ
    simp only [hap, inner_sub_right, inner_smul_right, dot]
    ring
  have hc1 : Continuous fun σ : Sph N => ⟪a, (m : Amb N)⟫_ℝ * (dot σ m * f (dot σ m)) :=
    continuous_const.mul ((w1_dot_cont m).mul (hf.comp (w1_dot_cont m)))
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add (w1_integrable hN hc1) (w1_integrable hN hcF),
    integral_const_mul, h0, add_zero]

/-! ### Second moments at the base point e_0 -/

/-- the coordinate reflection x_i ↦ -x_i -/
def reflC (i : Fin N) : Amb N ≃ₗᵢ[ℝ] Amb N where
  toFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  map_add' x y := by
    ext j
    by_cases h : j = i <;> simp [h] <;> ring
  map_smul' c x := by
    ext j
    by_cases h : j = i <;> simp [h]
  left_inv x := by
    ext j
    by_cases h : j = i <;> simp [h]
  right_inv x := by
    ext j
    by_cases h : j = i <;> simp [h]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : j = i <;> simp [h]

theorem reflC_apply (i j : Fin N) (x : Amb N) : (reflC i x) j = if j = i then -x j else x j := rfl

/-- the transposition of the coordinates i and j -/
def swapC (i j : Fin N) : Amb N ≃ₗᵢ[ℝ] Amb N where
  toFun x := WithLp.toLp 2 (fun k => x (Equiv.swap i j k))
  invFun x := WithLp.toLp 2 (fun k => x (Equiv.swap i j k))
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.swap i j) (fun k => ‖x k‖ ^ 2)

theorem swapC_apply (i j k : Fin N) (x : Amb N) : (swapC i j x) k = x (Equiv.swap i j k) := rfl

theorem inner_eq_sum (x y : Amb N) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem sum_sq_coord (σ : Sph N) : ∑ i, (σ : Amb N) i * (σ : Amb N) i = 1 := by
  rw [← inner_eq_sum, w1_inner_self]

/-- coordinate 0 -/
theorem coord_off (hN : 0 < N) {f : ℝ → ℝ} (hf : Continuous f) {i j : Fin N} (hij : i ≠ j) :
    ∫ σ, (σ : Amb N) i * (σ : Amb N) j * f ((σ : Amb N) ⟨0, hN⟩) ∂(omega N) = 0 := by
  -- reflect a coordinate k ∈ {i, j} with k ≠ 0
  obtain ⟨k, hk0, hk⟩ : ∃ k : Fin N, k ≠ ⟨0, hN⟩ ∧ ((k = i ∧ j ≠ k) ∨ (k = j ∧ i ≠ k)) := by
    by_cases hj : j = ⟨0, hN⟩
    · exact ⟨i, fun h => hij (h.trans hj.symm), Or.inl ⟨rfl, Ne.symm hij⟩⟩
    · exact ⟨j, hj, Or.inr ⟨rfl, hij⟩⟩
  have hc : Continuous fun σ : Sph N => (σ : Amb N) i * (σ : Amb N) j * f ((σ : Amb N) ⟨0, hN⟩) :=
    ((w1_coord_cont i).mul (w1_coord_cont j)).mul (hf.comp (w1_coord_cont _))
  have h := int_iso hN (reflC k) hc
  have e : ∀ σ : Sph N, ((sphMap (reflC k) σ : Sph N) : Amb N) i * ((sphMap (reflC k) σ : Sph N) : Amb N) j
      * f (((sphMap (reflC k) σ : Sph N) : Amb N) ⟨0, hN⟩) = -((σ : Amb N) i * (σ : Amb N) j * f ((σ : Amb N) ⟨0, hN⟩)) := by
    intro σ
    show (reflC k (σ : Amb N)) i * (reflC k (σ : Amb N)) j * f ((reflC k (σ : Amb N)) ⟨0, hN⟩) = _
    rw [reflC_apply, reflC_apply, reflC_apply, if_neg (Ne.symm hk0)]
    rcases hk with ⟨rfl, hjk⟩ | ⟨rfl, hik⟩
    · rw [if_pos rfl, if_neg hjk]
      ring
    · rw [if_neg hik, if_pos rfl]
      ring
  simp only [e, integral_neg] at h
  linarith

theorem coord_same (hN : 0 < N) {f : ℝ → ℝ} (hf : Continuous f) {i j : Fin N} (hi : i ≠ ⟨0, hN⟩)
    (hj : j ≠ ⟨0, hN⟩) :
    ∫ σ, (σ : Amb N) i * (σ : Amb N) i * f ((σ : Amb N) ⟨0, hN⟩) ∂(omega N)
      = ∫ σ, (σ : Amb N) j * (σ : Amb N) j * f ((σ : Amb N) ⟨0, hN⟩) ∂(omega N) := by
  have hc : Continuous fun σ : Sph N => (σ : Amb N) j * (σ : Amb N) j * f ((σ : Amb N) ⟨0, hN⟩) :=
    ((w1_coord_cont j).mul (w1_coord_cont j)).mul (hf.comp (w1_coord_cont _))
  have h := int_iso hN (swapC i j) hc
  have e : ∀ σ : Sph N, ((sphMap (swapC i j) σ : Sph N) : Amb N) j * ((sphMap (swapC i j) σ : Sph N) : Amb N) j
      * f (((sphMap (swapC i j) σ : Sph N) : Amb N) ⟨0, hN⟩) = (σ : Amb N) i * (σ : Amb N) i * f ((σ : Amb N) ⟨0, hN⟩) := by
    intro σ
    show (swapC i j (σ : Amb N)) j * (swapC i j (σ : Amb N)) j * f ((swapC i j (σ : Amb N)) ⟨0, hN⟩) = _
    simp only [swapC_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
  simp only [e] at h
  exact h

/-- the second coordinate moments at the base point: off-diagonal 0, diagonal c₀ = (I_0 - I_2)/(N-1) off the axis -/
theorem coord_diag (hN : 2 ≤ N) {f : ℝ → ℝ} (hf : Continuous f) {i : Fin N} (hi : i ≠ ⟨0, by omega⟩) :
    ∫ σ, (σ : Amb N) i * (σ : Amb N) i * f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N)
      = ((∫ σ, f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N))
          - ∫ σ, (σ : Amb N) ⟨0, by omega⟩ * (σ : Amb N) ⟨0, by omega⟩ * f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N))
          / ((N : ℝ) - 1) := by
  have hN0 : 0 < N := by omega
  set z : Fin N := ⟨0, hN0⟩ with hz
  have hcont : ∀ k : Fin N, Continuous fun σ : Sph N => (σ : Amb N) k * (σ : Amb N) k * f ((σ : Amb N) z) :=
    fun k => ((w1_coord_cont k).mul (w1_coord_cont k)).mul (hf.comp (w1_coord_cont _))
  have hsum : ∑ k : Fin N, ∫ σ, (σ : Amb N) k * (σ : Amb N) k * f ((σ : Amb N) z) ∂(omega N)
      = ∫ σ, f ((σ : Amb N) z) ∂(omega N) := by
    rw [← integral_finset_sum _ (fun k _ => w1_integrable hN0 (hcont k))]
    congr 1
    funext σ
    rw [← Finset.sum_mul, sum_sq_coord, one_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hsum
  have hrest : ∀ k ∈ Finset.univ.erase z, ∫ σ, (σ : Amb N) k * (σ : Amb N) k * f ((σ : Amb N) z) ∂(omega N)
      = ∫ σ, (σ : Amb N) i * (σ : Amb N) i * f ((σ : Amb N) z) ∂(omega N) :=
    fun k hk => coord_same hN0 hf (Finset.ne_of_mem_erase hk) hi
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1] at hsum
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [eq_div_iff hpos]
  linarith

/-- the base point e_0 -/
def e0pt (N : ℕ) (hN : 0 < N) : Sph N := ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp⟩

theorem dot_e0pt (hN : 0 < N) (σ : Sph N) : dot σ (e0pt N hN) = (σ : Amb N) ⟨0, hN⟩ := by
  simp only [dot, e0pt, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- the second moments at e_0 -/
theorem sph_mat0 (hN : 2 ≤ N) {f : ℝ → ℝ} (hf : Continuous f) (a b : Amb N) :
    ∫ σ, ⟪(σ : Amb N), a⟫_ℝ * ⟪(σ : Amb N), b⟫_ℝ * f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N)
      = ((∫ σ, f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N))
          - ∫ σ, (σ : Amb N) ⟨0, by omega⟩ * (σ : Amb N) ⟨0, by omega⟩ * f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N))
          / ((N : ℝ) - 1) * ⟪a, b⟫_ℝ
        + (∫ σ, (σ : Amb N) ⟨0, by omega⟩ * (σ : Amb N) ⟨0, by omega⟩ * f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N)
          - ((∫ σ, f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N))
            - ∫ σ, (σ : Amb N) ⟨0, by omega⟩ * (σ : Amb N) ⟨0, by omega⟩ * f ((σ : Amb N) ⟨0, by omega⟩) ∂(omega N))
            / ((N : ℝ) - 1)) * (a ⟨0, by omega⟩ * b ⟨0, by omega⟩) := by
  have hN0 : 0 < N := by omega
  set z : Fin N := ⟨0, hN0⟩ with hz
  set I0 := ∫ σ, f ((σ : Amb N) z) ∂(omega N)
  set I2 := ∫ σ, (σ : Amb N) z * (σ : Amb N) z * f ((σ : Amb N) z) ∂(omega N)
  set c0 := (I0 - I2) / ((N : ℝ) - 1)
  have hM : ∀ i j : Fin N, ∫ σ, (σ : Amb N) i * (σ : Amb N) j * f ((σ : Amb N) z) ∂(omega N)
      = if i = j then (if i = z then I2 else c0) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      by_cases hiz : i = z
      · subst hiz
        rw [if_pos rfl]
      · rw [if_neg hiz]
        exact coord_diag hN hf hiz
    · rw [if_neg hij]
      exact coord_off hN0 hf hij
  have hc : ∀ i j : Fin N, Continuous fun σ : Sph N => a i * b j * ((σ : Amb N) i * (σ : Amb N) j * f ((σ : Amb N) z)) :=
    fun i j => continuous_const.mul (((w1_coord_cont i).mul (w1_coord_cont j)).mul (hf.comp (w1_coord_cont _)))
  have hexp : ∀ σ : Sph N, ⟪(σ : Amb N), a⟫_ℝ * ⟪(σ : Amb N), b⟫_ℝ * f ((σ : Amb N) z)
      = ∑ i, ∑ j, a i * b j * ((σ : Amb N) i * (σ : Amb N) j * f ((σ : Amb N) z)) := by
    intro σ
    rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => w1_integrable hN0 (hc i j)))]
  simp_rw [integral_finset_sum _ (fun j _ => w1_integrable hN0 (hc _ j)), integral_const_mul, hM]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [inner_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  rw [if_pos rfl]
  have hr : ∀ i ∈ Finset.univ.erase z, (if i = z then a i * b i * I2 else a i * b i * c0) = c0 * (a i * b i) := by
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
    ring
  rw [Finset.sum_congr rfl hr, ← Finset.mul_sum]
  ring

/-! ### Second moments at every base point -/

theorem sph_mat (hN : 2 ≤ N) {f : ℝ → ℝ} (hf : Continuous f) (m : Sph N) (a b : Amb N) :
    ∫ σ, ⟪(σ : Amb N), a⟫_ℝ * ⟪(σ : Amb N), b⟫_ℝ * f (dot σ m) ∂(omega N)
      = ((∫ σ, f (dot σ m) ∂(omega N)) - ∫ σ, dot σ m ^ 2 * f (dot σ m) ∂(omega N)) / ((N : ℝ) - 1) * ⟪a, b⟫_ℝ
        + ((N : ℝ) * (∫ σ, dot σ m ^ 2 * f (dot σ m) ∂(omega N)) - ∫ σ, f (dot σ m) ∂(omega N)) / ((N : ℝ) - 1)
          * (⟪a, (m : Amb N)⟫_ℝ * ⟪b, (m : Amb N)⟫_ℝ) := by
  have hN0 : 0 < N := by omega
  set z : Fin N := ⟨0, hN0⟩ with hz
  set e0 := e0pt N hN0
  set R := Submodule.reflection (ℝ ∙ ((e0 : Amb N) - (m : Amb N)))ᗮ with hR
  have hRe : R e0 = m := Submodule.reflection_sub (by rw [w1_norm, w1_norm])
  have hRm : R m = e0 := by rw [← hRe, hR, Submodule.reflection_reflection]
  -- move to e_0
  have hc : Continuous fun σ : Sph N => ⟪(σ : Amb N), a⟫_ℝ * ⟪(σ : Amb N), b⟫_ℝ * f (dot σ m) :=
    ((w1_inner_cont a).mul (w1_inner_cont b)).mul (hf.comp (w1_dot_cont m))
  have h1 := int_iso hN0 R hc
  have e1 : ∀ σ : Sph N, ⟪((sphMap R σ : Sph N) : Amb N), a⟫_ℝ * ⟪((sphMap R σ : Sph N) : Amb N), b⟫_ℝ
      * f (dot (sphMap R σ) m) = ⟪(σ : Amb N), R a⟫_ℝ * ⟪(σ : Amb N), R b⟫_ℝ * f ((σ : Amb N) z) := by
    intro σ
    show ⟪R (σ : Amb N), a⟫_ℝ * ⟪R (σ : Amb N), b⟫_ℝ * f ⟪R (σ : Amb N), (m : Amb N)⟫_ℝ = _
    rw [hR, refl_inner, refl_inner, refl_inner, ← hR, hRm]
    congr 2
    exact dot_e0pt hN0 σ
  simp only [e1] at h1
  rw [← h1, sph_mat0 hN hf]
  -- the scalar moments at e_0 equal those at m
  have i0 : ∫ σ, f ((σ : Amb N) z) ∂(omega N) = ∫ σ, f (dot σ m) ∂(omega N) := by
    rw [← sph_indep hN0 hf e0 m]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ => congrArg f (dot_e0pt hN0 σ).symm)
  have i2 : ∫ σ, (σ : Amb N) z * (σ : Amb N) z * f ((σ : Amb N) z) ∂(omega N)
      = ∫ σ, dot σ m ^ 2 * f (dot σ m) ∂(omega N) := by
    rw [← sph_indep hN0 (f := fun t => t ^ 2 * f t) ((continuous_pow 2).mul hf) e0 m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    show (σ : Amb N) ⟨0, hN0⟩ * (σ : Amb N) ⟨0, hN0⟩ * f ((σ : Amb N) ⟨0, hN0⟩)
      = dot σ (e0pt N hN0) ^ 2 * f (dot σ (e0pt N hN0))
    rw [dot_e0pt hN0 σ]
    ring
  have hab : ⟪R a, R b⟫_ℝ = ⟪a, b⟫_ℝ := LinearIsometryEquiv.inner_map_map R a b
  have hcoord : ∀ v : Amb N, v z = ⟪v, (e0 : Amb N)⟫_ℝ := by
    intro v
    show v ⟨0, hN0⟩ = ⟪v, (EuclideanSpace.single (⟨0, hN0⟩ : Fin N) (1 : ℝ) : Amb N)⟫_ℝ
    rw [EuclideanSpace.inner_single_right]
    simp
  have ha0 : (R a) z = ⟪a, (m : Amb N)⟫_ℝ := by
    rw [hcoord, hR, refl_inner, ← hR, hRe]
  have hb0 : (R b) z = ⟪b, (m : Amb N)⟫_ℝ := by
    rw [hcoord, hR, refl_inner, ← hR, hRe]
  rw [i0, i2, hab, ha0, hb0]
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp
  ring

end G2S1W
