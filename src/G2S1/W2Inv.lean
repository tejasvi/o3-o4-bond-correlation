/-
G2S1.W2Inv (W2b of the Theorem 6.5 assembly;: invariant integrals for the level
selection of Appendix A §A.2 (tex l.2771-2793). The parity of the zonal polynomials; an O(N)-invariant q integrates g and
g ∘ A alike; the quadratic moments ∫ (y_a)_i (y_b)_j q of an invariant q form a multiple of the identity matrix
(reflections kill the off-diagonal entries, coordinate swaps equalize the diagonal), which gives int_quad.
-/
import G2S1.W2Spec
import G2S4a.Trunc3

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Parity of the zonal polynomials -/

/-- Z_e(-t) = (-1)^e Z_e(t), by recursion on e -/
theorem zon_neg_aux {N : ℕ} (hN : 2 ≤ N) : ∀ (e : ℕ) (t : ℝ), zon N e (-t) = (-1) ^ e * zon N e t
  | 0, t => by rw [zon_zero, zon_zero]; ring
  | 1, t => by rw [zon_one hN, zon_one hN]; ring
  | e + 2, t => by
    have h1 : t * zon N (e + 1) t = alphaK N (e + 1) * zon N (e + 2) t + betaK N (e + 1) * zon N e t := by
      have := zon_rec hN (e + 1) t
      simpa using this
    have h2 : -t * zon N (e + 1) (-t) = alphaK N (e + 1) * zon N (e + 2) (-t) + betaK N (e + 1) * zon N e (-t) := by
      have := zon_rec hN (e + 1) (-t)
      simpa using this
    rw [zon_neg_aux hN (e + 1) t, zon_neg_aux hN e t] at h2
    have hα : alphaK N (e + 1) ≠ 0 := by unfold alphaK; positivity
    have e1 : alphaK N (e + 1) * zon N (e + 2) (-t)
        = -t * ((-1) ^ (e + 1) * zon N (e + 1) t) - betaK N (e + 1) * ((-1) ^ e * zon N e t) := by linarith
    have e2 : alphaK N (e + 1) * zon N (e + 2) t = t * zon N (e + 1) t - betaK N (e + 1) * zon N e t := by linarith
    have e3 : alphaK N (e + 1) * zon N (e + 2) (-t) = alphaK N (e + 1) * ((-1) ^ (e + 2) * zon N (e + 2) t) := by
      linear_combination e1 - (-1) ^ (e + 2) * e2
    exact mul_left_cancel₀ hα e3

/-- Z_e(-t) = (-1)^e Z_e(t) -/
theorem zon_neg {N : ℕ} (hN : 2 ≤ N) (e : ℕ) (t : ℝ) : zon N e (-t) = (-1) ^ e * zon N e t :=
  zon_neg_aux hN e t

/-! ### Invariant integrals -/

/-- an invariant q integrates g and g ∘ A alike, A ∈ O(N) acting on all three rows -/
theorem int_rot (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (g : C(Col N, ℝ)) (A : Amb N ≃ₗᵢ[ℝ] Amb N) :
    ∫ y, g (rotC A y) * q y ∂(mu3 N) = ∫ y, g y * q y ∂(mu3 N) := by
  have hqA : (q : Col N → ℝ) =ᵐ[mu3 N] (q : Col N → ℝ) ∘ rotC A := by
    have h1 := compL_ae (mu3 N) (rotC A) (mp_rotC A) q
    have h2 : compL (mu3 N) (rotC A) (mp_rotC A) q = q := (mem_Hinv q).mp hq A
    rw [h2] at h1
    exact h1
  have e1 : ∫ y, g (rotC A y) * q y ∂(mu3 N) = ∫ y, g (rotC A y) * q (rotC A y) ∂(mu3 N) := by
    refine integral_congr_ae ?_
    filter_upwards [hqA] with y hy
    rw [hy, Function.comp_apply]
  rw [e1]
  have hmeas : AEStronglyMeasurable (fun y => g y * q y) (mu3 N) :=
    g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable q)
  exact integral_comp_mp (mu3 N) (rotC A) (mp_rotC A) (fun y => g y * q y) hmeas

/-- a continuous function times an L² function is integrable -/
theorem integ (g : C(Col N, ℝ)) (q : Lp ℝ 2 (mu3 N)) : Integrable (fun y => g y * q y) (mu3 N) :=
  (L2_integrable (mu3 N) q).bdd_mul (c := ‖g‖) g.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => g.norm_coe_le_norm y)

theorem int_eq_inner (q : Lp ℝ 2 (mu3 N)) (g : C(Col N, ℝ)) :
    ∫ y, g y * q y ∂(mu3 N) = ⟪toL2 (mu3 N) g, q⟫_ℝ :=
  (inner_toL2_left (mu3 N) g q).symm

/-- y ↦ (y_a)_i (y_b)_j -/
def cpC (N : ℕ) (a b : Fin 3) (i j : Fin N) : C(Col N, ℝ) :=
  ⟨fun y => (y a : Amb N) i * (y b : Amb N) j,
    ((w1_coord_cont i).comp (continuous_apply a)).mul ((w1_coord_cont j).comp (continuous_apply b))⟩

/-- y ↦ ⟨u, y_a⟩⟨v, y_b⟩ -/
def quadC (N : ℕ) (a b : Fin 3) (u v : Amb N) : C(Col N, ℝ) :=
  ⟨fun y => ⟪u, (y a : Amb N)⟫_ℝ * ⟪v, (y b : Amb N)⟫_ℝ,
    (continuous_const.inner (continuous_subtype_val.comp (continuous_apply a))).mul
      (continuous_const.inner (continuous_subtype_val.comp (continuous_apply b)))⟩

/-- y ↦ y_a · y_b -/
def dotC (N : ℕ) (a b : Fin 3) : C(Col N, ℝ) :=
  ⟨fun y => dot (y a) (y b),
    (continuous_subtype_val.comp (continuous_apply a)).inner (continuous_subtype_val.comp (continuous_apply b))⟩

/-- reflections kill the off-diagonal moments -/
theorem mom_off (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (a b : Fin 3) {i j : Fin N} (hij : i ≠ j) :
    ∫ y, cpC N a b i j y * q y ∂(mu3 N) = 0 := by
  have h := int_rot q hq (cpC N a b i j) (reflC i)
  have e : ∀ y, cpC N a b i j (rotC (reflC i) y) = -(cpC N a b i j y) := by
    intro y
    show (reflC i (y a : Amb N)) i * (reflC i (y b : Amb N)) j = -((y a : Amb N) i * (y b : Amb N) j)
    rw [reflC_apply, reflC_apply, if_pos rfl, if_neg (Ne.symm hij)]
    ring
  simp only [e, neg_mul, integral_neg] at h
  linarith

/-- coordinate swaps equalize the diagonal moments -/
theorem mom_diag (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (a b : Fin 3) (i j : Fin N) :
    ∫ y, cpC N a b i i y * q y ∂(mu3 N) = ∫ y, cpC N a b j j y * q y ∂(mu3 N) := by
  have h := int_rot q hq (cpC N a b i i) (swapC i j)
  have e : ∀ y, cpC N a b i i (rotC (swapC i j) y) = cpC N a b j j y := by
    intro y
    show (swapC i j (y a : Amb N)) i * (swapC i j (y b : Amb N)) i = (y a : Amb N) j * (y b : Amb N) j
    rw [swapC_apply, swapC_apply, Equiv.swap_apply_left]
  simp only [e] at h
  exact h.symm

/-- the invariant quadratic moments: ∫ ⟨u, y_a⟩⟨v, y_b⟩ q = ⟨u, v⟩ (1/N) ∫ (y_a·y_b) q -/
theorem int_quad (hN : 2 ≤ N) (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (a b : Fin 3) (u v : Amb N) :
    ∫ y, ⟪u, (y a : Amb N)⟫_ℝ * ⟪v, (y b : Amb N)⟫_ℝ * q y ∂(mu3 N)
      = ⟪u, v⟫_ℝ * ((N : ℝ)⁻¹ * ∫ y, dot (y a) (y b) * q y ∂(mu3 N)) := by
  set i0 : Fin N := ⟨0, by omega⟩
  set M : ℝ := ∫ y, cpC N a b i0 i0 y * q y ∂(mu3 N) with hMdef
  have hM : ∀ i j, ⟪toL2 (mu3 N) (cpC N a b i j), q⟫_ℝ = if i = j then M else 0 := by
    intro i j
    rw [← int_eq_inner]
    split_ifs with h
    · subst h; exact mom_diag q hq a b i i0
    · exact mom_off q hq a b h
  have hquad : quadC N a b u v = ∑ i, ∑ j, (u i * v j) • cpC N a b i j := by
    ext y
    simp only [quadC, cpC, ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, inner_eq_sum]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdot : dotC N a b = ∑ i, cpC N a b i i := by
    ext y
    simp only [dotC, cpC, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply, dot, inner_eq_sum]
  have h1 : ∫ y, ⟪u, (y a : Amb N)⟫_ℝ * ⟪v, (y b : Amb N)⟫_ℝ * q y ∂(mu3 N) = ⟪u, v⟫_ℝ * M := by
    have e : ∫ y, ⟪u, (y a : Amb N)⟫_ℝ * ⟪v, (y b : Amb N)⟫_ℝ * q y ∂(mu3 N)
        = ∫ y, quadC N a b u v y * q y ∂(mu3 N) := rfl
    rw [e, int_eq_inner, hquad, map_sum, sum_inner]
    simp only [map_sum, sum_inner, map_smul, real_inner_smul_left, hM, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, inner_eq_sum u v, Finset.sum_mul]
  have h2 : ∫ y, dot (y a) (y b) * q y ∂(mu3 N) = (N : ℝ) * M := by
    have e : ∫ y, dot (y a) (y b) * q y ∂(mu3 N) = ∫ y, dotC N a b y * q y ∂(mu3 N) := rfl
    rw [e, int_eq_inner, hdot, map_sum, sum_inner]
    simp only [hM, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc ((N : ℝ)⁻¹), inv_mul_cancel₀ hN0, one_mul]

end G2S1W
