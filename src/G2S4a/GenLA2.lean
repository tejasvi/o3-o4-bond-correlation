/-
G2S4a.GenLA2 (post-freeze; GenLA core, parts B, C, D;. For a symmetric map T on a finite-dimensional
real inner product space, with Mathlib's sorted eigenvalues: Kato-Temple for one vector (and the residual form that locates
the eigenvalue), the one-vector Davis-Kahan sin θ bound with the √2 sign lemma, and λ_k ≤ ‖T - B‖ for every symmetric B of
rank ≤ k.
-/
import G2S4a.GenLA1

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

section GenLA2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

include hT in
/-- for a unit vector, ⟪T x - μ x, T x - ν x⟫ = r² + (ρ - μ)(ρ - ν) -/
theorem inner_sub_sub_eq_res (x : E) (hx : ‖x‖ = 1) (μ ν : ℝ) :
    ⟪T x - μ • x, T x - ν • x⟫_ℝ = ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 + (⟪x, T x⟫_ℝ - μ) * (⟪x, T x⟫_ℝ - ν) := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x (T x), hxx]
  ring

/-- ★ Kato-Temple: ρ = ⟪x, T x⟫, r = ‖T x - ρ x‖; λ_j the only eigenvalue in [α, β] -/
theorem kato_temple (x : E) (hx : ‖x‖ = 1) (j : Fin n) {α β : ℝ} (hα : α < ⟪x, T x⟫_ℝ) (hβ : ⟪x, T x⟫_ℝ < β)
    (hj : α ≤ hT.eigenvalues hn j ∧ hT.eigenvalues hn j ≤ β)
    (hgap : ∀ i, i ≠ j → hT.eigenvalues hn i ≤ α ∨ β ≤ hT.eigenvalues hn i) :
    ⟪x, T x⟫_ℝ - ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 / (β - ⟪x, T x⟫_ℝ) ≤ hT.eigenvalues hn j ∧
      hT.eigenvalues hn j ≤ ⟪x, T x⟫_ℝ + ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 / (⟪x, T x⟫_ℝ - α) := by
  have hr0 : 0 ≤ ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 := sq_nonneg _
  constructor
  · by_cases hlt : hT.eigenvalues hn j < ⟪x, T x⟫_ℝ
    · have hg := inner_sub_sub_nonneg_of_gap hn hT x hj.2 (fun i => by
        by_cases hij : i = j
        · left
          rw [hij]
        · rcases hgap i hij with h | h
          · left
            exact h.trans hj.1
          · right
            exact h)
      rw [inner_sub_sub_eq_res hT x hx] at hg
      have hbρ : 0 < β - ⟪x, T x⟫_ℝ := by linarith
      have key : (⟪x, T x⟫_ℝ - hT.eigenvalues hn j) * (β - ⟪x, T x⟫_ℝ) ≤ ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 := by
        nlinarith
      have h2 := (le_div_iff₀ hbρ).mpr key
      linarith
    · push Not at hlt
      have : 0 ≤ ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 / (β - ⟪x, T x⟫_ℝ) := div_nonneg hr0 (by linarith)
      linarith
  · by_cases hgt : ⟪x, T x⟫_ℝ < hT.eigenvalues hn j
    · have hg := inner_sub_sub_nonneg_of_gap hn hT x hj.1 (fun i => by
        by_cases hij : i = j
        · right
          rw [hij]
        · rcases hgap i hij with h | h
          · left
            exact h
          · right
            exact hj.2.trans h)
      rw [inner_sub_sub_eq_res hT x hx] at hg
      have hρα : 0 < ⟪x, T x⟫_ℝ - α := by linarith
      have key : (hT.eigenvalues hn j - ⟪x, T x⟫_ℝ) * (⟪x, T x⟫_ℝ - α) ≤ ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 := by
        nlinarith
      have h2 := (le_div_iff₀ hρα).mpr key
      linarith
    · push Not at hgt
      have : 0 ≤ ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 / (⟪x, T x⟫_ℝ - α) := div_nonneg hr0 (by linarith)
      linarith

/-- ★ the residual locates the eigenvalue: with no other index in (α, β), the Temple bounds hold for j -/
theorem kato_temple_of_residual (x : E) (hx : ‖x‖ = 1) (j : Fin n) {α β : ℝ} (hα : α < ⟪x, T x⟫_ℝ)
    (hβ : ⟪x, T x⟫_ℝ < β) (hr : ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 < (⟪x, T x⟫_ℝ - α) * (β - ⟪x, T x⟫_ℝ))
    (hgap : ∀ i, i ≠ j → hT.eigenvalues hn i ≤ α ∨ β ≤ hT.eigenvalues hn i) :
    α < hT.eigenvalues hn j ∧ hT.eigenvalues hn j < β ∧
      ⟪x, T x⟫_ℝ - ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 / (β - ⟪x, T x⟫_ℝ) ≤ hT.eigenvalues hn j ∧
      hT.eigenvalues hn j ≤ ⟪x, T x⟫_ℝ + ‖T x - ⟪x, T x⟫_ℝ • x‖ ^ 2 / (⟪x, T x⟫_ℝ - α) := by
  have hin : α < hT.eigenvalues hn j ∧ hT.eigenvalues hn j < β := by
    by_contra hcon
    have hall : ∀ i, hT.eigenvalues hn i ≤ α ∨ β ≤ hT.eigenvalues hn i := by
      intro i
      by_cases hij : i = j
      · rw [hij]
        by_contra h'
        push Not at h'
        exact hcon ⟨h'.1, h'.2⟩
      · exact hgap i hij
    have hg := inner_sub_sub_nonneg_of_gap hn hT x (le_of_lt (hα.trans hβ)) hall
    rw [inner_sub_sub_eq_res hT x hx] at hg
    nlinarith
  have hk := kato_temple hn hT x hx j hα hβ ⟨hin.1.le, hin.2.le⟩ hgap
  exact ⟨hin.1, hin.2, hk.1, hk.2⟩

/-- ★ sin θ ≤ r / δ for one vector -/
theorem sin_theta_vec (x : E) (ρ : ℝ) (j : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ j → δ ≤ |hT.eigenvalues hn i - ρ|) :
    ‖x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j‖ ≤ ‖T x - ρ • x‖ / δ := by
  have hy : ∀ i, ⟪hT.eigenvectorBasis hn i, x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j⟫_ℝ =
      if i = j then 0 else ⟪hT.eigenvectorBasis hn i, x⟫_ℝ := by
    intro i
    rw [inner_sub_right, real_inner_smul_right]
    by_cases hij : i = j
    · rw [if_pos hij, hij, real_inner_self_eq_norm_sq, norm_eigenvectorBasis hn hT, one_pow, mul_one, sub_self]
    · rw [if_neg hij, (hT.eigenvectorBasis hn).orthonormal.2 hij, mul_zero, sub_zero]
  have hz : ∀ i, ⟪hT.eigenvectorBasis hn i, T x - ρ • x⟫_ℝ =
      (hT.eigenvalues hn i - ρ) * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ := by
    intro i
    rw [inner_sub_right, real_inner_smul_right, inner_eig_apply hn hT]
    ring
  have key : δ ^ 2 * ‖x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j‖ ^ 2 ≤ ‖T x - ρ • x‖ ^ 2 := by
    rw [norm_sq_eq_sum_eig hn hT (x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j),
      norm_sq_eq_sum_eig hn hT (T x - ρ • x), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hy i, hz i]
    by_cases hij : i = j
    · rw [if_pos hij]
      nlinarith [sq_nonneg ((hT.eigenvalues hn i - ρ) * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ)]
    · rw [if_neg hij]
      have h1 := hgap i hij
      have h2 : δ ^ 2 ≤ (hT.eigenvalues hn i - ρ) ^ 2 := by
        nlinarith [abs_nonneg (hT.eigenvalues hn i - ρ), sq_abs (hT.eigenvalues hn i - ρ)]
      rw [mul_pow]
      nlinarith [sq_nonneg ⟪hT.eigenvectorBasis hn i, x⟫_ℝ]
  rw [le_div_iff₀ hδ]
  have hy0 := norm_nonneg (x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j)
  have hz0 := norm_nonneg (T x - ρ • x)
  have hfin : (‖x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j‖ * δ) ^ 2 ≤ ‖T x - ρ • x‖ ^ 2 := by
    have e : (‖x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j‖ * δ) ^ 2 =
        δ ^ 2 * ‖x - ⟪hT.eigenvectorBasis hn j, x⟫_ℝ • hT.eigenvectorBasis hn j‖ ^ 2 := by ring
    rw [e]
    exact key
  exact (pow_le_pow_iff_left₀ (mul_nonneg hy0 hδ.le) hz0 two_ne_zero).mp hfin

omit [FiniteDimensional ℝ E] in
/-- ★ the sign: ‖x - σ u‖ ≤ √2 sin θ for unit x, u -/
theorem exists_sign_near (x u : E) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖x - σ • u‖ ≤ Real.sqrt 2 * ‖x - ⟪u, x⟫_ℝ • u‖ := by
  have hc : |⟪u, x⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm u x
    rw [hu, hx, mul_one] at h
    exact h
  have hsq : ∀ σ : ℝ, ‖x - σ • u‖ ^ 2 = 1 - 2 * σ * ⟪u, x⟫_ℝ + σ ^ 2 := by
    intro σ
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hu, real_inner_comm u x]
    ring
  have h2 : ‖x - ⟪u, x⟫_ℝ • u‖ ^ 2 = 1 - ⟪u, x⟫_ℝ ^ 2 := by
    rw [hsq]
    ring
  refine ⟨if 0 ≤ ⟪u, x⟫_ℝ then 1 else -1, ?_, ?_⟩
  · split_ifs
    · left
      rfl
    · right
      rfl
  · have key : ‖x - (if 0 ≤ ⟪u, x⟫_ℝ then (1 : ℝ) else -1) • u‖ ^ 2 ≤ (Real.sqrt 2 * ‖x - ⟪u, x⟫_ℝ • u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2, hsq]
      split_ifs with h0
      · have h1 : ⟪u, x⟫_ℝ ≤ 1 := (abs_le.mp hc).2
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      · push Not at h0
        have h1 : -1 ≤ ⟪u, x⟫_ℝ := (abs_le.mp hc).1
        nlinarith [mul_nonneg (neg_nonneg.mpr h0.le) (by linarith : (0 : ℝ) ≤ ⟪u, x⟫_ℝ + 1)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

/-- ★ λ_k ≤ ‖T - B‖ for every symmetric B of rank ≤ k (Eckart-Young direction, operator norm) -/
theorem eigenvalues_le_of_rank (k : Fin n) {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric)
    (hrank : Module.finrank ℝ (LinearMap.range B) ≤ k) :
    hT.eigenvalues hn k ≤ ‖LinearMap.toContinuousLinearMap (T - B)‖ := by
  have hW := abs_eigenvalues_sub_le_norm hn hT hB k
  have hB0 : hB.eigenvalues hn k ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hanti := hB.eigenvalues_antitone hn
    let e : Fin ((k : ℕ) + 1) → Fin n := fun a => ⟨a, by have := a.isLt; have := k.isLt; omega⟩
    have hmem : ∀ a, hB.eigenvectorBasis hn (e a) ∈ LinearMap.range B := by
      intro a
      have hle : e a ≤ k := by
        show (a : ℕ) ≤ (k : ℕ)
        have := a.isLt
        omega
      have hl : 0 < hB.eigenvalues hn (e a) := lt_of_lt_of_le hpos (hanti hle)
      refine LinearMap.mem_range.mpr ⟨(hB.eigenvalues hn (e a))⁻¹ • hB.eigenvectorBasis hn (e a), ?_⟩
      rw [map_smul, hB.apply_eigenvectorBasis, smul_smul]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [inv_mul_cancel₀ hl.ne', one_smul]
    let v : Fin ((k : ℕ) + 1) → LinearMap.range B := fun a => ⟨_, hmem a⟩
    have hinj : Function.Injective e := fun a b hab => Fin.ext (Fin.mk.inj hab)
    have hv : LinearIndependent ℝ v := by
      refine LinearIndependent.of_comp (LinearMap.range B).subtype ?_
      exact ((hB.eigenvectorBasis hn).orthonormal.comp e hinj).linearIndependent
    have hcard := hv.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  have h3 := (abs_le.mp hW).2
  linarith

end GenLA2

end G2S4a
