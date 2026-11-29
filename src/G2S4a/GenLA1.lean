/-
G2S4a.GenLA1 (post-freeze; GenLA core, part A;. For a symmetric map T on a finite-dimensional real
inner product space: the eigen-expansions in Mathlib's eigenvector basis, the gap lemma, and the bridge from Mathlib's
sorted eigenvalues to the deflation eigenvalues of MinMax (a positive shift). The bridge carries Courant-Fischer and Weyl
over from MinMax, so the min-max argument is not proved a second time.
-/
import G2S4a.MinMax

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

section GenLA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

theorem inner_eig_apply (x : E) (i : Fin n) :
    ⟪hT.eigenvectorBasis hn i, T x⟫_ℝ = hT.eigenvalues hn i * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ := by
  rw [← hT (hT.eigenvectorBasis hn i) x, hT.apply_eigenvectorBasis, real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

theorem norm_eigenvectorBasis (i : Fin n) : ‖hT.eigenvectorBasis hn i‖ = 1 :=
  (hT.eigenvectorBasis hn).orthonormal.1 i

theorem norm_sq_eq_sum_eig (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis hn).sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (hT.eigenvectorBasis hn i) x, sq]

theorem inner_apply_eq_sum_eig (x : E) :
    ⟪x, T x⟫_ℝ = ∑ i, hT.eigenvalues hn i * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner x (T x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_eig_apply hn hT, real_inner_comm (hT.eigenvectorBasis hn i) x]
  ring

theorem inner_sub_sub_eq_sum_eig (x : E) (μ ν : ℝ) : ⟪T x - μ • x, T x - ν • x⟫_ℝ =
    ∑ i, (hT.eigenvalues hn i - μ) * (hT.eigenvalues hn i - ν) * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner (T x - μ • x) (T x - ν • x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (hT.eigenvectorBasis hn i) (T x - μ • x), inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, inner_eig_apply hn hT]
  ring

/-- no eigenvalue strictly between μ ≤ ν -/
theorem inner_sub_sub_nonneg_of_gap (x : E) {μ ν : ℝ} (hμν : μ ≤ ν)
    (h : ∀ i, hT.eigenvalues hn i ≤ μ ∨ ν ≤ hT.eigenvalues hn i) : 0 ≤ ⟪T x - μ • x, T x - ν • x⟫_ℝ := by
  rw [inner_sub_sub_eq_sum_eig hn hT]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
  rcases h i with hi | hi
  · have h1 : 0 ≤ μ - hT.eigenvalues hn i := by linarith
    have h2 : 0 ≤ ν - hT.eigenvalues hn i := by linarith
    nlinarith [mul_nonneg h1 h2]
  · have h1 : 0 ≤ hT.eigenvalues hn i - μ := by linarith
    have h2 : 0 ≤ hT.eigenvalues hn i - ν := by linarith
    exact mul_nonneg h1 h2

/-! ### The bridge to MinMax -/

theorem inner_shift_apply (c : ℝ) (x : E) :
    ⟪x, (LinearMap.toContinuousLinearMap T + c • (1 : E →L[ℝ] E)) x⟫_ℝ = ⟪x, T x⟫_ℝ + c * ‖x‖ ^ 2 := by
  rw [ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem inner_apply_ge_neg_norm (x : E) : -(‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ ^ 2) ≤ ⟪x, T x⟫_ℝ := by
  have h1 := abs_real_inner_le_norm x (T x)
  have h2 : ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ := by
    have h := (LinearMap.toContinuousLinearMap T).le_opNorm x
    rwa [LinearMap.coe_toContinuousLinearMap'] at h
  have h4 : ‖x‖ * ‖T x‖ ≤ ‖x‖ * (‖LinearMap.toContinuousLinearMap T‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
  have h5 : ‖x‖ * (‖LinearMap.toContinuousLinearMap T‖ * ‖x‖) = ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ ^ 2 := by
    ring
  linarith [neg_abs_le ⟪x, T x⟫_ℝ]

theorem shift_nonneg {s : ℝ} (hs : ‖LinearMap.toContinuousLinearMap T‖ ≤ s) (x : E) :
    0 ≤ ⟪x, T x⟫_ℝ + s * ‖x‖ ^ 2 := by
  have h1 := inner_apply_ge_neg_norm (T := T) x
  have h2 : ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ ^ 2 ≤ s * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  linarith

include hT in
theorem good_shift (c : ℝ) (hc : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ + c * ‖x‖ ^ 2) :
    GoodOp (LinearMap.toContinuousLinearMap T + c • (1 : E →L[ℝ] E)) := by
  refine ⟨isCompactOperator_of_locallyCompactSpace_dom _, ?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hT x y]
  · rw [inner_shift_apply]
    exact hc x

/-- ★ the bridge to MinMax: Mathlib's eigenvalues are the deflation eigenvalues of a positive shift -/
theorem eigenvalues_eq_dLam_shift (c : ℝ) (hc : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ + c * ‖x‖ ^ 2) (k : Fin n) :
    hT.eigenvalues hn k = dLam (LinearMap.toContinuousLinearMap T + c • (1 : E →L[ℝ] E)) k - c := by
  have hS := good_shift hT c hc
  have hanti := hT.eigenvalues_antitone hn
  have hlc : 0 ≤ hT.eigenvalues hn k + c := by
    have h := hc (hT.eigenvectorBasis hn k)
    rwa [inner_eig_apply hn hT, real_inner_self_eq_norm_sq, norm_eigenvectorBasis hn hT, one_pow, mul_one,
      mul_one] at h
  have hup : dLam (LinearMap.toContinuousLinearMap T + c • (1 : E →L[ℝ] E)) k ≤ hT.eigenvalues hn k + c := by
    refine dLam_le_of_orth _ hS k (fun a : Fin (k : ℕ) => hT.eigenvectorBasis hn ⟨a, a.isLt.trans k.isLt⟩)
      (hT.eigenvalues hn k + c) hlc fun x hx => ?_
    rw [inner_shift_apply, inner_apply_eq_sum_eig hn hT, norm_sq_eq_sum_eig hn hT, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · have h0 : ⟪hT.eigenvectorBasis hn i, x⟫_ℝ = 0 := hx ⟨i, hi⟩
      rw [h0]
      simp
    · have hki : k ≤ i := by
        rw [Fin.le_iff_val_le_val]
        omega
      have hl := hanti hki
      nlinarith [sq_nonneg ⟪hT.eigenvectorBasis hn i, x⟫_ℝ]
  have hlo : hT.eigenvalues hn k + c ≤ dLam (LinearMap.toContinuousLinearMap T + c • (1 : E →L[ℝ] E)) k := by
    have hinj : Function.Injective fun a : Fin ((k : ℕ) + 1) => (⟨a, by have := a.isLt; have := k.isLt; omega⟩ : Fin n) :=
      fun a b hab => Fin.ext (Fin.mk.inj hab)
    refine le_dLam_of_span _ hS k (fun a : Fin ((k : ℕ) + 1) =>
      hT.eigenvectorBasis hn ⟨a, by have := a.isLt; have := k.isLt; omega⟩)
      ((hT.eigenvectorBasis hn).orthonormal.comp _ hinj).linearIndependent (hT.eigenvalues hn k + c) fun a => ?_
    set y := ∑ b : Fin ((k : ℕ) + 1), a b • hT.eigenvectorBasis hn ⟨b, by have := b.isLt; have := k.isLt; omega⟩
      with hy
    have hcoef : ∀ m : Fin n, k < m → ⟪hT.eigenvectorBasis hn m, y⟫_ℝ = 0 := by
      intro m hm
      rw [hy, inner_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [real_inner_smul_right]
      have hne : m ≠ ⟨b, by have := b.isLt; have := k.isLt; omega⟩ := by
        intro h
        have h1 := congrArg Fin.val h
        have h2 := b.isLt
        rw [Fin.lt_iff_val_lt_val] at hm
        simp only at h1
        omega
      rw [(hT.eigenvectorBasis hn).orthonormal.2 hne, mul_zero]
    rw [inner_shift_apply, inner_apply_eq_sum_eig hn hT, norm_sq_eq_sum_eig hn hT, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : k < m
    · rw [hcoef m hm]
      simp
    · have hmk : m ≤ k := not_lt.mp hm
      have hl := hanti hmk
      nlinarith [sq_nonneg ⟪hT.eigenvectorBasis hn m, y⟫_ℝ]
  linarith

/-! ### Courant-Fischer and Weyl for Mathlib's eigenvalues -/

/-- ★ Courant-Fischer, upper half -/
theorem eigenvalues_le_of_orth (k : Fin n) (w : Fin (k : ℕ) → E) (c : ℝ)
    (h : ∀ x, (∀ a, ⟪w a, x⟫_ℝ = 0) → ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2) : hT.eigenvalues hn k ≤ c := by
  have hs : ‖LinearMap.toContinuousLinearMap T‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ + |c| :=
    le_add_of_nonneg_right (abs_nonneg c)
  have hsh := shift_nonneg hs
  rw [eigenvalues_eq_dLam_shift hn hT _ hsh k]
  have hc0 : 0 ≤ c + (‖LinearMap.toContinuousLinearMap T‖ + |c|) := by
    linarith [neg_abs_le c, norm_nonneg (LinearMap.toContinuousLinearMap T)]
  have h1 := dLam_le_of_orth _ (good_shift hT _ hsh) k w _ hc0 fun x hx => by
    rw [inner_shift_apply]
    have := h x hx
    nlinarith
  linarith

/-- ★ Courant-Fischer, lower half -/
theorem le_eigenvalues_of_span (k : Fin n) (v : Fin ((k : ℕ) + 1) → E) (hv : LinearIndependent ℝ v) (c : ℝ)
    (h : ∀ a : Fin ((k : ℕ) + 1) → ℝ, c * ‖∑ b, a b • v b‖ ^ 2 ≤ ⟪∑ b, a b • v b, T (∑ b, a b • v b)⟫_ℝ) :
    c ≤ hT.eigenvalues hn k := by
  have hs : ‖LinearMap.toContinuousLinearMap T‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ + |c| :=
    le_add_of_nonneg_right (abs_nonneg c)
  have hsh := shift_nonneg hs
  rw [eigenvalues_eq_dLam_shift hn hT _ hsh k]
  have h1 := le_dLam_of_span _ (good_shift hT _ hsh) k v hv (c + (‖LinearMap.toContinuousLinearMap T‖ + |c|))
    fun a => by
      rw [inner_shift_apply]
      have := h a
      nlinarith
  linarith

/-- ★ Weyl, quadratic-form form -/
theorem abs_eigenvalues_sub_le {T' : E →ₗ[ℝ] E} (hT' : T'.IsSymmetric) (ε : ℝ)
    (h : ∀ x, |⟪x, T x⟫_ℝ - ⟪x, T' x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) (k : Fin n) :
    |hT.eigenvalues hn k - hT'.eigenvalues hn k| ≤ ε := by
  have hs1 : ‖LinearMap.toContinuousLinearMap T‖ ≤
      ‖LinearMap.toContinuousLinearMap T‖ + ‖LinearMap.toContinuousLinearMap T'‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hs2 : ‖LinearMap.toContinuousLinearMap T'‖ ≤
      ‖LinearMap.toContinuousLinearMap T‖ + ‖LinearMap.toContinuousLinearMap T'‖ :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hsh1 := shift_nonneg hs1
  have hsh2 := shift_nonneg hs2
  have hε : 0 ≤ ε := by
    have h0 := h (hT.eigenvectorBasis hn k)
    rw [norm_eigenvectorBasis hn hT, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  rw [eigenvalues_eq_dLam_shift hn hT _ hsh1 k, eigenvalues_eq_dLam_shift hn hT' _ hsh2 k]
  have h1 := dLam_weyl _ _ (good_shift hT _ hsh1) (good_shift hT' _ hsh2) ε hε (fun x => by
    rw [inner_shift_apply, inner_shift_apply (T := T')]
    have e : ⟪x, T x⟫_ℝ + (‖LinearMap.toContinuousLinearMap T‖ + ‖LinearMap.toContinuousLinearMap T'‖) * ‖x‖ ^ 2 -
        (⟪x, T' x⟫_ℝ + (‖LinearMap.toContinuousLinearMap T‖ + ‖LinearMap.toContinuousLinearMap T'‖) * ‖x‖ ^ 2) =
        ⟪x, T x⟫_ℝ - ⟪x, T' x⟫_ℝ := by ring
    rw [e]
    exact h x) k
  have e2 : dLam (LinearMap.toContinuousLinearMap T + (‖LinearMap.toContinuousLinearMap T‖ +
        ‖LinearMap.toContinuousLinearMap T'‖) • (1 : E →L[ℝ] E)) k -
      (‖LinearMap.toContinuousLinearMap T‖ + ‖LinearMap.toContinuousLinearMap T'‖) -
      (dLam (LinearMap.toContinuousLinearMap T' + (‖LinearMap.toContinuousLinearMap T‖ +
        ‖LinearMap.toContinuousLinearMap T'‖) • (1 : E →L[ℝ] E)) k -
      (‖LinearMap.toContinuousLinearMap T‖ + ‖LinearMap.toContinuousLinearMap T'‖)) =
      dLam (LinearMap.toContinuousLinearMap T + (‖LinearMap.toContinuousLinearMap T‖ +
        ‖LinearMap.toContinuousLinearMap T'‖) • (1 : E →L[ℝ] E)) k -
      dLam (LinearMap.toContinuousLinearMap T' + (‖LinearMap.toContinuousLinearMap T‖ +
        ‖LinearMap.toContinuousLinearMap T'‖) • (1 : E →L[ℝ] E)) k := by ring
  rw [e2]
  exact h1

/-- ★ Weyl, operator-norm form -/
theorem abs_eigenvalues_sub_le_norm {T' : E →ₗ[ℝ] E} (hT' : T'.IsSymmetric) (k : Fin n) :
    |hT.eigenvalues hn k - hT'.eigenvalues hn k| ≤ ‖LinearMap.toContinuousLinearMap (T - T')‖ := by
  refine abs_eigenvalues_sub_le hn hT hT' _ (fun x => ?_) k
  have e : ⟪x, T x⟫_ℝ - ⟪x, T' x⟫_ℝ = ⟪x, (T - T') x⟫_ℝ := by
    rw [LinearMap.sub_apply, inner_sub_right]
  rw [e]
  have h1 := abs_real_inner_le_norm x ((T - T') x)
  have h2 : ‖(T - T') x‖ ≤ ‖LinearMap.toContinuousLinearMap (T - T')‖ * ‖x‖ := by
    have h := (LinearMap.toContinuousLinearMap (T - T')).le_opNorm x
    rwa [LinearMap.coe_toContinuousLinearMap'] at h
  have h4 : ‖x‖ * ‖(T - T') x‖ ≤ ‖x‖ * (‖LinearMap.toContinuousLinearMap (T - T')‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
  have h5 : ‖x‖ * (‖LinearMap.toContinuousLinearMap (T - T')‖ * ‖x‖) =
      ‖LinearMap.toContinuousLinearMap (T - T')‖ * ‖x‖ ^ 2 := by ring
  linarith

end GenLA

end G2S4a
