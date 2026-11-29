/-
G2S4a.LinkGen (post-freeze): the generic finite-dimensional eigenvalue link. If a good operator C on a real Hilbert space
acts as the matrix M in an orthonormal family b (C x = Σ_i Σ_j (M_ij ⟪b_j, x⟫) b_i), then its deflation eigenvalues are the
eigenvalues of M (Mathlib's, decreasing, 0-based). Proof: transport the min-max of MinMax through the isometry
y ↦ Σ_i y_i b_i, with the eigenvectors of M as test vectors (top k for the upper bound, top k + 1 for the lower one).
-/
import G2S4a.LinkDefs

noncomputable section
open MeasureTheory Filter Topology Set Module
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

universe u

/-- the inclusion of the first k + 1 indices -/
def headF {m : ℕ} (k : ℕ) (hk : k < m) (i : Fin (k + 1)) : Fin m := ⟨i.val, by omega⟩

/-- the inclusion of the first k indices -/
def headF' {m : ℕ} (k : ℕ) (hk : k < m) (i : Fin k) : Fin m := ⟨i.val, by omega⟩

/-! ### Euclidean coordinates -/

theorem inner_eucl {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) : ⟪y, z⟫_ℝ = ∑ j, y j * z j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem toEuclideanLin_apply_coord {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (Matrix.toEuclideanLin M y) i = ∑ j, M i j * y j := by
  change (WithLp.toLp 2 (Matrix.mulVec M (WithLp.ofLp y))) i = _
  rfl

section Gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_embE {m : ℕ} {b : Fin m → E} (hb : Orthonormal ℝ b) (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ⟪b i, embE b y⟫_ℝ = y i :=
  hb.inner_right_fintype (fun j => y j) i

theorem inner_embE_left {m : ℕ} {b : Fin m → E} (y : EuclideanSpace ℝ (Fin m)) (x : E) :
    ⟪embE b y, x⟫_ℝ = ∑ i, y i * ⟪b i, x⟫_ℝ := by
  unfold embE
  rw [sum_inner]
  simp_rw [real_inner_smul_left]

theorem inner_embE_right {m : ℕ} {b : Fin m → E} (x : E) (z : EuclideanSpace ℝ (Fin m)) :
    ⟪x, embE b z⟫_ℝ = ∑ j, z j * ⟪b j, x⟫_ℝ := by
  rw [real_inner_comm, inner_embE_left]

theorem inner_embE_embE {m : ℕ} {b : Fin m → E} (hb : Orthonormal ℝ b) (y z : EuclideanSpace ℝ (Fin m)) :
    ⟪embE b y, embE b z⟫_ℝ = ⟪y, z⟫_ℝ := by
  rw [inner_embE_left, inner_eucl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_embE hb]

theorem norm_embE {m : ℕ} {b : Fin m → E} (hb : Orthonormal ℝ b) (y : EuclideanSpace ℝ (Fin m)) :
    ‖embE b y‖ = ‖y‖ := by
  have h := inner_embE_embE hb y y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem coord_embE {m : ℕ} {b : Fin m → E} (hb : Orthonormal ℝ b) (y : EuclideanSpace ℝ (Fin m)) :
    (WithLp.toLp 2 fun j => ⟪b j, embE b y⟫_ℝ : EuclideanSpace ℝ (Fin m)) = y :=
  PiLp.ext fun j => inner_embE hb y j

theorem embE_add {m : ℕ} (b : Fin m → E) (y z : EuclideanSpace ℝ (Fin m)) :
    embE b (y + z) = embE b y + embE b z := by
  unfold embE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.add_apply, add_smul]

theorem embE_smul {m : ℕ} (b : Fin m → E) (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    embE b (c • y) = c • embE b y := by
  unfold embE
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_smul]

/-- embE as a linear map -/
def embL {m : ℕ} (b : Fin m → E) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E where
  toFun := embE b
  map_add' := embE_add b
  map_smul' := embE_smul b

theorem embE_sum_smul {m n : ℕ} (b : Fin m → E) (a : Fin n → ℝ) (u : Fin n → EuclideanSpace ℝ (Fin m)) :
    embE b (∑ i, a i • u i) = ∑ i, a i • embE b (u i) := by
  show embL b (∑ i, a i • u i) = ∑ i, a i • embL b (u i)
  rw [map_sum]
  simp only [map_smul]

/-- C x = embE b (M (coordinates of x)) -/
theorem apply_eq_embE (C : E →L[ℝ] E) {m : ℕ} (b : Fin m → E) (M : Matrix (Fin m) (Fin m) ℝ)
    (hCM : ∀ x, C x = ∑ i, ∑ j, (M i j * ⟪b j, x⟫_ℝ) • b i) (x : E) :
    C x = embE b (Matrix.toEuclideanLin M (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ)) := by
  rw [hCM x]
  unfold embE
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_apply_coord, Finset.sum_smul]
  all_goals rfl

theorem apply_embE (C : E →L[ℝ] E) {m : ℕ} {b : Fin m → E} (hb : Orthonormal ℝ b) (M : Matrix (Fin m) (Fin m) ℝ)
    (hCM : ∀ x, C x = ∑ i, ∑ j, (M i j * ⟪b j, x⟫_ℝ) • b i) (y : EuclideanSpace ℝ (Fin m)) :
    C (embE b y) = embE b (Matrix.toEuclideanLin M y) := by
  rw [apply_eq_embE C b M hCM, coord_embE hb]

end Gen

/-! ### Eigen-expansion of a symmetric matrix -/

section Mat

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}

theorem eig_quad (hM : (Matrix.toEuclideanLin M).IsSymmetric) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin M y, y⟫_ℝ = ∑ l, hM.eigenvalues finrank_euclideanSpace_fin l *
      ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin l, y⟫_ℝ ^ 2 := by
  rw [← (hM.eigenvectorBasis finrank_euclideanSpace_fin).repr.inner_map_map, inner_eucl]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hM.eigenvectorBasis_apply_self_apply, OrthonormalBasis.repr_apply_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

theorem eig_norm_sq (hM : (Matrix.toEuclideanLin M).IsSymmetric) (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ l, ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin l, y⟫_ℝ ^ 2 := by
  rw [← (hM.eigenvectorBasis finrank_euclideanSpace_fin).repr.norm_map, ← real_inner_self_eq_norm_sq, inner_eucl]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [OrthonormalBasis.repr_apply_apply]
  ring

theorem eig_nonneg_of_psd (hM : (Matrix.toEuclideanLin M).IsSymmetric)
    (hpsd : ∀ y, 0 ≤ ⟪Matrix.toEuclideanLin M y, y⟫_ℝ) (l : Fin m) :
    0 ≤ hM.eigenvalues finrank_euclideanSpace_fin l := by
  have h := hpsd (hM.eigenvectorBasis finrank_euclideanSpace_fin l)
  rw [hM.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 l] at h
  simpa using h

end Mat

/-! ### The link -/

section Link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- ★ the finite-dimensional eigenvalue link -/
theorem dLam_eq_eigenvalues (C : E →L[ℝ] E) (hC : GoodOp C) {m : ℕ} (b : Fin m → E) (hb : Orthonormal ℝ b)
    (M : Matrix (Fin m) (Fin m) ℝ) (hCM : ∀ x, C x = ∑ i, ∑ j, (M i j * ⟪b j, x⟫_ℝ) • b i)
    (hM : (Matrix.toEuclideanLin M).IsSymmetric) (k : ℕ) (hk : k < m) :
    dLam C k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
  have hanti := hM.eigenvalues_antitone finrank_euclideanSpace_fin
  -- the quadratic form of C in coordinates
  have hquad : ∀ x : E, ⟪x, C x⟫_ℝ = ⟪Matrix.toEuclideanLin M (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ),
      (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ)⟫_ℝ := by
    intro x
    rw [apply_eq_embE C b M hCM x, inner_embE_right, inner_eucl]
    all_goals rfl
  have hquad' : ∀ y : EuclideanSpace ℝ (Fin m), ⟪embE b y, C (embE b y)⟫_ℝ = ⟪Matrix.toEuclideanLin M y, y⟫_ℝ := by
    intro y
    rw [hquad, coord_embE hb]
  have hpsd : ∀ y, 0 ≤ ⟪Matrix.toEuclideanLin M y, y⟫_ℝ := fun y => by
    rw [← hquad']
    exact hC.2.2 _
  have hlam0 : 0 ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := eig_nonneg_of_psd hM hpsd _
  -- upper bound: test the orthogonal complement of the top k eigenvectors of M
  have hup : dLam C k ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
    refine dLam_le_of_orth C hC k
      (fun i => embE b (hM.eigenvectorBasis finrank_euclideanSpace_fin (headF' k hk i))) _ hlam0 fun x hx => ?_
    have horth : ∀ l : Fin m, l.val < k →
        ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin l, (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ)⟫_ℝ = 0 := by
      intro l hl
      have h := hx ⟨l.val, hl⟩
      rw [inner_embE_left] at h
      rw [inner_eucl]
      exact h
    have hbes : ‖(WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eucl]
      have h := Orthonormal.sum_inner_products_le (𝕜 := ℝ) (s := Finset.univ) x hb
      simp only [Real.norm_eq_abs, sq_abs] at h
      calc ∑ j, (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ : EuclideanSpace ℝ (Fin m)) j *
            (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ : EuclideanSpace ℝ (Fin m)) j = ∑ j, ⟪b j, x⟫_ℝ ^ 2 := by
            exact Finset.sum_congr rfl fun j _ => (sq _).symm
        _ ≤ ‖x‖ ^ 2 := h
    rw [hquad, eig_quad hM]
    calc ∑ l, hM.eigenvalues finrank_euclideanSpace_fin l *
          ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin l, (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ)⟫_ℝ ^ 2
        ≤ ∑ l, hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ *
          ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin l, (WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ)⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hl : l.val < k
          · rw [horth l hl]
            simp
          · exact mul_le_mul_of_nonneg_right (hanti (Fin.le_iff_val_le_val.mpr (show k ≤ l.val by omega)))
              (sq_nonneg _)
      _ = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ *
          ‖(WithLp.toLp 2 fun j => ⟪b j, x⟫_ℝ : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
          rw [← Finset.mul_sum, ← eig_norm_sq hM]
      _ ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hbes hlam0
  -- lower bound: test the span of the top k + 1 eigenvectors of M
  have hlow : hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ dLam C k := by
    have hv : Orthonormal ℝ (fun i : Fin (k + 1) => embE b (hM.eigenvectorBasis finrank_euclideanSpace_fin (headF k hk i))) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rw [norm_embE hb]
        exact (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 _
      · dsimp only
        rw [inner_embE_embE hb]
        refine (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.2 fun h => hij (Fin.ext ?_)
        have h' := congrArg Fin.val h
        simpa [headF] using h'
    refine le_dLam_of_span C hC k _ hv.linearIndependent _ fun a => ?_
    rw [← embE_sum_smul, hquad', norm_embE hb, eig_quad hM, eig_norm_sq hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : l.val ≤ k
    · exact mul_le_mul_of_nonneg_right (hanti (Fin.le_iff_val_le_val.mpr (show l.val ≤ k by omega))) (sq_nonneg _)
    · have h0 : ⟪hM.eigenvectorBasis finrank_euclideanSpace_fin l,
          ∑ i, a i • hM.eigenvectorBasis finrank_euclideanSpace_fin (headF k hk i)⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right, (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.2 ?_, mul_zero]
        intro h
        have h' := congrArg Fin.val h
        simp only [headF] at h'
        have := i.isLt
        omega
      rw [h0]
      simp
  exact le_antisymm hup hlow

theorem dLam_eq_eigenvalues_holds : stmt_dLam_eq_eigenvalues.{u} := by
  intro E _ _ _ C hC m b hb M hCM hM k hk
  exact dLam_eq_eigenvalues C hC b hb M hCM hM k hk

end Link

end G2S4a
