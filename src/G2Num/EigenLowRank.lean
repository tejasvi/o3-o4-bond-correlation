/-
G2Num.EigenLowRank (library L6, part e; kernel-only): the two finite eigenvalue facts of the small-J λ5 bound (G2Num.PilotS4.pointMinMax),
for real matrices with Mathlib's sorted eigenvalues of `Matrix.toEuclideanLin` (0-based, decreasing; G2Num.Eigen).
- `eigenvalue_le_add_frobenius` (Weyl in Frobenius form): |λ_k(S) - λ_k(F)| ≤ ‖S - F‖_F.
- `eigenvalues_lowrank_ostrowski`: F = Vᵀ diag(Λ) V with m positive non-increasing values Λ and ‖V Vᵀ - 1‖_F ≤ f < 1 has
  λ_k(F) ∈ Λ_k [1 - f, 1 + f] for k < m and λ_k(F) = 0 for m ≤ k. Proof by min-max (G2Num.Eigen.eigenvalue_le_of_orth,
  le_eigenvalue_of_mem): the upper end on the complement of the first k rows of V, with ‖V x‖² ≤ (1 + f) ‖x‖²; the lower end on
  range(Vᵀ) ∩ (rows k+1, ..., m-1)^⊥ (dimension ≥ k + 1), with ‖G z‖² ≥ (1 - f) ⟨z, G z⟩ for G = V Vᵀ, which follows from
  |⟨z, (G - 1) z⟩| ≤ f ‖z‖² and Cauchy-Schwarz alone ((a + f)(a + 1) ≥ 0 for a ≥ -f).
-/
import G2Num.EigenMat

namespace G2Num.Eigen

open Module

/-- **Weyl in Frobenius form**: for symmetric real matrices S, F, |λ_k(S) - λ_k(F)| ≤ ‖S - F‖_F -/
theorem eigenvalue_le_add_frobenius {m : ℕ} (S F : Matrix (Fin m) (Fin m) ℝ) (hS : (Matrix.toEuclideanLin S).IsSymmetric)
    (hF : (Matrix.toEuclideanLin F).IsSymmetric) (k : ℕ) (hk : k < m) :
    |hS.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ - hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩| ≤
      Real.sqrt (∑ i, ∑ j, (S i j - F i j) ^ 2) := by
  refine weyl hF hS finrank_euclideanSpace_fin k hk _ (fun x => ?_)
  rw [inner_toEuclideanLin, inner_toEuclideanLin, norm_sq_euclid]
  have hq := G2Num.Quad.quad_frobenius (fun i j => S i j - F i j) (fun i => x i)
  simp only at hq
  have e : ∑ i, ∑ j, S i j * x i * x j - ∑ i, ∑ j, F i j * x i * x j = ∑ i, ∑ j, (S i j - F i j) * x i * x j := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  rw [e]
  exact hq

section lowrank

variable {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)

/-- the coordinates (V x)_r -/
def vx (x : EuclideanSpace ℝ (Fin n)) (r : Fin m) : ℝ := ∑ i, V r i * x i

/-- the row r of V as a vector -/
def vrow (r : Fin m) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => V r i)

/-- the Gram matrix entries G r s = Σ_i V r i V s i -/
def gram (r s : Fin m) : ℝ := ∑ i, V r i * V s i

theorem inner_vrow (r : Fin m) (x : EuclideanSpace ℝ (Fin n)) : inner ℝ (vrow V r) x = vx V x r := by
  simp only [vrow, vx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl; intro i _; simp [mul_comm]

/-- the quadratic form of Vᵀ diag(Λ) V -/
theorem qform_lowrank (Λ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toEuclideanLin (V.transpose * Matrix.diagonal Λ * V) x) x = ∑ r, Λ r * vx V x r ^ 2 := by
  rw [inner_toEuclideanLin]
  have hF : ∀ i j, (V.transpose * Matrix.diagonal Λ * V) i j = ∑ s, V s i * (Λ s * V s j) := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro s _
    rw [Matrix.diagonal_mul, Matrix.transpose_apply]
  simp only [hF]
  have e1 : ∀ i j, (∑ s, V s i * (Λ s * V s j)) * x i * x j = ∑ s, Λ s * ((V s i * x i) * (V s j * x j)) := by
    intro i j; rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; ring
  have e2 : ∀ s, Λ s * vx V x s ^ 2 = ∑ i, ∑ j, Λ s * ((V s i * x i) * (V s j * x j)) := by
    intro s; unfold vx; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  simp only [e1, e2]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- |Σ_rs (G - 1)_rs y_r y_s| ≤ f Σ y_r² -/
theorem gram_dev_quad (f : ℝ) (hf : Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f)
    (y : Fin m → ℝ) :
    |∑ r, ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * y r * y s| ≤ f * ∑ r, y r ^ 2 := by
  have hq := G2Num.Quad.quad_frobenius (fun r s => gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) y
  have hG : ∀ r s, gram V r s = (V * V.transpose) r s := by
    intro r s; simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [hG] at hq ⊢
  have hy : 0 ≤ ∑ r, y r ^ 2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  exact le_trans hq (mul_le_mul_of_nonneg_right hf hy)

/-- the Gram form: Σ_rs z_r z_s G_rs = Σ_i (Σ_r V r i z_r)² -/
theorem gram_form (z : Fin m → ℝ) : ∑ r, ∑ s, gram V r s * z r * z s = ∑ i, (∑ r, V r i * z r) ^ 2 := by
  have e1 : ∀ r s, gram V r s * z r * z s = ∑ i, V r i * z r * (V s i * z s) := by
    intro r s; simp only [gram, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
  have e2 : ∀ i, (∑ r, V r i * z r) ^ 2 = ∑ r, ∑ s, V r i * z r * (V s i * z s) := by
    intro i; rw [sq, Finset.sum_mul_sum]
  simp only [e1, e2]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem f_nonneg (f : ℝ) (hf : Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f) :
    0 ≤ f := le_trans (Real.sqrt_nonneg _) hf

/-- ‖V x‖² ≤ (1 + f) ‖x‖² -/
theorem norm_vx_sq_le (f : ℝ) (hf : Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f)
    (x : EuclideanSpace ℝ (Fin n)) : ∑ r, vx V x r ^ 2 ≤ (1 + f) * ‖x‖ ^ 2 := by
  set y : Fin m → ℝ := fun r => vx V x r with hy
  set w : Fin n → ℝ := fun i => ∑ r, V r i * y r with hw
  set Y := ∑ r, y r ^ 2 with hY
  have hf0 := f_nonneg V f hf
  have hYn : 0 ≤ Y := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  -- Y = Σ_i x_i w_i
  have h1 : Y = ∑ i, x i * w i := by
    have e : ∀ r, y r ^ 2 = ∑ i, V r i * x i * y r := by
      intro r
      have : y r = ∑ i, V r i * x i := rfl
      rw [sq]; nth_rewrite 1 [this]
      rw [Finset.sum_mul]
    have e2 : ∀ i, x i * w i = ∑ r, V r i * x i * y r := by
      intro i; simp only [hw, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hY]; simp only [e, e2]
    rw [Finset.sum_comm]
  -- Σ_i w_i² = Σ_rs y_r y_s G_rs ≤ (1 + f) Y
  have h2 : ∑ i, w i ^ 2 ≤ (1 + f) * Y := by
    have hgf := gram_form V y
    have hdev := gram_dev_quad V f hf y
    have split : ∑ r, ∑ s, gram V r s * y r * y s =
        ∑ r, y r ^ 2 + ∑ r, ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * y r * y s := by
      have : ∀ r, ∑ s, gram V r s * y r * y s = y r ^ 2 + ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * y r * y s := by
        intro r
        have e : ∀ s, gram V r s * y r * y s = (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * y r * y s +
            (1 : Matrix (Fin m) (Fin m) ℝ) r s * y r * y s := by intro s; ring
        simp only [e, Finset.sum_add_distrib]
        have e2 : ∑ s, (1 : Matrix (Fin m) (Fin m) ℝ) r s * y r * y s = y r ^ 2 := by
          simp [Matrix.one_apply, sq]
        rw [e2]; ring
      simp only [this, Finset.sum_add_distrib]
    have : ∑ i, w i ^ 2 = ∑ r, ∑ s, gram V r s * y r * y s := by rw [hgf]
    rw [this, split]
    have := (abs_le.mp hdev).2
    linarith
  -- Cauchy-Schwarz: Y² ≤ ‖x‖² Σ w²
  have h3 : Y ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, w i ^ 2 := by
    rw [h1]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [norm_sq_euclid]
  rcases eq_or_lt_of_le hYn with h0 | hpos
  · rw [← h0]; have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _); nlinarith
  · have hx0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have : Y ^ 2 ≤ (∑ i, x i ^ 2) * ((1 + f) * Y) := le_trans h3 (mul_le_mul_of_nonneg_left h2 hx0)
    nlinarith

/-- ‖G z‖² ≥ (1 - f) ⟨z, G z⟩ -/
theorem gram_lower (f : ℝ) (hf : Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f)
    (hf1 : f < 1) (z : Fin m → ℝ) :
    (1 - f) * ∑ r, z r * (∑ s, gram V r s * z s) ≤ ∑ r, (∑ s, gram V r s * z s) ^ 2 := by
  set e : Fin m → ℝ := fun r => ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * z s with he
  have hGz : ∀ r, ∑ s, gram V r s * z s = z r + e r := by
    intro r
    have : ∀ s, gram V r s * z s = (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * z s + (1 : Matrix (Fin m) (Fin m) ℝ) r s * z s := by
      intro s; ring
    simp only [this, Finset.sum_add_distrib, he]
    simp [Matrix.one_apply]; ring
  simp only [hGz]
  set A := ∑ r, z r * e r with hA
  set B := ∑ r, e r ^ 2 with hB
  set Z := ∑ r, z r ^ 2 with hZ
  have hf0 := f_nonneg V f hf
  have hZn : 0 ≤ Z := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hBn : 0 ≤ B := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hAq : |A| ≤ f * Z := by
    have hd := gram_dev_quad V f hf z
    have : A = ∑ r, ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * z r * z s := by
      simp only [hA, he, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _; ring
    rw [this]; exact hd
  have hCS : A ^ 2 ≤ Z * B := by
    simp only [hA, hZ, hB]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e1 : ∑ r, z r * (z r + e r) = Z + A := by
    simp only [hZ, hA, mul_add, Finset.sum_add_distrib, sq]
  have e2 : ∑ r, (z r + e r) ^ 2 = Z + 2 * A + B := by
    simp only [hZ, hA, hB, add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
  rw [e1, e2]
  have hA1 := (abs_le.mp hAq).1
  rcases eq_or_lt_of_le hZn with h0 | hpos
  · have hA0 : A = 0 := by
      have := (abs_le.mp hAq).2; rw [← h0] at hA1 this; linarith
    rw [← h0, hA0]; nlinarith
  · have key : 0 ≤ (A + f * Z) * (A + Z) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem vx_toLin_transpose (z : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    vx V (Matrix.toEuclideanLin V.transpose z) r = ∑ s, gram V r s * z s := by
  simp only [vx, gram, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

theorem norm_toLin_transpose_sq (z : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin V.transpose z‖ ^ 2 = ∑ r, z r * (∑ s, gram V r s * z s) := by
  rw [norm_sq_euclid]
  have h := gram_form V (fun r => z r)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [← h]
  apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring

/-- G z = 0 forces z = 0 -/
theorem gram_inj (f : ℝ) (hf : Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f)
    (hf1 : f < 1) (z : Fin m → ℝ) (hz : ∀ r, ∑ s, gram V r s * z s = 0) : ∀ r, z r = 0 := by
  have hd := gram_dev_quad V f hf z
  have split : ∑ r, ∑ s, gram V r s * z r * z s =
      ∑ r, z r ^ 2 + ∑ r, ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * z r * z s := by
    have : ∀ r, ∑ s, gram V r s * z r * z s = z r ^ 2 + ∑ s, (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * z r * z s := by
      intro r
      have e : ∀ s, gram V r s * z r * z s = (gram V r s - (1 : Matrix (Fin m) (Fin m) ℝ) r s) * z r * z s +
          (1 : Matrix (Fin m) (Fin m) ℝ) r s * z r * z s := by intro s; ring
      simp only [e, Finset.sum_add_distrib]
      have e2 : ∑ s, (1 : Matrix (Fin m) (Fin m) ℝ) r s * z r * z s = z r ^ 2 := by simp [Matrix.one_apply, sq]
      rw [e2]; ring
    simp only [this, Finset.sum_add_distrib]
  have h0 : ∑ r, ∑ s, gram V r s * z r * z s = 0 := by
    have : ∀ r, ∑ s, gram V r s * z r * z s = z r * ∑ s, gram V r s * z s := by
      intro r; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    simp only [this, hz, mul_zero, Finset.sum_const_zero]
  have hZn : 0 ≤ ∑ r, z r ^ 2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hZ : ∑ r, z r ^ 2 = 0 := by
    have := (abs_le.mp hd).1
    have hf0 := f_nonneg V f hf
    nlinarith
  intro r
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (z r))).mp hZ r (Finset.mem_univ r)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- **Ostrowski for a low-rank model**: F = Vᵀ diag(Λ) V with m positive non-increasing values Λ and ‖V Vᵀ - 1‖_F ≤ f < 1 has
λ_k(F) ∈ Λ_k [1 - f, 1 + f] for k < m and λ_k(F) = 0 for m ≤ k -/
theorem eigenvalues_lowrank_ostrowski (Λ : Fin m → ℝ) (hΛ : ∀ i, 0 < Λ i) (hanti : Antitone Λ) (f : ℝ)
    (hf : Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f) (hf1 : f < 1)
    (hF : (Matrix.toEuclideanLin (V.transpose * Matrix.diagonal Λ * V)).IsSymmetric) (k : ℕ) (hk : k < n) :
    (∀ hkm : k < m, Λ ⟨k, hkm⟩ * (1 - f) ≤ hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ∧
        hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ Λ ⟨k, hkm⟩ * (1 + f)) ∧
    (m ≤ k → hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ = 0) := by
  have hf0 := f_nonneg V f hf
  set T := Matrix.toEuclideanLin (V.transpose * Matrix.diagonal Λ * V) with hT
  have hq0 : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ inner ℝ (T x) x := by
    intro x; rw [hT, qform_lowrank]; exact Finset.sum_nonneg (fun r _ => mul_nonneg (hΛ r).le (sq_nonneg _))
  have hlow0 : 0 ≤ hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
    refine le_eigenvalue_of_mem hF finrank_euclideanSpace_fin k hk ⊤ ?_ 0 ?_
    · rw [finrank_top, finrank_euclideanSpace_fin]; omega
    · intro x _; rw [zero_mul]; exact hq0 x
  -- the span of the first j rows (j ≤ m) and the vanishing of (V x)_r on its complement
  have rows_perp : ∀ (j : ℕ) (hj : j ≤ m) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ (Submodule.span ℝ (Set.range (fun t : Fin j => vrow V ⟨t.val, by omega⟩)))ᗮ → ∀ r : Fin m, r.val < j → vx V x r = 0 := by
    intro j hj x hx r hr
    rw [← inner_vrow]
    have hmem : vrow V r ∈ Submodule.span ℝ (Set.range (fun t : Fin j => vrow V ⟨t.val, by omega⟩)) := by
      apply Submodule.subset_span
      exact ⟨⟨r.val, hr⟩, by simp⟩
    exact Submodule.inner_right_of_mem_orthogonal hmem hx
  have rows_dim : ∀ (j : ℕ) (hj : j ≤ m),
      finrank ℝ (Submodule.span ℝ (Set.range (fun t : Fin j => vrow V ⟨t.val, by omega⟩))) ≤ j := by
    intro j hj
    have h := finrank_range_le_card (R := ℝ) (fun t : Fin j => vrow V ⟨t.val, by omega⟩)
    rw [Fintype.card_fin] at h
    exact h
  refine ⟨fun hkm => ⟨?_, ?_⟩, fun hmk => ?_⟩
  · -- lower end: on range(Vᵀ) ∩ (rows k+1..m-1)^⊥
    set K := Submodule.span ℝ (Set.range (fun t : Fin (m - k - 1) => vrow V ⟨k + 1 + t.val, by omega⟩)) with hK
    set A := LinearMap.range (Matrix.toEuclideanLin V.transpose) with hA
    have hinj : Function.Injective (Matrix.toEuclideanLin V.transpose) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have hg : ∀ r, ∑ s, gram V r s * z s = 0 := by
        intro r; rw [← vx_toLin_transpose, hz]; simp [vx]
      have hz0 := gram_inj V f hf hf1 (fun r => z r) hg
      ext r; simpa using hz0 r
    have hAdim : finrank ℝ A = m := by
      rw [hA, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
    have hKdim : finrank ℝ K ≤ m - k - 1 := by
      have h := finrank_range_le_card (R := ℝ) (fun t : Fin (m - k - 1) => vrow V ⟨k + 1 + t.val, by omega⟩)
      rw [Fintype.card_fin] at h
      exact h
    have hKo := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin] at hKo
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq A Kᗮ
    have hsup : finrank ℝ ↥(A ⊔ Kᗮ) ≤ n := by
      have := Submodule.finrank_le (A ⊔ Kᗮ); rwa [finrank_euclideanSpace_fin] at this
    have hUdim : k + 1 ≤ finrank ℝ ↥(A ⊓ Kᗮ) := by omega
    refine le_eigenvalue_of_mem hF finrank_euclideanSpace_fin k hk (A ⊓ Kᗮ) hUdim _ ?_
    intro x hx
    obtain ⟨hxA, hxK⟩ := Submodule.mem_inf.mp hx
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hxA
    have hzero : ∀ r : Fin m, k < r.val → vx V (Matrix.toEuclideanLin V.transpose z) r = 0 := by
      intro r hr
      rw [← inner_vrow]
      have hmem : vrow V r ∈ K := by
        apply Submodule.subset_span
        refine ⟨⟨r.val - k - 1, by omega⟩, ?_⟩
        simp only
        congr 1; ext; simp; omega
      exact Submodule.inner_right_of_mem_orthogonal hmem hxK
    rw [hT, qform_lowrank, norm_toLin_transpose_sq]
    have hterm : ∀ r : Fin m, Λ ⟨k, hkm⟩ * vx V (Matrix.toEuclideanLin V.transpose z) r ^ 2 ≤
        Λ r * vx V (Matrix.toEuclideanLin V.transpose z) r ^ 2 := by
      intro r
      by_cases hr : r.val ≤ k
      · exact mul_le_mul_of_nonneg_right (hanti (Fin.mk_le_mk.mpr hr |> fun h => by exact h)) (sq_nonneg _)
      · rw [hzero r (by omega)]; simp
    have hsum : Λ ⟨k, hkm⟩ * ∑ r, vx V (Matrix.toEuclideanLin V.transpose z) r ^ 2 ≤
        ∑ r, Λ r * vx V (Matrix.toEuclideanLin V.transpose z) r ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun r _ => hterm r)
    have hgl := gram_lower V f hf hf1 (fun r => z r)
    simp only [vx_toLin_transpose] at hsum
    have hΛk := hΛ ⟨k, hkm⟩
    have : Λ ⟨k, hkm⟩ * ((1 - f) * ∑ r, z r * ∑ s, gram V r s * z s) ≤
        Λ ⟨k, hkm⟩ * ∑ r, (∑ s, gram V r s * z s) ^ 2 := mul_le_mul_of_nonneg_left hgl hΛk.le
    simp only [vx_toLin_transpose]
    nlinarith
  · -- upper end: on the complement of rows 0..k-1
    refine eigenvalue_le_of_orth hF finrank_euclideanSpace_fin k hk _ (rows_dim k hkm.le) _ ?_
    intro x hx
    have hz := rows_perp k hkm.le x hx
    rw [hT, qform_lowrank]
    have hterm : ∀ r : Fin m, Λ r * vx V x r ^ 2 ≤ Λ ⟨k, hkm⟩ * vx V x r ^ 2 := by
      intro r
      by_cases hr : k ≤ r.val
      · exact mul_le_mul_of_nonneg_right (hanti (Fin.mk_le_mk.mpr hr |> fun h => by exact h)) (sq_nonneg _)
      · rw [hz r (by omega)]; simp
    have hsum : ∑ r, Λ r * vx V x r ^ 2 ≤ Λ ⟨k, hkm⟩ * ∑ r, vx V x r ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun r _ => hterm r)
    have hn := norm_vx_sq_le V f hf x
    have hΛk := hΛ ⟨k, hkm⟩
    nlinarith
  · -- m ≤ k: the form vanishes on the complement of all rows
    have hup : hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ 0 := by
      refine eigenvalue_le_of_orth hF finrank_euclideanSpace_fin k hk _ (le_trans (rows_dim m le_rfl) hmk) 0 ?_
      intro x hx
      have hz := rows_perp m le_rfl x hx
      rw [hT, qform_lowrank, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero; intro r _; rw [hz r r.isLt]; simp
    linarith

end lowrank

end G2Num.Eigen
