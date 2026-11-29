/- N = 3 port of G2S4a.CertS6g generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6g (kernel-only; S6 of the cert chain, part 7): generic tools for the block angle.
- dk_opN3: Davis-Kahan in operator norm under interval separation (the classical shift trick): if
  ‖A z - c z‖ ≥ (r + δ) ‖z‖ on the range of Z and ‖Λ x - c x‖ ≤ r ‖x‖, then ‖Z‖ ≤ ‖A Z - Z Λ‖/δ;
- eigvec_pmN3: a unit eigenvector of a simple eigenvalue is ± the basis eigenvector;
- projIN3: the eigenbasis components outside an index set I (norm, commutation with an eigenbasis operator);
- coordSLN3: the coordinates on the cut states as a continuous linear map (Bessel's inequality);
- blockLN3: c ↦ Σ c_a φ_a (isometric for orthonormal φ); diagLN3: the diagonal map, ‖Λ x - c x‖ ≤ r ‖x‖ when |d_a - c| ≤ r.
-/
import G2S4a.CertS6fN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- ★ Davis-Kahan, operator norm, interval separation -/
theorem dk_opN3 {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : F →L[ℝ] E) (A : E →L[ℝ] E) (Lm : F →L[ℝ] F) (c r δ : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hA : ∀ x, (r + δ) * ‖Z x‖ ≤ ‖A (Z x) - c • Z x‖) (hL : ∀ x, ‖Lm x - c • x‖ ≤ r * ‖x‖) :
    ‖Z‖ ≤ ‖A ∘L Z - Z ∘L Lm‖ / δ := by
  have hrd : 0 < r + δ := by linarith
  have hb : ∀ x, ‖Z x‖ ≤ ((‖A ∘L Z - Z ∘L Lm‖ + r * ‖Z‖) / (r + δ)) * ‖x‖ := by
    intro x
    have e : A (Z x) - c • Z x = (A ∘L Z - Z ∘L Lm) x + Z (Lm x - c • x) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_sub,
        map_smul]
      abel
    have h1 := hA x
    rw [e] at h1
    have h2 : ‖(A ∘L Z - Z ∘L Lm) x + Z (Lm x - c • x)‖ ≤ ‖A ∘L Z - Z ∘L Lm‖ * ‖x‖ + ‖Z‖ * (r * ‖x‖) :=
      le_trans (norm_add_le _ _) (add_le_add (ContinuousLinearMap.le_opNorm _ _)
        (le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_left (hL x) (norm_nonneg _))))
    rw [div_mul_eq_mul_div, le_div_iff₀ hrd]
    nlinarith [norm_nonneg (Z x), norm_nonneg x, norm_nonneg Z]
  have hZ := ContinuousLinearMap.opNorm_le_bound Z
    (div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))) hrd.le) hb
  rw [le_div_iff₀ hrd] at hZ
  rw [le_div_iff₀ hδ]
  linarith

/-- the squared norm in an orthonormal basis -/
theorem norm_sq_obasisN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) x, sq]

/-- ★ a unit eigenvector of a simple eigenvalue is ± the basis eigenvector -/
theorem eigvec_pmN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (l : Fin n) (y : E) (hy : ‖y‖ = 1)
    (hTy : T y = hT.eigenvalues hn l • y) (hsim : ∀ j, j ≠ l → hT.eigenvalues hn j ≠ hT.eigenvalues hn l) :
    hT.eigenvectorBasis hn l = ⟪hT.eigenvectorBasis hn l, y⟫_ℝ • y := by
  have hyj : ∀ j, j ≠ l → ⟪hT.eigenvectorBasis hn j, y⟫_ℝ = 0 := by
    intro j hj
    have h1 : ⟪hT.eigenvectorBasis hn j, T y⟫_ℝ = hT.eigenvalues hn l * ⟪hT.eigenvectorBasis hn j, y⟫_ℝ := by
      rw [hTy, real_inner_smul_right]
    have h2 := inner_eig_apply hn hT y j
    have h3 : (hT.eigenvalues hn j - hT.eigenvalues hn l) * ⟪hT.eigenvectorBasis hn j, y⟫_ℝ = 0 := by
      rw [sub_mul]
      linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) (hsim j hj)
    · exact h
  have hyl : ⟪hT.eigenvectorBasis hn l, y⟫_ℝ ^ 2 = 1 := by
    have h := norm_sq_eq_sum_eig hn hT y
    rw [hy, Finset.sum_eq_single l (fun j _ hj => by rw [hyj j hj]; ring)
      (fun h => absurd (Finset.mem_univ l) h)] at h
    linarith
  have hyeq : y = ⟪hT.eigenvectorBasis hn l, y⟫_ℝ • hT.eigenvectorBasis hn l := by
    conv_lhs => rw [← (hT.eigenvectorBasis hn).sum_repr' y]
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [hyj j hj, zero_smul]) (fun h => absurd (Finset.mem_univ l) h)]
  calc hT.eigenvectorBasis hn l = (⟪hT.eigenvectorBasis hn l, y⟫_ℝ ^ 2) • hT.eigenvectorBasis hn l := by
        rw [hyl, one_smul]
    _ = ⟪hT.eigenvectorBasis hn l, y⟫_ℝ • (⟪hT.eigenvectorBasis hn l, y⟫_ℝ • hT.eigenvectorBasis hn l) := by
        rw [smul_smul, sq]
    _ = ⟪hT.eigenvectorBasis hn l, y⟫_ℝ • y := by rw [← hyeq]

/-! ### the components outside an index set -/

/-- the eigenbasis components outside I -/
def projIN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (I : Finset (Fin n)) : E →L[ℝ] E :=
  ∑ i ∈ Iᶜ, (innerSL ℝ (b i)).smulRight (b i)

theorem projI_applyN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) :
    projIN3 b I x = ∑ i ∈ Iᶜ, ⟪b i, x⟫_ℝ • b i := by
  unfold projIN3
  rw [ContinuousLinearMap.sum_apply]
  rfl

theorem inner_projIN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) (j : Fin n) :
    ⟪b j, projIN3 b I x⟫_ℝ = if j ∈ I then 0 else ⟪b j, x⟫_ℝ := by
  rw [projI_applyN3, inner_sum]
  have h : ∀ i ∈ Iᶜ, ⟪b j, ⟪b i, x⟫_ℝ • b i⟫_ℝ = if i = j then ⟪b j, x⟫_ℝ else 0 := by
    intro i _
    rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hj : j ∈ I
  · rw [if_neg (by simpa using hj), if_pos hj]
  · rw [if_pos (by simpa using hj), if_neg hj]

theorem norm_sq_projIN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) :
    ‖projIN3 b I x‖ ^ 2 = ∑ i ∈ Iᶜ, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [norm_sq_obasisN3 b, ← Finset.sum_add_sum_compl I]
  rw [Finset.sum_eq_zero (fun i hi => by rw [inner_projIN3, if_pos hi]; ring), zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_projIN3, if_neg (Finset.mem_compl.mp hi)]

theorem norm_projI_leN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) : ‖projIN3 b I x‖ ≤ ‖x‖ := by
  have h1 := norm_sq_projIN3 b I x
  have h2 := norm_sq_obasisN3 b x
  have h3 : ∑ i ∈ Iᶜ, ⟪b i, x⟫_ℝ ^ 2 ≤ ∑ i, ⟪b i, x⟫_ℝ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- the part of x on I lies in the span of the basis vectors of I -/
theorem sub_projI_eqN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) :
    x - projIN3 b I x = ∑ i ∈ I, ⟪b i, x⟫_ℝ • b i := by
  rw [projI_applyN3]
  conv_lhs => arg 1; rw [← b.sum_repr' x]
  rw [← Finset.sum_add_sum_compl I, add_sub_cancel_right]

/-- an operator diagonal in the basis commutes with projI -/
theorem projI_commN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (d : Fin n → ℝ)
    (hd : ∀ i, T (b i) = d i • b i) (x : E) : T (projIN3 b I x) = projIN3 b I (T x) := by
  rw [projI_applyN3, projI_applyN3, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hd i, smul_smul, ← hT (b i) x, hd i, real_inner_smul_left, mul_comm]

/-! ### coordinates, the block map and diagonal maps -/

/-- the coordinates on the cut states as a continuous linear map -/
def coordSLN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) : Lp ℝ 2 (mu3 3) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ i, (innerSL ℝ (eS3 (st i))).smulRight (EuclideanSpace.single i (1 : ℝ))

theorem coordSL_applyN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 3)) : coordSLN3 st x = coordS3 st x := by
  ext j
  unfold coordSLN3 coordS3
  rw [ContinuousLinearMap.sum_apply]
  simp [Pi.single_apply]

theorem norm_coordS_leN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 3)) :
    ‖coordS3 st x‖ ≤ ‖x‖ := by
  have hb := (orthonormal_eS_enumN3 hst).sum_inner_products_le (s := Finset.univ) (x := x)
  have h1 : ‖coordS3 st x‖ ^ 2 = ∑ i, ‖⟪eS3 (st i), x⟫_ℝ‖ ^ 2 := by
    rw [norm_sq_eucl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h1]; exact hb)

/-- the block map c ↦ Σ c_a φ_a -/
def blockLN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (φ : Fin m → E) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (embL φ)

theorem blockL_applyN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (φ : Fin m → E)
    (c : EuclideanSpace ℝ (Fin m)) : blockLN3 φ c = embE φ c := rfl

/-- the diagonal map -/
def diagLN3 {m : ℕ} (d : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal d))

theorem diagL_applyN3 {m : ℕ} (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) (a : Fin m) :
    diagLN3 d x a = d a * x a := by
  show (Matrix.toEuclideanLin (Matrix.diagonal d) x) a = _
  rw [toEuclideanLin_apply_coord]
  simp [Matrix.diagonal_apply]

theorem diagL_boundN3 {m : ℕ} (d : Fin m → ℝ) (c r : ℝ) (hr : 0 ≤ r) (hd : ∀ a, |d a - c| ≤ r)
    (x : EuclideanSpace ℝ (Fin m)) : ‖diagLN3 d x - c • x‖ ≤ r * ‖x‖ := by
  have h1 : ‖diagLN3 d x - c • x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [norm_sq_eucl, mul_pow, norm_sq_eucl, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [PiLp.sub_apply, PiLp.smul_apply, diagL_applyN3, smul_eq_mul, ← sub_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd a) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)) two_ne_zero).mp h1

/-- the block map of eigenvectors intertwines the operator with the diagonal map -/
theorem blockL_eigN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (S : E →L[ℝ] E)
    (φ : Fin m → E) (d : Fin m → ℝ) (hφ : ∀ a, S (φ a) = d a • φ a) (c : EuclideanSpace ℝ (Fin m)) :
    S (blockLN3 φ c) = blockLN3 φ (diagLN3 d c) := by
  rw [blockL_applyN3, blockL_applyN3]
  unfold embE
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, hφ a, smul_smul, diagL_applyN3, mul_comm]

end G2S4a.Cert

#check @G2S4a.Cert.dk_opN3
#check @G2S4a.Cert.eigvec_pmN3
