/- patched from CertS6gX.lean ed557190 with (3 replacements) -/
/- generated from G2Num.SJ4.CertS6gX a76d2dd8 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated from frozen G2S4a.CertS6g b736daf0 and CertS6j 0c39abd2 (generic declarations) -/
/-
G2Num.SJ4.CertS6gX (route (A)): the generic tools of the block angle, unchanged: Davis-Kahan in operator
norm (dk_op), the eigenbasis components outside an index set (projI), the coordinates as a continuous linear map
(coordSL), the block and diagonal maps (blockL, diagL), and the Q-part of a block of eigenvectors (blockQ_gen).
-/
import G2Num.SJ3Y.CertS6cH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

theorem dk_op {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem norm_sq_obasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) x, sq]

theorem eigvec_pm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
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

def projI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (I : Finset (Fin n)) : E →L[ℝ] E :=
  ∑ i ∈ Iᶜ, (innerSL ℝ (b i)).smulRight (b i)

theorem projI_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) :
    projI b I x = ∑ i ∈ Iᶜ, ⟪b i, x⟫_ℝ • b i := by
  unfold projI
  rw [ContinuousLinearMap.sum_apply]
  rfl

theorem inner_projI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) (j : Fin n) :
    ⟪b j, projI b I x⟫_ℝ = if j ∈ I then 0 else ⟪b j, x⟫_ℝ := by
  rw [projI_apply, inner_sum]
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

theorem norm_sq_projI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) :
    ‖projI b I x‖ ^ 2 = ∑ i ∈ Iᶜ, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [norm_sq_obasis b, ← Finset.sum_add_sum_compl I]
  rw [Finset.sum_eq_zero (fun i hi => by rw [inner_projI, if_pos hi]; ring), zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_projI, if_neg (Finset.mem_compl.mp hi)]

theorem norm_projI_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) : ‖projI b I x‖ ≤ ‖x‖ := by
  have h1 := norm_sq_projI b I x
  have h2 := norm_sq_obasis b x
  have h3 : ∑ i ∈ Iᶜ, ⟪b i, x⟫_ℝ ^ 2 ≤ ∑ i, ⟪b i, x⟫_ℝ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

theorem sub_projI_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) :
    x - projI b I x = ∑ i ∈ I, ⟪b i, x⟫_ℝ • b i := by
  rw [projI_apply]
  conv_lhs => arg 1; rw [← b.sum_repr' x]
  rw [← Finset.sum_add_sum_compl I, add_sub_cancel_right]

theorem projI_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (d : Fin n → ℝ)
    (hd : ∀ i, T (b i) = d i • b i) (x : E) : T (projI b I x) = projI b I (T x) := by
  rw [projI_apply, projI_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hd i, smul_smul, ← hT (b i) x, hd i, real_inner_smul_left, mul_comm]

def coordSL {m : ℕ} (st : Fin m → Fin 3 → ℕ) : Lp ℝ 2 (mu3 3) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ i, (innerSL ℝ (eS3 (st i))).smulRight (EuclideanSpace.single i (1 : ℝ))

theorem coordSL_apply {m : ℕ} (st : Fin m → Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 3)) : coordSL st x = coordS3 st x := by
  ext j
  unfold coordSL coordS3
  rw [ContinuousLinearMap.sum_apply]
  simp [Pi.single_apply]

theorem norm_coordS_le {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hR3 : hRecoupling3 sixjR three0R L) (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 3)) :
    ‖coordS3 st x‖ ≤ ‖x‖ := by
  have hb := (orthonormal_eS3_enum sixjR three0R hR3 hst).sum_inner_products_le (s := Finset.univ) (x := x)
  have h1 : ‖coordS3 st x‖ ^ 2 = ∑ i, ‖⟪eS3 (st i), x⟫_ℝ‖ ^ 2 := by
    rw [norm_sq_eucl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h1]; exact hb)

def blockL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (φ : Fin m → E) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (embL φ)

theorem blockL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (φ : Fin m → E)
    (c : EuclideanSpace ℝ (Fin m)) : blockL φ c = embE φ c := rfl

def diagL {m : ℕ} (d : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal d))

theorem diagL_apply {m : ℕ} (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) (a : Fin m) :
    diagL d x a = d a * x a := by
  show (Matrix.toEuclideanLin (Matrix.diagonal d) x) a = _
  rw [toEuclideanLin_apply_coord]
  simp [Matrix.diagonal_apply]

theorem diagL_bound {m : ℕ} (d : Fin m → ℝ) (c r : ℝ) (hr : 0 ≤ r) (hd : ∀ a, |d a - c| ≤ r)
    (x : EuclideanSpace ℝ (Fin m)) : ‖diagL d x - c • x‖ ≤ r * ‖x‖ := by
  have h1 : ‖diagL d x - c • x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [norm_sq_eucl, mul_pow, norm_sq_eucl, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [PiLp.sub_apply, PiLp.smul_apply, diagL_apply, smul_eq_mul, ← sub_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd a) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)) two_ne_zero).mp h1

theorem blockL_eig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (S : E →L[ℝ] E)
    (φ : Fin m → E) (d : Fin m → ℝ) (hφ : ∀ a, S (φ a) = d a • φ a) (c : EuclideanSpace ℝ (Fin m)) :
    S (blockL φ c) = blockL φ (diagL d c) := by
  rw [blockL_apply, blockL_apply]
  unfold embE
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, hφ a, smul_smul, diagL_apply, mul_comm]

theorem shift_of_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (τ c0 : ℝ)
    (hA : ‖A‖ ≤ τ) (u : E) : (c0 - τ) * ‖u‖ ≤ ‖A u - c0 • u‖ := by
  rcases (norm_nonneg u).lt_or_eq with hu | hu
  · have h1 : ⟪u, A u⟫_ℝ ≤ τ * ‖u‖ ^ 2 := by
      have := real_inner_le_norm u (A u)
      have h2 : ‖A u‖ ≤ τ * ‖u‖ := le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      nlinarith [norm_nonneg u]
    have h3 : ⟪u, c0 • u - A u⟫_ℝ ≤ ‖u‖ * ‖A u - c0 • u‖ := by
      rw [← norm_neg (A u - c0 • u), neg_sub]
      exact real_inner_le_norm _ _
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    have h4 : (c0 - τ) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖A u - c0 • u‖ := by nlinarith
    rw [sq, ← mul_assoc] at h4
    exact le_of_mul_le_mul_right (by linarith [mul_comm ‖u‖ ‖A u - c0 • u‖]) hu
  · rw [← hu, mul_zero]
    exact norm_nonneg _

theorem blockQ_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
    (P S : E →L[ℝ] E) (hPP : P ∘L P = P) (φ : Fin m → E) (d : Fin m → ℝ) (hφ : ∀ a, S (φ a) = d a • φ a)
    (dlo dhi τ : ℝ) (hdd : dlo ≤ dhi) (hd : ∀ a, dlo ≤ d a ∧ d a ≤ dhi)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hlt : τ < dlo) :
    ‖((1 : E →L[ℝ] E) - P) ∘L blockL φ‖ ≤ ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L P) ∘L blockL φ‖ / (dlo - τ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 : E →L[ℝ] E) - P := ⟨_, rfl⟩
  rw [← hQ] at hτ ⊢
  have hQQ : ∀ y, Q (Q y) = Q y := by
    intro y
    rw [hQ]
    exact compl_apply_idem P hPP y
  have hPQ : ∀ y, y = P y + Q y := by
    intro y
    rw [hQ]
    exact proj_add_compl P y
  have hr : 0 ≤ (dhi - dlo) / 2 := by linarith
  have hδ : 0 < dlo - τ := by linarith
  have hA : ∀ x, ((dhi - dlo) / 2 + (dlo - τ)) * ‖(Q ∘L blockL φ) x‖ ≤
      ‖(Q ∘L S ∘L Q) ((Q ∘L blockL φ) x) - ((dhi + dlo) / 2) • (Q ∘L blockL φ) x‖ := by
    intro x
    have h := shift_of_quad (Q ∘L S ∘L Q) τ ((dhi + dlo) / 2) hτ ((Q ∘L blockL φ) x)
    have e : (dhi + dlo) / 2 - τ = (dhi - dlo) / 2 + (dlo - τ) := by ring
    rw [e] at h
    exact h
  have hL : ∀ x, ‖diagL d x - ((dhi + dlo) / 2) • x‖ ≤ (dhi - dlo) / 2 * ‖x‖ :=
    diagL_bound d _ _ hr (fun a => abs_le.mpr ⟨by linarith [(hd a).1, (hd a).2], by linarith [(hd a).1, (hd a).2]⟩)
  have key := dk_op (Q ∘L blockL φ) (Q ∘L S ∘L Q) (diagL d) _ _ _ hδ hr hA hL
  have hid : (Q ∘L S ∘L Q) ∘L (Q ∘L blockL φ) - (Q ∘L blockL φ) ∘L diagL d = -((Q ∘L S ∘L P) ∘L blockL φ) := by
    ext1 x
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← blockL_eig S φ d hφ x, hQQ]
    conv_lhs => arg 2; rw [hPQ (blockL φ x), map_add, map_add]
    abel
  rw [hid, norm_neg] at key
  exact key

end G2Num.CertSJ3Y.P6
