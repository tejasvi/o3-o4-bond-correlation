/-
G2S4a.GenLA5 (post-freeze; GenLA, the S6 items of. sin θ against an index set; the sign sgnR of
sigF; a sine triangle inequality; the leak of an eigenvector out of a compression; the compressed residual;
the Gram lower bound of a near-orthonormal frame; frame span close to a subspace; the subspace gap turned around between
subspaces of equal finite dimension; infDist as the projection distance; additivity of subspace gaps.
-/
import G2S4a.GenLA2

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

section Gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy-Schwarz for finite sums of reals, with square roots -/
theorem sum_mul_le_sqrt_mul_sqrt' {k : ℕ} (f g : Fin k → ℝ) :
    ∑ a, f a * g a ≤ Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have h1 := Real.abs_le_sqrt h
  rw [Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg (f a))] at h1
  exact (le_abs_self _).trans h1

/-- ★ the sign of sigF (sgnR ⟪x, u⟫) -/
theorem norm_sub_sgn_smul_le (x u : E) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ‖x - (if 0 ≤ ⟪x, u⟫_ℝ then (1 : ℝ) else -1) • u‖ ≤ Real.sqrt 2 * ‖x - ⟪u, x⟫_ℝ • u‖ := by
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
  have hxu : ⟪x, u⟫_ℝ = ⟪u, x⟫_ℝ := real_inner_comm u x
  have key : ‖x - (if 0 ≤ ⟪x, u⟫_ℝ then (1 : ℝ) else -1) • u‖ ^ 2 ≤ (Real.sqrt 2 * ‖x - ⟪u, x⟫_ℝ • u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2, hsq, hxu]
    split_ifs with h0
    · have h1 : ⟪u, x⟫_ℝ ≤ 1 := (abs_le.mp hc).2
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    · push Not at h0
      have h1 : -1 ≤ ⟪u, x⟫_ℝ := (abs_le.mp hc).1
      nlinarith [mul_nonneg (neg_nonneg.mpr h0.le) (by linarith : (0 : ℝ) ≤ ⟪u, x⟫_ℝ + 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

/-- removing the component along a unit vector does not increase the norm -/
theorem norm_sub_inner_smul_le (w z : E) (hz : ‖z‖ = 1) : ‖w - ⟪z, w⟫_ℝ • z‖ ≤ ‖w‖ := by
  have key : ‖w - ⟪z, w⟫_ℝ • z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq z, hz, real_inner_comm z w]
    nlinarith [sq_nonneg ⟪w, z⟫_ℝ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key

/-- ★ sine triangle inequality -/
theorem sin_triangle (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖x - ⟪z, x⟫_ℝ • z‖ ≤ ‖x - ⟪y, x⟫_ℝ • y‖ + ‖y - ⟪z, y⟫_ℝ • z‖ := by
  set w := x - ⟪y, x⟫_ℝ • y with hw
  have hid : x - ⟪z, x⟫_ℝ • z = (w - ⟪z, w⟫_ℝ • z) + ⟪y, x⟫_ℝ • (y - ⟪z, y⟫_ℝ • z) := by
    rw [hw, inner_sub_right, real_inner_smul_right]
    simp only [sub_smul, smul_sub, smul_smul]
    abel_nf
  have hyx : |⟪y, x⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm y x
    rw [hy, hx, mul_one] at h
    exact h
  rw [hid]
  calc ‖(w - ⟪z, w⟫_ℝ • z) + ⟪y, x⟫_ℝ • (y - ⟪z, y⟫_ℝ • z)‖
      ≤ ‖w - ⟪z, w⟫_ℝ • z‖ + ‖⟪y, x⟫_ℝ • (y - ⟪z, y⟫_ℝ • z)‖ := norm_add_le _ _
    _ ≤ ‖w‖ + 1 * ‖y - ⟪z, y⟫_ℝ • z‖ := by
        refine add_le_add (norm_sub_inner_smul_le w z hz) ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hyx (norm_nonneg _)
    _ = ‖w‖ + ‖y - ⟪z, y⟫_ℝ • z‖ := by ring

/-- ★ an eigenvector of S leaks out of the compression by at most ‖Q S P φ‖ / (λ - τ) -/
theorem eigvec_compl_bound [CompleteSpace E] (S P : E →L[ℝ] E) (hS : IsSelfAdjoint S) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P)
    (φ : E) (l τ : ℝ) (hφ : S φ = l • φ)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hl : τ < l) :
    ‖((1 : E →L[ℝ] E) - P) φ‖ ≤ ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L P) φ‖ / (l - τ) := by
  set Q : E →L[ℝ] E := (1 : E →L[ℝ] E) - P with hQ
  set y := Q φ with hy
  have hQQ : ∀ v, Q (Q v) = Q v := by
    intro v
    rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_sub, proj_idem P hPP]
    abel
  have hsplit : l • y = (Q ∘L S ∘L P) φ + (Q ∘L S ∘L Q) y := by
    have h1 : Q (S φ) = l • y := by rw [hφ, map_smul]
    have h2 : φ = P φ + Q φ := by
      rw [hQ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      abel
    rw [← h1]
    conv_lhs => rw [h2]
    simp only [ContinuousLinearMap.comp_apply, map_add]
    rw [hy, hQQ]
  have hinner : l * ‖y‖ ^ 2 = ⟪y, (Q ∘L S ∘L P) φ⟫_ℝ + ⟪y, (Q ∘L S ∘L Q) y⟫_ℝ := by
    rw [← inner_add_right, ← hsplit, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : ⟪y, (Q ∘L S ∘L P) φ⟫_ℝ ≤ ‖y‖ * ‖(Q ∘L S ∘L P) φ‖ := real_inner_le_norm _ _
  have h2 : ⟪y, (Q ∘L S ∘L Q) y⟫_ℝ ≤ τ * ‖y‖ ^ 2 := by
    calc ⟪y, (Q ∘L S ∘L Q) y⟫_ℝ ≤ ‖y‖ * ‖(Q ∘L S ∘L Q) y‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (τ * ‖y‖) := mul_le_mul_of_nonneg_left ((Q ∘L S ∘L Q).le_of_opNorm_le hτ y) (norm_nonneg _)
      _ = τ * ‖y‖ ^ 2 := by ring
  have hlt : 0 < l - τ := by linarith
  have h3 : (l - τ) * ‖y‖ ^ 2 ≤ ‖y‖ * ‖(Q ∘L S ∘L P) φ‖ := by nlinarith
  rw [le_div_iff₀ hlt]
  rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  · have h4 : ‖y‖ * ((l - τ) * ‖y‖) ≤ ‖y‖ * ‖(Q ∘L S ∘L P) φ‖ := by nlinarith
    have h5 := le_of_mul_le_mul_left h4 hpos
    linarith

/-- the compressed residual of an eigenvector -/
theorem compress_residual_eq [CompleteSpace E] (S P : E →L[ℝ] E) (hPP : P ∘L P = P) (φ : E) (l : ℝ) (hφ : S φ = l • φ) :
    (P ∘L S ∘L P) (P φ) - l • P φ = -((P ∘L S ∘L ((1 : E →L[ℝ] E) - P)) φ) := by
  have h1 : P (S φ) = l • P φ := by rw [hφ, map_smul]
  have h2 : φ = P φ + ((1 : E →L[ℝ] E) - P) φ := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    abel
  have h3 : P (S (P φ)) + P (S (((1 : E →L[ℝ] E) - P) φ)) = l • P φ := by
    rw [← h1, ← map_add, ← map_add, ← h2]
  simp only [ContinuousLinearMap.comp_apply, proj_idem P hPP]
  rw [← h3]
  abel

/-- ★ Gram lower bound of a near-orthonormal frame -/
theorem frame_gram_lower {k : ℕ} (w : Fin k → E) (ε : ℝ)
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (c : Fin k → ℝ) :
    (1 - ε) * ∑ a, c a ^ 2 ≤ ‖∑ a, c a • w a‖ ^ 2 := by
  have hexp0 : ‖∑ a, c a • w a‖ ^ 2 = ∑ a, ∑ b, c a * c b * ⟪w a, w b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (w a) (w b)]
    ring
  have hdiag : ∑ a, ∑ b, (if a = b then (1 : ℝ) else 0) * (c a * c b) = ∑ a, c a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [if_pos rfl, one_mul, sq]
  have hexp : ‖∑ a, c a • w a‖ ^ 2 =
      ∑ a, c a ^ 2 + ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b) := by
    rw [hexp0, ← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hcs : |∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b)| ≤ ε * ∑ a, c a ^ 2 := by
    have h1 : (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b)) ^ 2 ≤
        (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) * (∑ a, ∑ b, (c a * c b) ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcc : ∑ a, ∑ b, (c a * c b) ^ 2 = (∑ a, c a ^ 2) ^ 2 := by
      rw [sq (∑ a, c a ^ 2), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcc] at h1
    have h2 := Real.abs_le_sqrt h1
    have hD0 : (0 : ℝ) ≤ ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    rw [Real.sqrt_mul hD0, Real.sqrt_sq (Finset.sum_nonneg fun a _ => sq_nonneg (c a))] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun a _ => sq_nonneg (c a)))
  rw [hexp]
  have h3 := neg_abs_le (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b))
  linarith

/-- Pythagoras for an orthogonal projection -/
theorem norm_sq_eq_proj_add (U : Submodule ℝ E) [U.HasOrthogonalProjection] (v : E) :
    ‖v‖ ^ 2 = ‖U.starProjection v‖ ^ 2 + ‖v - U.starProjection v‖ ^ 2 := by
  have h0 : ⟪U.starProjection v, v - U.starProjection v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero v _ (Submodule.starProjection_apply_mem U v)
  have h := norm_add_sq_real (U.starProjection v) (v - U.starProjection v)
  rw [h0, mul_zero, add_zero, add_sub_cancel] at h
  exact h

/-- the projection is the best approximation -/
theorem norm_sub_proj_le (U : Submodule ℝ E) [U.HasOrthogonalProjection] (v w : E) (hw : w ∈ U) :
    ‖v - U.starProjection v‖ ≤ ‖v - w‖ := by
  have h0 : ⟪v - U.starProjection v, U.starProjection v - w⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero v _ (U.sub_mem (Submodule.starProjection_apply_mem U v) hw)
  have h := norm_add_sq_real (v - U.starProjection v) (U.starProjection v - w)
  rw [h0, mul_zero, add_zero, sub_add_sub_cancel] at h
  have key : ‖v - U.starProjection v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖U.starProjection v - w‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key

/-- ★ frame span close to U when each frame vector is -/
theorem frame_compl_bound (U : Submodule ℝ E) [U.HasOrthogonalProjection] {k : ℕ} (w : Fin k → E) {ε η : ℝ}
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (hε1 : ε < 1)
    (hη : Real.sqrt (∑ a, ‖w a - U.starProjection (w a)‖ ^ 2) ≤ η) (x : E)
    (hx : x ∈ Submodule.span ℝ (Set.range w)) :
    ‖x - U.starProjection x‖ ≤ η / Real.sqrt (1 - ε) * ‖x‖ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hpos : 0 < 1 - ε := by linarith
  have hs : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr hpos
  have hη0 : 0 ≤ η := (Real.sqrt_nonneg _).trans hη
  have hlin : (∑ a, c a • w a) - U.starProjection (∑ a, c a • w a) = ∑ a, c a • (w a - U.starProjection (w a)) := by
    rw [map_sum]
    simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
  have h1 : ‖(∑ a, c a • w a) - U.starProjection (∑ a, c a • w a)‖ ≤
      Real.sqrt (∑ a, c a ^ 2) * Real.sqrt (∑ a, ‖w a - U.starProjection (w a)‖ ^ 2) := by
    rw [hlin]
    refine (norm_sum_le _ _).trans ?_
    have e : ∀ a, ‖c a • (w a - U.starProjection (w a))‖ = |c a| * ‖w a - U.starProjection (w a)‖ := fun a => by
      rw [norm_smul, Real.norm_eq_abs]
    simp only [e]
    have h2 := sum_mul_le_sqrt_mul_sqrt' (fun a => |c a|) (fun a => ‖w a - U.starProjection (w a)‖)
    simp only [sq_abs] at h2
    exact h2
  have h3 : Real.sqrt (∑ a, c a ^ 2) ≤ ‖∑ a, c a • w a‖ / Real.sqrt (1 - ε) := by
    rw [le_div_iff₀ hs, ← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg (c a)),
      ← Real.sqrt_sq (norm_nonneg (∑ a, c a • w a))]
    refine Real.sqrt_le_sqrt ?_
    have := frame_gram_lower w ε hε c
    linarith
  calc ‖(∑ a, c a • w a) - U.starProjection (∑ a, c a • w a)‖
      ≤ Real.sqrt (∑ a, c a ^ 2) * Real.sqrt (∑ a, ‖w a - U.starProjection (w a)‖ ^ 2) := h1
    _ ≤ (‖∑ a, c a • w a‖ / Real.sqrt (1 - ε)) * η :=
        mul_le_mul h3 hη (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) hs.le)
    _ = η / Real.sqrt (1 - ε) * ‖∑ a, c a • w a‖ := by ring

theorem infDist_eq_norm_sub_proj (U : Submodule ℝ E) [U.HasOrthogonalProjection] (y : E) :
    Metric.infDist y (U : Set E) = ‖y - U.starProjection y‖ := by
  rw [← U.dist_starProjection_eq_infDist y, dist_eq_norm]

/-- ★ additivity of subspace gaps -/
theorem subspace_gap_trans (U V W : Submodule ℝ E) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    {a b : ℝ} (hab : ∀ y ∈ U, ‖y - V.starProjection y‖ ≤ a * ‖y‖)
    (hbc : ∀ z ∈ V, ‖z - W.starProjection z‖ ≤ b * ‖z‖) (hb : 0 ≤ b) (y : E) (hy : y ∈ U) :
    ‖y - W.starProjection y‖ ≤ (a + b) * ‖y‖ := by
  set z := V.starProjection y with hz
  have hzV : z ∈ V := Submodule.starProjection_apply_mem V y
  have h1 := norm_sub_proj_le W y (W.starProjection z) (Submodule.starProjection_apply_mem W z)
  have h2 : ‖y - W.starProjection z‖ ≤ ‖y - z‖ + ‖z - W.starProjection z‖ := by
    have e : y - W.starProjection z = (y - z) + (z - W.starProjection z) := by abel
    rw [e]
    exact norm_add_le _ _
  have h3 := hab y hy
  have h4 := hbc z hzV
  have h5 : ‖z‖ ≤ ‖y‖ := Submodule.norm_starProjection_apply_le V y
  have h6 : b * ‖z‖ ≤ b * ‖y‖ := mul_le_mul_of_nonneg_left h5 hb
  linarith

/-- ★ the subspace gap turns around between subspaces of equal finite dimension -/
theorem dist_proj_symm (U W : Submodule ℝ E) [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ U = Module.finrank ℝ W) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ x ∈ W, ‖x - U.starProjection x‖ ≤ θ * ‖x‖) (y : E) (hy : y ∈ U) :
    ‖y - W.starProjection y‖ ≤ θ * ‖y‖ := by
  by_cases hθ1 : 1 ≤ θ
  · have h1 := norm_sq_eq_proj_add W y
    have h2 : ‖y - W.starProjection y‖ ≤ ‖y‖ := by
      have key : ‖y - W.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖W.starProjection y‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key
    nlinarith [norm_nonneg y]
  push Not at hθ1
  have hμ : 0 < 1 - θ ^ 2 := by nlinarith
  -- the lower bound ‖P_U x‖² ≥ (1 - θ²) ‖x‖² on W
  have hK : ∀ x ∈ W, (1 - θ ^ 2) * ‖x‖ ^ 2 ≤ ‖U.starProjection x‖ ^ 2 := by
    intro x hx
    have h1 := norm_sq_eq_proj_add U x
    have h2 := h x hx
    have h3 : ‖x - U.starProjection x‖ ^ 2 ≤ (θ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  -- K : W → U is injective, hence onto
  let K : W →ₗ[ℝ] U := (U.orthogonalProjectionOnto : E →L[ℝ] U).toLinearMap.comp W.subtype
  have hKx : ∀ x : W, ((K x : U) : E) = U.starProjection (x : E) := fun x => rfl
  have hinj : Function.Injective K := by
    refine (injective_iff_map_eq_zero K).mpr fun x hx0 => ?_
    have h1 : U.starProjection (x : E) = 0 := by rw [← hKx, hx0]; rfl
    have h2 := hK (x : E) x.2
    rw [h1, norm_zero] at h2
    have h3 : ‖(x : E)‖ ^ 2 ≤ 0 := by nlinarith
    have h4 : ‖(x : E)‖ = 0 := by nlinarith [norm_nonneg (x : E)]
    exact Subtype.ext (by simpa using h4)
  have hsurj : Function.Surjective K := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hinj
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hPx : U.starProjection (x : E) = y := by
    rw [← hKx, hx]
  -- B = P_W P_U on W, symmetric, B ≥ (1 - θ²)
  let B : W →ₗ[ℝ] W := (W.orthogonalProjectionOnto : E →L[ℝ] W).toLinearMap.comp
    ((U.starProjection : E →L[ℝ] E).toLinearMap.comp W.subtype)
  have hBx : ∀ x' : W, ((B x' : W) : E) = W.starProjection (U.starProjection (x' : E)) := fun x' => rfl
  have hPUU : ∀ u v : E, ⟪U.starProjection u, v⟫_ℝ = ⟪U.starProjection u, U.starProjection v⟫_ℝ := by
    intro u v
    have hidem : U.starProjection (U.starProjection v) = U.starProjection v :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v)
    calc ⟪U.starProjection u, v⟫_ℝ = ⟪u, U.starProjection v⟫_ℝ := Submodule.inner_starProjection_left_eq_right U u v
      _ = ⟪u, U.starProjection (U.starProjection v)⟫_ℝ := by rw [hidem]
      _ = ⟪U.starProjection u, U.starProjection v⟫_ℝ :=
          (Submodule.inner_starProjection_left_eq_right U u (U.starProjection v)).symm
  have hquad : ∀ x' : W, ⟪B x', x'⟫_ℝ = ‖U.starProjection (x' : E)‖ ^ 2 := by
    intro x'
    rw [Submodule.coe_inner, hBx, Submodule.inner_starProjection_left_eq_right W,
      Submodule.starProjection_eq_self_iff.mpr x'.2, hPUU, real_inner_self_eq_norm_sq]
  have hBsym : B.IsSymmetric := by
    intro a b
    rw [Submodule.coe_inner, Submodule.coe_inner, hBx, hBx]
    rw [Submodule.inner_starProjection_left_eq_right W, Submodule.starProjection_eq_self_iff.mpr b.2,
      ← Submodule.inner_starProjection_left_eq_right W (a : E), Submodule.starProjection_eq_self_iff.mpr a.2,
      Submodule.inner_starProjection_left_eq_right U]
  -- ‖B x‖² ≥ (1 - θ²) ⟪B x, x⟫ by the eigen-expansion of B on W
  have hev : ∀ i, 1 - θ ^ 2 ≤ hBsym.eigenvalues rfl i := by
    intro i
    have h1 := hquad (hBsym.eigenvectorBasis rfl i)
    have h2 := hK _ (hBsym.eigenvectorBasis rfl i).2
    have hn1 := norm_eigenvectorBasis rfl hBsym i
    rw [Submodule.coe_norm] at hn1
    rw [hn1, one_pow, mul_one, ← h1, hBsym.apply_eigenvectorBasis, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eigenvectorBasis rfl hBsym i, one_pow, mul_one] at h2
    simpa using h2
  have hkey : (1 - θ ^ 2) * ⟪x, B x⟫_ℝ ≤ ‖B x‖ ^ 2 := by
    have hexp1 := inner_apply_eq_sum_eig rfl hBsym x
    have hexp2 := inner_sub_sub_eq_sum_eig rfl hBsym x 0 0
    simp only [zero_smul, sub_zero] at hexp2
    rw [real_inner_self_eq_norm_sq] at hexp2
    rw [hexp1, hexp2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hev i
    have h2 : 0 ≤ (1 - θ ^ 2) := hμ.le
    nlinarith [sq_nonneg ⟪hBsym.eigenvectorBasis rfl i, x⟫_ℝ,
      mul_nonneg (sub_nonneg.mpr h1) (le_trans h2 h1)]
  have hBxy : ‖B x‖ = ‖W.starProjection y‖ := by
    rw [Submodule.coe_norm, hBx, hPx]
  have hxBx : ⟪x, B x⟫_ℝ = ‖y‖ ^ 2 := by
    rw [real_inner_comm, hquad, hPx]
  rw [hBxy, hxBx] at hkey
  have h1 := norm_sq_eq_proj_add W y
  have key : ‖y - W.starProjection y‖ ^ 2 ≤ (θ * ‖y‖) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hθ (norm_nonneg _)) two_ne_zero).mp key

end Gen

section Fin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

/-- ★ sin θ against an index set (the components outside I) -/
theorem sin_theta_vec_set (x : E) (ρ : ℝ) (I : Finset (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i, i ∉ I → δ ≤ |hT.eigenvalues hn i - ρ|) :
    ∑ i ∈ Iᶜ, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 ≤ (‖T x - ρ • x‖ / δ) ^ 2 := by
  have hexp : ‖T x - ρ • x‖ ^ 2 = ∑ i, (hT.eigenvalues hn i - ρ) * (hT.eigenvalues hn i - ρ) *
      ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_sub_eq_sum_eig hn hT]
  rw [div_pow, le_div_iff₀ (by positivity), Finset.sum_mul, hexp]
  calc ∑ i ∈ Iᶜ, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 * δ ^ 2
      ≤ ∑ i ∈ Iᶜ, (hT.eigenvalues hn i - ρ) * (hT.eigenvalues hn i - ρ) * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := hgap i (Finset.mem_compl.mp hi)
        have h2 : δ ^ 2 ≤ (hT.eigenvalues hn i - ρ) * (hT.eigenvalues hn i - ρ) := by
          nlinarith [abs_nonneg (hT.eigenvalues hn i - ρ), sq_abs (hT.eigenvalues hn i - ρ)]
        nlinarith [sq_nonneg ⟪hT.eigenvectorBasis hn i, x⟫_ℝ]
    _ ≤ ∑ i, (hT.eigenvalues hn i - ρ) * (hT.eigenvalues hn i - ρ) * ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          mul_nonneg (mul_self_nonneg _) (sq_nonneg _)

end Fin

end G2S4a
