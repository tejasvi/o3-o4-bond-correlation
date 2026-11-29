/-
G2S1.W3C7b (W3e;: tools of (C7). For flip-symmetric L, R, ⟨L, T_Y R⟩ = ⟨L, T_X R⟩, so the
(C7) expression is ⟨L, T_XY R⟩⟨L, T R⟩ - ⟨L, T_X R⟩². In four-state coordinates, with A = αψ + p_A and C = γψ + p_C
(p ⊥ ψ, ψ the deep eigenvector), (A·M_XY C)(A·M C) - (A·M_X C)² ≥ α²γ²(μ⟨ψ, M_XY ψ⟩ - ⟨ψ, M_X ψ⟩²) - R (E4_pert).
-/
import G2S1.W3Ta

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem inner_TY_flip (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L R : Lp ℝ 2 (mu3 N)) (hL : flipL N L = L)
    (hR : flipL N R = R) : ⟪L, TY N J R⟫_ℝ = ⟪L, TX N J R⟫_ℝ := by
  rw [← flipL_inner L (TY N J R), flipL_TY hN hJ, hL, hR]

/-- a symmetric bilinear form split along ψ and its complement -/
theorem bil_split (K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hK : K.IsSymmetric)
    (ψ A C : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ‖ = 1) :
    ⟪A, K C⟫_ℝ = ⟪ψ, A⟫_ℝ * ⟪ψ, C⟫_ℝ * ⟪ψ, K ψ⟫_ℝ +
      ⟪ψ, A⟫_ℝ * ⟪G2Num.Eigen.perpPart ψ (K ψ), G2Num.Eigen.perpPart ψ C⟫_ℝ +
      ⟪ψ, C⟫_ℝ * ⟪G2Num.Eigen.perpPart ψ (K ψ), G2Num.Eigen.perpPart ψ A⟫_ℝ +
      ⟪G2Num.Eigen.perpPart ψ A, K (G2Num.Eigen.perpPart ψ C)⟫_ℝ := by
  have h1 : ⟪ψ, ψ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ, one_pow]
  have s1 : ⟪K ψ, C⟫_ℝ = ⟪ψ, K C⟫_ℝ := hK ψ C
  have s2 : ⟪K ψ, A⟫_ℝ = ⟪A, K ψ⟫_ℝ := real_inner_comm _ _
  have s3 : ⟪K ψ, ψ⟫_ℝ = ⟪ψ, K ψ⟫_ℝ := real_inner_comm _ _
  simp only [G2Num.Eigen.perpPart, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, s1, s2, s3, h1]
  ring

theorem E4_arith {bT bX bXY α γ w x μ tT tX tXY a wb xb μb e1 e2 e3 : ℝ}
    (hT : bT = α * γ * μ + tT) (hX : bX = α * γ * x + tX) (hXY : bXY = α * γ * w + tXY)
    (h1 : |tT| ≤ e1) (h2 : |tX| ≤ e2) (h3 : |tXY| ≤ e3) (ha : |α| ≤ a) (hc : |γ| ≤ a) (hw : |w| ≤ wb)
    (hx : |x| ≤ xb) (hμ : |μ| ≤ μb) :
    α ^ 2 * γ ^ 2 * (μ * w - x ^ 2) - (a ^ 2 * wb * e1 + e3 * (a ^ 2 * μb + e1) + 2 * a ^ 2 * xb * e2 + e2 ^ 2) ≤
      bXY * bT - bX ^ 2 := by
  subst hT hX hXY
  have a0 : 0 ≤ a := (abs_nonneg _).trans ha
  have hag : |α * γ| ≤ a ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ha hc (abs_nonneg _) a0
  have q1 : |α * γ * w * tT| ≤ a ^ 2 * wb * e1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hag hw (abs_nonneg _) (sq_nonneg a)) h1 (abs_nonneg _)
      (mul_nonneg (sq_nonneg a) ((abs_nonneg _).trans hw))
  have q2' : |α * γ * μ + tT| ≤ a ^ 2 * μb + e1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul]; exact mul_le_mul hag hμ (abs_nonneg _) (sq_nonneg a)
  have q2 : |tXY * (α * γ * μ + tT)| ≤ e3 * (a ^ 2 * μb + e1) := by
    rw [abs_mul]; exact mul_le_mul h3 q2' (abs_nonneg _) ((abs_nonneg _).trans h3)
  have q3 : |2 * (α * γ * x) * tX| ≤ 2 * a ^ 2 * xb * e2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := mul_le_mul (mul_le_mul hag hx (abs_nonneg _) (sq_nonneg a)) h2 (abs_nonneg _)
      (mul_nonneg (sq_nonneg a) ((abs_nonneg _).trans hx))
    linarith
  have q4 : tX ^ 2 ≤ e2 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have key : (α * γ * w + tXY) * (α * γ * μ + tT) - (α * γ * x + tX) ^ 2 - α ^ 2 * γ ^ 2 * (μ * w - x ^ 2) =
      α * γ * w * tT + tXY * (α * γ * μ + tT) - 2 * (α * γ * x) * tX - tX ^ 2 := by ring
  linarith [(abs_le.mp q1).1, (abs_le.mp q2).1, (abs_le.mp q3).2]

theorem abs3_le {a0 c0 x1 x2 x3 a kd Kd : ℝ} (ha : |a0| ≤ a) (hc : |c0| ≤ a) (h1 : |x1| ≤ kd) (h2 : |x2| ≤ kd)
    (h3 : |x3| ≤ Kd) : |a0 * x1 + c0 * x2 + x3| ≤ 2 * a * kd + Kd := by
  have a0' : 0 ≤ a := (abs_nonneg _).trans ha
  have t1 : |a0 * x1| ≤ a * kd := by rw [abs_mul]; exact mul_le_mul ha h1 (abs_nonneg _) a0'
  have t2 : |c0 * x2| ≤ a * kd := by rw [abs_mul]; exact mul_le_mul hc h2 (abs_nonneg _) a0'
  have s1 := abs_add_le (a0 * x1 + c0 * x2) x3
  have s2 := abs_add_le (a0 * x1) (c0 * x2)
  linarith

/-- the four-state part of (C7) near the deep eigenvector ψ of M -/
theorem E4_pert (M MX MXY : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hM : M.IsSymmetric)
    (hX : MX.IsSymmetric) (hXY : MXY.IsSymmetric) (ψ : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ‖ = 1) (μ : ℝ)
    (hMψ : M ψ = μ • ψ) (μ' kx KX kxy KXY a d μb xb wb : ℝ)
    (hμ' : ∀ w, ‖G2Num.Eigen.perpPart ψ (M w)‖ ≤ μ' * ‖w‖) (hkx : ‖G2Num.Eigen.perpPart ψ (MX ψ)‖ ≤ kx)
    (hKX : ∀ w, ‖MX w‖ ≤ KX * ‖w‖) (hkxy : ‖G2Num.Eigen.perpPart ψ (MXY ψ)‖ ≤ kxy)
    (hKXY : ∀ w, ‖MXY w‖ ≤ KXY * ‖w‖) (hμb : |μ| ≤ μb) (hxb : |⟪ψ, MX ψ⟫_ℝ| ≤ xb) (hwb : |⟪ψ, MXY ψ⟫_ℝ| ≤ wb)
    (A C : EuclideanSpace ℝ (Fin 4)) (ha : |⟪ψ, A⟫_ℝ| ≤ a) (hc : |⟪ψ, C⟫_ℝ| ≤ a)
    (hdA : ‖G2Num.Eigen.perpPart ψ A‖ ≤ d) (hdC : ‖G2Num.Eigen.perpPart ψ C‖ ≤ d) :
    ⟪ψ, A⟫_ℝ ^ 2 * ⟪ψ, C⟫_ℝ ^ 2 * (μ * ⟪ψ, MXY ψ⟫_ℝ - ⟪ψ, MX ψ⟫_ℝ ^ 2) -
      (a ^ 2 * wb * (μ' * d ^ 2) + (2 * a * kxy * d + KXY * d ^ 2) * (a ^ 2 * μb + μ' * d ^ 2) +
        2 * a ^ 2 * xb * (2 * a * kx * d + KX * d ^ 2) + (2 * a * kx * d + KX * d ^ 2) ^ 2) ≤
      ⟪A, MXY C⟫_ℝ * ⟪A, M C⟫_ℝ - ⟪A, MX C⟫_ℝ ^ 2 := by
  have d0 : 0 ≤ d := (norm_nonneg _).trans hdA
  have h1 : ⟪ψ, ψ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ, one_pow]
  have hpA : ⟪ψ, G2Num.Eigen.perpPart ψ A⟫_ℝ = 0 := by
    rw [G2Num.Eigen.perpPart, inner_sub_right, real_inner_smul_right, h1, mul_one, sub_self]
  have pos : ∀ (K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (Kb : ℝ),
      (∀ w, ‖K w‖ ≤ Kb * ‖w‖) → 0 ≤ Kb := fun K Kb hK => by
    have := hK ψ; rw [hψ, mul_one] at this; exact (norm_nonneg _).trans this
  -- the corrections of one form
  have corr : ∀ (K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (k Kb : ℝ),
      ‖G2Num.Eigen.perpPart ψ (K ψ)‖ ≤ k → (∀ w, ‖K w‖ ≤ Kb * ‖w‖) →
      |⟪ψ, A⟫_ℝ * ⟪G2Num.Eigen.perpPart ψ (K ψ), G2Num.Eigen.perpPart ψ C⟫_ℝ +
        ⟪ψ, C⟫_ℝ * ⟪G2Num.Eigen.perpPart ψ (K ψ), G2Num.Eigen.perpPart ψ A⟫_ℝ +
        ⟪G2Num.Eigen.perpPart ψ A, K (G2Num.Eigen.perpPart ψ C)⟫_ℝ| ≤ 2 * a * (k * d) + Kb * d ^ 2 := by
    intro K k Kb hk hKb
    have k0 : 0 ≤ k := (norm_nonneg _).trans hk
    refine abs3_le ha hc ((abs_real_inner_le_norm _ _).trans (mul_le_mul hk hdC (norm_nonneg _) k0))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hk hdA (norm_nonneg _) k0)) ?_
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hdA ((hKb _).trans
      (mul_le_mul_of_nonneg_left hdC (pos K Kb hKb))) (norm_nonneg _) d0).trans (le_of_eq ?_))
    ring
  -- the three forms
  have eT := bil_split M hM ψ A C hψ
  have eX := bil_split MX hX ψ A C hψ
  have eXY := bil_split MXY hXY ψ A C hψ
  have hpM : G2Num.Eigen.perpPart ψ (M ψ) = 0 := by rw [hMψ, pp_smul, pp_self _ hψ, smul_zero]
  rw [hpM, inner_zero_left, inner_zero_left, mul_zero, mul_zero, add_zero, add_zero, hMψ, real_inner_smul_right,
    h1, mul_one] at eT
  have tT : |⟪G2Num.Eigen.perpPart ψ A, M (G2Num.Eigen.perpPart ψ C)⟫_ℝ| ≤ μ' * d ^ 2 := by
    have e := inner_pp ψ (G2Num.Eigen.perpPart ψ A) (M (G2Num.Eigen.perpPart ψ C)) hψ
    rw [hpA, zero_mul, zero_add, pp_of_orth ψ _ hpA] at e
    rw [e]
    have μ0 : 0 ≤ μ' := by have := hμ' ψ; rw [hψ, mul_one] at this; exact (norm_nonneg _).trans this
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hdA ((hμ' _).trans
      (mul_le_mul_of_nonneg_left hdC μ0)) (norm_nonneg _) d0).trans (le_of_eq ?_))
    ring
  have key := E4_arith eT (eX.trans (by ring)) (eXY.trans (by ring)) tT (corr MX kx KX hkx hKX)
    (corr MXY kxy KXY hkxy hKXY) ha hc hwb hxb hμb
  have e2 : 2 * a * (kx * d) + KX * d ^ 2 = 2 * a * kx * d + KX * d ^ 2 := by ring
  have e3 : 2 * a * (kxy * d) + KXY * d ^ 2 = 2 * a * kxy * d + KXY * d ^ 2 := by ring
  rw [e2, e3] at key
  exact key

end G2S1W
