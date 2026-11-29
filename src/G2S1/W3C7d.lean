/-
G2S1.W3C7d (W3e;: the deep four-state same-column value, exact algebra. The quadratic forms
q of T_4, T_{X,4}, T_{XY,4} at (1, β, γ, β) (quad_v4; qT_eq, qX_eq, qXY_eq, in the moments k_0 = m_0, k_1 = m_1, m_2, m_3 and
A, B, A', B'), and D4_alg: q(T)q(T_XY) - q(T_X)² = 2√N m_0⁵ m_1 (m_0 m_2 - m_1²)² γ + (terms ≥ 0)
- (2c_X Q_X + L_X² + 2L_X Q_X + Q_X²); the single-column terms and the first-order β terms cancel exactly (D4_cancel).
-/
import G2S1.W3C7c

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- the quadratic form of a matrix s_i W_ij s_j at (1, β, γ, β) -/
theorem quad_v4 (M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (W : Matrix (Fin 4) (Fin 4) ℝ)
    (s : Fin 4 → ℝ) (s0 s1 : ℝ) (hM : ∀ u i, M u i = ∑ j, s i * W i j * s j * u j) (hW : ∀ i j, W i j = W j i)
    (hs0 : s 0 = s0) (hs1 : s 1 = s1) (hs2 : s 2 = s1) (hs3 : s 3 = s1) (β γ : ℝ) :
    ⟪v4 1 β γ β, M (v4 1 β γ β)⟫_ℝ = s0 ^ 2 * W 0 0 + 2 * (s0 * s1) * (β * (W 0 1 + W 0 3) + γ * W 0 2) +
      s1 ^ 2 * (β ^ 2 * (W 1 1 + W 3 3 + 2 * W 1 3) + γ ^ 2 * W 2 2 + 2 * β * γ * (W 1 2 + W 2 3)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [hM, Fin.sum_univ_four, v4_0, v4_1, v4_2, v4_3, RCLike.inner_apply, conj_trivial, hs0, hs1, hs2, hs3]
  rw [hW 1 0, hW 2 0, hW 3 0, hW 2 1, hW 3 1, hW 3 2]
  ring

theorem kap_sqrt {m0 m1 : ℝ} (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) :
    Real.sqrt (m0 ^ 3) ^ 2 = m0 ^ 3 ∧ Real.sqrt (m0 ^ 3) * Real.sqrt (m1 ^ 2 * m0) = m0 ^ 2 * m1 ∧
      Real.sqrt (m1 ^ 2 * m0) ^ 2 = m1 ^ 2 * m0 := by
  refine ⟨Real.sq_sqrt (by positivity), ?_, Real.sq_sqrt (by positivity)⟩
  rw [← Real.sqrt_mul (by positivity), show m0 ^ 3 * (m1 ^ 2 * m0) = (m0 ^ 2 * m1) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

theorem mom01_pos (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 < momJ N 0 J ∧ 0 < momJ N 1 J := by
  rw [momJ_zero_eq hN, momJ_one_eq hN]
  exact ⟨kConc_pos hN 0 hJ, kConc_pos hN 1 hJ⟩

theorem qT_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (β γ : ℝ) :
    ⟪v4 1 β γ β, Mw N J (v4 1 β γ β)⟫_ℝ = momJ N 0 J ^ 3 * momJ N 0 J ^ 2 +
      2 * (momJ N 0 J ^ 2 * momJ N 1 J) * (β * (Real.sqrt N * momJ N 0 J * momJ N 1 J +
        Real.sqrt N * momJ N 0 J * momJ N 1 J) + γ * (Real.sqrt N * momJ N 1 J ^ 2)) +
      momJ N 1 J ^ 2 * momJ N 0 J * (β ^ 2 * (N * momJ N 0 J * momJ N 2 J + N * momJ N 0 J * momJ N 2 J +
        2 * (N * momJ N 1 J ^ 2)) + γ ^ 2 * (N * (N * AJ N J ^ 2 + 2 * AJ N J * BJ N J + BJ N J ^ 2)) +
        2 * β * γ * (N * momJ N 1 J * momJ N 2 J + N * momJ N 1 J * momJ N 2 J)) := by
  obtain ⟨h0, h1⟩ := mom01_pos hN hJ
  obtain ⟨k1, k2, k3⟩ := kap_sqrt h0.le h1.le
  rw [quad_v4 (Mw N J) (V4 N J) (fun i => Real.sqrt (kap N J i))
    (Real.sqrt (momJ N 0 J ^ 3)) (Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J))
    (fun u i => by rw [Mw_apply]; exact Finset.sum_congr rfl fun j _ => by rw [T4_entry hN hJ])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) rfl rfl rfl rfl β γ, k1, k2, k3]
  rfl

theorem qX_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (β γ : ℝ) :
    ⟪v4 1 β γ β, MXw N J (v4 1 β γ β)⟫_ℝ = momJ N 0 J ^ 3 * (momJ N 0 J * momJ N 1 J) +
      2 * (momJ N 0 J ^ 2 * momJ N 1 J) * (β * (Real.sqrt N * momJ N 0 J * momJ N 2 J +
        Real.sqrt N * momJ N 1 J ^ 2) + γ * (Real.sqrt N * momJ N 1 J * momJ N 2 J)) +
      momJ N 1 J ^ 2 * momJ N 0 J * (β ^ 2 * (N * momJ N 0 J * momJ N 3 J + N * momJ N 1 J * momJ N 2 J +
        2 * (N * momJ N 1 J * momJ N 2 J)) +
        γ ^ 2 * (N * (N * AJ N J * ApJ N J + ApJ N J * BJ N J + AJ N J * BpJ N J + BJ N J * BpJ N J)) +
        2 * β * γ * (N * momJ N 1 J * momJ N 3 J + N * momJ N 2 J ^ 2)) := by
  obtain ⟨h0, h1⟩ := mom01_pos hN hJ
  obtain ⟨k1, k2, k3⟩ := kap_sqrt h0.le h1.le
  rw [quad_v4 (MXw N J) (XV4 N J) (fun i => Real.sqrt (kap N J i))
    (Real.sqrt (momJ N 0 J ^ 3)) (Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J))
    (fun u i => by rw [MXw_apply]; exact Finset.sum_congr rfl fun j _ => by rw [TX4_entry hN hJ])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) rfl rfl rfl rfl β γ, k1, k2, k3]
  rfl

theorem qXY_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (β γ : ℝ) :
    ⟪v4 1 β γ β, MXYw N J (v4 1 β γ β)⟫_ℝ = momJ N 0 J ^ 3 * momJ N 1 J ^ 2 +
      2 * (momJ N 0 J ^ 2 * momJ N 1 J) * (β * (Real.sqrt N * momJ N 2 J * momJ N 1 J +
        Real.sqrt N * momJ N 2 J * momJ N 1 J) + γ * (Real.sqrt N * momJ N 2 J ^ 2)) +
      momJ N 1 J ^ 2 * momJ N 0 J * (β ^ 2 * (N * momJ N 3 J * momJ N 1 J + N * momJ N 3 J * momJ N 1 J +
        2 * (N * momJ N 2 J ^ 2)) + γ ^ 2 * (N * (N * ApJ N J ^ 2 + 2 * ApJ N J * BpJ N J + BpJ N J ^ 2)) +
        2 * β * γ * (N * momJ N 3 J * momJ N 2 J + N * momJ N 2 J * momJ N 3 J)) := by
  obtain ⟨h0, h1⟩ := mom01_pos hN hJ
  obtain ⟨k1, k2, k3⟩ := kap_sqrt h0.le h1.le
  rw [quad_v4 (MXYw N J) (XYV4 N J) (fun i => Real.sqrt (kap N J i))
    (Real.sqrt (momJ N 0 J ^ 3)) (Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J))
    (fun u i => by rw [MXYw_apply]; exact Finset.sum_congr rfl fun j _ => by rw [TXY4_entry hN hJ])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) rfl rfl rfl rfl β γ, k1, k2, k3]
  rfl

/-- the cancellations of the same-column value: zeroth order and the first-order β terms -/
theorem D4_cancel (m0 m1 m2 sN β γ : ℝ) :
    m0 ^ 3 * m0 ^ 2 * (m0 ^ 3 * m1 ^ 2) = (m0 ^ 3 * (m0 * m1)) ^ 2 ∧
    m0 ^ 3 * m0 ^ 2 * (2 * (m0 ^ 2 * m1) * (β * (sN * m2 * m1 + sN * m2 * m1) + γ * (sN * m2 ^ 2))) +
      2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m1 + sN * m0 * m1) + γ * (sN * m1 ^ 2)) * (m0 ^ 3 * m1 ^ 2) -
      2 * (m0 ^ 3 * (m0 * m1)) * (2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m2 + sN * m1 ^ 2) + γ * (sN * m1 * m2))) =
      2 * sN * m0 ^ 5 * m1 * (m0 * m2 - m1 ^ 2) ^ 2 * γ :=
  ⟨by ring, by ring⟩

theorem D4_alg {c0V LV QV c0X LX QX c0XY LXY QXY Mn : ℝ} (h0 : c0V * c0XY = c0X ^ 2)
    (h1 : c0V * LXY + LV * c0XY - 2 * c0X * LX = Mn) (p1 : 0 ≤ c0V) (p2 : 0 ≤ LV) (p3 : 0 ≤ QV) (p4 : 0 ≤ c0XY)
    (p5 : 0 ≤ LXY) (p6 : 0 ≤ QXY) :
    Mn - (2 * c0X * QX + LX ^ 2 + 2 * LX * QX + QX ^ 2) ≤
      (c0V + LV + QV) * (c0XY + LXY + QXY) - (c0X + LX + QX) ^ 2 := by
  have e : (c0V + LV + QV) * (c0XY + LXY + QXY) - (c0X + LX + QX) ^ 2 =
      (c0V * c0XY - c0X ^ 2) + (c0V * LXY + LV * c0XY - 2 * c0X * LX) +
        (c0V * QXY + QV * c0XY + LV * LXY + LV * QXY + QV * LXY + QV * QXY) -
        (2 * c0X * QX + LX ^ 2 + 2 * LX * QX + QX ^ 2) := by ring
  rw [e, h1, h0, sub_self, zero_add]
  have : 0 ≤ c0V * QXY + QV * c0XY + LV * LXY + LV * QXY + QV * LXY + QV * QXY :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg p1 p6) (mul_nonneg p3 p4))
      (mul_nonneg p2 p5)) (mul_nonneg p2 p6)) (mul_nonneg p3 p5)) (mul_nonneg p3 p6)
  linarith

end G2S1W
