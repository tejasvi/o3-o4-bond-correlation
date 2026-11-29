/-
G2S1.W3C7e (W3e;: the deep four-state same-column value D4 = μ_1⟨ψ_1, M_XY ψ_1⟩
- ⟨ψ_1, M_X ψ_1⟩² = n⁴(q(T)q(T_XY) - q(T_X)²) (D4_val), and D4 ≥ 0.00195 J⁴ at N = 4 and ≥ 0.0082 J⁴ at N = 3
(D4_N4, D4_N3; the paper's J⁴/512 and 2J⁴/243 are 0.001953 J⁴ and 0.008230 J⁴). The moments with m_3 and A, B, A', B'
(all ≥ 0) from the series and enclosures (mom4x, mom3x); no B4 box is used.
-/
import G2S1.W3C7d

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

/-- the quadratic forms at (1, β, γ, β) in the moments (qT_eq, qX_eq, qXY_eq) -/
def qTf (m0 m1 m2 A B sN nN β γ : ℝ) : ℝ := m0 ^ 3 * m0 ^ 2 +
  2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m1 + sN * m0 * m1) + γ * (sN * m1 ^ 2)) +
  m1 ^ 2 * m0 * (β ^ 2 * (nN * m0 * m2 + nN * m0 * m2 + 2 * (nN * m1 ^ 2)) + γ ^ 2 * (nN * (nN * A ^ 2 + 2 * A * B + B ^ 2)) +
    2 * β * γ * (nN * m1 * m2 + nN * m1 * m2))

def qXf (m0 m1 m2 m3 A B A' B' sN nN β γ : ℝ) : ℝ := m0 ^ 3 * (m0 * m1) +
  2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m2 + sN * m1 ^ 2) + γ * (sN * m1 * m2)) +
  m1 ^ 2 * m0 * (β ^ 2 * (nN * m0 * m3 + nN * m1 * m2 + 2 * (nN * m1 * m2)) +
    γ ^ 2 * (nN * (nN * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (nN * m1 * m3 + nN * m2 ^ 2))

def qXYf (m0 m1 m2 m3 A' B' sN nN β γ : ℝ) : ℝ := m0 ^ 3 * m1 ^ 2 +
  2 * (m0 ^ 2 * m1) * (β * (sN * m2 * m1 + sN * m2 * m1) + γ * (sN * m2 ^ 2)) +
  m1 ^ 2 * m0 * (β ^ 2 * (nN * m3 * m1 + nN * m3 * m1 + 2 * (nN * m2 ^ 2)) +
    γ ^ 2 * (nN * (nN * A' ^ 2 + 2 * A' * B' + B' ^ 2)) + 2 * β * γ * (nN * m3 * m2 + nN * m2 * m3))

/-- D4 = μ⟨ψ, M_XY ψ⟩ - ⟨ψ, M_X ψ⟩² = n⁴(q(T)q(T_XY) - q(T_X)²) for the unit eigenvector ψ = n(1, β, γ, β) -/
theorem D4_val (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ψ0 : EuclideanSpace ℝ (Fin 4)) (n β γ μ : ℝ)
    (hψ : ψ0 = n • v4 1 β γ β) (hu : ‖ψ0‖ = 1) (heig : Mw N J ψ0 = μ • ψ0) :
    μ * ⟪ψ0, MXYw N J ψ0⟫_ℝ - ⟪ψ0, MXw N J ψ0⟫_ℝ ^ 2 =
      (n ^ 2) ^ 2 * (qTf (momJ N 0 J) (momJ N 1 J) (momJ N 2 J) (AJ N J) (BJ N J) (Real.sqrt N) N β γ *
        qXYf (momJ N 0 J) (momJ N 1 J) (momJ N 2 J) (momJ N 3 J) (ApJ N J) (BpJ N J) (Real.sqrt N) N β γ -
        qXf (momJ N 0 J) (momJ N 1 J) (momJ N 2 J) (momJ N 3 J) (AJ N J) (BJ N J) (ApJ N J) (BpJ N J) (Real.sqrt N) N
          β γ ^ 2) := by
  have hμ : μ = ⟪ψ0, Mw N J ψ0⟫_ℝ := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  have e : ∀ K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4),
      ⟪ψ0, K ψ0⟫_ℝ = n ^ 2 * ⟪v4 1 β γ β, K (v4 1 β γ β)⟫_ℝ := fun K => by
    rw [hψ, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hμ, e, e, e, qT_eq hN hJ, qX_eq hN hJ, qXY_eq hN hJ]
  simp only [qTf, qXf, qXYf]
  ring

/-- n² ≥ 1 - (2β² + γ²) for ψ = n(1, β, γ, β) of norm 1 -/
theorem nsq_ge (ψ0 : EuclideanSpace ℝ (Fin 4)) (n β γ : ℝ) (hψ : ψ0 = n • v4 1 β γ β) (hu : ‖ψ0‖ = 1) :
    1 - (2 * β ^ 2 + γ ^ 2) ≤ n ^ 2 := by
  have h : n ^ 2 * (1 + 2 * β ^ 2 + γ ^ 2) = 1 := by
    have h2 : ‖ψ0‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [hψ, norm_smul, mul_pow, norm_v4_sq, Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hx : 0 ≤ 2 * β ^ 2 + γ ^ 2 := by positivity
  have hnx : 0 ≤ n ^ 2 * (2 * β ^ 2 + γ ^ 2) := mul_nonneg (sq_nonneg n) hx
  have hn1 : n ^ 2 ≤ 1 := by linarith
  have := mul_le_of_le_one_left hx hn1
  linarith

theorem mom4x {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ momJ 4 0 J ∧ momJ 4 0 J ≤ 10001 / 10000 ∧ J / 4 ≤ momJ 4 1 J ∧ momJ 4 1 J ≤ 2501 / 10000 * J ∧
    1 / 4 ≤ momJ 4 2 J ∧ momJ 4 2 J ≤ 2501 / 10000 ∧ 0 ≤ momJ 4 3 J ∧ momJ 4 3 J ≤ 1251 / 10000 * J ∧
    0 ≤ AJ 4 J ∧ AJ 4 J ≤ 2501 / 10000 ∧ 0 ≤ BJ 4 J ∧ BJ 4 J ≤ 1 / 10000 ∧
    0 ≤ ApJ 4 J ∧ ApJ 4 J ≤ J / 20 ∧ 0 ≤ BpJ 4 J ∧ BpJ 4 J ≤ J / 10 := by
  obtain ⟨e0, e1, e2⟩ := momJ4_ser hJ hJ1
  have e3 := momJ43_ser hJ hJ1
  obtain ⟨a0, a1⟩ := G2Num.WeakN4.K0r_encl hJ.le hJ1
  obtain ⟨b0, b1⟩ := G2Num.WeakN4.K1rr_encl hJ.le hJ1
  obtain ⟨c0, c1⟩ := G2Num.WeakN4.M2r_encl hJ.le hJ1
  obtain ⟨d0, d1⟩ := G2Num.WeakN4.M3r_encl hJ.le hJ1
  push_cast at a0 a1 b0 b1 c0 c1 d0 d1
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 ≤ J ^ 2 := sq_nonneg J
  have hK1r : K1r 4 J = 1 / 4 + J ^ 2 * K1rr 4 J := G2Num.K1r_rem (N := 4) (by norm_num) (by nlinarith)
  have t0 := mul_le_mul hJ2 (show K0r 4 J ≤ 1 / 7 by linarith) (by linarith) (by norm_num)
  have t1 := mul_le_mul hJ2 (show K1rr 4 J ≤ 1 / 40 by linarith) (by linarith) (by norm_num)
  have t2 := mul_le_mul hJ2 (show M2r 4 J ≤ 1 / 15 by linarith) (by linarith) (by norm_num)
  have u0 : 0 ≤ J ^ 2 * K0r 4 J := mul_nonneg hJ2p (by linarith)
  have u1 : 0 ≤ J ^ 2 * K1rr 4 J := mul_nonneg hJ2p (by linarith)
  have u2 : 0 ≤ J ^ 2 * M2r 4 J := mul_nonneg hJ2p (by linarith)
  have hB : 0 ≤ J ^ 2 * (4 * M2r 4 J - K0r 4 J) := mul_nonneg hJ2p (by linarith)
  have hB' : J ^ 2 * (4 * M2r 4 J - K0r 4 J) ≤ 1 / 10000 * (1 / 7) :=
    mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have m1d : J * (K1r 4 J - M3r 4 J) = J * (1 / 4 + J ^ 2 * K1rr 4 J - M3r 4 J) := by rw [hK1r]
  have pA' : 0 ≤ 1 / 4 + J ^ 2 * K1rr 4 J - M3r 4 J := by linarith
  have qA' := mul_le_mul_of_nonneg_left (show 1 / 4 + J ^ 2 * K1rr 4 J - M3r 4 J ≤ 3 / 20 by linarith) hJ.le
  have pB' : 0 ≤ 4 * M3r 4 J - (1 / 4 + J ^ 2 * K1rr 4 J) := by linarith
  have qB' := mul_le_mul_of_nonneg_left (show 4 * M3r 4 J - (1 / 4 + J ^ 2 * K1rr 4 J) ≤ 3 / 10 by linarith) hJ.le
  have qm1 := mul_le_mul_of_nonneg_left (show 1 / 4 + J ^ 2 * K1rr 4 J ≤ 2501 / 10000 by linarith) hJ.le
  have qm1' := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 4 ≤ 1 / 4 + J ^ 2 * K1rr 4 J by linarith) hJ.le
  have qm3 := mul_le_mul_of_nonneg_left (show M3r 4 J ≤ 1251 / 10000 by linarith) hJ.le
  simp only [AJ, BJ, ApJ, BpJ]
  rw [h3, h4]
  rw [e0, e1, e2, e3, hK1r]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, mul_nonneg hJ.le (by linarith),
    by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (4 * (1 / 4 + J ^ 2 * M2r 4 J) - (1 + J ^ 2 * K0r 4 J)) / 3 = J ^ 2 * (4 * M2r 4 J - K0r 4 J) / 3 := by ring
    rw [e]; linarith
  · have e : (4 * (1 / 4 + J ^ 2 * M2r 4 J) - (1 + J ^ 2 * K0r 4 J)) / 3 = J ^ 2 * (4 * M2r 4 J - K0r 4 J) / 3 := by ring
    rw [e]; linarith
  · have e : (J * (1 / 4 + J ^ 2 * K1rr 4 J) - J * M3r 4 J) / 3 = J * (1 / 4 + J ^ 2 * K1rr 4 J - M3r 4 J) / 3 := by ring
    rw [e]; exact div_nonneg (mul_nonneg hJ.le pA') (by norm_num)
  · have e : (J * (1 / 4 + J ^ 2 * K1rr 4 J) - J * M3r 4 J) / 3 = J * (1 / 4 + J ^ 2 * K1rr 4 J - M3r 4 J) / 3 := by ring
    rw [e]; linarith
  · have e : (4 * (J * M3r 4 J) - J * (1 / 4 + J ^ 2 * K1rr 4 J)) / 3 =
        J * (4 * M3r 4 J - (1 / 4 + J ^ 2 * K1rr 4 J)) / 3 := by ring
    rw [e]; exact div_nonneg (mul_nonneg hJ.le pB') (by norm_num)
  · have e : (4 * (J * M3r 4 J) - J * (1 / 4 + J ^ 2 * K1rr 4 J)) / 3 =
        J * (4 * M3r 4 J - (1 / 4 + J ^ 2 * K1rr 4 J)) / 3 := by ring
    rw [e]; linarith

theorem mom3x {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ momJ 3 0 J ∧ momJ 3 0 J ≤ 10001 / 10000 ∧ J / 3 ≤ momJ 3 1 J ∧ momJ 3 1 J ≤ 3334 / 10000 * J ∧
    1 / 3 ≤ momJ 3 2 J ∧ momJ 3 2 J ≤ 3334 / 10000 ∧ 0 ≤ momJ 3 3 J ∧ momJ 3 3 J ≤ 2001 / 10000 * J ∧
    0 ≤ AJ 3 J ∧ AJ 3 J ≤ 3334 / 10000 ∧ 0 ≤ BJ 3 J ∧ BJ 3 J ≤ 1 / 10000 ∧
    0 ≤ ApJ 3 J ∧ ApJ 3 J ≤ J / 14 ∧ 0 ≤ BpJ 3 J ∧ BpJ 3 J ≤ J / 7 := by
  obtain ⟨e0, e1, e2⟩ := momJ3_ser hJ hJ1
  have e3 := momJ33_ser hJ hJ1
  obtain ⟨a0, a1⟩ := G2Num.WeakN3.K0r_encl hJ.le hJ1
  obtain ⟨b0, b1⟩ := G2Num.WeakN3.K1rr_encl hJ.le hJ1
  obtain ⟨c0, c1⟩ := G2Num.WeakN3.M2r_encl hJ.le hJ1
  obtain ⟨d0, d1⟩ := G2Num.WeakN3.M3r_encl hJ.le hJ1
  push_cast at a0 a1 b0 b1 c0 c1 d0 d1
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 ≤ J ^ 2 := sq_nonneg J
  have hK1r : K1r 3 J = 1 / 3 + J ^ 2 * K1rr 3 J := G2Num.K1r_rem (N := 3) (by norm_num) (by nlinarith)
  have t0 := mul_le_mul hJ2 (show K0r 3 J ≤ 1 / 5 by linarith) (by linarith) (by norm_num)
  have t1 := mul_le_mul hJ2 (show K1rr 3 J ≤ 1 / 25 by linarith) (by linarith) (by norm_num)
  have t2 := mul_le_mul hJ2 (show M2r 3 J ≤ 1 / 9 by linarith) (by linarith) (by norm_num)
  have u0 : 0 ≤ J ^ 2 * K0r 3 J := mul_nonneg hJ2p (by linarith)
  have u1 : 0 ≤ J ^ 2 * K1rr 3 J := mul_nonneg hJ2p (by linarith)
  have u2 : 0 ≤ J ^ 2 * M2r 3 J := mul_nonneg hJ2p (by linarith)
  have hB : 0 ≤ J ^ 2 * (3 * M2r 3 J - K0r 3 J) := mul_nonneg hJ2p (by linarith)
  have hB' : J ^ 2 * (3 * M2r 3 J - K0r 3 J) ≤ 1 / 10000 * (1 / 7) :=
    mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have h3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have h4 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have pA' : 0 ≤ 1 / 3 + J ^ 2 * K1rr 3 J - M3r 3 J := by linarith
  have qA' := mul_le_mul_of_nonneg_left (show 1 / 3 + J ^ 2 * K1rr 3 J - M3r 3 J ≤ 1 / 7 by linarith) hJ.le
  have pB' : 0 ≤ 3 * M3r 3 J - (1 / 3 + J ^ 2 * K1rr 3 J) := by linarith
  have qB' := mul_le_mul_of_nonneg_left (show 3 * M3r 3 J - (1 / 3 + J ^ 2 * K1rr 3 J) ≤ 2 / 7 by linarith) hJ.le
  have qm1 := mul_le_mul_of_nonneg_left (show 1 / 3 + J ^ 2 * K1rr 3 J ≤ 3334 / 10000 by linarith) hJ.le
  have qm1' := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 3 ≤ 1 / 3 + J ^ 2 * K1rr 3 J by linarith) hJ.le
  have qm3 := mul_le_mul_of_nonneg_left (show M3r 3 J ≤ 2001 / 10000 by linarith) hJ.le
  simp only [AJ, BJ, ApJ, BpJ]
  rw [h3, h4]
  rw [e0, e1, e2, e3, hK1r]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, mul_nonneg hJ.le (by linarith),
    by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (3 * (1 / 3 + J ^ 2 * M2r 3 J) - (1 + J ^ 2 * K0r 3 J)) / 2 = J ^ 2 * (3 * M2r 3 J - K0r 3 J) / 2 := by ring
    rw [e]; linarith
  · have e : (3 * (1 / 3 + J ^ 2 * M2r 3 J) - (1 + J ^ 2 * K0r 3 J)) / 2 = J ^ 2 * (3 * M2r 3 J - K0r 3 J) / 2 := by ring
    rw [e]; linarith
  · have e : (J * (1 / 3 + J ^ 2 * K1rr 3 J) - J * M3r 3 J) / 2 = J * (1 / 3 + J ^ 2 * K1rr 3 J - M3r 3 J) / 2 := by ring
    rw [e]; exact div_nonneg (mul_nonneg hJ.le pA') (by norm_num)
  · have e : (J * (1 / 3 + J ^ 2 * K1rr 3 J) - J * M3r 3 J) / 2 = J * (1 / 3 + J ^ 2 * K1rr 3 J - M3r 3 J) / 2 := by ring
    rw [e]; linarith
  · have e : (3 * (J * M3r 3 J) - J * (1 / 3 + J ^ 2 * K1rr 3 J)) / 2 =
        J * (3 * M3r 3 J - (1 / 3 + J ^ 2 * K1rr 3 J)) / 2 := by ring
    rw [e]; exact div_nonneg (mul_nonneg hJ.le pB') (by norm_num)
  · have e : (3 * (J * M3r 3 J) - J * (1 / 3 + J ^ 2 * K1rr 3 J)) / 2 =
        J * (3 * M3r 3 J - (1 / 3 + J ^ 2 * K1rr 3 J)) / 2 := by ring
    rw [e]; linarith

end G2S1W
