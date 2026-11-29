/- generated from G2SJ3.S10HzVS 849042ed -/
/- generated from S10HzV.lean 626c3337; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzVS (S10HzV, abstract, unchanged): the last-position model change, abstract. For a distance
j + 1 against the core position n + 1: the normalized model vectors (⟪ψ, T^k b⟫)⁻¹ T^k b = ψ + eT_k, their rate images through
RT (‖RT w‖ ≤ λ K ‖w‖ on S), the uT fuzz at α = 1 (s4h_uT_core), both deviations (s3_deepmu) and the far-end triangle steps.
-/
import G2NumX.S10HzUS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- two decay terms against the geometric radius 2(1 + E)RE/dn -/
theorem s4h_dec2 {a b R1 R E dn D : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ R1) (hb : b ≤ R1) (hR : R1 ≤ R) (hE : 0 ≤ E) (hd0 : 0 < dn)
    (hd1 : dn ≤ 1) (hD : 2 * (1 + E) * R * E / dn ≤ D) : a * E + b * E ≤ D := by
  have h := s3_geo4 (R := R) hE (by linarith) hd0 hd1
  linarith [mul_le_mul_of_nonneg_right ha hE, mul_le_mul_of_nonneg_right hb hE, mul_le_mul_of_nonneg_right hR hE]

/-- ★ the last-position model change (abstract): both deviations and the uT fuzz carried to a far end C -/
theorem s4h_deepM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Submodule ℝ E} {ψ b x y z : E}
    {T RT : E →L[ℝ] E} (LE : ℕ → E) {l1 K e1 e2 Y1 Y2 dRy X dy dz : ℝ} (n j : ℕ) (hψ : ‖ψ‖ = 1)
    (hTS : ∀ k, (T ^ k) b ∈ S) (hc : ∀ k, 0 < ⟪ψ, (T ^ k) b⟫_ℝ) (hcs : ∀ k, ⟪ψ, (T ^ (k + 1)) b⟫_ℝ = l1 * ⟪ψ, (T ^ k) b⟫_ℝ)
    (hl1 : 0 < l1) (hLE : ∀ k, LE (k + 1) = RT ((T ^ k) b)) (hRT : ∀ w ∈ S, ‖RT w‖ ≤ l1 * K * ‖w‖) (hK0 : 0 ≤ K)
    (he1 : ‖eT ψ ((T ^ (j + 1)) b) - eT ψ ((T ^ (n + 1)) b)‖ ≤ e1) (he2 : ‖eT ψ ((T ^ j) b) - eT ψ ((T ^ n) b)‖ ≤ e2)
    (hY1 : ‖ψ + eT ψ ((T ^ (n + 1)) b)‖ ≤ Y1) (hY2 : ‖ψ + eT ψ ((T ^ n) b)‖ ≤ Y2) (hdR : K * e2 ≤ dRy)
    (hX : dRy * (1 + Y1 + e1) + K * Y2 * e1 ≤ X)
    (hy : ‖(⟪ψ, x⟫_ℝ / ⟪ψ, (T ^ (n + 1)) b⟫_ℝ) • (T ^ (n + 1)) b - y‖ ≤ dy * ‖x‖)
    (hz : ‖(⟪ψ, x⟫_ℝ / ⟪ψ, (T ^ (n + 1)) b⟫_ℝ) • LE (n + 1) - z‖ ≤ dz * ‖x‖) :
    ‖(⟪ψ, x⟫_ℝ * (⟪ψ, (T ^ (j + 1)) b⟫_ℝ)⁻¹) • (T ^ (j + 1)) b - y‖ ≤ (e1 + dy) * ‖x‖ ∧
      ‖(⟪ψ, x⟫_ℝ * (⟪ψ, (T ^ (j + 1)) b⟫_ℝ)⁻¹) • LE (j + 1) - z‖ ≤ (dRy + dz) * ‖x‖ ∧ ∀ C : E,
      (∀ nf, ‖uT ψ ((T ^ (n + 1)) b) (LE (n + 1)) - C‖ ≤ nf → ‖uT ψ ((T ^ (j + 1)) b) (LE (j + 1)) - C‖ ≤ nf + X) ∧
      ∀ φ : E, ‖φ‖ = 1 → ∀ m, |⟪φ, uT ψ ((T ^ (n + 1)) b) (LE (n + 1)) - C⟫_ℝ| ≤ m →
        |⟪φ, uT ψ ((T ^ (j + 1)) b) (LE (j + 1)) - C⟫_ℝ| ≤ m + X := by
  have hn : ∀ k, (⟪ψ, (T ^ k) b⟫_ℝ)⁻¹ • (T ^ k) b = ψ + eT ψ ((T ^ k) b) := fun k => by
    rw [eT_eq _ _ (hc k).ne']; abel
  have hm : ∀ k, ψ + eT ψ ((T ^ k) b) ∈ S := fun k => by rw [← hn k]; exact S.smul_mem _ (hTS k)
  have hL : ∀ k, (⟪ψ, (T ^ (k + 1)) b⟫_ℝ)⁻¹ • LE (k + 1) = l1⁻¹ • RT (ψ + eT ψ ((T ^ k) b)) := fun k => by
    rw [hLE, hcs, mul_inv, mul_smul, ← hn k, map_smul]
  have hR : ∀ w ∈ S, ‖l1⁻¹ • RT w‖ ≤ K * ‖w‖ := fun w hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl1]
    refine (mul_le_mul_of_nonneg_left (hRT w hw) (inv_nonneg.mpr hl1.le)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hl1.ne', one_mul]
  have D1 : ‖(⟪ψ, (T ^ (j + 1)) b⟫_ℝ)⁻¹ • (T ^ (j + 1)) b - (⟪ψ, (T ^ (n + 1)) b⟫_ℝ)⁻¹ • (T ^ (n + 1)) b‖ ≤ e1 := by
    rw [hn, hn, add_sub_add_left_eq_sub]; exact he1
  have D2 : ‖(⟪ψ, (T ^ (j + 1)) b⟫_ℝ)⁻¹ • LE (j + 1) - (⟪ψ, (T ^ (n + 1)) b⟫_ℝ)⁻¹ • LE (n + 1)‖ ≤ dRy := by
    rw [hL, hL, ← smul_sub, ← map_sub]
    exact (hR _ (S.sub_mem (hm j) (hm n))).trans
      (by rw [add_sub_add_left_eq_sub]; exact (mul_le_mul_of_nonneg_left he2 hK0).trans hdR)
  have hD : ‖uT ψ ((T ^ (j + 1)) b) (LE (j + 1)) - uT ψ ((T ^ (n + 1)) b) (LE (n + 1))‖ ≤ X := by
    rw [← s3_uT_smul ψ ((T ^ (j + 1)) b) (LE (j + 1)) (inv_ne_zero (hc (j + 1)).ne'),
      ← s3_uT_smul ψ ((T ^ (n + 1)) b) (LE (n + 1)) (inv_ne_zero (hc (n + 1)).ne')]
    refine ((s4h_uT_core hψ one_pos (by rw [real_inner_smul_right, inv_mul_cancel₀ (hc _).ne'])
      (by rw [real_inner_smul_right, inv_mul_cancel₀ (hc _).ne']) (by rwa [mul_one]) (by rwa [mul_one])
      (by rw [mul_one, hn]; exact hY1) ?_).1).trans hX
    rw [mul_one]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [hψ, one_mul, hL]; exact (hR _ (hm n)).trans (mul_le_mul_of_nonneg_left hY2 hK0))
  refine ⟨s3_deepmu hψ D1 hy, s3_deepmu hψ D2 hz, fun C => ⟨fun nf h => ?_, fun φ hφ m h => ?_⟩⟩
  · rw [← sub_add_sub_cancel _ (uT ψ ((T ^ (n + 1)) b) (LE (n + 1))) C]; exact (norm_add_le _ _).trans (by linarith)
  · rw [← sub_add_sub_cancel _ (uT ψ ((T ^ (n + 1)) b) (LE (n + 1))) C, inner_add_right]
    have := (abs_real_inner_le_norm φ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ.le).trans hD)
    exact (abs_add_le _ _).trans (by linarith)

end G2Num.CertSJ3Y.S10
