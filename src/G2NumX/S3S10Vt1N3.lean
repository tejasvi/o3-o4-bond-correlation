/-
G2NumX.S3S10Vt1N3 (kernel-only; generated from G2NumX.S3S10Vt1M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt1M used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt1N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt1M.
-/
import G2NumX.S3S10Vt1M
import G2NumX.S3S9Q5N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s3_contractN3 {A : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)} (hA : GoodOp A) (hl : 0 < dLam A 0)
    {σ : ℝ} (hσ : σ * σ = 1) {x : Lp ℝ 2 (mu3 3)} {c : ℝ} (hc : 0 < c) (hu : 0 < ⟪σ • dPhi A 0, x⟫_ℝ) :
    0 < ⟪σ • dPhi A 0, c • A x⟫_ℝ ∧
      ‖eT (σ • dPhi A 0) (c • A x)‖ ≤ dLam A 1 / dLam A 0 * ‖eT (σ • dPhi A 0) x‖ := by
  have hd1 : ‖dPhi A 0‖ = 1 := dPhi0_unitN3 A hA hl
  have hσa : |σ| = 1 := by
    have h := abs_mul_abs_self σ
    rw [hσ] at h
    have h2 : (|σ| - 1) * (|σ| + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith [abs_nonneg σ]
  have hφ1 : ‖σ • dPhi A 0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hd1, one_mul]
  have hAφ : A (σ • dPhi A 0) = dLam A 0 • (σ • dPhi A 0) := by
    rw [map_smul, apply_dPhi A hA 0, smul_comm]
  have he0 : ⟪σ • dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ = 0 := s3_eT_orth _ x hφ1
  have hde : ⟪dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ = 0 := by
    have h := he0
    rw [real_inner_smul_left] at h
    have e : σ * (σ * ⟪dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ) = ⟪dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ := by
      rw [← mul_assoc, hσ, one_mul]
    rw [← e, h, mul_zero]
  have hx : x = ⟪σ • dPhi A 0, x⟫_ℝ • (σ • dPhi A 0 + eT (σ • dPhi A 0) x) := s3_decomp _ x hu.ne'
  have hAe : A (eT (σ • dPhi A 0) x) = deflOp A 1 (eT (σ • dPhi A 0) x) :=
    (deflOp_apply_of_orth A 1 _ (fun j hj => by obtain rfl : j = 0 := (by omega); exact hde)).symm
  have hφAe : ⟪σ • dPhi A 0, A (eT (σ • dPhi A 0) x)⟫_ℝ = 0 := by
    rw [← inner_map_sa A hA.2.1, hAφ, real_inner_smul_left, he0, mul_zero]
  have hAx : A x = (⟪σ • dPhi A 0, x⟫_ℝ * dLam A 0) •
      (σ • dPhi A 0 + (dLam A 0)⁻¹ • A (eT (σ • dPhi A 0) x)) := by
    have e1 : A x = ⟪σ • dPhi A 0, x⟫_ℝ • (dLam A 0 • (σ • dPhi A 0) + A (eT (σ • dPhi A 0) x)) := by
      conv_lhs => rw [hx]
      rw [map_smul, map_add, hAφ]
    rw [e1, smul_add, smul_add, smul_smul ⟪σ • dPhi A 0, x⟫_ℝ (dLam A 0),
      smul_smul (⟪σ • dPhi A 0, x⟫_ℝ * dLam A 0) (dLam A 0)⁻¹, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
  have hpos : 0 < ⟪σ • dPhi A 0, c • A x⟫_ℝ := by
    rw [real_inner_smul_right, ← inner_map_sa A hA.2.1, hAφ, real_inner_smul_left]
    exact mul_pos hc (mul_pos hl hu)
  refine ⟨hpos, ?_⟩
  have hne : ⟪σ • dPhi A 0, x⟫_ℝ * dLam A 0 ≠ 0 := (mul_pos hu hl).ne'
  have horth : ⟪σ • dPhi A 0, (dLam A 0)⁻¹ • A (eT (σ • dPhi A 0) x)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hφAe, mul_zero]
  rw [s3_eT_smul _ _ hc.ne', hAx, s3_eT_smul _ _ hne, s3_eT_add_orth _ _ hφ1 horth, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hl, hAe]
  have hn : ‖deflOp A 1 (eT (σ • dPhi A 0) x)‖ ≤ dLam A 1 * ‖eT (σ • dPhi A 0) x‖ := by
    rw [dLam_eq_norm A hA 1]; exact ContinuousLinearMap.le_opNorm _ _
  calc (dLam A 0)⁻¹ * ‖deflOp A 1 (eT (σ • dPhi A 0) x)‖ ≤ (dLam A 0)⁻¹ * (dLam A 1 * ‖eT (σ • dPhi A 0) x‖) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hl.le)
    _ = dLam A 1 / dLam A 0 * ‖eT (σ • dPhi A 0) x‖ := by ring

end G2Num.Cert5c
