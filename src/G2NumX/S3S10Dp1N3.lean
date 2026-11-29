/-
G2NumX.S3S10Dp1N3 (kernel-only; generated from G2NumX.S3S10Dp1M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Dp1M used by S10. Hand blocks
scripts/n3s10hand/S3S10Dp1N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Dp1M.
-/
import G2NumX.S3S10Dp1M
import G2NumX.S3S10Vt4bN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s3_model_eTN3 {J : ℝ} (hJ : 0 < J) {σ : ℝ} (hσ : σ * σ = 1) (hβ : 0 < ⟪σ • phi 3 J 1, bvec 3 J⟫_ℝ) (k : ℕ) :
    0 < ⟪σ • phi 3 J 1, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ ∧
      ‖eT (σ • phi 3 J 1) ((Top 3 J ^ k) (bvec 3 J))‖ ≤
        (lam 3 J 2 / lam 3 J 1) ^ k * ‖eT (σ • phi 3 J 1) (bvec 3 J)‖ := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hg := S0op_good hN hJ
  have hl1 : 0 < dLam (S0op 3 J) 0 := lam1_pos hN hJ
  have hd1 : ‖dPhi (S0op 3 J) 0‖ = 1 := dPhi_unit_of_pos _ hg 0 hl1
  have hσa : |σ| = 1 := by
    have h := abs_mul_abs_self σ
    rw [hσ] at h
    have h2 : (|σ| - 1) * (|σ| + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith [abs_nonneg σ]
  have hphi : phi 3 J 1 = dPhi (S0op 3 J) 0 := rfl
  rw [hphi] at hβ ⊢
  have hφ1 : ‖σ • dPhi (S0op 3 J) 0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hd1, one_mul]
  have hbH : bvec 3 J ∈ Hinv 3 := bvec_mem hN hJ
  have hd0H : dPhi (S0op 3 J) 0 ∈ Hinv 3 := dPhi_mem hN hJ 0
  have hw0 : ⟪dPhi (S0op 3 J) 0, bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0)⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd1, real_inner_smul_left]
    linear_combination (-⟪dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ) * hσ
  have hwH : bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0) ∈ Hinv 3 :=
    (Hinv 3).sub_mem hbH ((Hinv 3).smul_mem _ ((Hinv 3).smul_mem _ hd0H))
  have hTφ : ∀ m : ℕ, (Top 3 J ^ m) (σ • dPhi (S0op 3 J) 0) = dLam (S0op 3 J) 0 ^ m • (σ • dPhi (S0op 3 J) 0) := fun m => by
    rw [map_smul, Top_pow_dPhi hN hJ 0 m, smul_comm]
  have hTw0 : ∀ m : ℕ, ⟪σ • dPhi (S0op 3 J) 0, (Top 3 J ^ m) (bvec 3 J -
      ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0))⟫_ℝ = 0 := fun m => by
    rw [← Top_pow_isSelfAdjoint hN hJ m, hTφ, real_inner_smul_left, real_inner_smul_left, hw0, mul_zero, mul_zero]
  have hTwn : ∀ m : ℕ, ‖(Top 3 J ^ m) (bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0))‖ ≤
      dLam (S0op 3 J) 1 ^ m * ‖bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0)‖ := fun m =>
    norm_Top_pow_le hN hJ 1 _ hwH (fun j hj => by obtain rfl : j = 0 := (by omega); exact hw0) m
  set φ := σ • dPhi (S0op 3 J) 0 with hφd
  set β := ⟪φ, bvec 3 J⟫_ℝ with hβd
  set w := bvec 3 J - β • φ with hwd
  set l1 := dLam (S0op 3 J) 0 with hl1d
  have hTb : (Top 3 J ^ k) (bvec 3 J) = (β * l1 ^ k) • φ + (Top 3 J ^ k) w := by
    have hb : bvec 3 J = β • φ + w := by rw [hwd]; abel
    conv_lhs => rw [hb]
    rw [map_add, map_smul, hTφ, smul_smul]
  have hin : ⟪φ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ = β * l1 ^ k := by
    rw [hTb, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ1, hTw0]; ring
  have hpos : 0 < β * l1 ^ k := mul_pos hβ (pow_pos hl1 k)
  refine ⟨by rw [hin]; exact hpos, ?_⟩
  have he1 : eT φ ((Top 3 J ^ k) (bvec 3 J)) = (β * l1 ^ k)⁻¹ • (Top 3 J ^ k) w := by
    rw [eT_eq φ _ (by rw [hin]; exact hpos.ne'), hin, hTb, smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]; abel
  have he0 : eT φ (bvec 3 J) = β⁻¹ • w := by
    rw [eT_eq φ _ hβ.ne', ← hβd]
    have hb : bvec 3 J = β • φ + w := by rw [hwd]; abel
    conv_lhs => rw [hb]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  rw [he1, he0, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hpos,
    abs_of_pos hβ]
  have hl2 : 0 ≤ dLam (S0op 3 J) 1 := dLam_nonneg _ hg 1
  calc (β * l1 ^ k)⁻¹ * ‖(Top 3 J ^ k) w‖ ≤ (β * l1 ^ k)⁻¹ * (dLam (S0op 3 J) 1 ^ k * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hTwn k) (inv_nonneg.mpr hpos.le)
    _ = (dLam (S0op 3 J) 1 / l1) ^ k * (β⁻¹ * ‖w‖) := by
        rw [div_pow, mul_inv]; ring
    _ = (lam 3 J 2 / lam 3 J 1) ^ k * (β⁻¹ * ‖w‖) := rfl

theorem s3_bx_trelN3 {iv : IvData} (hC2 : HypC2_3 iv) (htc : (tcC iv).ok = true) (s : ItSt)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (hu0b : 0 < u0bOf iv) :
    (bxOf iv s II : ℝ) / lloOf iv 0 ≤ (trelOf iv s : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hρ1 := rho_ge_one htl ht0
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q by linarith) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hQb := Qb_nonnegIR3 hC2.1 htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (s3_inI_zero iv))
  have hbx : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonnegIR3 hC2 s j
  have h := trel_ge iv s hllo hu0b hr0 hQb hebs (fun j _ => hbx j)
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hE0 : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) :=
    div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le
  have hc : ∀ j, (0 : ℝ) ≤ (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) j := fun j => div_nonneg (hbx j) hl'.le
  have hm := truncE_mono hρ1 hE0 hc (II + 2) (show II + 1 ≤ II + 2 by omega)
  have hE := truncE_nonneg (div_nonneg hr0 hQ0.le) hE0 hc II
  have hstep : (bxOf iv s II : ℝ) / lloOf iv 0 ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q)
      (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 1) := by
    show _ ≤ (rhoOf iv : ℝ) / 2 ^ Q * truncE _ _ _ II + (bxOf iv s II : ℝ) / lloOf iv 0
    have := mul_nonneg (div_nonneg hr0 hQ0.le) hE
    linarith
  linarith

end G2Num.Cert5c
