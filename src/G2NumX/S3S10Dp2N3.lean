/-
G2NumX.S3S10Dp2N3 (kernel-only; generated from G2NumX.S3S10Dp2M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Dp2M used by S10. Hand blocks
scripts/n3s10hand/S3S10Dp2N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Dp2M.
-/
import G2NumX.S3S10Dp2M
import G2NumX.S3S10Dp1N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the deep vector algebra (free vectors): Y_k = T^k b / ⟨ψ, T^k b⟩, A_k = s T Y_k, B_k = s Op Y_k -/
theorem s3_dcoreN3 {J : ℝ} (hJ : 0 < J) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) (ψ : Lp ℝ 2 (mu3 3)) (n i : ℕ)
    {sR lam lhi a am edv yv eta av amv fac : ℝ}
    (hTopN : ∀ z ∈ Hinv 3, ‖Top 3 J z‖ ≤ lam * ‖z‖) (hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam * ‖z‖)
    (hTψ : Top 3 J ψ = lam • ψ) (hψ1 : ‖ψ‖ = 1)
    (hpn : 0 < ⟪ψ, (Top 3 J ^ n) (bvec 3 J)⟫_ℝ) (hpi : 0 < ⟪ψ, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ)
    (hdev : ‖eT ψ ((Top 3 J ^ i) (bvec 3 J)) - eT ψ ((Top 3 J ^ n) (bvec 3 J))‖ ≤ edv)
    (hyv : ‖eT ψ ((Top 3 J ^ n) (bvec 3 J))‖ + 1 ≤ yv)
    (hs0 : 0 < sR) (hSn : sR * lam ≤ lhi) (hlam : 0 ≤ lam)
    (ha : a ≤ sR * lam) (hama : am ≤ a) (ham0 : 0 < am) (havl : av ≤ a) (hamvl : amv ≤ am) (hav0 : 0 < av)
    (hamv0 : 0 < amv)
    (heta : lhi * edv / am + lhi * yv * (lhi * edv) / a / am + lhi * edv * (lhi * yv + lhi * edv) / am / am +
      lhi * yv * (lhi * edv) / am / am + lhi * yv * (lhi * yv) * (lhi * edv) * (2 * a + lhi * edv) / a / a / am / am ≤ eta)
    (hfac : (1 + lhi * yv / av) / amv * edv ≤ fac) :
    ‖uT ψ ((Top 3 J ^ (i + 1)) (bvec 3 J)) (Op ((Top 3 J ^ i) (bvec 3 J))) -
        uT ψ ((Top 3 J ^ (n + 1)) (bvec 3 J)) (Op ((Top 3 J ^ n) (bvec 3 J)))‖ ≤ eta ∧
      ‖(⟪ψ, (Top 3 J ^ (i + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ (i + 1)) (bvec 3 J) -
        (⟪ψ, (Top 3 J ^ (n + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ (n + 1)) (bvec 3 J)‖ ≤ lhi * fac ∧
      ‖(⟪ψ, (Top 3 J ^ (i + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • Op ((Top 3 J ^ i) (bvec 3 J)) -
        (⟪ψ, (Top 3 J ^ (n + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • Op ((Top 3 J ^ n) (bvec 3 J))‖ ≤ lhi * fac := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hlhi : 0 ≤ lhi := le_trans (mul_nonneg hs0.le hlam) hSn
  have ha0 : 0 < a := lt_of_lt_of_le ham0 hama
  have hinψ : ∀ z : Lp ℝ 2 (mu3 3), |⟪ψ, z⟫_ℝ| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm ψ z; rwa [hψ1, one_mul] at this
  obtain ⟨Yn, hYn⟩ : ∃ Y : Lp ℝ 2 (mu3 3), Y = (⟪ψ, (Top 3 J ^ n) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ n) (bvec 3 J) := ⟨_, rfl⟩
  obtain ⟨Yi, hYi⟩ : ∃ Y : Lp ℝ 2 (mu3 3), Y = (⟪ψ, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ i) (bvec 3 J) := ⟨_, rfl⟩
  have hYnH : Yn ∈ Hinv 3 := by rw [hYn]; exact (Hinv 3).smul_mem _ (topPow_memN3 hJ n)
  have hYiH : Yi ∈ Hinv 3 := by rw [hYi]; exact (Hinv 3).smul_mem _ (topPow_memN3 hJ i)
  have hψYn : ⟪ψ, Yn⟫_ℝ = 1 := by rw [hYn, real_inner_smul_right, inv_mul_cancel₀ hpn.ne']
  have hψYi : ⟪ψ, Yi⟫_ℝ = 1 := by rw [hYi, real_inner_smul_right, inv_mul_cancel₀ hpi.ne']
  have hYY : ‖Yi - Yn‖ ≤ edv := by
    have e : eT ψ ((Top 3 J ^ i) (bvec 3 J)) - eT ψ ((Top 3 J ^ n) (bvec 3 J)) = Yi - Yn := by
      rw [eT_eq ψ _ hpi.ne', eT_eq ψ _ hpn.ne', hYi, hYn, sub_sub_sub_cancel_right]
    rw [← e]; exact hdev
  have hYnn : ‖Yn‖ ≤ yv := by
    have e : Yn = eT ψ ((Top 3 J ^ n) (bvec 3 J)) + ψ := by rw [eT_eq ψ _ hpn.ne', hYn]; abel
    rw [e]; linarith [norm_add_le (eT ψ ((Top 3 J ^ n) (bvec 3 J))) ψ]
  have hyv0 : 0 ≤ yv := le_trans (norm_nonneg _) hYnn
  have hedv0 : 0 ≤ edv := le_trans (norm_nonneg _) hYY
  obtain ⟨An, hAn⟩ : ∃ A : Lp ℝ 2 (mu3 3), A = sR • Top 3 J Yn := ⟨_, rfl⟩
  obtain ⟨Ai, hAi⟩ : ∃ A : Lp ℝ 2 (mu3 3), A = sR • Top 3 J Yi := ⟨_, rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ B : Lp ℝ 2 (mu3 3), B = sR • Op Yn := ⟨_, rfl⟩
  obtain ⟨Bi, hBi⟩ : ∃ B : Lp ℝ 2 (mu3 3), B = sR • Op Yi := ⟨_, rfl⟩
  have hUA : ∀ Y : Lp ℝ 2 (mu3 3), ⟪ψ, Y⟫_ℝ = 1 → ⟪ψ, sR • Top 3 J Y⟫_ℝ = sR * lam := fun Y hY => by
    rw [real_inner_smul_right, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left, hY, mul_one]
  have hUn : ⟪ψ, An⟫_ℝ = sR * lam := by rw [hAn]; exact hUA Yn hψYn
  have hUi : ⟪ψ, Ai⟫_ℝ = sR * lam := by rw [hAi]; exact hUA Yi hψYi
  have hsc : ∀ (Op' : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)), (∀ z ∈ Hinv 3, ‖Op' z‖ ≤ lam * ‖z‖) →
      ∀ z ∈ Hinv 3, ∀ c, ‖z‖ ≤ c → ‖sR • Op' z‖ ≤ lhi * c := fun Op' hO z hz c hc => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR * ‖Op' z‖ ≤ sR * (lam * ‖z‖) := mul_le_mul_of_nonneg_left (hO z hz) hs0.le
      _ = sR * lam * ‖z‖ := by ring
      _ ≤ lhi * c := mul_le_mul hSn hc (norm_nonneg _) hlhi
  have hD1 : ‖Ai - An‖ ≤ lhi * edv := by
    rw [hAi, hAn, ← smul_sub, ← map_sub]; exact hsc _ hTopN _ ((Hinv 3).sub_mem hYiH hYnH) _ hYY
  have hDE : ‖Bi - Bn‖ ≤ lhi * edv := by
    rw [hBi, hBn, ← smul_sub, ← map_sub]; exact hsc _ hOpN _ ((Hinv 3).sub_mem hYiH hYnH) _ hYY
  have hL1 : ‖An‖ ≤ lhi * yv := by rw [hAn]; exact hsc _ hTopN _ hYnH _ hYnn
  have hLE : ‖Bn‖ ≤ lhi * yv := by rw [hBn]; exact hsc _ hOpN _ hYnH _ hYnn
  have heab : |⟪ψ, Bn⟫_ℝ| ≤ lhi * yv := le_trans (hinψ _) hLE
  have hu : a ≤ ⟪ψ, An⟫_ℝ := by rw [hUn]; exact ha
  have hU : am ≤ ⟪ψ, Ai⟫_ℝ := by rw [hUi]; linarith
  have hfive := s3_five ψ Ai Bi An Bn hψ1 ha0 ham0 hu hU hD1 hDE hL1 hLE heab
  have hscal : ∀ k : ℕ, 0 < ⟪ψ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ →
      sR • Top 3 J ((⟪ψ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ k) (bvec 3 J)) =
        (sR * (⟪ψ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ)⁻¹) • (Top 3 J ^ (k + 1)) (bvec 3 J) := fun k _ => by
    rw [map_smul, smul_smul, pow_apply_succ]
  have hscalO : ∀ k : ℕ, sR • Op ((⟪ψ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ k) (bvec 3 J)) =
      (sR * (⟪ψ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ)⁻¹) • Op ((Top 3 J ^ k) (bvec 3 J)) := fun k => by
    rw [map_smul, smul_smul]
  have hcn : sR * (⟪ψ, (Top 3 J ^ n) (bvec 3 J)⟫_ℝ)⁻¹ ≠ 0 := (mul_pos hs0 (inv_pos.mpr hpn)).ne'
  have hci : sR * (⟪ψ, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ)⁻¹ ≠ 0 := (mul_pos hs0 (inv_pos.mpr hpi)).ne'
  have hAn' : An = (sR * (⟪ψ, (Top 3 J ^ n) (bvec 3 J)⟫_ℝ)⁻¹) • (Top 3 J ^ (n + 1)) (bvec 3 J) := by
    rw [hAn, hYn]; exact hscal n hpn
  have hAi' : Ai = (sR * (⟪ψ, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ)⁻¹) • (Top 3 J ^ (i + 1)) (bvec 3 J) := by
    rw [hAi, hYi]; exact hscal i hpi
  have hBn' : Bn = (sR * (⟪ψ, (Top 3 J ^ n) (bvec 3 J)⟫_ℝ)⁻¹) • Op ((Top 3 J ^ n) (bvec 3 J)) := by
    rw [hBn, hYn]; exact hscalO n
  have hBi' : Bi = (sR * (⟪ψ, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ)⁻¹) • Op ((Top 3 J ^ i) (bvec 3 J)) := by
    rw [hBi, hYi]; exact hscalO i
  have hnrm : ∀ (c : ℝ) (z w : Lp ℝ 2 (mu3 3)), c ≠ 0 → (⟪ψ, c • z⟫_ℝ)⁻¹ • (c • w) = (⟪ψ, z⟫_ℝ)⁻¹ • w := by
    intro c z w hc
    rw [real_inner_smul_right, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  obtain ⟨hdv1, hdv2⟩ := s3_dvv ψ Ai Bi An Bn hψ1 hav0 hamv0 (le_trans havl hu) (by rw [hUi]; linarith) hD1 hDE hL1 hLE
  have hfac' : (lhi * edv + lhi * yv * (lhi * edv) / av) / amv ≤ lhi * fac := by
    have e : (lhi * edv + lhi * yv * (lhi * edv) / av) / amv = lhi * ((1 + lhi * yv / av) / amv * edv) := by
      ring
    rw [e]; exact mul_le_mul_of_nonneg_left hfac hlhi
  have eUi : uT ψ Ai Bi = uT ψ ((Top 3 J ^ (i + 1)) (bvec 3 J)) (Op ((Top 3 J ^ i) (bvec 3 J))) := by
    rw [hAi', hBi']; exact s3_uT_smul _ _ _ hci
  have eUn : uT ψ An Bn = uT ψ ((Top 3 J ^ (n + 1)) (bvec 3 J)) (Op ((Top 3 J ^ n) (bvec 3 J))) := by
    rw [hAn', hBn']; exact s3_uT_smul _ _ _ hcn
  have eAi : (⟪ψ, Ai⟫_ℝ)⁻¹ • Ai = (⟪ψ, (Top 3 J ^ (i + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ (i + 1)) (bvec 3 J) := by
    rw [hAi']; exact hnrm _ _ _ hci
  have eAn : (⟪ψ, An⟫_ℝ)⁻¹ • An = (⟪ψ, (Top 3 J ^ (n + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • (Top 3 J ^ (n + 1)) (bvec 3 J) := by
    rw [hAn']; exact hnrm _ _ _ hcn
  have eBi : (⟪ψ, Ai⟫_ℝ)⁻¹ • Bi = (⟪ψ, (Top 3 J ^ (i + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • Op ((Top 3 J ^ i) (bvec 3 J)) := by
    rw [hAi', hBi']; exact hnrm _ _ _ hci
  have eBn : (⟪ψ, An⟫_ℝ)⁻¹ • Bn = (⟪ψ, (Top 3 J ^ (n + 1)) (bvec 3 J)⟫_ℝ)⁻¹ • Op ((Top 3 J ^ n) (bvec 3 J)) := by
    rw [hAn', hBn']; exact hnrm _ _ _ hcn
  have k1 := le_trans hfive heta
  rw [eUi, eUn] at k1
  have k2 := le_trans hdv1 hfac'
  rw [eAi, eAn] at k2
  have k3 := le_trans hdv2 hfac'
  rw [eBi, eBn] at k3
  exact ⟨k1, k2, k3⟩

end G2Num.Cert5c
