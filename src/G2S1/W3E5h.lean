/-
G2S1.W3E5h (W3d;: the comparisons of (E5) at N = 3, as W3E5d/W3E5e for N = 4, with the
boundary factor ‖D_hψ_l‖ ≤ 0.708 for the h type (hDh3).
-/
import G2S1.W3E5g

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

theorem hor_facts3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) (i : ℕ) :
    0 < |⟪G2S4a.phi1 3 J, Khalf 3 J (chainVec 3 J i)⟫_ℝ| ∧
    |rate 3 0 J - ⟪G2S4a.phi1 3 J, RKhalf 3 J τ (chainVec 3 J i)⟫_ℝ /
      ⟪G2S4a.phi1 3 J, Khalf 3 J (chainVec 3 J i)⟫_ℝ| ≤ J := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by
    have h := mul_le_mul hJ2 hJ2 (sq_nonneg J) (by norm_num)
    have e : J ^ 4 = J ^ 2 * J ^ 2 := by ring
    linarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, hRφ⟩ := e2_facts3 hJ hJ1 τ
  obtain ⟨hP, hφ0⟩ := phi1_P_N3 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cChi1_3] at c1
  have c1' : ‖Qw 3 (G2S4a.phi1 3 J)‖ ≤ 174 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hB0 := P1Ve0_N3 hJ hJ1
  obtain ⟨hu, hY, -⟩ := hor_chain_facts hN hJ hJ' i (9999 / 10000) (215 / 1000 * J ^ 4)
    (272231 / 1000000 * J ^ 2) (174 / 1000 * J ^ 4) (81654 / 100000 * J) hk21 hk10 hlam1 hφ1 (by norm_num) hb hE hP
    c1' hB0
  have hE1 : 1 + 215 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hYm : max (Real.exp (2 * J) / (9999 / 10000)) (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) *
      (1 + 215 / 1000 * J ^ 4))) ≤ 103 / 100 := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · have := mul_le_mul he (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) (by positivity) (by norm_num)
      linarith
  have hY' := hY.trans (mul_le_mul_of_nonneg_right hYm (abs_nonneg _))
  refine ⟨hu, ?_⟩
  have hRφu : ‖RKhalf 3 J τ (G2S4a.phi1 3 J)‖ ≤ 34 / 100 * J := by
    refine hRφ.trans ?_
    have a1 : J ^ 2 ≤ J * (1 / 100) := by nlinarith
    have a2 : J * (174 / 1000 * J ^ 4) ≤ J * (174 / 1000 * (1 / 100000000)) :=
      mul_le_mul_of_nonneg_left (by linarith) hJ.le
    nlinarith
  have hce : |⟪G2S4a.phi1 3 J, RKhalf 3 J τ (chainVec 3 J i)⟫_ℝ / ⟪G2S4a.phi1 3 J, Khalf 3 J (chainVec 3 J i)⟫_ℝ| ≤
      34 / 100 * J * (103 / 100) := by
    rw [abs_div, div_le_iff₀ hu, ← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖RKhalf 3 J τ (G2S4a.phi1 3 J)‖ * ‖chainVec 3 J i‖ ≤
        34 / 100 * J * (103 / 100 * |⟪G2S4a.phi1 3 J, Khalf 3 J (chainVec 3 J i)⟫_ℝ|) :=
          mul_le_mul hRφu hY' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hr0 := rate_nonneg hN hJ 0
  have hr1 := J_rate_le hN hJ 0
  norm_num at hr1
  have hr : rate 3 0 J ≤ J / 3 := by nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hr0]
  linarith

theorem ver_facts3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (i : ℕ) :
    ⟪G2S4a.phi1 3 J, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ ≠ 0 ∧
    |⟪G2S4a.phi1 3 J, TX 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ /
      ⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| ≤ 11 / 10 ∧
    |⟪G2S4a.phi1 3 J, TY 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ /
      ⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| ≤ 11 / 10 := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ' : J ≤ 1 := by linarith
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by
    have h := mul_le_mul hJ2 hJ2 (sq_nonneg J) (by norm_num)
    have e : J ^ 4 = J ^ 2 * J ^ 2 := by ring
    linarith
  obtain ⟨-, hk10, hk21, -, -⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, -⟩ := e2_facts3 hJ hJ1 0
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  obtain ⟨u', -, -, hu'0, hu'le, hTX⟩ := vert_setup hN hJ hJ' i (215 / 1000 * J ^ 4) hk21 hk10 hlam1 hφ1
    (lt_of_lt_of_le (by norm_num) hb) (hE i)
  have hbne : ⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hb)
  have hh0 : ⟪G2S4a.phi1 3 J, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ ≠ 0 := by
    have h := u1_eq hN hJ EType.t i
    rw [show u1 3 J EType.t i = ⟪G2S4a.phi1 3 J, (Top 3 J ^ i) (bvec 3 J)⟫_ℝ from rfl] at h
    rw [h]; exact mul_ne_zero (pow_ne_zero _ (lam1_pos hN hJ).ne') hbne
  have hT0 : 0 < |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| := lt_of_lt_of_le hu'0 hu'le
  have hE1 : 1 + 215 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hk : Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) * (|u'| * (1 + 215 / 1000 * J ^ 4)))) ≤
      11 / 10 * |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| := by
    have h1 : Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) * (|u'| * (1 + 215 / 1000 * J ^ 4)))) =
        (Real.sqrt (kap0 3 J) * Real.exp (2 * J) * Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4)) * |u'| := by ring
    have h2 : Real.sqrt (kap0 3 J) * Real.exp (2 * J) * Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4) ≤ 11 / 10 := by
      have := mul_le_mul (mul_le_mul (mul_le_mul hsk0 he (by positivity) (by norm_num)) hsk0 (by positivity)
        (by norm_num)) hE1 (by positivity) (by norm_num)
      linarith
    rw [h1]
    exact mul_le_mul h2 hu'le (abs_nonneg _) (by norm_num)
  have hc : ∀ z : Lp ℝ 2 (mu3 3), ‖z‖ ≤ ‖TX 3 J ((Top 3 J ^ i) (bvec 3 J))‖ →
      |⟪G2S4a.phi1 3 J, z⟫_ℝ / ⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| ≤ 11 / 10 := by
    intro z hz
    rw [abs_div, div_le_iff₀ hT0]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hφ1, one_mul]
    exact hz.trans (hTX.trans hk)
  refine ⟨hh0, hc _ le_rfl, hc _ (le_of_eq ?_)⟩
  rw [← flipL_norm (TY 3 J _), flipL_TY hN hJ, flipL_Tpow_b hN hJ]

set_option maxHeartbeats 400000 in
theorem vfacts3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    (∀ v, ‖MXw 3 J v‖ ≤ 11 / 10 * ‖v‖) ∧
    (∀ p, p ∈ H4 3 → ‖Qw 3 (TX 3 J p)‖ ≤ J ^ 2 * ‖p‖) ∧
    (∀ p, p ∈ H4 3 → ‖Qw 3 (Top 3 J p)‖ ≤ J ^ 2 * ‖p‖) ∧
    (∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ 1) ∧
    |(lam 3 J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| ≤ 54 / 1000 * J ^ 8 ∧ 1 ≤ lam 3 J 1 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ' : J ≤ 1 := by linarith
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by
    have := mul_le_mul hJ2 hJ1 hJ.le (by norm_num)
    have e : J ^ 3 = J ^ 2 * J := by ring
    linarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, hlam1, -, -, -, -⟩ := e2_facts3 hJ hJ1 0
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; linarith
  have he0 : 0 < Real.exp (2 * J) := Real.exp_pos _
  have hk0p := e1_kap0_nonneg hN hJ
  have hk1p := e1_kap1_nonneg hN hJ
  have hk0 : kap0 3 J ≤ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsk0 2
    rw [Real.sq_sqrt hk0p] at h
    norm_num at h; linarith
  have hk1 : kap1 3 J ≤ 2 := le_trans hk10 hk0
  have he2 : Real.exp (2 * J) ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ he0.le he 2
    norm_num at h; linarith
  have hKX : ∀ v, ‖MXw 3 J v‖ ≤ 11 / 10 * ‖v‖ := fun v => by
    refine (MXw_norm_le hN hJ hJ' hk21 hk10 v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have := mul_le_mul hsk0 (mul_le_mul he hsk0 (Real.sqrt_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    linarith
  have hA : ‖Qw 3 (XVop 3 J (eL 3 0))‖ ≤ Real.exp (2 * J) := by
    refine (norm_Qw_le hN _).trans ?_
    have hv : ‖vJ 3 J * XC 3‖ ≤ Real.exp (2 * J) := by
      have h0 := norm_vJXc hN hJ.le 0
      rwa [zero_smul, sub_zero, abs_zero, add_zero, mul_one] at h0
    show ‖mop (mu3 3) (vJ 3 J * XC 3) (eL 3 0)‖ ≤ _
    refine (norm_mop_apply_le _ _).trans ?_
    rw [(eL_orthonormal' hN).1 0, mul_one]; exact hv
  have hs2' : Real.sqrt (kap2 3 J) ≤ J ^ 2 / 11 := hs2
  have hCX : ∀ p, p ∈ H4 3 → ‖Qw 3 (TX 3 J p)‖ ≤ J ^ 2 * ‖p‖ := fun p hp => by
    refine (Qw_TX_H4 hN hJ hJ' _ hA p hp).trans ?_
    have h1 : kap0 3 J * Real.exp (2 * J) ^ 2 ≤ 2 * 2 := mul_le_mul hk0 he2 (sq_nonneg _) (by norm_num)
    have h2 : kap1 3 J * Real.exp (2 * J) ^ 2 ≤ 2 * 2 := mul_le_mul hk1 he2 (sq_nonneg _) (by norm_num)
    have hs : Real.sqrt (kap0 3 J * Real.exp (2 * J) ^ 2 + kap1 3 J * Real.exp (2 * J) ^ 2) ≤ 11 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    calc Real.sqrt (kap2 3 J) * (Real.sqrt (kap0 3 J * Real.exp (2 * J) ^ 2 + kap1 3 J * Real.exp (2 * J) ^ 2) * ‖p‖)
        ≤ J ^ 2 / 11 * (11 * ‖p‖) :=
          mul_le_mul hs2' (mul_le_mul_of_nonneg_right hs (norm_nonneg p)) (by positivity) (by positivity)
      _ = J ^ 2 * ‖p‖ := by ring
  have hCT : ∀ p, p ∈ H4 3 → ‖Qw 3 (Top 3 J p)‖ ≤ J ^ 2 * ‖p‖ := fun p hp => by
    refine (Qw_T_H4 hN hJ hJ' p hp).trans ?_
    have hr0 : 0 ≤ rho2 J := by unfold rho2; linarith [Real.add_one_le_exp (2 * J)]
    have hr1 : rho2 J ≤ 1 := by linarith
    have hr2 : rho2 J ^ 2 ≤ 1 := by nlinarith
    have hq : 2 * J + rho2 J ≤ 2 := by linarith
    have hq2 : (2 * J + rho2 J) ^ 2 ≤ 4 := by nlinarith
    have h1 : kap0 3 J * rho2 J ^ 2 ≤ 2 * 1 := mul_le_mul hk0 hr2 (sq_nonneg _) (by norm_num)
    have h2 : kap1 3 J * (2 * J + rho2 J) ^ 2 ≤ 2 * 4 := mul_le_mul hk1 hq2 (sq_nonneg _) (by norm_num)
    have hs : Real.sqrt (kap0 3 J * rho2 J ^ 2 + kap1 3 J * (2 * J + rho2 J) ^ 2) ≤ 11 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    calc Real.sqrt (kap2 3 J) * (Real.sqrt (kap0 3 J * rho2 J ^ 2 + kap1 3 J * (2 * J + rho2 J) ^ 2) * ‖p‖)
        ≤ J ^ 2 / 11 * (11 * ‖p‖) :=
          mul_le_mul hs2' (mul_le_mul_of_nonneg_right hs (norm_nonneg p)) (by positivity) (by positivity)
      _ = J ^ 2 * ‖p‖ := by ring
  have hμk : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ 1 := by
    intro k hk
    obtain ⟨-, -, hb3, -⟩ := lemA2_N3_b hJ hJ1 hM
    have h := hb3 k hk
    obtain ⟨hκl, hκu⟩ := kapE_bounds3 hJ hJ1
    have hκ0 : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) hκl
    rw [abs_le] at h
    have hr0 : 0 ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J := by linarith
    have hr2 : hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J ≤ 2 := by linarith
    have e : hM.eigenvalues finrank_euclideanSpace_fin k =
        kapE 3 J * (hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J) := by field_simp
    have hm := mul_le_mul hκu hr2 hr0 (by positivity)
    have hm0 := mul_nonneg hκ0.le hr0
    rw [abs_le]; constructor <;> linarith
  obtain ⟨a1, -, -, -⟩ := lemA2_N3_a hJ hJ1 hM
  obtain ⟨l1, -, -⟩ := errE0_lam (N := 3) (Or.inl rfl) hJ hJ1 hM
  rw [cLam1_3] at l1
  have hl : 1 ≤ lam 3 J 1 := hlam1
  have hμ0 : 1 ≤ hM.eigenvalues finrank_euclideanSpace_fin 0 := by have := sq_nonneg J; linarith
  have hΛ : |(lam 3 J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| ≤ 54 / 1000 * J ^ 8 := by
    rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm]
    have hp : 1 ≤ |lam 3 J 1 * hM.eigenvalues finrank_euclideanSpace_fin 0| := by
      rw [abs_of_pos (by positivity)]
      have := mul_le_mul hl hμ0 (by norm_num) (by linarith)
      linarith
    exact (div_le_self (abs_nonneg _) hp).trans l1
  exact ⟨hKX, hCX, hCT, hμk, hΛ, hl⟩

theorem kfacts3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (k : Fin 4) (hk : k ≠ 0) :
    phi 3 J (k.val + 1) ∈ Hinv 3 ∧ ‖phi 3 J (k.val + 1)‖ = 1 ∧
    ‖G2Num.Eigen.perpPart (ψ k) (coordw 3 (phi 3 J (k.val + 1)))‖ ≤ 93 / 10 * J ^ 3 ∧
    ‖Qw 3 (phi 3 J (k.val + 1))‖ ≤ 53 / 100 * J ^ 2 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hg := S0op_good hN hJ
  obtain ⟨hinj, -, -⟩ := spec3 hJ hJ1 hM
  obtain ⟨sk, hsk, hek⟩ := ebasis_eq_pm hM ψ hon heig k (fun j hj => hinj j k hj)
  obtain ⟨-, wk⟩ := errE0_w3 hJ hJ1 hM
  obtain ⟨-, c2⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (fun h => hk (Fin.ext h))
  have hk4 := k.isLt
  refine ⟨dPhi_mem hN hJ _, ?_, ?_, ?_⟩
  · exact (dPhi_unit_or_zero _ hg k.val).resolve_left (dPhi_ne_zero_of_dec _ hg k.val (lam_dec3 hJ hJ1 k.val k.isLt))
  · have h := wk k hk
    rw [cW_3, hek, perpPart_pm _ _ sk hsk, coordw_Pw hN] at h
    exact h
  · have h := c2 (k.val + 1) (by omega) (by omega)
    rwa [cChi_3] at h

theorem p1facts3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) :
    ‖coordw 3 (G2S4a.phi1 3 J) - (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) • ψ 0‖ ≤
      85 / 1000 * J ^ 8 ∧ ‖Qw 3 (G2S4a.phi1 3 J)‖ ≤ 174 / 1000 * J ^ 4 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  obtain ⟨hinj, -, -⟩ := spec3 hJ hJ1 hM
  obtain ⟨s0, hs0, he0⟩ := ebasis_eq_pm hM ψ hon heig 0 (fun j hj => hinj j 0 hj)
  obtain ⟨w0, -⟩ := errE0_w3 hJ hJ1 hM
  rw [cW1_3, he0, perpPart_pm _ _ s0 hs0, coordw_Pw hN] at w0
  have w0' : ‖G2Num.Eigen.perpPart (ψ 0) (coordw 3 (G2S4a.phi1 3 J))‖ ≤ 54 / 1000 * J ^ 8 := w0
  obtain ⟨c1, -⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cChi1_3] at c1
  have c1' : ‖Qw 3 (G2S4a.phi1 3 J)‖ ≤ 174 / 1000 * J ^ 4 := c1
  obtain ⟨-, -, hφ1, -, -, -⟩ := e2_facts3 hJ hJ1 0
  have h := coord_phi1_close hN hJ hφ1 (ψ 0) (hon.1 0)
  have hp := G2Num.WeakF0Chain.psihat_N3 hJ hJ1 (norm_nonneg _) w0' (norm_nonneg _) c1'
  exact ⟨h.trans (by linarith), c1'⟩

/-- ‖D_hψ_l‖ ≤ 0.708 for the two even eigenvectors of Lemma A.3 at N = 3 -/
theorem hDh3 {J p2 p4 ε2 ε4 : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (e2l : 0 ≤ ε2) (e2u : ε2 ≤ J)
    (e4l : 0 ≤ ε4) (e4u : ε4 ≤ 106115 / 1000000 * J) (hp2 : p2 ^ 2 ≤ 1) (hp4 : p4 ^ 2 ≤ 1) :
    ‖Drow 1 (v4 p2 (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2)
      (Real.sqrt (1 - p2 ^ 2) * Real.sin (Real.pi / 4 + ε2))
      (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2))‖ ≤ 708 / 1000 ∧
    ‖Drow 1 (v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
      (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
      (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2))‖ ≤ 708 / 1000 := by
  have hD : ∀ a b c d : ℝ, Drow 1 (v4 a b c d) = v4 0 b 0 d := fun a b c d => rfl
  have hn : ∀ x : ℝ, ‖v4 0 (x / Real.sqrt 2) 0 (x / Real.sqrt 2)‖ = |x| := by
    intro x
    have h := norm_v4_sq 0 (x / Real.sqrt 2) 0 (x / Real.sqrt 2)
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e : (0 : ℝ) ^ 2 + (x / Real.sqrt 2) ^ 2 + 0 ^ 2 + (x / Real.sqrt 2) ^ 2 = x ^ 2 := by
      field_simp; rw [hs]; ring
    rw [e] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_sq_eq_abs]
  have hr2 : Real.sqrt (1 - p2 ^ 2) ≤ 1 := (Real.sqrt_le_sqrt (by linarith [sq_nonneg p2])).trans_eq Real.sqrt_one
  have hr4 : Real.sqrt (1 - p4 ^ 2) ≤ 1 := (Real.sqrt_le_sqrt (by linarith [sq_nonneg p4])).trans_eq Real.sqrt_one
  have hr20 := Real.sqrt_nonneg (1 - p2 ^ 2)
  have hr40 := Real.sqrt_nonneg (1 - p4 ^ 2)
  have h2l : 141421 / 100000 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hcos : ∀ ε : ℝ, Real.cos (Real.pi / 4 + ε) = Real.sqrt 2 / 2 * (Real.cos ε - Real.sin ε) := fun ε => by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin : ∀ ε : ℝ, Real.sin (Real.pi / 4 + ε) = Real.sqrt 2 / 2 * (Real.cos ε + Real.sin ε) := fun ε => by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rw [hD, hn, abs_mul, abs_of_nonneg hr20, hcos]
    have hc0 : 0 ≤ Real.cos ε2 - Real.sin ε2 := by
      have := Real.sin_le e2l
      have := Real.one_sub_sq_div_two_le_cos (x := ε2)
      have hε2 : ε2 ^ 2 ≤ 1 := by nlinarith
      linarith
    have hc1 : Real.cos ε2 - Real.sin ε2 ≤ 1 := by
      have := Real.cos_le_one ε2
      have := Real.sin_nonneg_of_nonneg_of_le_pi e2l (by linarith [Real.pi_gt_three])
      linarith
    rw [abs_of_nonneg (mul_nonneg (by positivity) hc0)]
    have h1 : Real.sqrt 2 / 2 * (Real.cos ε2 - Real.sin ε2) ≤ Real.sqrt 2 / 2 := by
      have := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2)
      linarith
    have h2u : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h3 := mul_le_mul hr2 h1 (by positivity) (by norm_num)
    linarith
  · rw [show v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
        (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
        (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2) =
        v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
        (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
        (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2) from rfl, hD, hn, abs_mul,
      abs_of_nonneg hr40, hsin]
    have hs0 : 0 ≤ Real.sin ε4 := Real.sin_nonneg_of_nonneg_of_le_pi e4l (by linarith [Real.pi_gt_three])
    have hc0 : 0 ≤ Real.cos ε4 := by
      have := Real.one_sub_sq_div_two_le_cos (x := ε4)
      have hε4 : ε4 ^ 2 ≤ 1 := by nlinarith
      linarith
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    have hsl := Real.sin_le e4l
    have h1 : Real.cos ε4 + Real.sin ε4 ≤ 1 + 106115 / 1000000 * (1 / 100) := by
      have := Real.cos_le_one ε4
      have : ε4 ≤ 106115 / 1000000 * (1 / 100) := by nlinarith
      linarith
    have h2 : Real.sqrt 2 / 2 * (Real.cos ε4 + Real.sin ε4) ≤ 708 / 1000 := by
      have hpos : 0 ≤ Real.cos ε4 + Real.sin ε4 := by linarith
      have h2u : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have := mul_le_mul (show Real.sqrt 2 / 2 ≤ 141422 / 200000 by linarith) h1 hpos (by norm_num)
      nlinarith
    have h3 := mul_le_mul hr4 h2 (by positivity) (by norm_num)
    linarith


/-! ### The comparison of every coordinate with its model value at N = 3 -/

theorem e5_cmp_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k)
    (hr1 : refl4 (ψ 1) = ψ 1) (hr2 : refl4 (ψ 2) = -ψ 2) (hr3 : refl4 (ψ 3) = ψ 3)
    (ty : EType) (i : ℕ) (k : Fin 4) (hk : k ≠ 0) (Dh : ℝ) (hDh1 : Dh ≤ 1) (hDh : ‖Drow 1 (ψ k)‖ ≤ Dh) :
    |((if 0 ≤ ⟪ψ k, coordw 3 (phi 3 J (k.val + 1))⟫_ℝ then 1 else -1) *
          (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 3 J ty i (k.val + 1) -
        ⟪ψ k, mvec 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0) ty⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤
      6 * Real.sqrt 3 * (215 / 1000) * (if ty = EType.h then Dh else 1) * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hσ : (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) = 1 ∨
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) = -1 := by
    split_ifs <;> simp
  obtain ⟨hφH, hφ1, hW, hX⟩ := kfacts3 hJ hJ1 hM ψ hon heig k hk
  obtain ⟨ht, hX1⟩ := p1facts3 hJ hJ1 hM ψ hon heig
  obtain ⟨hKX, hCX, hCT, hμ, hΛ, hl⟩ := vfacts3 hJ hJ1 hM
  obtain ⟨hρl, hρu⟩ := rho_bounds3 hJ hJ1
  have hρ0 : 0 ≤ rhoE 3 J := le_trans (by positivity) hρl
  have hg := S0op_good hN hJ
  obtain ⟨-, heps⟩ := errE1 (N := 3) (Or.inl rfl) hJ hJ1
  rw [cEps_3] at heps
  have hl1 := lam1_pos hN hJ
  have hd := lam_dec3 hJ hJ1 0 (by norm_num)
  have hl0 : 0 ≤ lam 3 J 2 / lam 3 J 1 := div_nonneg (dLam_nonneg _ hg 1) hl1.le
  have hlr : lam 3 J 2 / lam 3 J 1 ≤ 1 := by
    show dLam (S0op 3 J) 1 / dLam (S0op 3 J) 0 ≤ 1
    rw [div_le_one hl1]; exact hd.le
  have hE : ∀ (ty' : EType) (i' : ℕ), ‖epsL 3 J ty' i'‖ ≤ 215 / 1000 * J ^ 4 := fun ty' i' =>
    calc ‖epsL 3 J ty' i'‖ ≤ (lam 3 J 2 / lam 3 J 1) ^ pos ty' i' * (215 / 1000 * J ^ 4) := heps ty' i'
      _ ≤ 1 * (215 / 1000 * J ^ 4) := mul_le_mul_of_nonneg_right (pow_le_one₀ hl0 hlr) (by positivity)
      _ = 215 / 1000 * J ^ 4 := one_mul _
  have hU : ∀ (ty' : EType) (i' : ℕ), ‖uTil 3 J ty' i'‖ ≤ 28 / 100 * J := fun ty' i' => by
    have := errE3 (N := 3) (Or.inl rfl) hJ hJ1 ty' i'; rwa [cU_3] at this
  have hQ : ∀ (ty' : EType) (i' : ℕ), ‖Qw 3 (uTil 3 J ty' i')‖ ≤ 35 / 100 * J ^ 3 := fun ty' i' => by
    have h := errE2 (N := 3) (Or.inl rfl) hJ hJ1 ty' i'
    have h3 := pow_pos hJ 3
    split_ifs at h
    · rwa [cE2h_3] at h
    · rw [cE2v_3] at h; linarith
  have hor : ∀ (ty' : EType) (τ : Fin 3) (Dm : ℝ), ‖Drow τ (ψ k)‖ ≤ Dm → Dm ≤ 1 →
      L1 3 J ty' i = Khalf 3 J (chainVec 3 J i) → LE 3 J ty' i = RKhalf 3 J τ (chainVec 3 J i) →
      |((if 0 ≤ ⟪ψ k, coordw 3 (phi 3 J (k.val + 1))⟫_ℝ then 1 else -1) *
          (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) *
            ⟪phi 3 J (k.val + 1), uTil 3 J ty' i⟫_ℝ -
          ⟪ψ k, cvec (rhoE 3 J) (Drow τ) (ψ 0) (ψ 0)⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤
        6 * Real.sqrt 3 * (215 / 1000) * Dm * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 := by
    intro ty' τ Dm hDm hDm1 hL1 hLE
    obtain ⟨hu, hC⟩ := hor_facts3 hJ hJ1 τ i
    have hu' : ⟪G2S4a.phi1 3 J, L1 3 J ty' i⟫_ℝ ≠ 0 := by rw [hL1]; exact abs_pos.mp hu
    exact e5_scale_hor_N3 Dm hJ hJ1 hρ0 hρu hJ.le le_rfl (norm_nonneg _) hDm hDm1 (norm_nonneg _) ht
      (norm_nonneg _) (hE ty' i) (norm_nonneg _) hX (norm_nonneg _) hW (norm_nonneg _) (hU ty' i) (norm_nonneg _)
      (hQ ty' i) (e5_hor_gen hN hJ ty' τ i hL1 hLE hu' ψ hon k hk _ hφH hφ1 _ hσ J hC hρ0)
  have hD1 : ∀ τ : Fin 3, ‖Drow τ (ψ k)‖ ≤ 1 := fun τ => (norm_Drow_le τ (ψ k)).trans (hon.1 k).le
  obtain ⟨hu, hca, hcb⟩ := ver_facts3 hJ hJ1 i
  have ver : ∀ (c : ℝ) (x : Lp ℝ 2 (mu3 3)),
      x = (⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ)⁻¹ •
        Khalf 3 J (mop (mu3 3) (vJ 3 J * (XC 3 - c • 1)) (Khalf 3 J ((Top 3 J ^ i) (bvec 3 J)))) →
      x ∈ Hinv 3 → |c| ≤ 11 / 10 → ‖x‖ ≤ 28 / 100 * J → ‖Qw 3 x‖ ≤ 35 / 100 * J ^ 3 →
      |((if 0 ≤ ⟪ψ k, coordw 3 (phi 3 J (k.val + 1))⟫_ℝ then 1 else -1) *
          (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ⟪phi 3 J (k.val + 1), x⟫_ℝ -
          ⟪ψ k, uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤
        6 * Real.sqrt 3 * (215 / 1000) * 1 * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 := by
    intro c x hx hxH hc hxn hxq
    exact e5_scale_ver_N3 hJ hJ1 hρl hρu (by norm_num) le_rfl (abs_nonneg _) hΛ (by norm_num) le_rfl
      (abs_nonneg _) (hμ k hk) (sq_nonneg J) le_rfl (sq_nonneg J) le_rfl (norm_nonneg _) ht (norm_nonneg _)
      (hE EType.t i) (norm_nonneg _) hX1 (norm_nonneg _) hX (norm_nonneg _) hW (norm_nonneg _) hxn
      (norm_nonneg _) hxq
      (e5_ver_gen hN hJ i c x hx hxH hu hM ψ hon heig k hk _ hφH hφ1 _ hσ (11 / 10) (J ^ 2) (J ^ 2) (11 / 10)
        hKX (sq_nonneg J) (sq_nonneg J) hCX hCT hc hl)
  cases ty with
  | t => rw [if_neg (show ¬(EType.t = EType.h) by decide)]; exact hor EType.t 0 1 (hD1 0) le_rfl (L1_t hN hJ i) rfl
  | h => rw [if_pos (show EType.h = EType.h from rfl)]; exact hor EType.h 1 Dh hDh hDh1 (L1_h hN hJ i) rfl
  | bb => rw [if_neg (show ¬(EType.bb = EType.h) by decide)]; exact hor EType.bb 2 1 (hD1 2) le_rfl (L1_bb hN hJ i) rfl
  | a =>
    rw [if_neg (show ¬(EType.a = EType.h) by decide)]
    exact ver _ _ (uTil_a_eq i) (uTil_mem hN hJ EType.a i) hca (hU EType.a i) (hQ EType.a i)
  | b =>
    rw [if_neg (show ¬(EType.b = EType.h) by decide)]
    obtain ⟨-, hp2, hp3, hp4⟩ := errE0_parity (N := 3) (Or.inl rfl) hJ hJ1
    obtain ⟨ε, hε, hfl, hrf⟩ := par_k ψ hp2 hp3 hp4 hr1 hr2 hr3 k hk
    have hx : flipL 3 (uTil 3 J EType.b i) = (⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ)⁻¹ •
        Khalf 3 J (mop (mu3 3) (vJ 3 J * (XC 3 - (⟪G2S4a.phi1 3 J, TY 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ /
          ⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ) • 1)) (Khalf 3 J ((Top 3 J ^ i) (bvec 3 J)))) := by
      rw [uTil_b_eq, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ, flipL_Tpow_b hN hJ]
    have key := ver _ _ hx (flipL_mem _ (uTil_mem hN hJ EType.b i)) hcb
      (by rw [flipL_norm]; exact hU EType.b i) (by rw [← flipL_Qw hN, flipL_norm]; exact hQ EType.b i)
    have e1 : ahat 3 J EType.b i (k.val + 1) = ε * ⟪phi 3 J (k.val + 1), flipL 3 (uTil 3 J EType.b i)⟫_ℝ := by
      unfold ahat
      rw [← flipL_inner (phi 3 J (k.val + 1)) (uTil 3 J EType.b i), hfl, real_inner_smul_left]
    have e2 : ⟪ψ k, mvec 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0) EType.b⟫_ℝ =
        ε * ⟪ψ k, uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)⟫_ℝ := by
      show ⟪ψ k, refl4 (uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))⟫_ℝ = _
      rw [← inner_refl4, hrf, real_inner_smul_left]
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [e1, e2]
    have e3 : ∀ s σ A B : ℝ, (s * σ * (ε * A) - ε * B) / (Real.sqrt 3 * J / 18) =
        ε * ((s * σ * A - B) / (Real.sqrt 3 * J / 18)) := by
      intro s σ A B; ring
    rw [e3, abs_mul, hεa, one_mul]
    exact key

end G2S1W
