/-
G2S1.W3E5e (W3d;: (E5) of Lemma A.4 at N = 4, all five edge types and every distance.
-/
import G2S1.W3E5d

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-! ### The inputs at N = 4 -/

set_option maxHeartbeats 400000 in
theorem vfacts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
    (∀ v, ‖MXw 4 J v‖ ≤ 11 / 10 * ‖v‖) ∧
    (∀ p, p ∈ H4 4 → ‖Qw 4 (TX 4 J p)‖ ≤ J ^ 2 * ‖p‖) ∧
    (∀ p, p ∈ H4 4 → ‖Qw 4 (Top 4 J p)‖ ≤ J ^ 2 * ‖p‖) ∧
    (∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ 1) ∧
    |(lam 4 J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| ≤ 17 / 1000 * J ^ 8 ∧ 1 ≤ lam 4 J 1 := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hJ' : J ≤ 1 := by linarith
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by
    have := mul_le_mul hJ2 hJ1 hJ.le (by norm_num)
    have e : J ^ 3 = J ^ 2 * J := by ring
    linarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, -, -, -, -⟩ := e2_facts4 hJ hJ1 0
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; linarith
  have he0 : 0 < Real.exp (2 * J) := Real.exp_pos _
  have hk0p := e1_kap0_nonneg hN hJ
  have hk1p := e1_kap1_nonneg hN hJ
  have hk0 : kap0 4 J ≤ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsk0 2
    rw [Real.sq_sqrt hk0p] at h
    norm_num at h; linarith
  have hk1 : kap1 4 J ≤ 2 := le_trans hk10 hk0
  have he2 : Real.exp (2 * J) ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ he0.le he 2
    norm_num at h; linarith
  -- T_{X,4}
  have hKX : ∀ v, ‖MXw 4 J v‖ ≤ 11 / 10 * ‖v‖ := fun v => by
    refine (MXw_norm_le hN hJ hJ' hk21 hk10 v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have := mul_le_mul hsk0 (mul_le_mul he hsk0 (Real.sqrt_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    linarith
  -- the couplings
  have hA : ‖Qw 4 (XVop 4 J (eL 4 0))‖ ≤ Real.exp (2 * J) := by
    refine (norm_Qw_le hN _).trans ?_
    have hv : ‖vJ 4 J * XC 4‖ ≤ Real.exp (2 * J) := by
      have h0 := norm_vJXc hN hJ.le 0
      rwa [zero_smul, sub_zero, abs_zero, add_zero, mul_one] at h0
    show ‖mop (mu3 4) (vJ 4 J * XC 4) (eL 4 0)‖ ≤ _
    refine (norm_mop_apply_le _ _).trans ?_
    rw [(eL_orthonormal' hN).1 0, mul_one]; exact hv
  have hCX : ∀ p, p ∈ H4 4 → ‖Qw 4 (TX 4 J p)‖ ≤ J ^ 2 * ‖p‖ := fun p hp => by
    refine (Qw_TX_H4 hN hJ hJ' _ hA p hp).trans ?_
    have h1 : kap0 4 J * Real.exp (2 * J) ^ 2 ≤ 2 * 2 := mul_le_mul hk0 he2 (sq_nonneg _) (by norm_num)
    have h2 : kap1 4 J * Real.exp (2 * J) ^ 2 ≤ 2 * 2 := mul_le_mul hk1 he2 (sq_nonneg _) (by norm_num)
    have hs : Real.sqrt (kap0 4 J * Real.exp (2 * J) ^ 2 + kap1 4 J * Real.exp (2 * J) ^ 2) ≤ 19 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    calc Real.sqrt (kap2 4 J) * (Real.sqrt (kap0 4 J * Real.exp (2 * J) ^ 2 + kap1 4 J * Real.exp (2 * J) ^ 2) * ‖p‖)
        ≤ J ^ 2 / 19 * (19 * ‖p‖) :=
          mul_le_mul hs2 (mul_le_mul_of_nonneg_right hs (norm_nonneg p)) (by positivity) (by positivity)
      _ = J ^ 2 * ‖p‖ := by ring
  have hCT : ∀ p, p ∈ H4 4 → ‖Qw 4 (Top 4 J p)‖ ≤ J ^ 2 * ‖p‖ := fun p hp => by
    refine (Qw_T_H4 hN hJ hJ' p hp).trans ?_
    have hr0 : 0 ≤ rho2 J := by unfold rho2; linarith [Real.add_one_le_exp (2 * J)]
    have hr1 : rho2 J ≤ 1 := by linarith
    have hr2 : rho2 J ^ 2 ≤ 1 := by nlinarith
    have hq : 2 * J + rho2 J ≤ 2 := by linarith
    have hq2 : (2 * J + rho2 J) ^ 2 ≤ 4 := by nlinarith
    have h1 : kap0 4 J * rho2 J ^ 2 ≤ 2 * 1 := mul_le_mul hk0 hr2 (sq_nonneg _) (by norm_num)
    have h2 : kap1 4 J * (2 * J + rho2 J) ^ 2 ≤ 2 * 4 := mul_le_mul hk1 hq2 (sq_nonneg _) (by norm_num)
    have hs : Real.sqrt (kap0 4 J * rho2 J ^ 2 + kap1 4 J * (2 * J + rho2 J) ^ 2) ≤ 19 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    calc Real.sqrt (kap2 4 J) * (Real.sqrt (kap0 4 J * rho2 J ^ 2 + kap1 4 J * (2 * J + rho2 J) ^ 2) * ‖p‖)
        ≤ J ^ 2 / 19 * (19 * ‖p‖) :=
          mul_le_mul hs2 (mul_le_mul_of_nonneg_right hs (norm_nonneg p)) (by positivity) (by positivity)
      _ = J ^ 2 * ‖p‖ := by ring
  -- the eigenvalues
  have hμk : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ 1 := by
    intro k hk
    obtain ⟨-, -, hb3, -⟩ := lemA2_b hJ hJ1 hM
    have h := hb3 k hk
    obtain ⟨hκl, hκu⟩ := kapE_bounds hJ hJ1
    have hκ0 : 0 < kapE 4 J := lt_of_lt_of_le (by positivity) hκl
    rw [abs_le] at h
    have hr0 : 0 ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J := by linarith
    have hr2 : hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J ≤ 2 := by linarith
    have e : hM.eigenvalues finrank_euclideanSpace_fin k =
        kapE 4 J * (hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J) := by field_simp
    have hm := mul_le_mul hκu hr2 hr0 (by positivity)
    have hm0 := mul_nonneg hκ0.le hr0
    rw [abs_le]; constructor <;> linarith
  obtain ⟨a1, -, -, -⟩ := lemA2_a hJ hJ1 hM
  obtain ⟨l1, -, -⟩ := errE0_lam (N := 4) (Or.inr rfl) hJ hJ1 hM
  rw [cLam1_4] at l1
  have hl : 1 ≤ lam 4 J 1 := hlam1
  have hμ0 : 1 ≤ hM.eigenvalues finrank_euclideanSpace_fin 0 := by have := sq_nonneg J; linarith
  have hΛ : |(lam 4 J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| ≤ 17 / 1000 * J ^ 8 := by
    rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm]
    have hp : 1 ≤ |lam 4 J 1 * hM.eigenvalues finrank_euclideanSpace_fin 0| := by
      rw [abs_of_pos (by positivity)]
      have := mul_le_mul hl hμ0 (by norm_num) (by linarith)
      linarith
    exact (div_le_self (abs_nonneg _) hp).trans l1
  exact ⟨hKX, hCX, hCT, hμk, hΛ, hl⟩

theorem kfacts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw 4 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (k : Fin 4) (hk : k ≠ 0) :
    phi 4 J (k.val + 1) ∈ Hinv 4 ∧ ‖phi 4 J (k.val + 1)‖ = 1 ∧
    ‖G2Num.Eigen.perpPart (ψ k) (coordw 4 (phi 4 J (k.val + 1)))‖ ≤ 123 / 10 * J ^ 3 ∧
    ‖Qw 4 (phi 4 J (k.val + 1))‖ ≤ 415 / 1000 * J ^ 2 := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hg := S0op_good hN hJ
  obtain ⟨hinj, -, -⟩ := spec4 hJ hJ1 hM
  obtain ⟨sk, hsk, hek⟩ := ebasis_eq_pm hM ψ hon heig k (fun j hj => hinj j k hj)
  obtain ⟨-, wk⟩ := errE0_w4 hJ hJ1 hM
  obtain ⟨-, c2⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (fun h => hk (Fin.ext h))
  have hk4 := k.isLt
  refine ⟨dPhi_mem hN hJ _, ?_, ?_, ?_⟩
  · exact (dPhi_unit_or_zero _ hg k.val).resolve_left (dPhi_ne_zero_of_dec _ hg k.val (lam_dec4 hJ hJ1 k.val k.isLt))
  · have h := wk k hk
    rw [cW_4, hek, perpPart_pm _ _ sk hsk, coordw_Pw hN] at h
    exact h
  · have h := c2 (k.val + 1) (by omega) (by omega)
    rwa [cChi_4] at h

theorem p1facts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw 4 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) :
    ‖coordw 4 (G2S4a.phi1 4 J) - (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) • ψ 0‖ ≤
      28 / 1000 * J ^ 8 ∧ ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  obtain ⟨hinj, -, -⟩ := spec4 hJ hJ1 hM
  obtain ⟨s0, hs0, he0⟩ := ebasis_eq_pm hM ψ hon heig 0 (fun j hj => hinj j 0 hj)
  obtain ⟨w0, -⟩ := errE0_w4 hJ hJ1 hM
  rw [cW1_4, he0, perpPart_pm _ _ s0 hs0, coordw_Pw hN] at w0
  have w0' : ‖G2Num.Eigen.perpPart (ψ 0) (coordw 4 (G2S4a.phi1 4 J))‖ ≤ 17 / 1000 * J ^ 8 := w0
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have c1' : ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := c1
  obtain ⟨-, -, hφ1, -, -, -⟩ := e2_facts4 hJ hJ1 0
  have h := coord_phi1_close hN hJ hφ1 (ψ 0) (hon.1 0)
  have h8 := pow_pos hJ 8
  have hp := G2Num.WeakF0Chain.psihat_N4 hJ hJ1 (norm_nonneg _) (w0'.trans (by linarith)) (norm_nonneg _) c1'
  exact ⟨h.trans (by linarith), c1'⟩

/-! ### The comparison of every coordinate with its model value at N = 4 -/

theorem e5_cmp_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw 4 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k)
    (hr1 : refl4 (ψ 1) = ψ 1) (hr2 : refl4 (ψ 2) = -ψ 2) (hr3 : refl4 (ψ 3) = ψ 3)
    (ty : EType) (i : ℕ) (k : Fin 4) (hk : k ≠ 0) :
    |((if 0 ≤ ⟪ψ k, coordw 4 (phi 4 J (k.val + 1))⟫_ℝ then 1 else -1) *
          (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 4 J ty i (k.val + 1) -
        ⟪ψ k, mvec 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0) ty⟫_ℝ) / (J / 16)| ≤
      164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hσ : (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) = 1 ∨
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) = -1 := by
    split_ifs <;> simp
  obtain ⟨hφH, hφ1, hW, hX⟩ := kfacts4 hJ hJ1 hM ψ hon heig k hk
  obtain ⟨ht, hX1⟩ := p1facts4 hJ hJ1 hM ψ hon heig
  obtain ⟨hKX, hCX, hCT, hμ, hΛ, hl⟩ := vfacts4 hJ hJ1 hM
  obtain ⟨hρl, hρu⟩ := rho_bounds4 hJ hJ1
  have hρ0 : 0 ≤ rhoE 4 J := le_trans (by positivity) hρl
  have hg := S0op_good hN hJ
  obtain ⟨-, heps⟩ := errE1 (N := 4) (Or.inr rfl) hJ hJ1
  rw [cEps_4] at heps
  have hl1 := lam1_pos hN hJ
  have hd := lam_dec4 hJ hJ1 0 (by norm_num)
  have hl0 : 0 ≤ lam 4 J 2 / lam 4 J 1 := div_nonneg (dLam_nonneg _ hg 1) hl1.le
  have hlr : lam 4 J 2 / lam 4 J 1 ≤ 1 := by
    show dLam (S0op 4 J) 1 / dLam (S0op 4 J) 0 ≤ 1
    rw [div_le_one hl1]; exact hd.le
  have hE : ∀ (ty' : EType) (i' : ℕ), ‖epsL 4 J ty' i'‖ ≤ 102 / 1000 * J ^ 4 := fun ty' i' =>
    calc ‖epsL 4 J ty' i'‖ ≤ (lam 4 J 2 / lam 4 J 1) ^ pos ty' i' * (102 / 1000 * J ^ 4) := heps ty' i'
      _ ≤ 1 * (102 / 1000 * J ^ 4) := mul_le_mul_of_nonneg_right (pow_le_one₀ hl0 hlr) (by positivity)
      _ = 102 / 1000 * J ^ 4 := one_mul _
  have hU : ∀ (ty' : EType) (i' : ℕ), ‖uTil 4 J ty' i'‖ ≤ 181 / 1000 * J := fun ty' i' => by
    have := errE3 (N := 4) (Or.inr rfl) hJ hJ1 ty' i'; rwa [cU_4] at this
  have hQ : ∀ (ty' : EType) (i' : ℕ), ‖Qw 4 (uTil 4 J ty' i')‖ ≤ 45 / 100 * J ^ 3 := fun ty' i' => by
    have h := errE2 (N := 4) (Or.inr rfl) hJ hJ1 ty' i'
    have h3 := pow_pos hJ 3
    split_ifs at h
    · rwa [cE2h_4] at h
    · rw [cE2v_4] at h; linarith
  have hDk : ∀ τ : Fin 3, ‖Drow τ (ψ k)‖ ≤ 1 := fun τ => (norm_Drow_le τ (ψ k)).trans (hon.1 k).le
  -- the horizontal types
  have hor : ∀ (ty' : EType) (τ : Fin 3), L1 4 J ty' i = Khalf 4 J (chainVec 4 J i) →
      LE 4 J ty' i = RKhalf 4 J τ (chainVec 4 J i) →
      |((if 0 ≤ ⟪ψ k, coordw 4 (phi 4 J (k.val + 1))⟫_ℝ then 1 else -1) *
          (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) *
            ⟪phi 4 J (k.val + 1), uTil 4 J ty' i⟫_ℝ -
          ⟪ψ k, cvec (rhoE 4 J) (Drow τ) (ψ 0) (ψ 0)⟫_ℝ) / (J / 16)| ≤
        164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J := by
    intro ty' τ hL1 hLE
    obtain ⟨hu, hC⟩ := hor_facts4 hJ hJ1 τ i
    have hu' : ⟪G2S4a.phi1 4 J, L1 4 J ty' i⟫_ℝ ≠ 0 := by rw [hL1]; exact abs_pos.mp hu
    exact e5_scale_hor_N4 hJ hJ1 hρ0 hρu hJ.le le_rfl (norm_nonneg _) (hDk τ) (norm_nonneg _) ht (norm_nonneg _)
      (hE ty' i) (norm_nonneg _) hX (norm_nonneg _) hW (norm_nonneg _) (hU ty' i) (norm_nonneg _) (hQ ty' i)
      (e5_hor_gen hN hJ ty' τ i hL1 hLE hu' ψ hon k hk _ hφH hφ1 _ hσ J hC hρ0)
  -- the vertical form
  obtain ⟨hu, hca, hcb⟩ := ver_facts4 hJ hJ1 i
  have ver : ∀ (c : ℝ) (x : Lp ℝ 2 (mu3 4)),
      x = (⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ)⁻¹ •
        Khalf 4 J (mop (mu3 4) (vJ 4 J * (XC 4 - c • 1)) (Khalf 4 J ((Top 4 J ^ i) (bvec 4 J)))) →
      x ∈ Hinv 4 → |c| ≤ 11 / 10 → ‖x‖ ≤ 181 / 1000 * J → ‖Qw 4 x‖ ≤ 45 / 100 * J ^ 3 →
      |((if 0 ≤ ⟪ψ k, coordw 4 (phi 4 J (k.val + 1))⟫_ℝ then 1 else -1) *
          (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) * ⟪phi 4 J (k.val + 1), x⟫_ℝ -
          ⟪ψ k, uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)⟫_ℝ) / (J / 16)| ≤
        164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J := by
    intro c x hx hxH hc hxn hxq
    exact e5_scale_ver_N4 hJ hJ1 hρl hρu (by norm_num) le_rfl (abs_nonneg _) hΛ (by norm_num) le_rfl
      (abs_nonneg _) (hμ k hk) (sq_nonneg J) le_rfl (sq_nonneg J) le_rfl (norm_nonneg _) ht (norm_nonneg _)
      (hE EType.t i) (norm_nonneg _) hX1 (norm_nonneg _) hX (norm_nonneg _) hW (norm_nonneg _) hxn
      (norm_nonneg _) hxq
      (e5_ver_gen hN hJ i c x hx hxH hu hM ψ hon heig k hk _ hφH hφ1 _ hσ (11 / 10) (J ^ 2) (J ^ 2) (11 / 10)
        hKX (sq_nonneg J) (sq_nonneg J) hCX hCT hc hl)
  cases ty with
  | t => exact hor EType.t 0 (L1_t hN hJ i) rfl
  | h => exact hor EType.h 1 (L1_h hN hJ i) rfl
  | bb => exact hor EType.bb 2 (L1_bb hN hJ i) rfl
  | a => exact ver _ _ (uTil_a_eq i) (uTil_mem hN hJ EType.a i) hca (hU EType.a i) (hQ EType.a i)
  | b =>
    obtain ⟨-, hp2, hp3, hp4⟩ := errE0_parity (N := 4) (Or.inr rfl) hJ hJ1
    obtain ⟨ε, hε, hfl, hrf⟩ := par_k ψ hp2 hp3 hp4 hr1 hr2 hr3 k hk
    have hx : flipL 4 (uTil 4 J EType.b i) = (⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ)⁻¹ •
        Khalf 4 J (mop (mu3 4) (vJ 4 J * (XC 4 - (⟪G2S4a.phi1 4 J, TY 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ /
          ⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ) • 1)) (Khalf 4 J ((Top 4 J ^ i) (bvec 4 J)))) := by
      rw [uTil_b_eq, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ, flipL_Tpow_b hN hJ]
    have key := ver _ _ hx (flipL_mem _ (uTil_mem hN hJ EType.b i)) hcb
      (by rw [flipL_norm]; exact hU EType.b i) (by rw [← flipL_Qw hN, flipL_norm]; exact hQ EType.b i)
    have e1 : ahat 4 J EType.b i (k.val + 1) = ε * ⟪phi 4 J (k.val + 1), flipL 4 (uTil 4 J EType.b i)⟫_ℝ := by
      unfold ahat
      rw [← flipL_inner (phi 4 J (k.val + 1)) (uTil 4 J EType.b i), hfl, real_inner_smul_left]
    have e2 : ⟪ψ k, mvec 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0) EType.b⟫_ℝ =
        ε * ⟪ψ k, uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)⟫_ℝ := by
      show ⟪ψ k, refl4 (uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))⟫_ℝ = _
      rw [← inner_refl4, hrf, real_inner_smul_left]
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [e1, e2]
    have e3 : ∀ s σ A B : ℝ, (s * σ * (ε * A) - ε * B) / (J / 16) = ε * ((s * σ * A - B) / (J / 16)) := by
      intro s σ A B; ring
    rw [e3, abs_mul, hεa, one_mul]
    exact key

end G2S1W
