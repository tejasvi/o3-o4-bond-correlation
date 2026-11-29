/-
G2S1.W3E2f (W3c;: (E2) for the horizontal edge types at N = 4: ‖Q_wũ‖ ≤ 0.45J³
(the paper's §A.5 value; here ≤ 0.225J³, with the level-≥2 coefficient bound 0.11J of W3E2b).
-/
import G2S1.W3E2e

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

/-- ‖P_1 φ_1‖ ≤ 0.176801 J² at N = 4 (as in errE1_N4) -/
theorem phi1_P_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ‖Pw 4 (G2S4a.phi1 4 J) - ⟪eL 4 0, G2S4a.phi1 4 J⟫_ℝ • eL 4 0‖ ≤ 176801 / 1000000 * J ^ 2 ∧
      99996 / 100000 ≤ |⟪eL 4 0, G2S4a.phi1 4 J⟫_ℝ| := by
  have hN : 2 ≤ 4 := by norm_num
  have hM := Mw_isSymmetric (N := 4) hN hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp2 := pow_pos hJ 2
  have hp4 := pow_pos hJ 4
  have hg := S0op_good hN hJ
  have hφ1 : ‖G2S4a.phi1 4 J‖ = 1 :=
    (dPhi_unit_or_zero _ hg 0).resolve_left (dPhi_ne_zero_of_dec _ hg 0 (lam_dec4 hJ hJ1 0 (by norm_num)))
  obtain ⟨hinj, -, -⟩ := spec4 hJ hJ1 hM
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -⟩ := lemA2_c hJ hJ1 hM
  obtain ⟨s, hs, he⟩ := ebasis_eq_pm hM ψ hon heig 0 (fun j hj => hinj j 0 hj)
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hB : ‖v4 0 ((hM.eigenvectorBasis finrank_euclideanSpace_fin 0) 1)
      ((hM.eigenvectorBasis finrank_euclideanSpace_fin 0) 2) ((hM.eigenvectorBasis finrank_euclideanSpace_fin 0) 3)‖ ≤
      1768 / 10000 * J ^ 2 := by
    refine ev0_bound _ (ψ 0) s β γ _ hs he hψ0 (by positivity) ?_
    have hb2 : β ^ 2 ≤ (J ^ 2 / 8 * (10001 / 10000)) ^ 2 := pow_le_pow_left₀ hβ0 bu 2
    have hg2 : γ ^ 2 ≤ (J ^ 3 / 32 * (10003 / 10000)) ^ 2 := pow_le_pow_left₀ hγ0 gu 2
    have hJ6 : J ^ 4 * J ^ 2 ≤ J ^ 4 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp4.le
    nlinarith [hb2, hg2, hJ6]
  obtain ⟨w0, -⟩ := errE0_w4 hJ hJ1 hM
  rw [cW1_4] at w0
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have hen : ‖hM.eigenvectorBasis finrank_euclideanSpace_fin 0‖ = 1 :=
    (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 0
  obtain ⟨hP, hx0⟩ := phi1_geom hN (G2S4a.phi1 4 J) (dPhi_mem hN hJ 0) hφ1 _ hen _ _ _ hB w0 c1
  have hJ82 : J ^ 2 * J ^ 6 ≤ J ^ 2 * (1 / 1000000000000) :=
    mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hJ 6]) hp2.le
  exact ⟨hP.trans (by nlinarith [hJ82]), le_trans (by nlinarith [hJ82]) hx0⟩

/-- the per-N facts behind (E2) at N = 4 -/
theorem e2_facts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) :
    Real.sqrt (kap0 4 J) ≤ 100002 / 100000 ∧ 1 ≤ dLam (S0op 4 J) 0 ∧ ‖G2S4a.phi1 4 J‖ = 1 ∧
    9999 / 10000 ≤ |⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ| ∧ (∀ m, ‖epsL 4 J EType.t m‖ ≤ 102 / 1000 * J ^ 4) ∧
    ‖RKhalf 4 J τ (G2S4a.phi1 4 J)‖ ≤
      25001 / 100000 * J + 25002 / 100000 * (176801 / 1000000 * J ^ 2) + 11 / 100 * J * (103 / 1000 * J ^ 4) := by
  have hN : 2 ≤ 4 := by norm_num
  have hM := Mw_isSymmetric (N := 4) hN hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  obtain ⟨-, hK⟩ := kbounds4 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K4] at hU0 hU1
  have hsk0 : Real.sqrt (kap0 4 J) ≤ 100002 / 100000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have : kap0 4 J ≤ (1000013 / 1000000) ^ 3 := pow_le_pow_left₀ (kConc_pos hN 0 hJ).le hU0 3
    nlinarith
  have hlam1 : 1 ≤ dLam (S0op 4 J) 0 := by
    obtain ⟨l1, -, -⟩ := errE0_lam (N := 4) (Or.inr rfl) hJ hJ1 hM
    obtain ⟨a1, -, -, -⟩ := lemA2_a hJ hJ1 hM
    rw [cLam1_4, abs_le] at l1
    have h8 : J ^ 8 ≤ J ^ 2 := pow_le_pow_of_le_one hJ.le hJ' (by norm_num)
    show 1 ≤ lam 4 J 1
    nlinarith [l1.1]
  have hg := S0op_good hN hJ
  have hφ1 : ‖G2S4a.phi1 4 J‖ = 1 :=
    (dPhi_unit_or_zero _ hg 0).resolve_left (dPhi_ne_zero_of_dec _ hg 0 (lam_dec4 hJ hJ1 0 (by norm_num)))
  obtain ⟨hb, heps⟩ := errE1 (N := 4) (Or.inr rfl) hJ hJ1
  rw [cEps_4] at heps
  have hE : ∀ m, ‖epsL 4 J EType.t m‖ ≤ 102 / 1000 * J ^ 4 := by
    intro m
    have hd := lam_dec4 hJ hJ1 0 (by norm_num)
    have hl1 := lam1_pos hN hJ
    have hl0 : 0 ≤ lam 4 J 2 / lam 4 J 1 := div_nonneg (dLam_nonneg _ hg 1) hl1.le
    have hl : lam 4 J 2 / lam 4 J 1 ≤ 1 := by
      show dLam (S0op 4 J) 1 / dLam (S0op 4 J) 0 ≤ 1
      rw [div_le_one hl1]; exact hd.le
    calc ‖epsL 4 J EType.t m‖ ≤ (lam 4 J 2 / lam 4 J 1) ^ pos EType.t m * (102 / 1000 * J ^ 4) := heps EType.t m
      _ ≤ 1 * (102 / 1000 * J ^ 4) := mul_le_mul_of_nonneg_right (pow_le_one₀ hl0 hl) (by positivity)
      _ = 102 / 1000 * J ^ 4 := one_mul _
  obtain ⟨hc0, hcM⟩ := cR_sIdx hN hJ hJ' τ _ _ hU0 hU1
  have hc0' : |cR 4 J τ (sIdx 0)| ≤ 25001 / 100000 * J := by
    have h2 : cR 4 J τ (sIdx 0) ^ 2 ≤ (25001 / 100000 * J) ^ 2 := by
      push_cast at hc0
      have : J ^ 2 * cR 4 J τ (sIdx 0) ^ 2 ≤ J ^ 2 * (25001 / 100000 * J) ^ 2 := by nlinarith [hc0]
      exact le_of_mul_le_mul_left this hp2
    rw [← sq_abs] at h2
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2
  have hM' : ∀ i : Fin 4, i ≠ 0 → |cR 4 J τ (sIdx i)| ≤ 25002 / 100000 := by
    intro i hi
    have h := hcM i hi
    push_cast at h
    have h2 : cR 4 J τ (sIdx i) ^ 2 ≤ (25002 / 100000) ^ 2 := by
      have : J ^ 2 * cR 4 J τ (sIdx i) ^ 2 ≤ J ^ 2 * (25002 / 100000) ^ 2 := by
        have hJ4 : J ^ 2 * J ^ 2 ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
        nlinarith [h]
      exact le_of_mul_le_mul_left this hp2
    rw [← sq_abs] at h2
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2
  obtain ⟨hP, -⟩ := phi1_P_N4 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have hR := RKhalf_norm_H hN hJ τ (25002 / 100000) (11 / 100 * J) (by norm_num) hM' (by positivity)
    (cR_le4 hJ hJ1 τ) (G2S4a.phi1 4 J) (dPhi_mem hN hJ 0)
  have hφ0 : |⟪eL 4 0, G2S4a.phi1 4 J⟫_ℝ| ≤ 1 := (abs_e0_le hN _).trans hφ1.le
  refine ⟨hsk0, hlam1, hφ1, hb, hE, hR.trans ?_⟩
  have t1 := mul_le_mul hc0' hφ0 (abs_nonneg _) (by positivity)
  have t2 := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 25002 / 100000)
  have c1' : ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := c1
  have t3 := mul_le_mul_of_nonneg_left c1' (by positivity : (0 : ℝ) ≤ 11 / 100 * J)
  linarith

set_option maxHeartbeats 1000000 in
/-- **(E2), horizontal types, N = 4** -/
theorem e2_hor_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 4 J ty i = Khalf 4 J (chainVec 4 J i)) (hLE : LE 4 J ty i = RKhalf 4 J τ (chainVec 4 J i)) :
    ‖Qw 4 (uTil 4 J ty i)‖ ≤ 45 / 100 * J ^ 3 := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  obtain ⟨-, -, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, hRφ⟩ := e2_facts4 hJ hJ1 τ
  obtain ⟨hP, -⟩ := phi1_P_N4 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have hρ := rho2_le hJ.le hJ1
  have hρ0 := rho2_nonneg hJ.le
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  set Rφ := 25001 / 100000 * J + 25002 / 100000 * (176801 / 1000000 * J ^ 2) + 11 / 100 * J * (103 / 1000 * J ^ 4)
    with hRφdef
  have hRφu : Rφ ≤ 2506 / 10000 * J := by
    rw [hRφdef]
    have a1 : J ^ 2 ≤ J * (1 / 100) := by nlinarith
    have a2 : J * (103 / 1000 * J ^ 4) ≤ J * (103 / 1000 * (1 / 100000000)) := by
      have : J ^ 4 ≤ 1 / 100000000 := by nlinarith
      exact mul_le_mul_of_nonneg_left (by linarith) hJ.le
    nlinarith
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hKy : Khalf 4 J (chainVec 4 J 0) = bvec 4 J := rfl
    have hy : chainVec 4 J 0 = Vop 4 J (eL 4 0) := rfl
    have hu : 0 < |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J 0)⟫_ℝ| := by rw [hKy]; linarith
    have hY : ‖chainVec 4 J 0‖ ≤ (Real.exp (2 * J) / (9999 / 10000)) *
        |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J 0)⟫_ℝ| := by
      rw [hKy, hy]
      have h1 : ‖Vop 4 J (eL 4 0)‖ ≤ Real.exp (2 * J) := by
        refine ((Vop 4 J).le_opNorm _).trans ?_
        rw [(eL_orthonormal' hN).1 0, mul_one]; exact norm_Vop_le hJ.le
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      nlinarith [Real.exp_pos (2 * J)]
    have hQ : ‖Qw 4 (chainVec 4 J 0)‖ ≤ (rho2 J / (9999 / 10000)) *
        |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J 0)⟫_ℝ| := by
      rw [hKy, hy]
      refine (Qw_Vop_e0 hN hJ.le).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      nlinarith
    have h := e2_hor_core hN hJ ty τ 0 hL1 hLE (11 / 100 * J) (by positivity) (cR_le4 hJ hJ1 τ) hJ' Rφ _ _ (J ^ 2 / 19)
      hRφ hu hY hQ hs2 (by positivity)
    refine h.trans ?_
    -- (0.11 J + Rφ e^{2J}/0.9999 J²/19) ρ_2/0.9999 ≤ 0.45 J³
    have hA : 11 / 100 * J + Rφ * (Real.exp (2 * J) / (9999 / 10000)) * (J ^ 2 / 19) ≤ 111 / 1000 * J := by
      rw [hexp]
      have : Rφ * ((1 + 2 * J + rho2 J) / (9999 / 10000)) * (J ^ 2 / 19) ≤
          2506 / 10000 * J * (103 / 100) * (J ^ 2 / 19) := by
        have hr : (1 + 2 * J + rho2 J) / (9999 / 10000) ≤ 103 / 100 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith
        have hRφ0 : 0 ≤ Rφ := by rw [hRφdef]; positivity
        calc Rφ * ((1 + 2 * J + rho2 J) / (9999 / 10000)) * (J ^ 2 / 19)
            ≤ (2506 / 10000 * J) * (103 / 100) * (J ^ 2 / 19) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul hRφu hr (by positivity) (by positivity)
          _ = _ := by ring
      nlinarith [this]
    have hB : rho2 J / (9999 / 10000) ≤ 20180 / 10000 * J ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    calc (11 / 100 * J + Rφ * (Real.exp (2 * J) / (9999 / 10000)) * (J ^ 2 / 19)) * (rho2 J / (9999 / 10000))
        ≤ (111 / 1000 * J) * (20180 / 10000 * J ^ 2) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = 223998 / 1000000 * J ^ 3 := by ring
      _ ≤ 45 / 100 * J ^ 3 := by linarith [pow_pos hJ 3]
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hbne : ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ ≠ 0 := by intro h0; rw [h0, abs_zero] at hb; norm_num at hb
    have hsplit := Tpow_b_split hN hJ m hbne
    set u' := dLam (S0op 4 J) 0 ^ m * ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ with hu'
    have hl1 := lam1_pos hN hJ
    have hKy : Khalf 4 J (chainVec 4 J (m + 1)) = (Top 4 J ^ (m + 1)) (bvec 4 J) := Khalf_chainVec hN hJ (m + 1)
    have hu1 : ⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J (m + 1))⟫_ℝ = dLam (S0op 4 J) 0 * u' := by
      rw [hKy, hu']
      have := u1_eq hN hJ EType.t (m + 1)
      rw [show u1 4 J EType.t (m + 1) = ⟪G2S4a.phi1 4 J, (Top 4 J ^ (m + 1)) (bvec 4 J)⟫_ℝ from rfl] at this
      rw [this]; show dLam (S0op 4 J) 0 ^ (m + 1) * _ = _; ring
    have hu'0 : 0 < |u'| := by
      rw [hu', abs_mul, abs_pow, abs_of_pos hl1]; exact mul_pos (pow_pos hl1 _) (by linarith)
    have huabs : |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J (m + 1))⟫_ℝ| = dLam (S0op 4 J) 0 * |u'| := by
      rw [hu1, abs_mul, abs_of_pos hl1]
    have hu : 0 < |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J (m + 1))⟫_ℝ| := by rw [huabs]; positivity
    have hyeq : chainVec 4 J (m + 1) = Vop 4 J (Khalf 4 J (u' • (G2S4a.phi1 4 J + epsL 4 J EType.t m))) := by
      rw [chainVec_succ' hN hJ m, hsplit]
    have hφH := dPhi_mem hN hJ 0
    have hεH : epsL 4 J EType.t m ∈ Hinv 4 := by
      have h := (Hinv 4).sub_mem (Top_pow_mem hN hJ m _ (bvec_mem hN hJ)) ((Hinv 4).smul_mem u' hφH)
      have e : epsL 4 J EType.t m = u'⁻¹ • ((Top 4 J ^ m) (bvec 4 J) - u' • G2S4a.phi1 4 J) := by
        rw [hsplit, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (abs_pos.mp hu'0), one_smul]
      rw [e]; exact (Hinv 4).smul_mem _ h
    obtain ⟨-, hk10, -, -, -⟩ := kap_facts4 hJ hJ1
    have hhH : u' • (G2S4a.phi1 4 J + epsL 4 J EType.t m) ∈ Hinv 4 :=
      (Hinv 4).smul_mem _ ((Hinv 4).add_mem hφH hεH)
    have hEm := hE m
    have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
    have hnh : ‖u' • (G2S4a.phi1 4 J + epsL 4 J EType.t m)‖ ≤ |u'| * (1 + 102 / 1000 * J ^ 4) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [hφ1]; linarith)) (abs_nonneg _)
    have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
    have hlamu : |u'| ≤ dLam (S0op 4 J) 0 * |u'| := le_mul_of_one_le_left (abs_nonneg _) hlam1
    have hY : ‖chainVec 4 J (m + 1)‖ ≤ (103 / 100) * |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J (m + 1))⟫_ℝ| := by
      rw [huabs, hyeq]
      have h1 := ((Vop 4 J).le_opNorm (Khalf 4 J (u' • (G2S4a.phi1 4 J + epsL 4 J EType.t m)))).trans
        (mul_le_mul_of_nonneg_right (norm_Vop_le hJ.le) (norm_nonneg _))
      have h2 := Khalf_norm_le0 hN hJ hJ' hk21 hk10 _ hhH
      have h3 : ‖Khalf 4 J (u' • (G2S4a.phi1 4 J + epsL 4 J EType.t m))‖ ≤
          100002 / 100000 * (|u'| * (1 + 102 / 1000 * J ^ 4)) :=
        h2.trans (mul_le_mul hsk0 hnh (norm_nonneg _) (by norm_num))
      have h4 := mul_le_mul he h3 (norm_nonneg _) (by norm_num)
      have hJ4u : J ^ 4 * |u'| ≤ 1 / 100000000 * |u'| := mul_le_mul_of_nonneg_right hJ4 (abs_nonneg _)
      linarith [h1, h4, hJ4u, hlamu, abs_nonneg u']
    have hQ : ‖Qw 4 (chainVec 4 J (m + 1))‖ ≤ (2025 / 1000 * J ^ 2) *
        |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J (m + 1))⟫_ℝ| := by
      rw [huabs, hyeq]
      have h := Qw_V_Khalf_split hN hJ hJ' u' _ _ hφH hεH hφ1 (176801 / 1000000 * J ^ 2) (103 / 1000 * J ^ 4)
        (102 / 1000 * J ^ 4) hP c1 hEm
      refine h.trans ?_
      have hρ' : rho2 J ≤ 20178 / 10000 * J ^ 2 := by nlinarith
      have h1E : 1 + 102 / 1000 * J ^ 4 ≤ 100001 / 100000 := by nlinarith
      have t1 : Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) * rho2 J ≤
          100002 / 100000 * (100001 / 100000) * (20178 / 10000 * J ^ 2) :=
        mul_le_mul (mul_le_mul hsk0 h1E (by positivity) (by norm_num)) hρ' hρ0 (by norm_num)
      have hc2 : 2 * J + rho2 J ≤ 203 / 100 * J := by nlinarith
      have hPE : 176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4 ≤ 177 / 1000 * J ^ 2 := by nlinarith
      have t2 : Real.sqrt (kap1 4 J) * ((2 * J + rho2 J) * (176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4)) ≤
          25001 / 100000 * J * ((203 / 100 * J) * (177 / 1000 * J ^ 2)) :=
        mul_le_mul hs1 (mul_le_mul hc2 hPE (by positivity) (by positivity)) (by positivity) (by positivity)
      have hXE : 103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4 ≤ 205 / 1000 * J ^ 4 := by linarith
      have t3 : Real.exp (2 * J) * (Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4)) ≤
          10203 / 10000 * ((J ^ 2 / 19) * (205 / 1000 * J ^ 4)) :=
        mul_le_mul he (mul_le_mul hs2 hXE (by positivity) (by positivity)) (by positivity) (by norm_num)
      have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
        calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
          _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
      have hJ62 : J ^ 6 ≤ J ^ 2 * (1 / 100000000) := by
        calc J ^ 6 = J ^ 2 * J ^ 4 := by ring
          _ ≤ J ^ 2 * (1 / 100000000) := mul_le_mul_of_nonneg_left hJ4 hp2.le
      have hBn : Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) * rho2 J +
          Real.sqrt (kap1 4 J) * ((2 * J + rho2 J) * (176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4)) +
          Real.exp (2 * J) * (Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4)) ≤
          2025 / 1000 * J ^ 2 := by linarith [t1, t2, t3, hJ42, hJ62]
      have hB0 : 0 ≤ 2025 / 1000 * J ^ 2 := by positivity
      calc |u'| * _ ≤ |u'| * (2025 / 1000 * J ^ 2) := mul_le_mul_of_nonneg_left hBn (abs_nonneg _)
        _ ≤ 2025 / 1000 * J ^ 2 * (dLam (S0op 4 J) 0 * |u'|) := by
          have := mul_le_mul_of_nonneg_left hlamu hB0
          linarith
    have h := e2_hor_core hN hJ ty τ (m + 1) hL1 hLE (11 / 100 * J) (by positivity) (cR_le4 hJ hJ1 τ) hJ' Rφ _ _
      (J ^ 2 / 19) hRφ hu hY hQ hs2 (by positivity)
    refine h.trans ?_
    have hA : 11 / 100 * J + Rφ * (103 / 100) * (J ^ 2 / 19) ≤ 111 / 1000 * J := by
      have : Rφ * (103 / 100) * (J ^ 2 / 19) ≤ 2506 / 10000 * J * (103 / 100) * (J ^ 2 / 19) := by
        have hRφ0 : 0 ≤ Rφ := by rw [hRφdef]; positivity
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hRφu (by norm_num)
      have hJ3J : J ^ 3 ≤ J * (1 / 10000) := by
        calc J ^ 3 = J * J ^ 2 := by ring
          _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
      linarith [this, hJ3J]
    calc (11 / 100 * J + Rφ * (103 / 100) * (J ^ 2 / 19)) * (2025 / 1000 * J ^ 2)
        ≤ (111 / 1000 * J) * (2025 / 1000 * J ^ 2) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 224775 / 1000000 * J ^ 3 := by ring
      _ ≤ 45 / 100 * J ^ 3 := by linarith [pow_pos hJ 3]

/-- **(E2) for the horizontal types at N = 4** -/
theorem errE2_hor_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (hty : ty.isHor = true) (i : ℕ) :
    ‖Qw 4 (uTil 4 J ty i)‖ ≤ 45 / 100 * J ^ 3 := by
  have hN : 2 ≤ 4 := by norm_num
  cases ty
  · exact e2_hor_N4 hJ hJ1 EType.t 0 i (L1_t hN hJ i) rfl
  · exact e2_hor_N4 hJ hJ1 EType.h 1 i (L1_h hN hJ i) rfl
  · exact e2_hor_N4 hJ hJ1 EType.bb 2 i (L1_bb hN hJ i) rfl
  · exact absurd hty (by decide)
  · exact absurd hty (by decide)

end G2S1W
