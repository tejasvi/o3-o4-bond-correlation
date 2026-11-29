/-
G2S1.W3F0e (W3d;: F(0) ≥ cF0 J⁴ for every top-bottom pair at N = 3 (F0_N3), as F0_N4:
‖T_{X,4}‖ ≤ 0.88J, |μ_k| ≤ J²/8 (k ≥ 1), λ_2/λ_1 ≤ 0.13J², the error of every side ≤ 0.2J⁵.
-/
import G2S1.W3F0d

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

theorem mom3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ momJ 3 0 J ∧ momJ 3 0 J ≤ 10001 / 10000 ∧ 0 ≤ momJ 3 1 J ∧ momJ 3 1 J ≤ 3334 / 10000 * J ∧
      0 ≤ momJ 3 2 J ∧ momJ 3 2 J ≤ 3334 / 10000 := by
  obtain ⟨e0, e1, e2⟩ := momJ3_ser hJ hJ1
  obtain ⟨a0, a1⟩ := G2Num.WeakN3.K0r_encl hJ.le hJ1
  obtain ⟨b0, b1⟩ := G2Num.WeakN3.K1rr_encl hJ.le hJ1
  obtain ⟨c0, c1⟩ := G2Num.WeakN3.M2r_encl hJ.le hJ1
  push_cast at a0 a1 b0 b1 c0 c1
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 ≤ J ^ 2 := sq_nonneg J
  have hK1r : K1r 3 J = 1 / 3 + J ^ 2 * K1rr 3 J := G2Num.K1r_rem (N := 3) (by norm_num) (by nlinarith)
  have t0 : J ^ 2 * K0r 3 J ≤ 1 / 10000 * (1 / 5) := mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have t1 : J ^ 2 * K1rr 3 J ≤ 1 / 10000 * (1 / 25) := mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have t2 : J ^ 2 * M2r 3 J ≤ 1 / 10000 * (1 / 9) := mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have u0 : 0 ≤ J ^ 2 * K0r 3 J := mul_nonneg hJ2p (by linarith)
  have u1 : 0 ≤ J ^ 2 * K1rr 3 J := mul_nonneg hJ2p (by linarith)
  have u2 : 0 ≤ J ^ 2 * M2r 3 J := mul_nonneg hJ2p (by linarith)
  rw [e0, e1, e2, hK1r]
  have h := mul_le_mul_of_nonneg_left (show 1 / 3 + J ^ 2 * K1rr 3 J ≤ 3334 / 10000 by linarith) hJ.le
  exact ⟨by linarith, by linarith, mul_nonneg hJ.le (by linarith), by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
theorem F0_fin3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    99 / 24300 * J ^ 4 ≤ 9994 / 10000 * (J ^ 4 / 243) -
      (2 / 10 * J ^ 5 * (28 / 100 * J) + (28 / 100 * J + 2 / 10 * J ^ 5) * (2 / 10 * J ^ 5) +
        (174 / 1000 * J ^ 4 * (35 / 100 * J ^ 3) + 85 / 1000 * J ^ 8 * (28 / 100 * J)) ^ 2 +
        (174 / 1000 * J ^ 4 * (35 / 100 * J ^ 3)) ^ 2 + 562 / 1000 * J ^ 4 * (28 / 100 * J) ^ 2 +
        2 * Real.sqrt 3 * (53 / 100 * J ^ 2) * (28 / 100 * J) * (35 / 100 * J ^ 3) +
        3 * (53 / 100 * J ^ 2) ^ 2 * (35 / 100 * J ^ 3) ^ 2) := by
  have hs : Real.sqrt 3 ≤ 17321 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs6 : Real.sqrt 3 * J ^ 6 ≤ 17321 / 10000 * J ^ 6 := mul_le_mul_of_nonneg_right hs (by positivity)
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have k12 : J ^ 12 ≤ 1 / 10000 * J ^ 10 := jstep hJ hJ1 10
  have k14 : J ^ 14 ≤ 1 / 10000 * J ^ 12 := jstep hJ hJ1 12
  have k16 : J ^ 16 ≤ 1 / 10000 * J ^ 14 := jstep hJ hJ1 14
  have k18 : J ^ 18 ≤ 1 / 10000 * J ^ 16 := jstep hJ hJ1 16
  have p4 : 0 < J ^ 4 := by positivity
  have p16 : 0 ≤ J ^ 16 := by positivity
  have p18 : 0 ≤ J ^ 18 := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- **F(0) ≥ cF0 J⁴ for every top-bottom pair at N = 3** -/
theorem F0_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ d : PairD, d.topBottom → cF0 3 * J ^ 4 ≤ pl 3 J d 2 + pl 3 J d 4 + pl 3 J d 3 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -, -, -, -, hf⟩ := lemA3_N3 hJ hJ1 hM
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k7 : J ^ 7 ≤ 1 / 10000 * J ^ 5 := jstep hJ hJ1 5
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have k9 : J ^ 9 ≤ 1 / 10000 * J ^ 7 := jstep hJ hJ1 7
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have l6 : J ^ 6 ≤ 1 / 100 * J ^ 5 := jstep1 hJ hJ1 5
  have l3 : J ^ 3 ≤ 1 / 100 * J ^ 2 := jstep1 hJ hJ1 2
  have l2 : J ^ 2 ≤ 1 / 100 * J := by have := jstep1 hJ hJ1 1; rwa [pow_one] at this
  have p2 : 0 < J ^ 2 := by positivity
  have p3 : 0 < J ^ 3 := by positivity
  have p5 : 0 < J ^ 5 := by positivity
  have p7 : 0 < J ^ 7 := by positivity
  have p9 : 0 < J ^ 9 := by positivity
  have hs : Real.sqrt 3 ≤ 17321 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  -- φ_1, the vertical facts, the moments
  have hσ : (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) = 1 ∨
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) = -1 := by
    split_ifs <;> simp
  obtain ⟨ht, hX1⟩ := p1facts3 hJ hJ1 hM ψ hon heig
  obtain ⟨-, hCX, hCT, -, hΛ, hl⟩ := vfacts3 hJ hJ1 hM
  obtain ⟨hρl, hρu⟩ := rho_bounds3 hJ hJ1
  have hρ0 : 0 ≤ rhoE 3 J := le_trans (by positivity) hρl
  obtain ⟨-, hk10, hk21, hs1, -⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, -, -, -, hE0, -⟩ := e2_facts3 hJ hJ1 0
  obtain ⟨m0l, m0u, m1l, m1u, m2l, m2u⟩ := mom3 hJ hJ1
  -- ‖T_{X,4}‖ ≤ 0.88 J
  have hA : ‖MXw 3 J (v4 1 0 0 0)‖ ≤ 53 / 100 * J := by
    rw [MXw_v43 hJ]
    simp only [mul_zero, add_zero, mul_one]
    have s1 := mul_le_mul_of_nonneg_right hs hJ.le
    have s2 := mul_le_mul_of_nonneg_right hs p2.le
    have s3 := mul_le_mul_of_nonneg_right hs p3.le
    exact colA_le (by linarith) m0u m1l m1u m2l m2u (Real.sqrt_nonneg _) (by nlinarith)
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; linarith [rho2_le hJ.le hJ1]
  have hKX : ∀ v, ‖MXw 3 J v‖ ≤ 88 / 100 * J * ‖v‖ := fun v => by
    refine (MXw_norm_split hN hJ (by linarith) hk21 hk10 _ hA v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have := mul_le_mul (mul_le_mul hsk0 he (Real.exp_pos _).le (by norm_num)) hs1 (Real.sqrt_nonneg _)
      (by norm_num)
    linarith
  -- the eigenvalues: |μ_k| ≤ J²/8 (k ≥ 1), μ_1 ≥ 1, λ_2/λ_1 ≤ 0.13 J²
  obtain ⟨-, -, hb3, -⟩ := lemA2_N3_b hJ hJ1 hM
  obtain ⟨kE1, kE2⟩ := kapE_bounds3 hJ hJ1
  have hk : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) kE1
  have hμ' : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ J ^ 2 / 8 := by
    intro k hk0
    have h := hb3 k hk0
    rw [abs_le] at h
    have hu := (div_le_iff₀ hk).mp (by linarith [h.2] :
      hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J ≤ 1 + 48 / 100 * J)
    have hlo := (le_div_iff₀ hk).mp (by linarith [h.1] :
      1 - 48 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J)
    have e1 : (1 + 48 / 100 * J) * kapE 3 J ≤ 101 / 100 * (27779 / 250000 * J ^ 2) :=
      mul_le_mul (by linarith) kE2 hk.le (by norm_num)
    have e2 : 0 ≤ (1 - 48 / 100 * J) * kapE 3 J := mul_nonneg (by linarith) hk.le
    rw [abs_le]; constructor <;> linarith
  obtain ⟨a1, -⟩ := lemA2_N3_a hJ hJ1 hM
  have hμ00 : hM.eigenvalues finrank_euclideanSpace_fin 0 ≠ 0 := (lt_of_lt_of_le (by positivity) a1).ne'
  have hg := S0op_good hN hJ
  obtain ⟨-, lk, -⟩ := errE0_lam (N := 3) (Or.inl rfl) hJ hJ1 hM
  have e1 : |lam 3 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 3 * J ^ 6 := lk 1 (by decide)
  rw [cLam_3, abs_le] at e1
  obtain ⟨-, e1b⟩ := e1
  have hm1 := hμ' 1 (by decide)
  rw [abs_le] at hm1
  obtain ⟨-, hm1b⟩ := hm1
  have hratio : lam 3 J 2 / lam 3 J 1 ≤ 13 / 100 * J ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 13 / 100 * J ^ 2)
    linarith
  have hr0 : 0 ≤ lam 3 J 2 / lam 3 J 1 := div_nonneg (dLam_nonneg _ hg 1) (by linarith)
  obtain ⟨-, heps⟩ := errE1 (N := 3) (Or.inl rfl) hJ hJ1
  rw [cEps_3] at heps
  have hE1 : ∀ ty i, 1 ≤ pos ty i → ‖epsL 3 J ty i‖ ≤ 13 / 100 * J ^ 2 * (215 / 1000 * J ^ 4) := fun ty i hp =>
    (heps ty i).trans (mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one hr0 (hratio.trans (by linarith)) (by omega)).trans hratio) (by positivity))
  -- the edges
  have hU : ∀ ty i, ‖uTil 3 J ty i‖ ≤ 28 / 100 * J := fun ty i => by
    have := errE3 (N := 3) (Or.inl rfl) hJ hJ1 ty i; rwa [cU_3] at this
  have hQ : ∀ ty i, ‖Qw 3 (uTil 3 J ty i)‖ ≤ 35 / 100 * J ^ 3 := fun ty i => by
    have h := errE2 (N := 3) (Or.inl rfl) hJ hJ1 ty i
    split_ifs at h
    · rwa [cE2h_3] at h
    · rw [cE2v_3] at h; linarith
  have hQu : ∀ ty, |⟪Qw 3 (G2S4a.phi1 3 J), Qw 3 (uTil 3 J ty 0)⟫_ℝ| ≤ 174 / 1000 * J ^ 4 * (35 / 100 * J ^ 3) :=
    fun ty => (abs_real_inner_le_norm _ _).trans (mul_le_mul hX1 (hQ ty 0) (norm_nonneg _) (by positivity))
  -- b and b_end
  have hQb : |⟪Qw 3 (G2S4a.phi1 3 J), Qw 3 (bvec 3 J)⟫_ℝ| / (momJ 3 0 J ^ 3 * Real.sqrt (momJ 3 0 J)) ≤
      12 / 100 * J ^ 7 := by
    have hk1 : 1 ≤ momJ 3 0 J ^ 3 * Real.sqrt (momJ 3 0 J) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ m0l) (Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt m0l))
    refine (div_le_self (abs_nonneg _) hk1).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have hb : ‖Qw 3 (bvec 3 J)‖ ≤ 68 / 100 * J ^ 3 := by
      refine (Qw_bvec_le hN hJ (by linarith) hk21).trans ?_
      have := mul_le_mul hs1 (rho2_le hJ.le hJ1) (rho2_nonneg hJ.le) (by positivity)
      have l4 : J ^ 4 ≤ 1 / 100 * J ^ 3 := jstep1 hJ hJ1 3
      linarith
    have := mul_le_mul hX1 hb (norm_nonneg _) (by positivity)
    linarith
  have hs32 := sqrt3_le_two
  have hm0 : 1 ≤ momJ 3 0 J ^ 2 := one_le_pow₀ m0l
  have hm03 : 1 ≤ momJ 3 0 J ^ 3 := one_le_pow₀ m0l
  have hb1 : Real.sqrt 3 * momJ 3 1 J ^ 2 / momJ 3 0 J ^ 2 ≤ 2 * (3334 / 10000 * J) ^ 2 := by
    refine (div_le_self (by positivity) hm0).trans ?_
    exact mul_le_mul hs32 (pow_le_pow_left₀ m1l m1u 2) (by positivity) (by norm_num)
  have hg1 : Real.sqrt 3 * momJ 3 1 J ^ 3 / momJ 3 0 J ^ 3 ≤ 2 * (3334 / 10000 * J) ^ 3 := by
    refine (div_le_self (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg m1l 3)) hm03).trans ?_
    exact mul_le_mul hs32 (pow_le_pow_left₀ m1l m1u 3) (pow_nonneg m1l 3) (by norm_num)
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hn : 1 / 2 ≤ (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := by
    refine half_le_rpow (by nlinarith) ?_
    have h1 : β ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hs32 p2.le]
    have h2 : γ ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hs32 p3.le]
    nlinarith
  obtain ⟨hB, hβ, hD⟩ := bEnd_facts 3 J _ _ _ β γ (bEnd_eq3 J) (by positivity)
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg m1l 3)) (by positivity)) (by nlinarith) (by nlinarith)
    hβ0 hγ0 hn
  have hR : ∀ τ : Fin 3, ‖rhoE 3 J • Drow τ (bEnd 3 J)‖ ≤ J := fun τ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    have hDJ : ‖Drow τ (bEnd 3 J)‖ ≤ J ^ 2 := by nlinarith [hD τ]
    have h1 := mul_le_mul hρu hDJ (norm_nonneg _) (by positivity)
    have e : 1 / J * J ^ 2 = J := by rw [one_div, sq, ← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul]
    linarith
  -- the error terms
  have hρJ : rhoE 3 J * J ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hρu hJ.le
    rwa [one_div, inv_mul_cancel₀ hJ.ne'] at this
  have hEd : (J + rhoE 3 J) * (85 / 1000 * J ^ 8 + 13 / 100 * J ^ 2 * (215 / 1000 * J ^ 4)) ≤ 2 / 10 * J ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hρJ (by positivity : (0 : ℝ) ≤ 85 / 1000 * J ^ 7 + 2795 / 100000 * J ^ 5)
    linarith
  have hEe : 100 * (85 / 1000 * J ^ 8 + 12 / 100 * J ^ 7) * J + 5 * (174 / 1000 * J ^ 4 * (35 / 100 * J ^ 3)) ≤
      2 / 10 * J ^ 5 := by linarith
  have hEv : 88 / 100 * J * (85 / 1000 * J ^ 8 + 215 / 1000 * J ^ 4) + 54 / 1000 * J ^ 8 * (88 / 100 * J) +
      J ^ 2 * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4) + 11 / 10 * (J ^ 2 / 8 * (85 / 1000 * J ^ 8 + 215 / 1000 * J ^ 4)) +
      11 / 10 * (J ^ 2 * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4)) ≤ 2 / 10 * J ^ 5 := by linarith
  have ht1 : 85 / 1000 * J ^ 8 ≤ 1 / 100 := by
    have := pow_le_one₀ (n := 8) hJ.le (by linarith : J ≤ 1); linarith
  have hX1Qb : 12 / 100 * J ^ 7 ≤ 1 / 100 := by
    have := pow_le_one₀ (n := 5) hJ.le (by linarith : J ≤ 1); linarith
  -- the modes
  have hon' := dPhi_orthonormal4 hN hJ (lam_dec3 hJ hJ1)
  have hε := F0_eps (Or.inl rfl) hJ hJ1 (fun j : Fin 4 => dPhi (S0op 3 J) j) (fun j => rfl) hon' (562 / 1000 * J ^ 4)
    (by rw [cChi1_3, cChi_3]; nlinarith)
  have hX : ∀ j : Fin 4, j ≠ 0 → ‖Qw 3 (dPhi (S0op 3 J) j)‖ ≤ 53 / 100 * J ^ 2 := fun j hj =>
    (kfacts3 hJ hJ1 hM ψ hon heig j hj).2.2.2
  have hg0 := F0_gen hN hJ hM ψ hon heig (by rw [hψ0, refl4_smul_v4]) (9994 / 10000 * (J ^ 4 / 243))
    (fun u hu v hv => (hf u hu v hv).2) (fun j : Fin 4 => dPhi (S0op 3 J) j) (fun j => rfl) (lam_dec3 hJ hJ1) _ hσ
    (562 / 1000 * J ^ 4) (53 / 100 * J ^ 2) (85 / 1000 * J ^ 8) (174 / 1000 * J ^ 4) (28 / 100 * J)
    (35 / 100 * J ^ 3) (215 / 1000 * J ^ 4) (13 / 100 * J ^ 2 * (215 / 1000 * J ^ 4)) (11 / 10) (88 / 100 * J) (J ^ 2)
    (J ^ 2) (J ^ 2 / 8) (54 / 1000 * J ^ 8) J (12 / 100 * J ^ 7) (174 / 1000 * J ^ 4 * (35 / 100 * J ^ 3))
    (2 / 10 * J ^ 5) (by positivity) hε hX ht ht1 hX1 hU hQ hE0 hE1 hρ0 (hor_facts3 hJ hJ1) hB
    (by rw [hψ0]; exact hβ) hR hQb hX1Qb hQu (ver_facts3 hJ hJ1) hKX (by positivity) (by positivity) hCX hCT
    hl hμ' hμ00 hΛ (by positivity) hEd hEe hEv
  intro d hd
  have hc : cF0 3 = 99 / 24300 := if_pos rfl
  rw [hc]
  exact (F0_fin3 hJ hJ1).trans (hg0 d hd)

end G2S1W
