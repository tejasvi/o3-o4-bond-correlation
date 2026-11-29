/-
G2S1.W3F0d (W3d;: the inputs of F0_gen that hold for both N (the bound ε of the four modes on
H_4, ‖Q b‖ ≤ √κ_1 ρ_2, the facts of b_end, the first column of T_{X,4}), and F(0) ≥ cF0 J⁴ at N = 4 (F0_N4): the vertical
sides use ‖T_{X,4}‖ ≤ 0.64J (MXw_norm_split), the eigenvalues |μ_k| ≤ J²/10 (k ≥ 1) and λ_2/λ_1 ≤ 0.11J².
-/
import G2S1.W3F0c

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

theorem jstep {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (n : ℕ) : J ^ (n + 2) ≤ 1 / 10000 * J ^ n := by
  have h2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hJ.le n)
  rw [pow_add]; linarith

theorem jstep1 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (n : ℕ) : J ^ (n + 1) ≤ 1 / 100 * J ^ n := by
  have := mul_le_mul_of_nonneg_left hJ1 (pow_nonneg hJ.le n)
  rw [pow_succ]; linarith

/-- (1 - ε)‖x‖² ≤ Σ_j ⟨φ_j, x⟩² on H_4 (Q5_norm_sq, Q5_parity, (E0)) -/
theorem F0_eps (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (φ : Fin 4 → Lp ℝ 2 (mu3 N))
    (hφ : ∀ j : Fin 4, φ j = dPhi (S0op N J) j) (hon : Orthonormal ℝ φ) (ε : ℝ)
    (hε : (cChi1 N * J ^ 4) ^ 2 + 2 * (cChi N * J ^ 2) ^ 2 ≤ ε) :
    ∀ x, x ∈ H4 N → (1 - ε) * ‖x‖ ^ 2 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := by
  intro x hx
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> norm_num
  obtain ⟨c1, ck⟩ := errE0_chi hN hJ hJ1
  have s1 := pow_le_pow_left₀ (norm_nonneg _) c1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) (ck 2 le_rfl (by norm_num)) 2
  have s3 := pow_le_pow_left₀ (norm_nonneg _) (ck 3 (by norm_num) (by norm_num)) 2
  have s4 := pow_le_pow_left₀ (norm_nonneg _) (ck 4 (by norm_num) le_rfl) 2
  have hm : max (‖Qw N (phi N J 1)‖ ^ 2 + ‖Qw N (phi N J 2)‖ ^ 2 + ‖Qw N (phi N J 4)‖ ^ 2)
      (‖Qw N (phi N J 3)‖ ^ 2) ≤ ε :=
    max_le (by linarith) (by linarith [sq_nonneg (cChi1 N * J ^ 4), sq_nonneg (cChi N * J ^ 2)])
  have h3 : ‖Q5 N J x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (Q5_parity hN hJ hJ1 x hx) 2
    rw [mul_pow, Real.sq_sqrt (le_max_of_le_right (sq_nonneg _))] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  have h1 := Q5_norm_sq hN2 hJ φ hφ hon x (by rw [← Pw_of_mem_H4 hN2 x hx]; exact Pw_mem hN2 x)
  linarith

/-- ‖Q b‖ ≤ √κ_1 ρ_2 (b = K^{1/2} V 1) -/
theorem Qw_bvec_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J) :
    ‖Qw N (bvec N J)‖ ≤ Real.sqrt (kap1 N J) * rho2 J := by
  have hy : Vop N J (eL N 0) ∈ Hinv N := Vop_mem J _ (eL_mem_Hinv hN 0)
  show ‖Qw N (Khalf N J (Vop N J (eL N 0)))‖ ≤ _
  rw [Qw_Khalf hN hJ _ hy]
  exact (Khalf_norm_le1 hN hJ hJ1 hk21 _ (Qw_mem hN _) (Qw_orth hN _ 0)).trans
    (mul_le_mul_of_nonneg_left (Qw_Vop_e0 hN hJ.le) (Real.sqrt_nonneg _))

theorem half_le_rpow {s : ℝ} (h1 : 1 ≤ s) (h4 : s ≤ 4) : 1 / 2 ≤ s ^ (-(1 : ℝ) / 2) := by
  have hs : 0 < s := by linarith
  have hn0 : 0 < s ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  have h2 := rpow_neg_half_sq hs
  by_contra hc
  push_neg at hc
  have h3 : (s ^ (-(1 : ℝ) / 2)) ^ 2 < 1 / 4 := by nlinarith
  rw [h2, div_lt_div_iff₀ hs (by norm_num)] at h3
  linarith

theorem norm_v4_le_sum {w x y z : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ‖v4 w x y z‖ ≤ w + x + y + z := by
  have h2 : ‖v4 w x y z‖ ^ 2 ≤ (w + x + y + z) ^ 2 := by
    rw [norm_v4_sq]
    nlinarith [mul_nonneg hw hx, mul_nonneg hw hy, mul_nonneg hw hz, mul_nonneg hx hy, mul_nonneg hx hz,
      mul_nonneg hy hz]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp h2

/-- the facts of b_end = (1, b, g, b): ‖b_end‖ ≤ 2, ⟨ψ_1, b_end⟩ ≥ 1/2, ‖D_τ b_end‖ ≤ 2b + g -/
theorem bEnd_facts (N : ℕ) (J : ℝ) (b g n β γ : ℝ) (hb : bEnd N J = v4 1 b g b) (hb0 : 0 ≤ b) (hg0 : 0 ≤ g)
    (hb1 : b ≤ 1 / 2) (hg1 : g ≤ 1 / 2) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ) (hn : 1 / 2 ≤ n) :
    ‖bEnd N J‖ ≤ 2 ∧ 1 / 2 ≤ ⟪n • v4 1 β γ β, bEnd N J⟫_ℝ ∧ ∀ τ : Fin 3, ‖Drow τ (bEnd N J)‖ ≤ 2 * b + g := by
  rw [hb]
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ‖v4 1 b g b‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_v4_sq]
      nlinarith [mul_le_mul hb1 hb1 hb0 (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_le_mul hg1 hg1 hg0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h2
  · rw [real_inner_smul_left, inner_v4]
    have hP : 0 ≤ β * b + γ * g + β * b :=
      add_nonneg (add_nonneg (mul_nonneg hβ0 hb0) (mul_nonneg hγ0 hg0)) (mul_nonneg hβ0 hb0)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) hP]
  · intro τ
    have e : Drow τ (v4 1 b g b) = Drow τ (v4 0 b g b) := by fin_cases τ <;> rfl
    rw [e]
    refine (norm_Drow_le τ _).trans ?_
    have h2 : ‖v4 0 b g b‖ ^ 2 ≤ (2 * b + g) ^ 2 := by
      rw [norm_v4_sq]; nlinarith [mul_nonneg hb0 hg0, sq_nonneg b]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp h2

/-- the first column of T_{X,4} (entries k_0⁴k_1, κk_0³k_1m_2, κk_0²k_1²m_2, κk_0²k_1³) -/
theorem colA_le {a b c κ Bb Cc B : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 10001 / 10000) (hb0 : 0 ≤ b) (hb : b ≤ Bb)
    (hc0 : 0 ≤ c) (hc : c ≤ Cc) (hκ0 : 0 ≤ κ)
    (hB : 1001 / 1000 * (Bb + κ * (Bb * Cc) + κ * (Bb * Bb * Cc) + κ * (Bb * Bb * Bb)) ≤ B) :
    ‖v4 (a ^ 3 * (a * b)) (a ^ 2 * b * (κ * a * c)) (a ^ 2 * b * (κ * b * c)) (a ^ 2 * b * (κ * b ^ 2))‖ ≤ B := by
  have p4 : a ^ 4 ≤ 1001 / 1000 := (pow_le_pow_left₀ ha0 ha 4).trans (by norm_num)
  have p3 : a ^ 3 ≤ 1001 / 1000 := (pow_le_pow_left₀ ha0 ha 3).trans (by norm_num)
  have p2 : a ^ 2 ≤ 1001 / 1000 := (pow_le_pow_left₀ ha0 ha 2).trans (by norm_num)
  have hB0 : 0 ≤ Bb := hb0.trans hb
  have hbc : b * c ≤ Bb * Cc := mul_le_mul hb hc hc0 hB0
  have hbb : b * b ≤ Bb * Bb := mul_le_mul hb hb hb0 hB0
  have hbbc : b * b * c ≤ Bb * Bb * Cc := mul_le_mul hbb hc hc0 (mul_nonneg hB0 hB0)
  have hbbb : b * b * b ≤ Bb * Bb * Bb := mul_le_mul hbb hb hb0 (mul_nonneg hB0 hB0)
  have n1 : 0 ≤ κ * (b * c) := mul_nonneg hκ0 (mul_nonneg hb0 hc0)
  have n2 : 0 ≤ κ * (b * b * c) := mul_nonneg hκ0 (mul_nonneg (mul_nonneg hb0 hb0) hc0)
  have n3 : 0 ≤ κ * (b * b * b) := mul_nonneg hκ0 (mul_nonneg (mul_nonneg hb0 hb0) hb0)
  have e0 : a ^ 3 * (a * b) = a ^ 4 * b := by ring
  have e1 : a ^ 2 * b * (κ * a * c) = a ^ 3 * (κ * (b * c)) := by ring
  have e2 : a ^ 2 * b * (κ * b * c) = a ^ 2 * (κ * (b * b * c)) := by ring
  have e3 : a ^ 2 * b * (κ * b ^ 2) = a ^ 2 * (κ * (b * b * b)) := by ring
  rw [e0, e1, e2, e3]
  refine (norm_v4_le_sum (mul_nonneg (pow_nonneg ha0 4) hb0) (mul_nonneg (pow_nonneg ha0 3) n1)
    (mul_nonneg (pow_nonneg ha0 2) n2) (mul_nonneg (pow_nonneg ha0 2) n3)).trans ?_
  have q0 := mul_le_mul_of_nonneg_right p4 hb0
  have q1 := mul_le_mul_of_nonneg_right p3 n1
  have q2 := mul_le_mul_of_nonneg_right p2 n2
  have q3 := mul_le_mul_of_nonneg_right p2 n3
  have r1 := mul_le_mul_of_nonneg_left hbc hκ0
  have r2 := mul_le_mul_of_nonneg_left hbbc hκ0
  have r3 := mul_le_mul_of_nonneg_left hbbb hκ0
  nlinarith

/-! ### N = 4 -/

theorem mom4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ momJ 4 0 J ∧ momJ 4 0 J ≤ 10001 / 10000 ∧ 0 ≤ momJ 4 1 J ∧ momJ 4 1 J ≤ 2501 / 10000 * J ∧
      0 ≤ momJ 4 2 J ∧ momJ 4 2 J ≤ 2501 / 10000 := by
  obtain ⟨e0, e1, e2⟩ := momJ4_ser hJ hJ1
  obtain ⟨a0, a1⟩ := G2Num.WeakN4.K0r_encl hJ.le hJ1
  obtain ⟨b0, b1⟩ := G2Num.WeakN4.K1rr_encl hJ.le hJ1
  obtain ⟨c0, c1⟩ := G2Num.WeakN4.M2r_encl hJ.le hJ1
  push_cast at a0 a1 b0 b1 c0 c1
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2p : 0 ≤ J ^ 2 := sq_nonneg J
  have hK1r : K1r 4 J = 1 / 4 + J ^ 2 * K1rr 4 J := G2Num.K1r_rem (N := 4) (by norm_num) (by nlinarith)
  have t0 : J ^ 2 * K0r 4 J ≤ 1 / 10000 * (1 / 7) := mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have t1 : J ^ 2 * K1rr 4 J ≤ 1 / 10000 * (1 / 40) := mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have t2 : J ^ 2 * M2r 4 J ≤ 1 / 10000 * (1 / 15) := mul_le_mul hJ2 (by linarith) (by linarith) (by norm_num)
  have u0 : 0 ≤ J ^ 2 * K0r 4 J := mul_nonneg hJ2p (by linarith)
  have u1 : 0 ≤ J ^ 2 * K1rr 4 J := mul_nonneg hJ2p (by linarith)
  have u2 : 0 ≤ J ^ 2 * M2r 4 J := mul_nonneg hJ2p (by linarith)
  rw [e0, e1, e2, hK1r]
  have h := mul_le_mul_of_nonneg_left (show 1 / 4 + J ^ 2 * K1rr 4 J ≤ 2501 / 10000 by linarith) hJ.le
  exact ⟨by linarith, by linarith, mul_nonneg hJ.le (by linarith), by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
theorem F0_fin4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    93 / 100000 * J ^ 4 ≤ 9994 / 10000 * (J ^ 4 / 1024) -
      (7 / 100 * J ^ 5 * (181 / 1000 * J) + (181 / 1000 * J + 7 / 100 * J ^ 5) * (7 / 100 * J ^ 5) +
        (103 / 1000 * J ^ 4 * (45 / 100 * J ^ 3) + 28 / 1000 * J ^ 8 * (181 / 1000 * J)) ^ 2 +
        (103 / 1000 * J ^ 4 * (45 / 100 * J ^ 3)) ^ 2 + 345 / 1000 * J ^ 4 * (181 / 1000 * J) ^ 2 +
        2 * Real.sqrt 3 * (415 / 1000 * J ^ 2) * (181 / 1000 * J) * (45 / 100 * J ^ 3) +
        3 * (415 / 1000 * J ^ 2) ^ 2 * (45 / 100 * J ^ 3) ^ 2) := by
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
/-- **F(0) ≥ cF0 J⁴ for every top-bottom pair at N = 4** -/
theorem F0_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ d : PairD, d.topBottom → cF0 4 * J ^ 4 ≤ pl 4 J d 2 + pl 4 J d 4 + pl 4 J d 3 := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -, -, -, -, hf⟩ := lemA3_N4 hJ hJ1 hM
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
  have p5 : 0 < J ^ 5 := by positivity
  have p7 : 0 < J ^ 7 := by positivity
  have p9 : 0 < J ^ 9 := by positivity
  -- φ_1, the vertical facts, the moments
  have hσ : (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) = 1 ∨
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) = -1 := by
    split_ifs <;> simp
  obtain ⟨ht, hX1⟩ := p1facts4 hJ hJ1 hM ψ hon heig
  obtain ⟨-, hCX, hCT, -, hΛ, hl⟩ := vfacts4 hJ hJ1 hM
  obtain ⟨hρl, hρu⟩ := rho_bounds4 hJ hJ1
  have hρ0 : 0 ≤ rhoE 4 J := le_trans (by positivity) hρl
  obtain ⟨-, hk10, hk21, hs1, -⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, -, -, -, hE0, -⟩ := e2_facts4 hJ hJ1 0
  obtain ⟨m0l, m0u, m1l, m1u, m2l, m2u⟩ := mom4 hJ hJ1
  -- ‖T_{X,4}‖ ≤ 0.64 J
  have hA : ‖MXw 4 J (v4 1 0 0 0)‖ ≤ 38 / 100 * J := by
    rw [MXw_v4 hJ]
    simp only [mul_zero, add_zero, mul_one]
    exact colA_le (by linarith) m0u m1l m1u m2l m2u (by norm_num) (by nlinarith)
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; linarith [rho2_le hJ.le hJ1]
  have hKX : ∀ v, ‖MXw 4 J v‖ ≤ 64 / 100 * J * ‖v‖ := fun v => by
    refine (MXw_norm_split hN hJ (by linarith) hk21 hk10 _ hA v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    have := mul_le_mul (mul_le_mul hsk0 he (Real.exp_pos _).le (by norm_num)) hs1 (Real.sqrt_nonneg _)
      (by norm_num)
    linarith
  -- the eigenvalues: |μ_k| ≤ J²/10 (k ≥ 1), μ_1 ≥ 1, λ_2/λ_1 ≤ 0.11 J²
  obtain ⟨-, -, hb3, -⟩ := lemA2_b hJ hJ1 hM
  obtain ⟨kE1, kE2⟩ := kapE_bounds hJ hJ1
  have hk : 0 < kapE 4 J := lt_of_lt_of_le (by positivity) kE1
  have hμ' : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ J ^ 2 / 10 := by
    intro k hk0
    have h := hb3 k hk0
    rw [abs_le] at h
    have hu := (div_le_iff₀ hk).mp (by linarith [h.2] :
      hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J ≤ 1 + 36 / 100 * J)
    have hlo := (le_div_iff₀ hk).mp (by linarith [h.1] :
      1 - 36 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J)
    have e1 : (1 + 36 / 100 * J) * kapE 4 J ≤ 101 / 100 * (31251 / 500000 * J ^ 2) :=
      mul_le_mul (by linarith) kE2 hk.le (by norm_num)
    have e2 : 0 ≤ (1 - 36 / 100 * J) * kapE 4 J := mul_nonneg (by linarith) hk.le
    rw [abs_le]; constructor <;> linarith
  obtain ⟨a1, -⟩ := lemA2_a hJ hJ1 hM
  have hμ00 : hM.eigenvalues finrank_euclideanSpace_fin 0 ≠ 0 := (lt_of_lt_of_le (by positivity) a1).ne'
  have hg := S0op_good hN hJ
  obtain ⟨-, lk, -⟩ := errE0_lam (N := 4) (Or.inr rfl) hJ hJ1 hM
  have e1 : |lam 4 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 4 * J ^ 6 := lk 1 (by decide)
  rw [cLam_4, abs_le] at e1
  obtain ⟨-, e1b⟩ := e1
  have hm1 := hμ' 1 (by decide)
  rw [abs_le] at hm1
  obtain ⟨-, hm1b⟩ := hm1
  have hratio : lam 4 J 2 / lam 4 J 1 ≤ 11 / 100 * J ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 11 / 100 * J ^ 2)
    linarith
  have hr0 : 0 ≤ lam 4 J 2 / lam 4 J 1 := div_nonneg (dLam_nonneg _ hg 1) (by linarith)
  obtain ⟨-, heps⟩ := errE1 (N := 4) (Or.inr rfl) hJ hJ1
  rw [cEps_4] at heps
  have hE1 : ∀ ty i, 1 ≤ pos ty i → ‖epsL 4 J ty i‖ ≤ 11 / 100 * J ^ 2 * (102 / 1000 * J ^ 4) := fun ty i hp =>
    (heps ty i).trans (mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one hr0 (hratio.trans (by linarith)) (by omega)).trans hratio) (by positivity))
  -- the edges
  have hU : ∀ ty i, ‖uTil 4 J ty i‖ ≤ 181 / 1000 * J := fun ty i => by
    have := errE3 (N := 4) (Or.inr rfl) hJ hJ1 ty i; rwa [cU_4] at this
  have hQ : ∀ ty i, ‖Qw 4 (uTil 4 J ty i)‖ ≤ 45 / 100 * J ^ 3 := fun ty i => by
    have h := errE2 (N := 4) (Or.inr rfl) hJ hJ1 ty i
    have h3 := pow_pos hJ 3
    split_ifs at h
    · rwa [cE2h_4] at h
    · rw [cE2v_4] at h; linarith
  have hQu : ∀ ty, |⟪Qw 4 (G2S4a.phi1 4 J), Qw 4 (uTil 4 J ty 0)⟫_ℝ| ≤ 103 / 1000 * J ^ 4 * (45 / 100 * J ^ 3) :=
    fun ty => (abs_real_inner_le_norm _ _).trans (mul_le_mul hX1 (hQ ty 0) (norm_nonneg _) (by positivity))
  -- b and b_end
  have hQb : |⟪Qw 4 (G2S4a.phi1 4 J), Qw 4 (bvec 4 J)⟫_ℝ| / (momJ 4 0 J ^ 3 * Real.sqrt (momJ 4 0 J)) ≤
      6 / 100 * J ^ 7 := by
    have hk1 : 1 ≤ momJ 4 0 J ^ 3 * Real.sqrt (momJ 4 0 J) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ m0l) (Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt m0l))
    refine (div_le_self (abs_nonneg _) hk1).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have hb : ‖Qw 4 (bvec 4 J)‖ ≤ 51 / 100 * J ^ 3 := by
      refine (Qw_bvec_le hN hJ (by linarith) hk21).trans ?_
      have := mul_le_mul hs1 (rho2_le hJ.le hJ1) (rho2_nonneg hJ.le) (by positivity)
      have l4 : J ^ 4 ≤ 1 / 100 * J ^ 3 := jstep1 hJ hJ1 3
      nlinarith
    have := mul_le_mul hX1 hb (norm_nonneg _) (by positivity)
    nlinarith
  have hs4 : Real.sqrt 4 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hm0 : 1 ≤ momJ 4 0 J ^ 2 := one_le_pow₀ m0l
  have hm03 : 1 ≤ momJ 4 0 J ^ 3 := one_le_pow₀ m0l
  have hb1 : Real.sqrt 4 * momJ 4 1 J ^ 2 / momJ 4 0 J ^ 2 ≤ 2 * (2501 / 10000 * J) ^ 2 := by
    refine (div_le_self (by positivity) hm0).trans ?_
    exact mul_le_mul hs4 (pow_le_pow_left₀ m1l m1u 2) (by positivity) (by norm_num)
  have hg1 : Real.sqrt 4 * momJ 4 1 J ^ 3 / momJ 4 0 J ^ 3 ≤ 2 * (2501 / 10000 * J) ^ 3 := by
    refine (div_le_self (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg m1l 3)) hm03).trans ?_
    exact mul_le_mul hs4 (pow_le_pow_left₀ m1l m1u 3) (pow_nonneg m1l 3) (by norm_num)
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hn : 1 / 2 ≤ (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := by
    refine half_le_rpow (by nlinarith) ?_
    have h1 : β ≤ 1 / 2 := by nlinarith
    have h2 : γ ≤ 1 / 2 := by nlinarith
    nlinarith
  obtain ⟨hB, hβ, hD⟩ := bEnd_facts 4 J _ _ _ β γ (bEnd_eq J) (by positivity)
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg m1l 3)) (by positivity)) (by nlinarith) (by nlinarith)
    hβ0 hγ0 hn
  have hR : ∀ τ : Fin 3, ‖rhoE 4 J • Drow τ (bEnd 4 J)‖ ≤ J := fun τ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    have hDJ : ‖Drow τ (bEnd 4 J)‖ ≤ J ^ 2 := by nlinarith [hD τ]
    have h1 := mul_le_mul hρu hDJ (norm_nonneg _) (by positivity)
    have e : 1 / J * J ^ 2 = J := by rw [one_div, sq, ← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul]
    linarith
  -- the error terms
  have hρJ : rhoE 4 J * J ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hρu hJ.le
    rwa [one_div, inv_mul_cancel₀ hJ.ne'] at this
  have hEd : (J + rhoE 4 J) * (28 / 1000 * J ^ 8 + 11 / 100 * J ^ 2 * (102 / 1000 * J ^ 4)) ≤ 7 / 100 * J ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hρJ (by positivity : (0 : ℝ) ≤ 28 / 1000 * J ^ 7 + 1122 / 100000 * J ^ 5)
    linarith
  have hEe : 100 * (28 / 1000 * J ^ 8 + 6 / 100 * J ^ 7) * J + 5 * (103 / 1000 * J ^ 4 * (45 / 100 * J ^ 3)) ≤
      7 / 100 * J ^ 5 := by linarith
  have hEv : 64 / 100 * J * (28 / 1000 * J ^ 8 + 102 / 1000 * J ^ 4) + 17 / 1000 * J ^ 8 * (64 / 100 * J) +
      J ^ 2 * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4) + 11 / 10 * (J ^ 2 / 10 * (28 / 1000 * J ^ 8 + 102 / 1000 * J ^ 4)) +
      11 / 10 * (J ^ 2 * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4)) ≤ 7 / 100 * J ^ 5 := by linarith
  have ht1 : 28 / 1000 * J ^ 8 ≤ 1 / 100 := by
    have := pow_le_one₀ (n := 8) hJ.le (by linarith : J ≤ 1); linarith
  have hX1Qb : 6 / 100 * J ^ 7 ≤ 1 / 100 := by
    have := pow_le_one₀ (n := 5) hJ.le (by linarith : J ≤ 1); linarith
  -- the modes
  have hon' := dPhi_orthonormal4 hN hJ (lam_dec4 hJ hJ1)
  have hε := F0_eps (Or.inr rfl) hJ hJ1 (fun j : Fin 4 => dPhi (S0op 4 J) j) (fun j => rfl) hon' (345 / 1000 * J ^ 4)
    (by rw [cChi1_4, cChi_4]; nlinarith)
  have hX : ∀ j : Fin 4, j ≠ 0 → ‖Qw 4 (dPhi (S0op 4 J) j)‖ ≤ 415 / 1000 * J ^ 2 := fun j hj =>
    (kfacts4 hJ hJ1 hM ψ hon heig j hj).2.2.2
  have hg0 := F0_gen hN hJ hM ψ hon heig (by rw [hψ0, refl4_smul_v4]) (9994 / 10000 * (J ^ 4 / 1024))
    (fun u hu v hv => (hf u hu v hv).2) (fun j : Fin 4 => dPhi (S0op 4 J) j) (fun j => rfl) (lam_dec4 hJ hJ1) _ hσ
    (345 / 1000 * J ^ 4) (415 / 1000 * J ^ 2) (28 / 1000 * J ^ 8) (103 / 1000 * J ^ 4) (181 / 1000 * J)
    (45 / 100 * J ^ 3) (102 / 1000 * J ^ 4) (11 / 100 * J ^ 2 * (102 / 1000 * J ^ 4)) (11 / 10) (64 / 100 * J) (J ^ 2)
    (J ^ 2) (J ^ 2 / 10) (17 / 1000 * J ^ 8) J (6 / 100 * J ^ 7) (103 / 1000 * J ^ 4 * (45 / 100 * J ^ 3))
    (7 / 100 * J ^ 5) (by positivity) hε hX ht ht1 hX1 hU hQ hE0 hE1 hρ0 (hor_facts4 hJ hJ1) hB
    (by rw [hψ0]; exact hβ) hR hQb hX1Qb hQu (ver_facts4 hJ hJ1) hKX (by positivity) (by positivity) hCX hCT
    hl hμ' hμ00 hΛ (by positivity) hEd hEe hEv
  intro d hd
  have hc : cF0 4 = 93 / 100000 := if_neg (by norm_num)
  rw [hc]
  exact (F0_fin4 hJ hJ1).trans (hg0 d hd)

end G2S1W
