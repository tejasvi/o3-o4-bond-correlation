/-
G2S1.W3C7i (W3e;: **(C7) at N = 3 and N = 4** (colC7). C7_gen with the numbers of each N:
‖T_{X,4}‖ ≤ 0.64J / 0.88J (MXw_norm_split), the crude bound √κ_0 e^{2J} √κ_0 ≤ 1.03 for T, T_X, T_XY and their four-state
matrices, ‖pp(M_XY ψ_1)‖ ≤ 0.035J / 0.07J (kxy_gen), D4 ≥ 0.00195J⁴ / 0.0082J⁴ (D4_N4, D4_N3), the Q-parts J², J² and
‖Q T_XY P‖ ≤ 0.0134J² / 0.0253J² (W3C7a), t ≤ J⁴/1000, ‖ε_L‖ ≤ 0.102J⁴ / 0.215J⁴, ‖χ_1‖ ≤ 0.103J⁴ / 0.174J⁴.
-/
import G2S1.W3C7h

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

set_option maxHeartbeats 2000000 in
theorem colC7_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C7 4 J := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -, -, -, -, -⟩ := lemA3_N4 hJ hJ1 hM
  have hσ : (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) = 1 ∨
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) = -1 := by
    split_ifs <;> simp
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have l2 : J ^ 2 ≤ 1 / 100 * J := by have := jstep1 hJ hJ1 1; rwa [pow_one] at this
  have l3 : J ^ 3 ≤ 1 / 100 * J ^ 2 := jstep1 hJ hJ1 2
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have p2 : 0 < J ^ 2 := by positivity
  have p3 : 0 < J ^ 3 := by positivity
  have p4 : 0 < J ^ 4 := by positivity
  have k5 : J ^ 5 ≤ 1 / 100 * J ^ 4 := jstep1 hJ hJ1 4
  obtain ⟨ht0, hX1⟩ := p1facts4 hJ hJ1 hM ψ hon heig
  have ht : ‖coordw 4 (G2S4a.phi1 4 J) - (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) • ψ 0‖ ≤
      1 / 1000 * J ^ 4 := ht0.trans (by linarith)
  obtain ⟨-, hCX, hCT, hμ1, -, -⟩ := vfacts4 hJ hJ1 hM
  obtain ⟨-, hk10, hk21, hs1, -⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, -, -, -, hE, -⟩ := e2_facts4 hJ hJ1 0
  obtain ⟨m0l, m0u, m1l, m1u, m2l, m2u⟩ := mom4 hJ hJ1
  have m0p : 0 ≤ momJ 4 0 J := by linarith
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
  -- the crude operator bounds
  have hc : Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * Real.sqrt (kap0 4 J)) ≤ 103 / 100 := by
    have := mul_le_mul hsk0 (mul_le_mul he hsk0 (Real.sqrt_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    linarith
  have hop : ∀ x : ℝ, 0 ≤ x →
      Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) * x)) ≤ 103 / 100 * x := fun x hx => by
    have := mul_le_mul_of_nonneg_right hc hx
    calc _ = Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * Real.sqrt (kap0 4 J)) * x := by ring
      _ ≤ 103 / 100 * x := this
  have hKT : ∀ v, ‖Mw 4 J v‖ ≤ 103 / 100 * ‖v‖ := fun v =>
    (Mw_norm_le hN hJ (by linarith) hk21 hk10 v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hKXY : ∀ v, ‖MXYw 4 J v‖ ≤ 103 / 100 * ‖v‖ := fun v =>
    (MXYw_norm_le hN hJ (by linarith) hk21 hk10 v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hKT' : ∀ f, f ∈ Hinv 4 → ‖Top 4 J f‖ ≤ 103 / 100 * ‖f‖ := fun f hf =>
    (norm_Top_le hN hJ (by linarith) hk21 hk10 f hf).trans (hop _ (norm_nonneg _))
  have hKX' : ∀ f, f ∈ Hinv 4 → ‖TX 4 J f‖ ≤ 103 / 100 * ‖f‖ := fun f hf =>
    (norm_TX_le hN hJ (by linarith) hk21 hk10 f hf).trans (hop _ (norm_nonneg _))
  have hKXY' : ∀ f, f ∈ Hinv 4 → ‖TXY 4 J f‖ ≤ 103 / 100 * ‖f‖ := fun f hf =>
    (norm_TXY_le hN hJ (by linarith) hk21 hk10 f hf).trans (hop _ (norm_nonneg _))
  -- the deep eigenvector
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hβu : β ≤ 1251 / 10000 * J ^ 2 := by linarith
  have hγu : γ ≤ 313 / 10000 * J ^ 3 := by linarith
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := ⟨_, rfl⟩
  rw [← hnd] at hψ0
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hn0 : 0 < n := by rw [hnd]; exact Real.rpow_pos_of_pos hs _
  have hn2 : n ^ 2 ≤ 1 := by
    rw [hnd, rpow_neg_half_sq hs, div_le_one hs]; nlinarith [sq_nonneg β, sq_nonneg γ]
  have hn1 : n ≤ 1 := by nlinarith
  -- ‖pp(M_XY ψ_1)‖ ≤ 0.035 J
  have hs4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hk := kxy_gen hN hJ (ψ 0) n β γ hψ0 (hon.1 0) hn0 hn1 hβ0 hγ0 (by linarith) (103 / 100) hKXY
  rw [hs4] at hk
  have hkb : momJ 4 0 J ^ 3 * momJ 4 1 J ^ 2 * (2 * β + γ) + momJ 4 0 J ^ 2 * momJ 4 1 J *
      (2 * momJ 4 2 J * momJ 4 1 J + 2 * momJ 4 2 J ^ 2 + 2 * momJ 4 2 J * momJ 4 1 J) + 103 / 100 * (2 * β + γ) ≤
      (10001 / 10000) ^ 3 * (2501 / 10000 * J) ^ 2 * (2 * (1251 / 10000 * J ^ 2) + 313 / 10000 * J ^ 3) +
      (10001 / 10000) ^ 2 * (2501 / 10000 * J) * (2 * (2501 / 10000) * (2501 / 10000 * J) + 2 * (2501 / 10000) ^ 2 +
        2 * (2501 / 10000) * (2501 / 10000 * J)) + 103 / 100 * (2 * (1251 / 10000 * J ^ 2) + 313 / 10000 * J ^ 3) := by
    gcongr
  have hkxy : ‖G2Num.Eigen.perpPart (ψ 0) (MXYw 4 J (ψ 0))‖ ≤ 35 / 1000 * J := hk.trans (hkb.trans (by linarith))
  -- μ_1, D
  obtain ⟨a1, a2, -, -⟩ := lemA2_a hJ hJ1 hM
  have hμb : |hM.eigenvalues finrank_euclideanSpace_fin 0| ≤ 10001 / 10000 := by
    rw [abs_le]; constructor <;> nlinarith
  have hD := D4_N4 hJ hJ1 (ψ 0) n β γ _ hψ0 (hon.1 0) (heig 0) bl bu gl gu
  refine C7_gen hN hJ hM ψ hon heig _ hσ (1 / 1000 * J ^ 4) (102 / 1000 * J ^ 4) (103 / 1000 * J ^ 4) 1 (103 / 100)
    (64 / 100 * J) (103 / 100) (35 / 1000 * J) (10001 / 10000) (195 / 100000 * J ^ 4) (J ^ 2) (J ^ 2)
    (134 / 10000 * J ^ 2) (103 / 100) (103 / 100) (103 / 100) ht hE hX1 hμ1 hKT hKX hKXY hkxy hμb hD
    (by positivity) hCT hCX (fun p hp => Qw_TXY_N4 hJ hJ1 p hp) hKT' hKX' hKXY' (fun i => (ver_facts4 hJ hJ1 i).1)
    (by nlinarith) ?_
  have k5 : J ^ 5 ≤ 1 / 100 * J ^ 4 := jstep1 hJ hJ1 4
  have k7 : J ^ 7 ≤ 1 / 10000 * J ^ 5 := jstep hJ hJ1 5
  have k9 : J ^ 9 ≤ 1 / 10000 * J ^ 7 := jstep hJ hJ1 7
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have k11 : J ^ 11 ≤ 1 / 10000 * J ^ 9 := jstep hJ hJ1 9
  have k12 : J ^ 12 ≤ 1 / 10000 * J ^ 10 := jstep hJ hJ1 10
  have k13 : J ^ 13 ≤ 1 / 10000 * J ^ 11 := jstep hJ hJ1 11
  have k14 : J ^ 14 ≤ 1 / 10000 * J ^ 12 := jstep hJ hJ1 12
  have k15 : J ^ 15 ≤ 1 / 10000 * J ^ 13 := jstep hJ hJ1 13
  have k16 : J ^ 16 ≤ 1 / 10000 * J ^ 14 := jstep hJ hJ1 14
  have k17 : J ^ 17 ≤ 1 / 10000 * J ^ 15 := jstep hJ hJ1 15
  have k18 : J ^ 18 ≤ 1 / 10000 * J ^ 16 := jstep hJ hJ1 16
  have k19 : J ^ 19 ≤ 1 / 10000 * J ^ 17 := jstep hJ hJ1 17
  have k20 : J ^ 20 ≤ 1 / 10000 * J ^ 18 := jstep hJ hJ1 18
  have k21 : J ^ 21 ≤ 1 / 10000 * J ^ 19 := jstep hJ hJ1 19
  have k22 : J ^ 22 ≤ 1 / 10000 * J ^ 20 := jstep hJ hJ1 20
  have k23 : J ^ 23 ≤ 1 / 10000 * J ^ 21 := jstep hJ hJ1 21
  have k24 : J ^ 24 ≤ 1 / 10000 * J ^ 22 := jstep hJ hJ1 22
  have k25 : J ^ 25 ≤ 1 / 10000 * J ^ 23 := jstep hJ hJ1 23
  have k26 : J ^ 26 ≤ 1 / 10000 * J ^ 24 := jstep hJ hJ1 24
  have hx0 : 0 ≤ 103 / 1000 * J ^ 4 := by positivity
  have hx1 : 103 / 1000 * J ^ 4 ≤ 1 := by linarith
  have hb4 : 1 - 4 * (103 / 1000 * J ^ 4) ≤ (1 - 1 / 1000 * J ^ 4 - 102 / 1000 * J ^ 4) ^ 4 := by
    have e : 1 - 1 / 1000 * J ^ 4 - 102 / 1000 * J ^ 4 = 1 - 103 / 1000 * J ^ 4 := by ring
    rw [e]
    have hp : (1 - 103 / 1000 * J ^ 4) ^ 4 - (1 - 4 * (103 / 1000 * J ^ 4)) =
        (103 / 1000 * J ^ 4) ^ 2 * (6 - 4 * (103 / 1000 * J ^ 4) + (103 / 1000 * J ^ 4) ^ 2) := by ring
    have hq : 0 ≤ (103 / 1000 * J ^ 4) ^ 2 * (6 - 4 * (103 / 1000 * J ^ 4) + (103 / 1000 * J ^ 4) ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have hb := mul_le_mul_of_nonneg_right hb4 (by positivity : (0 : ℝ) ≤ 195 / 100000 * J ^ 4)
  have q : ∀ k : ℕ, 0 ≤ J ^ k := fun k => pow_nonneg hJ.le k
  linarith [q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12, q 13, q 14, q 15, q 16, q 17, q 18, q 19, q 20, q 21, q 22,
    q 23, q 24, q 25, q 26]

set_option maxHeartbeats 2000000 in
theorem colC7_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C7 3 J := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -, -, -, -, -⟩ := lemA3_N3 hJ hJ1 hM
  have hσ : (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) = 1 ∨
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) = -1 := by
    split_ifs <;> simp
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have l2 : J ^ 2 ≤ 1 / 100 * J := by have := jstep1 hJ hJ1 1; rwa [pow_one] at this
  have l3 : J ^ 3 ≤ 1 / 100 * J ^ 2 := jstep1 hJ hJ1 2
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have p2 : 0 < J ^ 2 := by positivity
  have p3 : 0 < J ^ 3 := by positivity
  have p4 : 0 < J ^ 4 := by positivity
  have k5 : J ^ 5 ≤ 1 / 100 * J ^ 4 := jstep1 hJ hJ1 4
  have hs : Real.sqrt 3 ≤ 17321 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  obtain ⟨ht0, hX1⟩ := p1facts3 hJ hJ1 hM ψ hon heig
  have ht : ‖coordw 3 (G2S4a.phi1 3 J) - (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) • ψ 0‖ ≤
      1 / 1000 * J ^ 4 := ht0.trans (by linarith)
  obtain ⟨-, hCX, hCT, hμ1, -, -⟩ := vfacts3 hJ hJ1 hM
  obtain ⟨-, hk10, hk21, hs1, -⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, -, -, -, hE, -⟩ := e2_facts3 hJ hJ1 0
  obtain ⟨m0l, m0u, m1l, m1u, m2l, m2u⟩ := mom3 hJ hJ1
  have m0p : 0 ≤ momJ 3 0 J := by linarith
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
  -- the crude operator bounds
  have hc : Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * Real.sqrt (kap0 3 J)) ≤ 103 / 100 := by
    have := mul_le_mul hsk0 (mul_le_mul he hsk0 (Real.sqrt_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    linarith
  have hop : ∀ x : ℝ, 0 ≤ x →
      Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) * x)) ≤ 103 / 100 * x := fun x hx => by
    have := mul_le_mul_of_nonneg_right hc hx
    calc _ = Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * Real.sqrt (kap0 3 J)) * x := by ring
      _ ≤ 103 / 100 * x := this
  have hKT : ∀ v, ‖Mw 3 J v‖ ≤ 103 / 100 * ‖v‖ := fun v =>
    (Mw_norm_le hN hJ (by linarith) hk21 hk10 v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hKXY : ∀ v, ‖MXYw 3 J v‖ ≤ 103 / 100 * ‖v‖ := fun v =>
    (MXYw_norm_le hN hJ (by linarith) hk21 hk10 v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hKT' : ∀ f, f ∈ Hinv 3 → ‖Top 3 J f‖ ≤ 103 / 100 * ‖f‖ := fun f hf =>
    (norm_Top_le hN hJ (by linarith) hk21 hk10 f hf).trans (hop _ (norm_nonneg _))
  have hKX' : ∀ f, f ∈ Hinv 3 → ‖TX 3 J f‖ ≤ 103 / 100 * ‖f‖ := fun f hf =>
    (norm_TX_le hN hJ (by linarith) hk21 hk10 f hf).trans (hop _ (norm_nonneg _))
  have hKXY' : ∀ f, f ∈ Hinv 3 → ‖TXY 3 J f‖ ≤ 103 / 100 * ‖f‖ := fun f hf =>
    (norm_TXY_le hN hJ (by linarith) hk21 hk10 f hf).trans (hop _ (norm_nonneg _))
  -- the deep eigenvector
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have s2 := mul_le_mul_of_nonneg_right hs p2.le
  have s3 := mul_le_mul_of_nonneg_right hs p3.le
  have hβu : β ≤ 1925 / 10000 * J ^ 2 := by linarith
  have hγu : γ ≤ 6417 / 100000 * J ^ 3 := by linarith
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := ⟨_, rfl⟩
  rw [← hnd] at hψ0
  have hsp : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hn0 : 0 < n := by rw [hnd]; exact Real.rpow_pos_of_pos hsp _
  have hn2 : n ^ 2 ≤ 1 := by
    rw [hnd, rpow_neg_half_sq hsp, div_le_one hsp]; nlinarith [sq_nonneg β, sq_nonneg γ]
  have hn1 : n ≤ 1 := by nlinarith
  -- ‖pp(M_XY ψ_1)‖ ≤ 0.07 J
  have hn3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hk := kxy_gen hN hJ (ψ 0) n β γ hψ0 (hon.1 0) hn0 hn1 hβ0 hγ0 (by linarith) (103 / 100) hKXY
  rw [hn3] at hk
  have hkb : momJ 3 0 J ^ 3 * momJ 3 1 J ^ 2 * (2 * β + γ) + momJ 3 0 J ^ 2 * momJ 3 1 J *
      (Real.sqrt 3 * momJ 3 2 J * momJ 3 1 J + Real.sqrt 3 * momJ 3 2 J ^ 2 + Real.sqrt 3 * momJ 3 2 J * momJ 3 1 J) +
      103 / 100 * (2 * β + γ) ≤
      (10001 / 10000) ^ 3 * (3334 / 10000 * J) ^ 2 * (2 * (1925 / 10000 * J ^ 2) + 6417 / 100000 * J ^ 3) +
      (10001 / 10000) ^ 2 * (3334 / 10000 * J) * (17321 / 10000 * (3334 / 10000) * (3334 / 10000 * J) +
        17321 / 10000 * (3334 / 10000) ^ 2 + 17321 / 10000 * (3334 / 10000) * (3334 / 10000 * J)) +
      103 / 100 * (2 * (1925 / 10000 * J ^ 2) + 6417 / 100000 * J ^ 3) := by
    gcongr
  have hkxy : ‖G2Num.Eigen.perpPart (ψ 0) (MXYw 3 J (ψ 0))‖ ≤ 7 / 100 * J := hk.trans (hkb.trans (by linarith))
  -- μ_1, D
  obtain ⟨a1, a2, -, -⟩ := lemA2_N3_a hJ hJ1 hM
  have hμb : |hM.eigenvalues finrank_euclideanSpace_fin 0| ≤ 10001 / 10000 := by
    rw [abs_le]; constructor <;> nlinarith
  have hD := D4_N3 hJ hJ1 (ψ 0) n β γ _ hψ0 (hon.1 0) (heig 0) bl bu gl gu
  refine C7_gen hN hJ hM ψ hon heig _ hσ (1 / 1000 * J ^ 4) (215 / 1000 * J ^ 4) (174 / 1000 * J ^ 4) 1 (103 / 100)
    (88 / 100 * J) (103 / 100) (7 / 100 * J) (10001 / 10000) (82 / 10000 * J ^ 4) (J ^ 2) (J ^ 2)
    (253 / 10000 * J ^ 2) (103 / 100) (103 / 100) (103 / 100) ht hE hX1 hμ1 hKT hKX hKXY hkxy hμb hD
    (by positivity) hCT hCX (fun p hp => Qw_TXY_N3 hJ hJ1 p hp) hKT' hKX' hKXY' (fun i => (ver_facts3 hJ hJ1 i).1)
    (by nlinarith) ?_
  have k7 : J ^ 7 ≤ 1 / 10000 * J ^ 5 := jstep hJ hJ1 5
  have k9 : J ^ 9 ≤ 1 / 10000 * J ^ 7 := jstep hJ hJ1 7
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have k11 : J ^ 11 ≤ 1 / 10000 * J ^ 9 := jstep hJ hJ1 9
  have k12 : J ^ 12 ≤ 1 / 10000 * J ^ 10 := jstep hJ hJ1 10
  have k13 : J ^ 13 ≤ 1 / 10000 * J ^ 11 := jstep hJ hJ1 11
  have k14 : J ^ 14 ≤ 1 / 10000 * J ^ 12 := jstep hJ hJ1 12
  have k15 : J ^ 15 ≤ 1 / 10000 * J ^ 13 := jstep hJ hJ1 13
  have k16 : J ^ 16 ≤ 1 / 10000 * J ^ 14 := jstep hJ hJ1 14
  have k17 : J ^ 17 ≤ 1 / 10000 * J ^ 15 := jstep hJ hJ1 15
  have k18 : J ^ 18 ≤ 1 / 10000 * J ^ 16 := jstep hJ hJ1 16
  have k19 : J ^ 19 ≤ 1 / 10000 * J ^ 17 := jstep hJ hJ1 17
  have k20 : J ^ 20 ≤ 1 / 10000 * J ^ 18 := jstep hJ hJ1 18
  have k21 : J ^ 21 ≤ 1 / 10000 * J ^ 19 := jstep hJ hJ1 19
  have k22 : J ^ 22 ≤ 1 / 10000 * J ^ 20 := jstep hJ hJ1 20
  have k23 : J ^ 23 ≤ 1 / 10000 * J ^ 21 := jstep hJ hJ1 21
  have k24 : J ^ 24 ≤ 1 / 10000 * J ^ 22 := jstep hJ hJ1 22
  have k25 : J ^ 25 ≤ 1 / 10000 * J ^ 23 := jstep hJ hJ1 23
  have k26 : J ^ 26 ≤ 1 / 10000 * J ^ 24 := jstep hJ hJ1 24
  have hx0 : 0 ≤ 216 / 1000 * J ^ 4 := by positivity
  have hx1 : 216 / 1000 * J ^ 4 ≤ 1 := by linarith
  have hb4 : 1 - 4 * (216 / 1000 * J ^ 4) ≤ (1 - 1 / 1000 * J ^ 4 - 215 / 1000 * J ^ 4) ^ 4 := by
    have e : 1 - 1 / 1000 * J ^ 4 - 215 / 1000 * J ^ 4 = 1 - 216 / 1000 * J ^ 4 := by ring
    rw [e]
    have hp : (1 - 216 / 1000 * J ^ 4) ^ 4 - (1 - 4 * (216 / 1000 * J ^ 4)) =
        (216 / 1000 * J ^ 4) ^ 2 * (6 - 4 * (216 / 1000 * J ^ 4) + (216 / 1000 * J ^ 4) ^ 2) := by ring
    have hq : 0 ≤ (216 / 1000 * J ^ 4) ^ 2 * (6 - 4 * (216 / 1000 * J ^ 4) + (216 / 1000 * J ^ 4) ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have hb := mul_le_mul_of_nonneg_right hb4 (by positivity : (0 : ℝ) ≤ 82 / 10000 * J ^ 4)
  have q : ∀ k : ℕ, 0 ≤ J ^ k := fun k => pow_nonneg hJ.le k
  linarith [q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12, q 13, q 14, q 15, q 16, q 17, q 18, q 19, q 20, q 21, q 22,
    q 23, q 24, q 25, q 26]

/-- **(C7) at N = 3 and N = 4** -/
theorem colC7 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C7 N J := by
  rcases hN with rfl | rfl
  · exact colC7_N3 hJ hJ1
  · exact colC7_N4 hJ hJ1

end G2S1W
