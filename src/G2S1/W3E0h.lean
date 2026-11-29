/-
G2S1.W3E0h (W3a;: (E0) of Lemma A.4 at N = 3, the tails ‖χ_1‖ ≤ 0.174·J⁴ and
‖χ_k‖ ≤ 0.53·J² (k = 2, 3, 4), and errE0_chi at both N.
-/
import G2S1.W3E0g
import G2S1.W2cA2cN3

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- the four-state spectrum at N = 3: simple, μ_1 ≈ 1, the cluster above τ_∞ by 0.1105768 J² -/
theorem spec3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    (∀ j k : Fin 4, j ≠ k → hM.eigenvalues finrank_euclideanSpace_fin j ≠ hM.eigenvalues finrank_euclideanSpace_fin k) ∧
    (∀ k : Fin 4, k ≠ 0 → 1105768 / 10000000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin k - J ^ 4 / 132) ∧
    999999 / 1000000 ≤ hM.eigenvalues finrank_euclideanSpace_fin 0 - J ^ 4 / 132 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hJJ : J ^ 2 * J ≤ J ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 (sq_nonneg J)
  have hJJ2 : J ^ 2 * J ^ 2 ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 (sq_nonneg J)
  obtain ⟨a1, -, -, -⟩ := lemA2_N3_a hJ hJ1 hM
  obtain ⟨g12, g23, b3, -⟩ := lemA2_N3_b hJ hJ1 hM
  obtain ⟨k1, k2⟩ := kapE_bounds3 hJ hJ1
  have hk : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) k1
  have hlo : ∀ k : Fin 4, k ≠ 0 → (1 - 48 / 100 * J) * kapE 3 J ≤ hM.eigenvalues finrank_euclideanSpace_fin k := by
    intro k hk0
    have hb := b3 k hk0; rw [abs_le] at hb
    have h2 := (le_div_iff₀ hk).mp (by linarith [hb.1] : 1 - 48 / 100 * J ≤ hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J)
    linarith
  have hhi : ∀ k : Fin 4, k ≠ 0 → hM.eigenvalues finrank_euclideanSpace_fin k ≤ 2 / 100000 := by
    intro k hk0
    have hb := b3 k hk0; rw [abs_le] at hb
    have h2 := (div_le_iff₀ hk).mp (by linarith [hb.2] : hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J ≤ 1 + 48 / 100 * J)
    nlinarith
  have g12' : 0 < hM.eigenvalues finrank_euclideanSpace_fin 1 - hM.eigenvalues finrank_euclideanSpace_fin 2 := by
    have := (le_div_iff₀ hk).mp g12; nlinarith [mul_pos hk hJ]
  have g23' : 0 < hM.eigenvalues finrank_euclideanSpace_fin 2 - hM.eigenvalues finrank_euclideanSpace_fin 3 := by
    have := (le_div_iff₀ hk).mp g23; nlinarith [mul_pos hk hJ]
  have h1 := hhi 1 (by decide); have h2 := hhi 2 (by decide); have h3 := hhi 3 (by decide)
  refine ⟨?_, ?_, by nlinarith⟩
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> (first | exact absurd rfl hjk | (intro h; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h; linarith))
  · intro k hk0
    nlinarith [hlo k hk0, mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 - 48 / 100 * J by linarith)]

theorem sqrt3_le_two : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
theorem chi1_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : ‖Qw 3 (phi 3 J 1)‖ ≤ 174 / 1000 * J ^ 4 := by
  have hM := Mw_isSymmetric (N := 3) (by norm_num) hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hJ8 : J ^ 8 ≤ 1 / 10000000000000000 := by nlinarith [pow_pos hJ 4]
  obtain ⟨hinj, -, hL0⟩ := spec3 hJ hJ1 hM
  obtain ⟨hτ, -⟩ := lemmaA1_inputs_N3 hJ hJ1
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -⟩ := lemA2_N3_c hJ hJ1 hM
  obtain ⟨w0, -⟩ := errE0_w3 hJ hJ1 hM
  obtain ⟨s, hs, he⟩ := ebasis_eq_pm hM ψ hon heig 0 (fun j hj => hinj j 0 hj)
  set e := hM.eigenvectorBasis finrank_euclideanSpace_fin 0 with hedef
  set x := coordw 3 (Pw 3 (phi 3 J 1)) with hxdef
  have hen : ‖e‖ = 1 := (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 0
  have hxn : ‖x‖ ≤ 1 := norm_coordw_Pw_phi_le (by norm_num) hJ 1
  have hX : |x 0| ≤ 1 := (abs_comp_le x 0).trans hxn
  set n := (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) with hn
  have hsum : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hn2 : n ^ 2 ≤ 1 := by
    rw [hn, rpow_neg_half_sq hsum, div_le_one hsum]; nlinarith [sq_nonneg β, sq_nonneg γ]
  have hecomp : e = v4 (s * n) (s * n * β) (s * n * γ) (s * n * β) := by
    rw [he, hψ0, v4_smul, v4_smul]; congr 1 <;> ring
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hs3 := sqrt3_le_two
  have hβ1 : β ≤ 3 / 100000 := by
    have : Real.sqrt 3 * J ^ 2 ≤ 2 * (1 / 10000) := mul_le_mul hs3 hJ2 (sq_nonneg J) (by norm_num)
    nlinarith
  have hγ1 : γ ≤ 1 / 10000000 := by
    have : Real.sqrt 3 * J ^ 3 ≤ 2 * (1 / 1000000) := mul_le_mul hs3 hJ3 (pow_pos hJ 3).le (by norm_num)
    nlinarith
  have hev : ‖v4 0 (e 1) (e 2) (e 3)‖ ≤ 1 / 2000 := by
    have he1 : e 1 = s * n * β := by rw [hecomp, v4_1]
    have he2 : e 2 = s * n * γ := by rw [hecomp, v4_2]
    have he3 : e 3 = s * n * β := by rw [hecomp, v4_3]
    have hsq := norm_v4_sq 0 (e 1) (e 2) (e 3)
    have hs2 := sgn_sq hs
    have hR : (0 : ℝ) ^ 2 + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 ≤ (1 / 2000) ^ 2 := by
      rw [he1, he2, he3]
      have : (0 : ℝ) ^ 2 + (s * n * β) ^ 2 + (s * n * γ) ^ 2 + (s * n * β) ^ 2 = s ^ 2 * n ^ 2 * (2 * β ^ 2 + γ ^ 2) := by ring
      rw [this, hs2, one_mul]
      have h3 : 2 * β ^ 2 + γ ^ 2 ≤ 1 / 100000000 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ 2 * β ^ 2 + γ ^ 2 by positivity)]
    have hv2 : ‖v4 0 (e 1) (e 2) (e 3)‖ ^ 2 ≤ (1 / 2000) ^ 2 := hsq ▸ hR
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hv2
  have hP : ‖v4 0 (x 1) (x 2) (x 3)‖ ≤ 1 / 1000 := by
    have h := p1_le e x hen hxn
    have hw : ‖G2Num.Eigen.perpPart e x‖ ≤ 1 / 2000 := by
      have := w0; rw [cW1_3] at this; nlinarith [pow_pos hJ 8]
    linarith
  have h := chi_core (N := 3) (by norm_num) hJ hM (J ^ 4 / 132) (34659 / 200000 * J ^ 4) (28983 / 500000 * J ^ 4)
    (by positivity) (by positivity) hτ (c0_in3 hJ hJ1) (c1_in3 hJ hJ1) 0 (999999 / 1000000) 1 (1 / 1000)
    (by norm_num) hL0 hX hP
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [pow_pos hJ 4]

set_option maxHeartbeats 1000000 in
theorem chik_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (j : Fin 4) (hj : j ≠ 0) :
    ‖Qw 3 (phi 3 J (j.val + 1))‖ ≤ 53 / 100 * J ^ 2 := by
  have hM := Mw_isSymmetric (N := 3) (by norm_num) hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ6 : J ^ 4 * J ^ 2 ≤ J ^ 4 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 (by positivity)
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ7 : J ^ 4 * J ^ 3 ≤ J ^ 4 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3 (by positivity)
  obtain ⟨hinj, hL, -⟩ := spec3 hJ hJ1 hM
  obtain ⟨hτ, -⟩ := lemmaA1_inputs_N3 hJ hJ1
  obtain ⟨ψ, hon, heig, -, hψ2, ⟨p2, p4, ε2, ε4, hψ1, hψ3, -, -, -, -, hp2, hp4, -, -⟩⟩ := lemA2_N3_c hJ hJ1 hM
  obtain ⟨-, wk⟩ := errE0_w3 hJ hJ1 hM
  obtain ⟨s, hs, he⟩ := ebasis_eq_pm hM ψ hon heig j (fun i hi => hinj i j hi)
  set e := hM.eigenvectorBasis finrank_euclideanSpace_fin j with hedef
  set x := coordw 3 (Pw 3 (phi 3 J (j.val + 1))) with hxdef
  have hen : ‖e‖ = 1 := (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 j
  have hxn : ‖x‖ ≤ 1 := norm_coordw_Pw_phi_le (by norm_num) hJ (j.val + 1)
  have he0 : |e 0| ≤ 2722 / 10000 * J ^ 2 := by
    have hes : e 0 = s * ψ j 0 := by rw [he]; rfl
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hes, abs_mul, hs1, one_mul]
    fin_cases j
    · exact absurd rfl hj
    · simp only [Fin.mk_one]; rw [hψ1, v4_0]; exact hp2
    · simp only [Fin.reduceFinMk]; rw [hψ2, v4_0, abs_zero]; positivity
    · simp only [Fin.reduceFinMk]; rw [hψ3, v4_0]; exact hp4
  have hX : |x 0| ≤ 2722 / 10000 * J ^ 2 + 93 / 10 * J ^ 3 := by
    have h := comp0_le e x hen hxn
    have hw := wk j hj; rw [cW_3] at hw
    linarith
  have hP : ‖v4 0 (x 1) (x 2) (x 3)‖ ≤ 1 := (v4_rest_le x).trans hxn
  have h := chi_core (N := 3) (by norm_num) hJ hM (J ^ 4 / 132) (34659 / 200000 * J ^ 4) (28983 / 500000 * J ^ 4)
    (by positivity) (by positivity) hτ (c0_in3 hJ hJ1) (c1_in3 hJ hJ1) j (1105768 / 10000000 * J ^ 2)
    (2722 / 10000 * J ^ 2 + 93 / 10 * J ^ 3) 1 (by positivity) (hL j hj) hX hP
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hJ6, hJ7, pow_pos hJ 4]

/-- **(E0), the tails χ_k = Q_w φ_k** (Lemma A.4 (E0); p16b §A.6 at N = 4, §A.8 at N = 3) -/
theorem errE0_chi (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ‖Qw N (phi N J 1)‖ ≤ cChi1 N * J ^ 4 ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ‖Qw N (phi N J k)‖ ≤ cChi N * J ^ 2 := by
  rcases hN with rfl | rfl
  · refine ⟨by rw [cChi1_3]; exact chi1_N3 hJ hJ1, fun k hk2 hk4 => ?_⟩
    rw [cChi_3]
    interval_cases k
    · exact chik_N3 hJ hJ1 1 (by decide)
    · exact chik_N3 hJ hJ1 2 (by decide)
    · exact chik_N3 hJ hJ1 3 (by decide)
  · refine ⟨by rw [cChi1_4]; exact chi1_N4 hJ hJ1, fun k hk2 hk4 => ?_⟩
    rw [cChi_4]
    interval_cases k
    · exact chik_N4 hJ hJ1 1 (by decide)
    · exact chik_N4 hJ hJ1 2 (by decide)
    · exact chik_N4 hJ hJ1 3 (by decide)

end G2S1W
