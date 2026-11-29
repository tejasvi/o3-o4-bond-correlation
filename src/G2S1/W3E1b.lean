/-
G2S1.W3E1b (W3b;: (E1) of Lemma A.4 at N = 4 and N = 3: |⟨φ_1, b⟩| ≥ 0.9999 and
‖ε_L‖ ≤ (λ_2/λ_1)^p · cEps·J⁴ (cEps = 0.102 at N = 4, the paper's §A.5; 0.215 at N = 3, the §A.8 table).
Route (§A.5): ‖b - ⟨φ_1, b⟩φ_1‖ ≤ (√κ_1 P + √κ_2 ‖χ_1‖)(√κ_1 + 2J + ρ_2)/|φ_1(0)| with P = ‖P_1 φ_1‖ (W3E1a.e1_core).
-/
import G2S1.W3E1a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem cEps_3 : cEps 3 = 215 / 1000 := by norm_num [cEps]
theorem cEps_4 : cEps 4 = 102 / 1000 := by norm_num [cEps]

theorem Pw_sub_e0 (hN : 2 ≤ N) (f : Lp ℝ 2 (mu3 N)) :
    Pw N f - ⟪eL N 0, f⟫_ℝ • eL N 0 =
      embw N (v4 0 (coordw N (Pw N f) 1) (coordw N (Pw N f) 2) (coordw N (Pw N f) 3)) := by
  conv_lhs => rw [Pw_apply, Fin.sum_univ_four]
  simp only [embw, Fin.sum_univ_four, v4_0, v4_1, v4_2, v4_3, coordw_apply, inner_eL_Pw hN, zero_smul, zero_add]
  abel

theorem norm_v4_first (a : ℝ) : ‖v4 a 0 0 0‖ = |a| := by
  have h := norm_v4_sq a 0 0 0
  rw [← Real.sqrt_sq (norm_nonneg (v4 a 0 0 0)), h, ← Real.sqrt_sq_eq_abs]
  congr 1; ring

/-- the level-1 part of φ and φ(0), from the four-state eigenvector e of φ's projection -/
theorem phi1_geom (hN : 2 ≤ N) (φ : Lp ℝ 2 (mu3 N)) (hφH : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1)
    (e : EuclideanSpace ℝ (Fin 4)) (hen : ‖e‖ = 1) (B W X : ℝ) (hB : ‖v4 0 (e 1) (e 2) (e 3)‖ ≤ B)
    (hW : ‖G2Num.Eigen.perpPart e (coordw N (Pw N φ))‖ ≤ W) (hX : ‖Qw N φ‖ ≤ X) :
    ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ B + W ∧ 1 - X - (B + W) ≤ |⟪eL N 0, φ⟫_ℝ| := by
  have hxn : ‖coordw N (Pw N φ)‖ ≤ 1 := by
    rw [norm_coordw hN, Pw_Pw hN]; exact (norm_Pw_le hN φ).trans hφ1.le
  have hP1 := p1_le e (coordw N (Pw N φ)) hen hxn
  have hPn : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ =
      ‖v4 0 (coordw N (Pw N φ) 1) (coordw N (Pw N φ) 2) (coordw N (Pw N φ) 3)‖ := by
    rw [Pw_sub_e0 hN φ, norm_embw hN]
  have hPB : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ B + W := by rw [hPn]; linarith
  refine ⟨hPB, ?_⟩
  have hx1 : 1 - X ≤ ‖coordw N (Pw N φ)‖ := by
    rw [norm_coordw hN, Pw_Pw hN]
    have h := norm_add_le (Pw N φ) (Qw N φ)
    rw [Pw_add_Qw φ hφH, hφ1] at h
    linarith
  have hsplit : coordw N (Pw N φ) = v4 ⟪eL N 0, φ⟫_ℝ 0 0 0 +
      v4 0 (coordw N (Pw N φ) 1) (coordw N (Pw N φ) 2) (coordw N (Pw N φ) 3) := by
    rw [v4_add]
    conv_lhs => rw [v4_eta (coordw N (Pw N φ))]
    simp only [add_zero, zero_add, coordw_apply, inner_eL_Pw hN]
  have hx2 : ‖coordw N (Pw N φ)‖ ≤ |⟪eL N 0, φ⟫_ℝ| +
      ‖v4 0 (coordw N (Pw N φ) 1) (coordw N (Pw N φ) 2) (coordw N (Pw N φ) 3)‖ := by
    calc ‖coordw N (Pw N φ)‖ = ‖v4 ⟪eL N 0, φ⟫_ℝ 0 0 0 +
          v4 0 (coordw N (Pw N φ) 1) (coordw N (Pw N φ) 2) (coordw N (Pw N φ) 3)‖ := by rw [← hsplit]
      _ ≤ _ := by rw [← norm_v4_first]; exact norm_add_le _ _
  linarith

/-- ‖P_1 ψ_1‖ from the shape ψ_1 = n·(1, β, γ, β) of the top four-state eigenvector -/
theorem ev0_bound (e ψ0 : EuclideanSpace ℝ (Fin 4)) (s β γ B : ℝ) (hs : s = 1 ∨ s = -1) (he : e = s • ψ0)
    (hψ0 : ψ0 = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) (hB0 : 0 ≤ B)
    (hβγ : 2 * β ^ 2 + γ ^ 2 ≤ B ^ 2) : ‖v4 0 (e 1) (e 2) (e 3)‖ ≤ B := by
  set n := (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) with hn
  have hsum : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hn2 : n ^ 2 ≤ 1 := by
    rw [hn, rpow_neg_half_sq hsum, div_le_one hsum]; nlinarith [sq_nonneg β, sq_nonneg γ]
  have hecomp : e = v4 (s * n) (s * n * β) (s * n * γ) (s * n * β) := by
    rw [he, hψ0, v4_smul, v4_smul]; congr 1 <;> ring
  have he1 : e 1 = s * n * β := by rw [hecomp, v4_1]
  have he2 : e 2 = s * n * γ := by rw [hecomp, v4_2]
  have he3 : e 3 = s * n * β := by rw [hecomp, v4_3]
  have hsq := norm_v4_sq 0 (e 1) (e 2) (e 3)
  have hs2 := sgn_sq hs
  have hR : (0 : ℝ) ^ 2 + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 ≤ B ^ 2 := by
    rw [he1, he2, he3]
    have : (0 : ℝ) ^ 2 + (s * n * β) ^ 2 + (s * n * γ) ^ 2 + (s * n * β) ^ 2 =
        s ^ 2 * n ^ 2 * (2 * β ^ 2 + γ ^ 2) := by ring
    rw [this, hs2, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ 2 * β ^ 2 + γ ^ 2 by positivity)]
  have hv2 : ‖v4 0 (e 1) (e 2) (e 3)‖ ^ 2 ≤ B ^ 2 := hsq ▸ hR
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).mp hv2

theorem kap_facts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ kap0 4 J ∧ kap1 4 J ≤ kap0 4 J ∧ kap2 4 J ≤ kap1 4 J ∧
      Real.sqrt (kap1 4 J) ≤ 25001 / 100000 * J ∧ Real.sqrt (kap2 4 J) ≤ J ^ 2 / 19 := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  obtain ⟨k1l, k1u⟩ := kapE_bounds hJ hJ1
  have hkap1 : kap1 4 J = kapE 4 J := by unfold kap1 kapE; rw [momJ_zero_eq hN, momJ_one_eq hN]
  have hk0 : 1 ≤ kap0 4 J := by
    have h := (G2Num.WeakA2PaperN4.k0_bounds hJ.le hJ1).1
    rw [k0_eq_kConc hN] at h
    show 1 ≤ kConc 4 0 J ^ 3
    exact one_le_pow₀ (by nlinarith)
  obtain ⟨-, -, hk2e⟩ := kap_eq_N hN hJ
  have htau := G2Num.WeakA2PaperN4.tau_bound hJ.le hJ1
  have hk2n := kap2_nonneg hN hJ
  have hexp : 1 ≤ Real.exp (2 * J) := Real.one_le_exp (by linarith)
  have hk2 : kap2 4 J ≤ J ^ 4 / 376 := by
    rw [hk2e] at hk2n ⊢
    nlinarith [mul_le_mul_of_nonneg_right hexp hk2n]
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by nlinarith [sq_nonneg J]
  refine ⟨hk0, by rw [hkap1]; nlinarith, by rw [hkap1]; nlinarith, ?_, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [hkap1]; nlinarith⟩
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [pow_pos hJ 4]⟩

theorem kap_facts3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ kap0 3 J ∧ kap1 3 J ≤ kap0 3 J ∧ kap2 3 J ≤ kap1 3 J ∧
      Real.sqrt (kap1 3 J) ≤ 33335 / 100000 * J ∧ Real.sqrt (kap2 3 J) ≤ J ^ 2 / 11 := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  obtain ⟨k1l, k1u⟩ := kapE_bounds3 hJ hJ1
  have hkap1 : kap1 3 J = kapE 3 J := by unfold kap1 kapE; rw [momJ_zero_eq hN, momJ_one_eq hN]
  have hk0 : 1 ≤ kap0 3 J := by
    obtain ⟨h0, -, -⟩ := momJ3_ser hJ hJ1
    obtain ⟨-, -, -, -, -, hK0, -⟩ := G2Num.WeakA2PaperN3.rem_nonneg hJ.le hJ1
    rw [momJ_zero_eq hN] at h0
    show 1 ≤ kConc 3 0 J ^ 3
    exact one_le_pow₀ (by rw [h0]; nlinarith [mul_nonneg (sq_nonneg J) hK0])
  obtain ⟨-, -, hk2e⟩ := kap_eq_N hN hJ
  have htau := G2Num.WeakA2PaperN3.tau_bound hJ.le hJ1
  have hk2n := kap2_nonneg hN hJ
  have hexp : 1 ≤ Real.exp (2 * J) := Real.one_le_exp (by linarith)
  have hk2 : kap2 3 J ≤ J ^ 4 / 132 := by
    rw [hk2e] at hk2n ⊢
    nlinarith [mul_le_mul_of_nonneg_right hexp hk2n]
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by nlinarith [sq_nonneg J]
  refine ⟨hk0, by rw [hkap1]; nlinarith, by rw [hkap1]; nlinarith, ?_, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [hkap1]; nlinarith⟩
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [pow_pos hJ 4]⟩

set_option maxHeartbeats 1000000 in
theorem errE1_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    9999 / 10000 ≤ |⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ| ∧
    ∀ (ty : EType) (i : ℕ), ‖epsL 4 J ty i‖ ≤ (lam 4 J 2 / lam 4 J 1) ^ pos ty i * (cEps 4 * J ^ 4) := by
  have hN : 2 ≤ 4 := by norm_num
  have hM := Mw_isSymmetric (N := 4) hN hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hp4 := pow_pos hJ 4
  obtain ⟨hk0, hk10, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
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
  have hPb : ‖Pw 4 (G2S4a.phi1 4 J) - ⟪eL 4 0, G2S4a.phi1 4 J⟫_ℝ • eL 4 0‖ ≤ 176801 / 1000000 * J ^ 2 :=
    hP.trans (by nlinarith [hJ82])
  have hx0b : 99996 / 100000 ≤ |⟪eL 4 0, G2S4a.phi1 4 J⟫_ℝ| := le_trans (by nlinarith [hJ82]) hx0
  have hT : Top 4 J (G2S4a.phi1 4 J) = dLam (S0op 4 J) 0 • G2S4a.phi1 4 J := Top_dPhi hN hJ 0
  have hbp := e1_core hN hJ (by linarith) hk0 hk10 hk21 (G2S4a.phi1 4 J) (dPhi_mem hN hJ 0) hφ1 _ hT
    (25001 / 100000 * J) (J ^ 2 / 19) (176801 / 1000000 * J ^ 2) (103 / 1000 * J ^ 4) (99996 / 100000)
    (2 * J ^ 2 + 16 / 9 * J ^ 3) hs1 hs2 hPb c1 (by norm_num) hx0b (rho2_le hJ.le hJ1)
  have hbn : ‖bvec 4 J - ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ • G2S4a.phi1 4 J‖ ≤ 1004 / 10000 * J ^ 4 := by
    refine hbp.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have hJ33 : J ^ 3 * J ^ 3 ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3 hp3.le
    have hA : 25001 / 100000 * J * (176801 / 1000000 * J ^ 2) + J ^ 2 / 19 * (103 / 1000 * J ^ 4) ≤
        442021 / 10000000 * J ^ 3 := by nlinarith [hJ33]
    have hJJ : J * J ≤ J * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 hJ.le
    have hJ3J : J * J ^ 2 ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
    have hBf : 25001 / 100000 * J + 2 * J + (2 * J ^ 2 + 16 / 9 * J ^ 3) ≤ 2270188 / 1000000 * J := by
      nlinarith [hJJ, hJ3J]
    have hprod := mul_le_mul hA hBf (by positivity) (by positivity)
    nlinarith [hprod]
  have hin := e1_inner hN hJ hk0 (G2S4a.phi1 4 J) hφ1
  have hc : 9999 / 10000 ≤ |⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ| := by
    have hbn2 := pow_le_pow_left₀ (norm_nonneg _) hbn 2
    have hJ8 := pow_le_pow_left₀ hp4.le hJ4 2
    have h2 : (9999 / 10000) ^ 2 ≤ |⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ| ^ 2 := by rw [sq_abs]; nlinarith [hin, hbn2, hJ8]
    exact (pow_le_pow_iff_left₀ (by norm_num) (abs_nonneg _) two_ne_zero).mp h2
  refine ⟨hc, fun ty i => ?_⟩
  have hbpos : 0 < |⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ| := by linarith
  refine (epsL_bound hN hJ hbpos ty i).trans ?_
  have hl : 0 ≤ lam 4 J 2 / lam 4 J 1 := div_nonneg (dLam_nonneg _ hg 1) (lam1_pos hN hJ).le
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl _)
  rw [cEps_4, div_le_iff₀ hbpos]
  nlinarith [hbn, hc, hp4]

set_option maxHeartbeats 1000000 in
theorem errE1_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    9999 / 10000 ≤ |⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ| ∧
    ∀ (ty : EType) (i : ℕ), ‖epsL 3 J ty i‖ ≤ (lam 3 J 2 / lam 3 J 1) ^ pos ty i * (cEps 3 * J ^ 4) := by
  have hN : 2 ≤ 3 := by norm_num
  have hM := Mw_isSymmetric (N := 3) hN hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hp4 := pow_pos hJ 4
  obtain ⟨hk0, hk10, hk21, hs1, hs2⟩ := kap_facts3 hJ hJ1
  have hg := S0op_good hN hJ
  have hφ1 : ‖G2S4a.phi1 3 J‖ = 1 :=
    (dPhi_unit_or_zero _ hg 0).resolve_left (dPhi_ne_zero_of_dec _ hg 0 (lam_dec3 hJ hJ1 0 (by norm_num)))
  obtain ⟨hinj, -, -⟩ := spec3 hJ hJ1 hM
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, -, -⟩ := lemA2_N3_c hJ hJ1 hM
  obtain ⟨s, hs, he⟩ := ebasis_eq_pm hM ψ hon heig 0 (fun j hj => hinj j 0 hj)
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hB : ‖v4 0 ((hM.eigenvectorBasis finrank_euclideanSpace_fin 0) 1)
      ((hM.eigenvectorBasis finrank_euclideanSpace_fin 0) 2) ((hM.eigenvectorBasis finrank_euclideanSpace_fin 0) 3)‖ ≤
      27223 / 100000 * J ^ 2 := by
    refine ev0_bound _ (ψ 0) s β γ _ hs he hψ0 (by positivity) ?_
    have hb2 : β ^ 2 ≤ (Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000)) ^ 2 := pow_le_pow_left₀ hβ0 bu 2
    have hg2 : γ ^ 2 ≤ (Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000)) ^ 2 := pow_le_pow_left₀ hγ0 gu 2
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hb2 hg2
    have hJ6 : J ^ 4 * J ^ 2 ≤ J ^ 4 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp4.le
    nlinarith [hb2, hg2, hJ6]
  obtain ⟨w0, -⟩ := errE0_w3 hJ hJ1 hM
  rw [cW1_3] at w0
  obtain ⟨c1, -⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cChi1_3] at c1
  have hen : ‖hM.eigenvectorBasis finrank_euclideanSpace_fin 0‖ = 1 :=
    (hM.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 0
  obtain ⟨hP, hx0⟩ := phi1_geom hN (G2S4a.phi1 3 J) (dPhi_mem hN hJ 0) hφ1 _ hen _ _ _ hB w0 c1
  have hJ82 : J ^ 2 * J ^ 6 ≤ J ^ 2 * (1 / 1000000000000) :=
    mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hJ 6]) hp2.le
  have hPb : ‖Pw 3 (G2S4a.phi1 3 J) - ⟪eL 3 0, G2S4a.phi1 3 J⟫_ℝ • eL 3 0‖ ≤ 272231 / 1000000 * J ^ 2 :=
    hP.trans (by nlinarith [hJ82])
  have hx0b : 99996 / 100000 ≤ |⟪eL 3 0, G2S4a.phi1 3 J⟫_ℝ| := le_trans (by nlinarith [hJ82]) hx0
  have hT : Top 3 J (G2S4a.phi1 3 J) = dLam (S0op 3 J) 0 • G2S4a.phi1 3 J := Top_dPhi hN hJ 0
  have hbp := e1_core hN hJ (by linarith) hk0 hk10 hk21 (G2S4a.phi1 3 J) (dPhi_mem hN hJ 0) hφ1 _ hT
    (33335 / 100000 * J) (J ^ 2 / 11) (272231 / 1000000 * J ^ 2) (174 / 1000 * J ^ 4) (99996 / 100000)
    (2 * J ^ 2 + 16 / 9 * J ^ 3) hs1 hs2 hPb c1 (by norm_num) hx0b (rho2_le hJ.le hJ1)
  have hbn : ‖bvec 3 J - ⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ • G2S4a.phi1 3 J‖ ≤ 2137 / 10000 * J ^ 4 := by
    refine hbp.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have hJ33 : J ^ 3 * J ^ 3 ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3 hp3.le
    have hA : 33335 / 100000 * J * (272231 / 1000000 * J ^ 2) + J ^ 2 / 11 * (174 / 1000 * J ^ 4) ≤
        907483 / 10000000 * J ^ 3 := by nlinarith [hJ33]
    have hJJ : J * J ≤ J * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 hJ.le
    have hJ3J : J * J ^ 2 ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
    have hBf : 33335 / 100000 * J + 2 * J + (2 * J ^ 2 + 16 / 9 * J ^ 3) ≤ 2353528 / 1000000 * J := by
      nlinarith [hJJ, hJ3J]
    have hprod := mul_le_mul hA hBf (by positivity) (by positivity)
    nlinarith [hprod]
  have hin := e1_inner hN hJ hk0 (G2S4a.phi1 3 J) hφ1
  have hc : 9999 / 10000 ≤ |⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ| := by
    have hbn2 := pow_le_pow_left₀ (norm_nonneg _) hbn 2
    have hJ8 := pow_le_pow_left₀ hp4.le hJ4 2
    have h2 : (9999 / 10000) ^ 2 ≤ |⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ| ^ 2 := by rw [sq_abs]; nlinarith [hin, hbn2, hJ8]
    exact (pow_le_pow_iff_left₀ (by norm_num) (abs_nonneg _) two_ne_zero).mp h2
  refine ⟨hc, fun ty i => ?_⟩
  have hbpos : 0 < |⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ| := by linarith
  refine (epsL_bound hN hJ hbpos ty i).trans ?_
  have hl : 0 ≤ lam 3 J 2 / lam 3 J 1 := div_nonneg (dLam_nonneg _ hg 1) (lam1_pos hN hJ).le
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl _)
  rw [cEps_3, div_le_iff₀ hbpos]
  nlinarith [hbn, hc, hp4]

/-- **(E1) of Lemma A.4** (p16b §A.5 at N = 4, §A.8 at N = 3) -/
theorem errE1 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    9999 / 10000 ≤ |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ| ∧
    ∀ (ty : EType) (i : ℕ), ‖epsL N J ty i‖ ≤ (lam N J 2 / lam N J 1) ^ pos ty i * (cEps N * J ^ 4) := by
  rcases hN with rfl | rfl
  · exact errE1_N3 hJ hJ1
  · exact errE1_N4 hJ hJ1

end G2S1W
