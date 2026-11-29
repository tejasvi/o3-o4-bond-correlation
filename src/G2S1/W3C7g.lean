/-
G2S1.W3C7g (W3e;: D4 ≥ 0.00195 J⁴ (N = 4) and ≥ 0.0082 J⁴ (N = 3) for the deep eigenvector of
Lemma A.3 (D4_N4, D4_N3); the first column of a four-state matrix (Mcol0); ‖pp_ψ(M_XY ψ)‖ for ψ = n(1, β, γ, β) (kxy_gen;
the e_101 entry √N m_2² of the first column makes it O(J)); ‖T_4 w‖ ≤ √κ_0 e^{2J} √κ_0 ‖w‖ (Mw_norm_le).
-/
import G2S1.W3C7f

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

theorem D4_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ψ0 : EuclideanSpace ℝ (Fin 4)) (n β γ μ : ℝ)
    (hψ : ψ0 = n • v4 1 β γ β) (hu : ‖ψ0‖ = 1) (heig : Mw 4 J ψ0 = μ • ψ0)
    (bl : J ^ 2 / 8 * (9999 / 10000) ≤ β) (bu : β ≤ J ^ 2 / 8 * (10001 / 10000))
    (gl : J ^ 3 / 32 * (99986 / 100000) ≤ γ) (gu : γ ≤ J ^ 3 / 32 * (10003 / 10000)) :
    195 / 100000 * J ^ 4 ≤ μ * ⟪ψ0, MXYw 4 J ψ0⟫_ℝ - ⟪ψ0, MXw 4 J ψ0⟫_ℝ ^ 2 := by
  rw [D4_val (by norm_num) hJ ψ0 n β γ μ hψ hu heig]
  have hs4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hn4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [hs4, hn4]
  obtain ⟨m0l, m0u, m1l, m1u, m2l, m2u, m3l, m3u, Al, Au, Bl, Bu, A'l, A'u, B'l, B'u⟩ := mom4x hJ hJ1
  have p2 : 0 ≤ J ^ 2 := sq_nonneg J
  have p3 : 0 < J ^ 3 := by positivity
  have βl : 0 ≤ β := le_trans (by positivity) bl
  have γ0 : 0 ≤ γ := le_trans (by positivity) gl
  have βu' : β ≤ 1251 / 10000 * J ^ 2 := by linarith
  have γu' : γ ≤ 313 / 10000 * J ^ 3 := by linarith
  have hΔ := D4_arith4 hJ hJ1 m0l m0u m1l m1u m2l m2u m3l m3u Al Au Bl Bu A'l A'u B'l B'u βl βu' gl γu'
  have hn := nsq_ge ψ0 n β γ hψ hu
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have b2 := pow_le_pow_left₀ βl βu' 2
  have g2 := pow_le_pow_left₀ γ0 γu' 2
  have p4 : 0 ≤ J ^ 4 := by positivity
  have hx : 2 * β ^ 2 + γ ^ 2 ≤ 314 / 10000 * J ^ 4 := by linarith
  have hn2 : 1 - 314 / 10000 * J ^ 4 ≤ n ^ 2 := by linarith
  have hn20 : 0 ≤ 1 - 314 / 10000 * J ^ 4 := by linarith
  have hn4' := pow_le_pow_left₀ hn20 hn2 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hΔ (by positivity))
  have h := mul_le_mul_of_nonneg_right hn4' (by positivity : (0 : ℝ) ≤ 1951 / 1000000 * J ^ 4)
  have p12 : 0 ≤ J ^ 12 := by positivity
  linarith

theorem D4_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ψ0 : EuclideanSpace ℝ (Fin 4)) (n β γ μ : ℝ)
    (hψ : ψ0 = n • v4 1 β γ β) (hu : ‖ψ0‖ = 1) (heig : Mw 3 J ψ0 = μ • ψ0)
    (bl : Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) ≤ β) (bu : β ≤ Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000))
    (gl : Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) ≤ γ) (gu : γ ≤ Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000)) :
    82 / 10000 * J ^ 4 ≤ μ * ⟪ψ0, MXYw 3 J ψ0⟫_ℝ - ⟪ψ0, MXw 3 J ψ0⟫_ℝ ^ 2 := by
  rw [D4_val (by norm_num) hJ ψ0 n β γ μ hψ hu heig]
  have hn3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hn3]
  obtain ⟨m0l, m0u, m1l, m1u, m2l, m2u, m3l, m3u, Al, Au, Bl, Bu, A'l, A'u, B'l, B'u⟩ := mom3x hJ hJ1
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hsu : Real.sqrt 3 ≤ 17321 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hss : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 ≤ J ^ 2 := sq_nonneg J
  have p3 : 0 < J ^ 3 := by positivity
  have βl : 0 ≤ β := le_trans (by positivity) bl
  have γ0 : 0 ≤ γ := le_trans (by positivity) gl
  have s2 := mul_le_mul_of_nonneg_right hsu p2
  have s3 := mul_le_mul_of_nonneg_right hsu p3.le
  have βu' : β ≤ 1925 / 10000 * J ^ 2 := by linarith
  have γu' : γ ≤ 6417 / 100000 * J ^ 3 := by linarith
  have hγs : J ^ 3 / 9 * (9998 / 10000) ≤ Real.sqrt 3 * γ := by
    have h := mul_le_mul_of_nonneg_left gl hs0
    have e : Real.sqrt 3 * (Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000)) =
        Real.sqrt 3 * Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) := by ring
    rw [e, hss] at h
    linarith
  have hΔ := D4_arith3 hJ hJ1 hs0 hsu m0l m0u m1l m1u m2l m2u m3l m3u Al Au Bl Bu A'l A'u B'l B'u βl βu' γ0 hγs γu'
  have hn := nsq_ge ψ0 n β γ hψ hu
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have b2 := pow_le_pow_left₀ βl βu' 2
  have g2 := pow_le_pow_left₀ γ0 γu' 2
  have p4 : 0 ≤ J ^ 4 := by positivity
  have hx : 2 * β ^ 2 + γ ^ 2 ≤ 742 / 10000 * J ^ 4 := by linarith
  have hn2 : 1 - 742 / 10000 * J ^ 4 ≤ n ^ 2 := by linarith
  have hn20 : 0 ≤ 1 - 742 / 10000 * J ^ 4 := by linarith
  have hn4' := pow_le_pow_left₀ hn20 hn2 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hΔ (by positivity))
  have h := mul_le_mul_of_nonneg_right hn4' (by positivity : (0 : ℝ) ≤ 822 / 100000 * J ^ 4)
  have p12 : 0 ≤ J ^ 12 := by positivity
  linarith

/-- the first column of a matrix s_i W_ij s_j -/
theorem Mcol0 (M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (W : Matrix (Fin 4) (Fin 4) ℝ)
    (s : Fin 4 → ℝ) (s0 s1 : ℝ) (hM : ∀ u i, M u i = ∑ j, s i * W i j * s j * u j) (hs0 : s 0 = s0) (hs1 : s 1 = s1)
    (hs2 : s 2 = s1) (hs3 : s 3 = s1) :
    M (v4 1 0 0 0) = v4 (s0 * W 0 0 * s0) (s1 * W 1 0 * s0) (s1 * W 2 0 * s0) (s1 * W 3 0 * s0) := by
  rw [v4_eta (M (v4 1 0 0 0))]
  congr 1 <;> rw [hM, Fin.sum_univ_four] <;> simp only [v4_0, v4_1, v4_2, v4_3, hs0, hs1, hs2, hs3] <;> ring

theorem Mw_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖Mw N J v‖ ≤ Real.sqrt (kap0 N J) * (Real.exp (2 * J) * Real.sqrt (kap0 N J)) * ‖v‖ := by
  have e : Mw N J v = coordw N (Top N J (embw N v)) := by
    conv_lhs => rw [← coordw_embw hN v]
    rw [Mw_coordw, Pw_of_mem_H4 hN _ (embw_mem_H4 v)]
  rw [e, norm_coordw hN]
  refine (norm_Pw_le hN _).trans ((norm_Top_le hN hJ hJ1 hk21 hk10 _ (embw_mem hN v)).trans (le_of_eq ?_))
  rw [norm_embw hN]
  ring

/-- ‖pp_ψ(M_XY ψ)‖ for ψ = n(1, β, γ, β) -/
theorem kxy_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ψ0 : EuclideanSpace ℝ (Fin 4)) (n β γ : ℝ)
    (hψ : ψ0 = n • v4 1 β γ β) (hu : ‖ψ0‖ = 1) (hn0 : 0 < n) (hn1 : n ≤ 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hm2 : 0 ≤ momJ N 2 J) (KXY : ℝ) (hKXY : ∀ v, ‖MXYw N J v‖ ≤ KXY * ‖v‖) :
    ‖G2Num.Eigen.perpPart ψ0 (MXYw N J ψ0)‖ ≤ momJ N 0 J ^ 3 * momJ N 1 J ^ 2 * (2 * β + γ) +
      momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J + Real.sqrt N * momJ N 2 J ^ 2 +
        Real.sqrt N * momJ N 2 J * momJ N 1 J) + KXY * (2 * β + γ) := by
  obtain ⟨h0, h1⟩ := mom01_pos hN hJ
  obtain ⟨k1, k2, -⟩ := kap_sqrt h0.le h1.le
  have hK0 : 0 ≤ KXY := by
    have := hKXY (v4 1 0 0 0)
    rw [norm_v4_first, abs_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hv : v4 1 β γ β = v4 1 0 0 0 + v4 0 β γ β := by rw [v4_add]; norm_num
  have hw : ‖v4 0 β γ β‖ ≤ 2 * β + γ := (norm_v4_le_sum le_rfl hβ hγ hβ).trans (le_of_eq (by ring))
  have hpe : ‖G2Num.Eigen.perpPart ψ0 (v4 1 0 0 0)‖ ≤ 2 * β + γ := by
    have e1 : v4 1 0 0 0 = -(v4 0 β γ β) + n⁻¹ • ψ0 := by
      rw [hψ, smul_smul, inv_mul_cancel₀ hn0.ne', one_smul, hv]; abel
    rw [e1, pp_add, pp_smul, pp_self _ hu, smul_zero, add_zero]
    exact (norm_pp_le _ _ hu).trans (by rw [norm_neg]; exact hw)
  have hcol := Mcol0 (MXYw N J) (XYV4 N J) (fun i => Real.sqrt (kap N J i)) (Real.sqrt (momJ N 0 J ^ 3))
    (Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J))
    (fun u i => by rw [MXYw_apply]; exact Finset.sum_congr rfl fun j _ => by rw [TXY4_entry hN hJ]) rfl rfl rfl rfl
  have ex : ∀ w : ℝ, Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) * w * Real.sqrt (momJ N 0 J ^ 3) =
      momJ N 0 J ^ 2 * momJ N 1 J * w := fun w => by
    rw [← k2]; ring
  have ex0 : Real.sqrt (momJ N 0 J ^ 3) * XYV4 N J 0 0 * Real.sqrt (momJ N 0 J ^ 3) =
      momJ N 0 J ^ 3 * XYV4 N J 0 0 := by
    rw [show Real.sqrt (momJ N 0 J ^ 3) * XYV4 N J 0 0 * Real.sqrt (momJ N 0 J ^ 3) =
      Real.sqrt (momJ N 0 J ^ 3) ^ 2 * XYV4 N J 0 0 by ring, k1]
  rw [ex0, ex, ex, ex] at hcol
  have hcol' : MXYw N J (v4 1 0 0 0) = (momJ N 0 J ^ 3 * XYV4 N J 0 0) • v4 1 0 0 0 +
      v4 0 (momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 1 0) (momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 2 0)
        (momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 3 0) := by
    rw [hcol, v4_smul, v4_add]
    congr 1 <;> ring
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hx0 : 0 ≤ momJ N 0 J ^ 3 * XYV4 N J 0 0 := by
    show 0 ≤ momJ N 0 J ^ 3 * momJ N 1 J ^ 2; positivity
  have hx1 : 0 ≤ momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 1 0 := by
    show 0 ≤ momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J); positivity
  have hx2 : 0 ≤ momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 2 0 := by
    show 0 ≤ momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J ^ 2); positivity
  have hx3 : 0 ≤ momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 3 0 := by
    show 0 ≤ momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J); positivity
  have hPe : ‖G2Num.Eigen.perpPart ψ0 (MXYw N J (v4 1 0 0 0))‖ ≤ momJ N 0 J ^ 3 * XYV4 N J 0 0 * (2 * β + γ) +
      (momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 1 0 + momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 2 0 +
        momJ N 0 J ^ 2 * momJ N 1 J * XYV4 N J 3 0) := by
    rw [hcol', pp_add, pp_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0]
      exact mul_le_mul_of_nonneg_left hpe hx0
    · refine (norm_pp_le _ _ hu).trans ((norm_v4_le_sum le_rfl hx1 hx2 hx3).trans (le_of_eq ?_))
      ring
  have hPe' : ‖G2Num.Eigen.perpPart ψ0 (MXYw N J (v4 1 0 0 0))‖ ≤ momJ N 0 J ^ 3 * momJ N 1 J ^ 2 * (2 * β + γ) +
      (momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J) +
        momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J ^ 2) +
        momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J)) := hPe
  have hMψ : MXYw N J ψ0 = n • (MXYw N J (v4 1 0 0 0) + MXYw N J (v4 0 β γ β)) := by
    rw [hψ, map_smul, hv, map_add]
  rw [hMψ, pp_smul, pp_add, norm_smul, Real.norm_eq_abs, abs_of_pos hn0]
  have hb : ‖G2Num.Eigen.perpPart ψ0 (MXYw N J (v4 0 β γ β))‖ ≤ KXY * (2 * β + γ) :=
    (norm_pp_le _ _ hu).trans ((hKXY _).trans (mul_le_mul_of_nonneg_left hw hK0))
  have hs := (norm_add_le _ _).trans (add_le_add hPe' hb)
  have hS0 : 0 ≤ momJ N 0 J ^ 3 * momJ N 1 J ^ 2 * (2 * β + γ) +
      momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J + Real.sqrt N * momJ N 2 J ^ 2 +
        Real.sqrt N * momJ N 2 J * momJ N 1 J) + KXY * (2 * β + γ) := by positivity
  calc n * ‖G2Num.Eigen.perpPart ψ0 (MXYw N J (v4 1 0 0 0)) + G2Num.Eigen.perpPart ψ0 (MXYw N J (v4 0 β γ β))‖
      ≤ n * (momJ N 0 J ^ 3 * momJ N 1 J ^ 2 * (2 * β + γ) +
        momJ N 0 J ^ 2 * momJ N 1 J * (Real.sqrt N * momJ N 2 J * momJ N 1 J + Real.sqrt N * momJ N 2 J ^ 2 +
          Real.sqrt N * momJ N 2 J * momJ N 1 J) + KXY * (2 * β + γ)) := by
        refine mul_le_mul_of_nonneg_left (hs.trans (le_of_eq ?_)) hn0.le
        ring
    _ ≤ _ := mul_le_of_le_one_left hS0 hn1

end G2S1W
