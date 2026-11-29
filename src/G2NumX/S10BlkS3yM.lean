/- generated from G2SJ3.S10BlkS abd98515 -/
/- generated from S10Blk.lean 92236b2e; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10BlkS, N = 3 proofs ported to the small-J world): stmt_S10_blockPair_SJ3
(StmtsS10a), from S10Blk (stmt_S10_blockPair of core 5c). The generic section is text; the interval
section reads efB as the stage-6 record field (anglesS, through s3_sub% as thq in S9Q5S), angleOk through s3_angle_ef and the
true block φ_2, φ_3, φ_4 from P6 (HypSJ).
With V = span(v̂_1, v̂_2, v̂_3) and W = span(φ_2, φ_3, φ_4) (orthonormal since λ_4 > 0):
- gram_bil_le: |Σ_a ⟨v̂_a, x⟩⟨v̂_a, y⟩ - ⟨P_V x, y⟩| ≤ ε(1 + ε)/(1 - ε) ‖x‖ ‖y‖ for Gram deviation ε < 1 (the coefficients
  of P_V x, the lower and upper frame bounds and a matrix-vector Cauchy-Schwarz); efB_ge: ε(1 + ε)/(1 - ε) ≤ efB (SI);
- proj_diff_le: ‖P_W x - P_V x‖ ≤ θ ‖x‖ from the two one-sided gaps (orthogonal split), the gap V → W from W → V by
  GenLA5 dist_proj_symm (dimension 3 on both sides);
- blk_core: Σ_l ⟨φ_l, U⟩⟨φ_l, U'⟩ = ⟨P_W U, U'⟩, the dB terms by bilinearity and ‖P_W‖ ≤ 1;
- tm3_lower: TM.lower of the three TM products lies below Σ_l ⟨v̂_{l+1}, u_X⟩⟨v̂_{l+1}, u_Y⟩; the rounding by umul_scale.
-/
import G2NumX.As4S3yM
import G2Num.SJ3Y.CertS5H
import G2Num.SJ3Y.CertS6eH
import G2S4a.GenLA5


set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

section Gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the upper frame bound of a near-orthonormal frame -/
theorem frame_gram_upper {k : ℕ} (w : Fin k → E) (ε : ℝ)
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (c : Fin k → ℝ) :
    ‖∑ a, c a • w a‖ ^ 2 ≤ (1 + ε) * ∑ a, c a ^ 2 := by
  have hexp0 : ‖∑ a, c a • w a‖ ^ 2 = ∑ a, ∑ b, c a * c b * ⟪w a, w b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (w a) (w b)]
    ring
  have hdiag : ∑ a, ∑ b, (if a = b then (1 : ℝ) else 0) * (c a * c b) = ∑ a, c a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [if_pos rfl, one_mul, sq]
  have hexp : ‖∑ a, c a • w a‖ ^ 2 =
      ∑ a, c a ^ 2 + ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b) := by
    rw [hexp0, ← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hcs : |∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b)| ≤ ε * ∑ a, c a ^ 2 := by
    have h1 : (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b)) ^ 2 ≤
        (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) * (∑ a, ∑ b, (c a * c b) ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcc : ∑ a, ∑ b, (c a * c b) ^ 2 = (∑ a, c a ^ 2) ^ 2 := by
      rw [sq (∑ a, c a ^ 2), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcc] at h1
    have h2 := Real.abs_le_sqrt h1
    have hD0 : (0 : ℝ) ≤ ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    rw [Real.sqrt_mul hD0, Real.sqrt_sq (Finset.sum_nonneg fun a _ => sq_nonneg (c a))] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun a _ => sq_nonneg (c a)))
  rw [hexp]
  have h3 := le_abs_self (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b))
  linarith

/-- Cauchy-Schwarz row by row: ‖M c‖² ≤ ‖M‖_F² ‖c‖² -/
theorem mat_vec_sq {k : ℕ} (M : Fin k → Fin k → ℝ) (c : Fin k → ℝ) :
    ∑ a, (∑ b, M a b * c b) ^ 2 ≤ (∑ a, ∑ b, M a b ^ 2) * ∑ b, c b ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- ★ V Vᵀ against P_V: |Σ_a ⟨w_a, x⟩⟨w_a, y⟩ - ⟨P_V x, y⟩| ≤ ε(1 + ε)/(1 - ε) ‖x‖ ‖y‖ for Gram deviation ε < 1 -/
theorem gram_bil_le {k : ℕ} (w : Fin k → E) {ε : ℝ}
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (hε1 : ε < 1)
    [(Submodule.span ℝ (Set.range w)).HasOrthogonalProjection] (x y : E) :
    |∑ a, ⟪w a, x⟫_ℝ * ⟪w a, y⟫_ℝ - ⟪(Submodule.span ℝ (Set.range w)).starProjection x, y⟫_ℝ| ≤
      ε * (1 + ε) / (1 - ε) * ‖x‖ * ‖y‖ := by
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans hε
  have hpos : 0 < 1 - ε := by linarith
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (Submodule.starProjection_apply_mem (Submodule.span ℝ (Set.range w)) x)
  obtain ⟨e, he⟩ : ∃ e : Fin k → ℝ, e = fun a => ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * c b := ⟨_, rfl⟩
  have hwx : ∀ a, ⟪w a, x⟫_ℝ = c a + e a := by
    intro a
    have h0 := Submodule.starProjection_inner_eq_zero x (w a)
      (Submodule.subset_span ⟨a, rfl⟩ : w a ∈ Submodule.span ℝ (Set.range w))
    rw [inner_sub_left] at h0
    have h1 : ⟪w a, x⟫_ℝ = ⟪w a, (Submodule.span ℝ (Set.range w)).starProjection x⟫_ℝ := by
      rw [real_inner_comm x (w a), real_inner_comm ((Submodule.span ℝ (Set.range w)).starProjection x) (w a)]
      linarith
    rw [h1, ← hc, inner_sum, he]
    simp only [real_inner_smul_right]
    have h2 : ∑ b, c b * ⟪w a, w b⟫_ℝ =
        ∑ b, ((if a = b then (1 : ℝ) else 0) * c b + (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * c b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h2, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [if_pos rfl, one_mul]
  have hdiff : ∑ a, ⟪w a, x⟫_ℝ * ⟪w a, y⟫_ℝ - ⟪(Submodule.span ℝ (Set.range w)).starProjection x, y⟫_ℝ =
      ⟪∑ a, e a • w a, y⟫_ℝ := by
    rw [← hc, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left, hwx a]
    ring
  have hlow := frame_gram_lower w ε hε c
  have hPx : ‖∑ a, c a • w a‖ ≤ ‖x‖ := by
    rw [hc]
    exact Submodule.norm_starProjection_apply_le _ x
  have hup := frame_gram_upper w ε hε e
  have hmv := mat_vec_sq (fun a b => ⟪w a, w b⟫_ℝ - if a = b then 1 else 0) c
  have hMs : ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2 ≤ ε ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    calc ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2
        = Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hε 2
  have he2 : ∑ a, e a ^ 2 ≤ ε ^ 2 * ∑ a, c a ^ 2 := by
    rw [he]
    exact hmv.trans (mul_le_mul_of_nonneg_right hMs (Finset.sum_nonneg fun a _ => sq_nonneg (c a)))
  have hc2 : (1 - ε) * ∑ a, c a ^ 2 ≤ ‖x‖ ^ 2 :=
    hlow.trans (pow_le_pow_left₀ (norm_nonneg _) hPx 2)
  have hc0 : 0 ≤ ∑ a, c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (c a)
  have hK : (1 + ε) * ε ^ 2 / (1 - ε) ≤ (ε * (1 + ε) / (1 - ε)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hpos (pow_pos hpos 2)]
    have h3 : 0 ≤ ε ^ 3 * (1 + ε) * (1 - ε) := mul_nonneg (mul_nonneg (pow_nonneg hε0 3) (by linarith)) hpos.le
    nlinarith [h3]
  have hnorm : ‖∑ a, e a • w a‖ ^ 2 ≤ (ε * (1 + ε) / (1 - ε) * ‖x‖) ^ 2 := by
    have h4 : (1 + ε) * ∑ a, e a ^ 2 ≤ (1 + ε) * ε ^ 2 * ∑ a, c a ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he2 (by linarith)
    have h5 : (1 + ε) * ε ^ 2 * ∑ a, c a ^ 2 ≤ (1 + ε) * ε ^ 2 / (1 - ε) * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      have h6 : 0 ≤ (1 + ε) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg ε)
      calc (1 + ε) * ε ^ 2 * (∑ a, c a ^ 2) * (1 - ε) = (1 + ε) * ε ^ 2 * ((1 - ε) * ∑ a, c a ^ 2) := by ring
        _ ≤ (1 + ε) * ε ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hc2 h6
    have h7 : (1 + ε) * ε ^ 2 / (1 - ε) * ‖x‖ ^ 2 ≤ (ε * (1 + ε) / (1 - ε)) ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    rw [mul_pow]
    linarith [hup, h4, h5, h7]
  have hK0 : 0 ≤ ε * (1 + ε) / (1 - ε) := div_nonneg (mul_nonneg hε0 (by linarith)) hpos.le
  have hn : ‖∑ a, e a • w a‖ ≤ ε * (1 + ε) / (1 - ε) * ‖x‖ :=
    le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hK0 (norm_nonneg _)) hnorm
  rw [hdiff]
  calc |⟪∑ a, e a • w a, y⟫_ℝ| ≤ ‖∑ a, e a • w a‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ ≤ ε * (1 + ε) / (1 - ε) * ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- the projection onto the span of an orthonormal family -/
theorem proj_orthonormal_eq {k : ℕ} (φ : Fin k → E) (hφ : Orthonormal ℝ φ)
    [(Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection] (x : E) :
    (Submodule.span ℝ (Set.range φ)).starProjection x = ∑ a, ⟪φ a, x⟫_ℝ • φ a := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
  intro z hz
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  rw [inner_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [real_inner_smul_right, inner_sub_left, sum_inner]
  have h1 : ∑ a, ⟪⟪φ a, x⟫_ℝ • φ a, φ b⟫_ℝ = ⟪φ b, x⟫_ℝ := by
    simp only [real_inner_smul_left]
    rw [Finset.sum_eq_single b (fun a _ hab => by rw [orthonormal_iff_ite.mp hφ a b, if_neg hab, mul_zero])
      (fun h => absurd (Finset.mem_univ b) h)]
    rw [orthonormal_iff_ite.mp hφ b b, if_pos rfl, mul_one]
  rw [h1, real_inner_comm x (φ b), sub_self, mul_zero]

/-- ★ ‖P_W x - P_V x‖ ≤ θ ‖x‖ from the two one-sided gaps -/
theorem proj_diff_le (V W : Submodule ℝ E) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] {θ : ℝ}
    (hθ : 0 ≤ θ) (hWV : ∀ y ∈ W, ‖y - V.starProjection y‖ ≤ θ * ‖y‖)
    (hVW : ∀ y ∈ V, ‖y - W.starProjection y‖ ≤ θ * ‖y‖) (x : E) :
    ‖W.starProjection x - V.starProjection x‖ ≤ θ * ‖x‖ := by
  have hpW : W.starProjection x ∈ W := Submodule.starProjection_apply_mem W x
  have hzW : W.starProjection (x - W.starProjection x) = 0 := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hpW, sub_self]
  have hsplit : W.starProjection x - V.starProjection x =
      (W.starProjection x - V.starProjection (W.starProjection x)) - V.starProjection (x - W.starProjection x) := by
    rw [map_sub]
    abel
  have horth : ⟪W.starProjection x - V.starProjection (W.starProjection x),
      V.starProjection (x - W.starProjection x)⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem V _)
  have h1 : ‖W.starProjection x - V.starProjection (W.starProjection x)‖ ≤ θ * ‖W.starProjection x‖ := hWV _ hpW
  have h2 : ‖V.starProjection (x - W.starProjection x)‖ ≤ θ * ‖x - W.starProjection x‖ := by
    have hqV : V.starProjection (x - W.starProjection x) ∈ V := Submodule.starProjection_apply_mem V _
    have e1 : ‖V.starProjection (x - W.starProjection x)‖ ^ 2 =
        ⟪V.starProjection (x - W.starProjection x), x - W.starProjection x⟫_ℝ := by
      have h0 := Submodule.starProjection_inner_eq_zero (x - W.starProjection x) _ hqV
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
      rw [real_inner_comm]
      linarith
    have e2 : ⟪W.starProjection (V.starProjection (x - W.starProjection x)), x - W.starProjection x⟫_ℝ = 0 := by
      rw [Submodule.inner_starProjection_left_eq_right, hzW, inner_zero_right]
    have e3 : ‖V.starProjection (x - W.starProjection x)‖ ^ 2 ≤
        θ * ‖V.starProjection (x - W.starProjection x)‖ * ‖x - W.starProjection x‖ := by
      have e4 : ‖V.starProjection (x - W.starProjection x)‖ ^ 2 =
          ⟪V.starProjection (x - W.starProjection x) - W.starProjection (V.starProjection (x - W.starProjection x)),
            x - W.starProjection x⟫_ℝ := by
        rw [inner_sub_left, e2, sub_zero, e1]
      rw [e4]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hVW _ hqV) (norm_nonneg _))
    by_cases hq0 : ‖V.starProjection (x - W.starProjection x)‖ = 0
    · rw [hq0]
      exact mul_nonneg hθ (norm_nonneg _)
    · have hqpos : 0 < ‖V.starProjection (x - W.starProjection x)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
      have h3 : ‖V.starProjection (x - W.starProjection x)‖ * ‖V.starProjection (x - W.starProjection x)‖ ≤
          ‖V.starProjection (x - W.starProjection x)‖ * (θ * ‖x - W.starProjection x‖) := by
        rw [← sq]
        linarith
      exact le_of_mul_le_mul_left h3 hqpos
  have hpz := norm_sq_eq_proj_add W x
  have hsq : ‖W.starProjection x - V.starProjection x‖ ^ 2 ≤ (θ * ‖x‖) ^ 2 := by
    rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero, mul_pow, hpz]
    have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at h1' h2'
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hθ (norm_nonneg _)) hsq

/-- ★ the block core: the frame product less (ε(1 + ε)/(1 - ε) + θ) ‖u‖ ‖u'‖ and the two dB terms is a lower bound of
the true block Σ_a ⟨φ_a, U⟩⟨φ_a, U'⟩ (φ orthonormal, w with Gram deviation ε < 1, span φ within θ of span w) -/
theorem blk_core (w φ : Fin 3 → E) (hφ : Orthonormal ℝ φ) {ε θ : ℝ}
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (hε1 : ε < 1)
    (hθ : ∀ y ∈ Submodule.span ℝ (Set.range φ), Metric.infDist y (Submodule.span ℝ (Set.range w) : Set E) ≤ θ * ‖y‖)
    (u u' U U' : E) :
    ∑ a, ⟪w a, u⟫_ℝ * ⟪w a, u'⟫_ℝ - (ε * (1 + ε) / (1 - ε) + θ) * ‖u‖ * ‖u'‖ - ‖U - u‖ * (‖u'‖ + ‖U' - u'‖) -
        ‖u‖ * ‖U' - u'‖ ≤ ∑ a, ⟪φ a, U⟫_ℝ * ⟪φ a, U'⟫_ℝ := by
  haveI hVfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hVop : (Submodule.span ℝ (Set.range w)).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  haveI hWfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : (Submodule.span ℝ (Set.range φ)).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hpos : 0 < 1 - ε := by linarith
  -- θ ≥ 0 at the unit vector φ 0
  have hθ0 : 0 ≤ θ := by
    have h0 := hθ (φ 0) (Submodule.subset_span ⟨0, rfl⟩)
    rw [hφ.1 0, mul_one] at h0
    exact le_trans Metric.infDist_nonneg h0
  -- dimensions
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := frame_gram_lower w ε hε g
    rw [hg, norm_zero] at h1
    have h2 : ∑ a, g a ^ 2 ≤ 0 := by
      have h3 : (1 - ε) * ∑ a, g a ^ 2 ≤ (1 - ε) * 0 := by
        rw [mul_zero]
        have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [h00] at h1
        exact h1
      exact le_of_mul_le_mul_left h3 hpos
    have h4 : g i ^ 2 ≤ ∑ a, g a ^ 2 := Finset.single_le_sum (fun a _ => sq_nonneg (g a)) (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (h4.trans h2) (sq_nonneg _))
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) := by
    rw [finrank_span_eq_card hli, finrank_span_eq_card hφ.linearIndependent]
  have hWV : ∀ y ∈ Submodule.span ℝ (Set.range φ),
      ‖y - (Submodule.span ℝ (Set.range w)).starProjection y‖ ≤ θ * ‖y‖ := by
    intro y hy
    rw [← infDist_eq_norm_sub_proj _ y]
    exact hθ y hy
  have hVW := dist_proj_symm _ _ hdim hθ0 hWV
  have hdiff := proj_diff_le _ _ hθ0 hWV hVW
  have hB : ∀ x y : E, ∑ a, ⟪φ a, x⟫_ℝ * ⟪φ a, y⟫_ℝ = ⟪(Submodule.span ℝ (Set.range φ)).starProjection x, y⟫_ℝ := by
    intro x y
    rw [proj_orthonormal_eq φ hφ x, sum_inner]
    simp only [real_inner_smul_left]
  have hA := gram_bil_le w hε hε1 u u'
  -- the gap term
  have hM2a : |⟪(Submodule.span ℝ (Set.range φ)).starProjection u, u'⟫_ℝ -
      ⟪(Submodule.span ℝ (Set.range w)).starProjection u, u'⟫_ℝ| ≤ θ * ‖u‖ * ‖u'‖ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hdiff u) (norm_nonneg _))
  -- the dB terms
  have hM1 : |⟪(Submodule.span ℝ (Set.range φ)).starProjection U, U'⟫_ℝ -
      ⟪(Submodule.span ℝ (Set.range φ)).starProjection u, u'⟫_ℝ| ≤
      ‖U - u‖ * (‖u'‖ + ‖U' - u'‖) + ‖u‖ * ‖U' - u'‖ := by
    have e : ⟪(Submodule.span ℝ (Set.range φ)).starProjection U, U'⟫_ℝ -
        ⟪(Submodule.span ℝ (Set.range φ)).starProjection u, u'⟫_ℝ =
        ⟪(Submodule.span ℝ (Set.range φ)).starProjection (U - u), U'⟫_ℝ +
          ⟪(Submodule.span ℝ (Set.range φ)).starProjection u, U' - u'⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    have hU' : ‖U'‖ ≤ ‖u'‖ + ‖U' - u'‖ := by
      have := norm_add_le u' (U' - u')
      rwa [add_sub_cancel] at this
    have h1 : |⟪(Submodule.span ℝ (Set.range φ)).starProjection (U - u), U'⟫_ℝ| ≤ ‖U - u‖ * (‖u'‖ + ‖U' - u'‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (Submodule.norm_starProjection_apply_le _ _) hU' (norm_nonneg _)
        (norm_nonneg _))
    have h2 : |⟪(Submodule.span ℝ (Set.range φ)).starProjection u, U' - u'⟫_ℝ| ≤ ‖u‖ * ‖U' - u'‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (Submodule.norm_starProjection_apply_le _ _)
        (norm_nonneg _))
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [hB U U']
  have hA' := le_abs_self (∑ a, ⟪w a, u⟫_ℝ * ⟪w a, u'⟫_ℝ - ⟪(Submodule.span ℝ (Set.range w)).starProjection u, u'⟫_ℝ)
  have h2' := neg_abs_le (⟪(Submodule.span ℝ (Set.range φ)).starProjection u, u'⟫_ℝ -
    ⟪(Submodule.span ℝ (Set.range w)).starProjection u, u'⟫_ℝ)
  have h1' := neg_abs_le (⟪(Submodule.span ℝ (Set.range φ)).starProjection U, U'⟫_ℝ -
    ⟪(Submodule.span ℝ (Set.range φ)).starProjection u, u'⟫_ℝ)
  have hsplit : (ε * (1 + ε) / (1 - ε) + θ) * ‖u‖ * ‖u'‖ =
      ε * (1 + ε) / (1 - ε) * ‖u‖ * ‖u'‖ + θ * ‖u‖ * ‖u'‖ := by ring
  rw [hsplit]
  linarith [hA, hM2a, hM1]

end Gen

/-! ### the core quantities -/

set_option maxRecDepth 4000 in
theorem s3_efB_v (r : R0) (f : R1) (g : R3) (s : R5) :
    (anglesS r f g s).efB = s3_divHi (s3_sub% (anglesS r f g s) 8 2) (s3_sub% (anglesS r f g s) 8 1) := by
  rw [anglesS.eq_1]

set_option maxRecDepth 4000 in
theorem s3_efBN_v (r : R0) (f : R1) (g : R3) (s : R5) :
    s3_sub% (anglesS r f g s) 8 2 = SI.pt (anglesS r f g s).ef * (SI.one + SI.pt (anglesS r f g s).ef) := by
  rw [anglesS.eq_1]

set_option maxRecDepth 4000 in
theorem s3_efBD_v (r : R0) (f : R1) (g : R3) (s : R5) : s3_sub% (anglesS r f g s) 8 1 = SI.one - SI.pt (anglesS r f g s).ef := by
  rw [anglesS.eq_1]

/-- the stage-6 efB at symbolic arguments: ef(1 + ef)/(1 - ef), upper end (the chain above; kernel-checked syntactically) -/
theorem s3_efB_rec {r : R0} {f : R1} {g : R3} {s5 : R5} {a : R6} (ha : a = anglesS r f g s5) :
    a.efB = (SI.pt a.ef * (SI.one + SI.pt a.ef) / (SI.one - SI.pt a.ef)).hi := by
  subst ha
  rw [s3_efB_v, s3_efBN_v, s3_efBD_v, s3_divHi_eq]

/-- the defining equation of efBOf at one interval (record form; the kernel never unfolds the interval division) -/
theorem efBOf_def (iv : IvData) :
    efBOf iv = (SI.pt (efOf iv) * (SI.one + SI.pt (efOf iv)) / (SI.one - SI.pt (efOf iv))).hi := by
  have ha : s6Of iv = anglesS (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) := rfl
  have heB : efBOf iv = (s6Of iv).efB := congrFun P14.efBOf_fn iv
  rw [heB, s3_efB_rec ha, show (s6Of iv).ef = efOf iv from rfl]

/-- ε(1 + ε)/(1 - ε) ≤ efB at ε = ef/2^Q (angleOk: 2 ef < SQ) -/
theorem efB_ge {iv : IvData} (hang : angleOk iv = true) :
    ((efOf iv : ℝ) / 2 ^ Q) * (1 + (efOf iv : ℝ) / 2 ^ Q) / (1 - (efOf iv : ℝ) / 2 ^ Q) ≤ (efBOf iv : ℝ) / 2 ^ Q := by
  have h2 := s3_angle_ef hang
  have hlo : 0 < (SI.one - SI.pt (efOf iv)).lo := by
    show (0 : ℤ) < 1 * SQ - efOf iv
    have := SQ_pos
    omega
  have h1 := SI.mem_add mem_one' (SI.mem_pt (efOf iv))
  have h3 := SI.mem_mul (SI.mem_pt (efOf iv)) h1
  have h4 := SI.mem_sub mem_one' (SI.mem_pt (efOf iv))
  have h5 := SI.mem_div h3 h4 (Or.inl hlo)
  rw [efBOf_def iv]
  exact P5.divQ_le_of_mem h5

/-- ef/2^Q < 1 (angleOk) -/
theorem ef_lt_one {iv : IvData} (hang : angleOk iv = true) : (efOf iv : ℝ) / 2 ^ Q < 1 := by
  have h2 := s3_angle_ef hang
  have h3 : efOf iv < SQ := by
    have := SQ_pos
    omega
  have h4 : (efOf iv : ℝ) < 2 ^ Q := by
    rw [← SQ_cast]
    exact_mod_cast h3
  rw [div_lt_one (by positivity)]
  exact h4

/-- the three TM products: TM.lower of their sum lies below the value at t -/
theorem tm3_lower {iv : IvData} {t : ℝ} (ht : InI iv t) (fX fY : Array TM) {x0 x1 x2 y0 y1 y2 : ℝ}
    (hx0 : TMMemAt fX[0]! t x0) (hx1 : TMMemAt fX[1]! t x1) (hx2 : TMMemAt fX[2]! t x2)
    (hy0 : TMMemAt fY[0]! t y0) (hy1 : TMMemAt fY[1]! t y1) (hy2 : TMMemAt fY[2]! t y2) :
    (TM.lower (ctxOf iv) (TM.mul (ctxOf iv) fX[0]! fY[0]! + TM.mul (ctxOf iv) fX[1]! fY[1]! +
      TM.mul (ctxOf iv) fX[2]! fY[2]!) : ℝ) / 2 ^ Q ≤ x0 * y0 + x1 * y1 + x2 * y2 := by
  obtain ⟨φ0, e0, v0⟩ := encl_of_memAt (h := (s0Of iv).hq) hx0
  obtain ⟨φ1, e1, v1⟩ := encl_of_memAt (h := (s0Of iv).hq) hx1
  obtain ⟨φ2, e2, v2⟩ := encl_of_memAt (h := (s0Of iv).hq) hx2
  obtain ⟨ψ0, f0, w0⟩ := encl_of_memAt (h := (s0Of iv).hq) hy0
  obtain ⟨ψ1, f1, w1⟩ := encl_of_memAt (h := (s0Of iv).hq) hy1
  obtain ⟨ψ2, f2, w2⟩ := encl_of_memAt (h := (s0Of iv).hq) hy2
  have hE := TM.encl_add (TM.encl_add (TM.encl_mul e0 f0) (TM.encl_mul e1 f1)) (TM.encl_mul e2 f2)
  have hl : (TM.lower (ctxOf iv) (TM.mul (ctxOf iv) fX[0]! fY[0]! + TM.mul (ctxOf iv) fX[1]! fY[1]! +
      TM.mul (ctxOf iv) fX[2]! fY[2]!) : ℝ) ≤ (φ0 t * ψ0 t + φ1 t * ψ1 t + φ2 t * ψ2 t) * 2 ^ Q :=
    TM.lower_le hE ht
  rw [v0, v1, v2, w0, w1, w2] at hl
  rw [div_le_iff₀ (by positivity)]
  exact hl

/-- a sum over Fin 3 of the shifted terms lies below the sum over Fin 4 (nonnegative terms; CertS6h) -/
theorem sum_succ_le (f : Fin 4 → ℝ) (hf : ∀ k, 0 ≤ f k) : ∑ a : Fin 3, f a.succ ≤ ∑ k : Fin 4, f k := by
  rw [Fin.sum_univ_succ f]
  linarith [hf 0]

/-- the Gram deviation of v̂_1, v̂_2, v̂_3 from the one of v̂_0, ..., v̂_3 (CertS6h gram3 with the deviation given) -/
theorem gram3_of {iv : IvData} {t ε : ℝ}
    (hg : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤ ε) :
    Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, (⟪vhatL iv (a.val + 1) t, vhatL iv (b.val + 1) t⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤
      ε := by
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hin : ∀ k l : ℕ, ⟪vhatL iv k t, vhatL iv l t⟫_ℝ = dotR (vhat iv k t) (vhat iv l t) := by
    intro k l
    have h := inner_embE_embE (orthonormal_eS_enumN3 hst) (WithLp.toLp 2 (vhat iv k t) : EuclideanSpace ℝ (Fin (nSt iv)))
      (WithLp.toLp 2 (vhat iv l t))
    rw [inner_eucl] at h
    exact h
  refine le_trans (Real.sqrt_le_sqrt ?_) hg
  have hrow : ∀ a : Fin 3, ∑ b : Fin 3, (⟪vhatL iv (a.val + 1) t, vhatL iv (b.val + 1) t⟫_ℝ - if a = b then 1 else 0) ^ 2 ≤
      ∑ l : Fin 4, (dotR (vhat iv (a.succ : ℕ) t) (vhat iv l t) - if a.succ = l then 1 else 0) ^ 2 := by
    intro a
    refine le_trans (le_of_eq ?_) (sum_succ_le (fun l : Fin 4 =>
      (dotR (vhat iv (a.succ : ℕ) t) (vhat iv l t) - if a.succ = l then 1 else 0) ^ 2) (fun l => sq_nonneg _))
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hin, Fin.val_succ, Fin.val_succ]
    simp only [Fin.succ_inj]
  refine le_trans (Finset.sum_le_sum fun a _ => hrow a) ?_
  exact sum_succ_le (fun k : Fin 4 => ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2)
    (fun k => Finset.sum_nonneg fun l _ => sq_nonneg _)

/-- ★ S10-SJ, block pair (StmtsS10a stmt_S10_blockPair_SJ3) -/
theorem stmt_S10_blockPair_SJ3_holds : stmt_S10_blockPair_SJ3 := by
  intro iv hH hang t ht hlam hgram hblk fX fY uX uY UX UY nX nY dX dY hfX hfY hnX hnY hdX hdY
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  set ε := (efOf iv : ℝ) / 2 ^ Q with hεd
  set θ := (thBOf iv : ℝ) / 2 ^ Q with hθd
  have hε1 : ε < 1 := ef_lt_one hang
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans hgram
  have hpos : 0 < 1 - ε := by linarith
  -- the families of the statement
  have eW : ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t] = fun a : Fin 3 => vhatL iv (a.val + 1) t := by
    funext a
    fin_cases a <;> rfl
  have eU : ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3, phi 3 (J0S3 iv + t) 4] =
      P6.phiB iv t := by
    funext a
    fin_cases a <;> rfl
  have hφ : Orthonormal ℝ ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3,
      phi 3 (J0S3 iv + t) 4] := by
    rw [eU]
    exact (P6.phiB_facts hH ht hlam).1
  have hgw : Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, (⟪![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t] a,
      ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t] b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε := by
    rw [eW]
    exact gram3_of hgram
  have hcore := blk_core _ _ hφ hgw hε1 hblk uX uY UX UY
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hcore
  -- the cut product
  have hT := tm3_lower ht fX fY (x0 := ⟪vhatL iv 1 t, uX⟫_ℝ) (x1 := ⟪vhatL iv 2 t, uX⟫_ℝ)
    (x2 := ⟪vhatL iv 3 t, uX⟫_ℝ) (y0 := ⟪vhatL iv 1 t, uY⟫_ℝ) (y1 := ⟪vhatL iv 2 t, uY⟫_ℝ)
    (y2 := ⟪vhatL iv 3 t, uY⟫_ℝ) (hfX 0 (by norm_num)) (hfX 1 (by norm_num)) (hfX 2 (by norm_num))
    (hfY 0 (by norm_num)) (hfY 1 (by norm_num)) (hfY 2 (by norm_num))
  -- the rounding
  have hθ0 : 0 ≤ θ := by
    have h0 := hblk (phi 3 (J0S3 iv + t) 2) (Submodule.subset_span ⟨0, rfl⟩)
    have hu : ‖phi 3 (J0S3 iv + t) 2‖ = 1 := hφ.1 0
    rw [hu, mul_one] at h0
    exact le_trans Metric.infDist_nonneg h0
  have hεB : ε * (1 + ε) / (1 - ε) ≤ (efBOf iv : ℝ) / 2 ^ Q := efB_ge hang
  have hεB0 : 0 ≤ ε * (1 + ε) / (1 - ε) := div_nonneg (mul_nonneg hε0 (by linarith)) hpos.le
  have hx1 : ε * (1 + ε) / (1 - ε) + θ ≤ ((efBOf iv + thBOf iv : ℤ) : ℝ) / 2 ^ Q := by
    rw [Int.cast_add, add_div]
    linarith
  have hu1 := P5.umul_scale (efBOf iv + thBOf iv) nX ‖uX‖ (ε * (1 + ε) / (1 - ε) + θ) (norm_nonneg _) hnX
    (add_nonneg hεB0 hθ0) hx1
  have hu2 := P5.umul_scale (umul (efBOf iv + thBOf iv) nX) nY ‖uY‖ (‖uX‖ * (ε * (1 + ε) / (1 - ε) + θ)) (norm_nonneg _)
    hnY (mul_nonneg (norm_nonneg _) (add_nonneg hεB0 hθ0)) hu1
  have hs3 : ‖uY‖ + ‖UY - uY‖ ≤ ((nY + dY : ℤ) : ℝ) / 2 ^ Q := by
    rw [Int.cast_add, add_div]
    linarith
  have hu3 := P5.umul_scale dX (nY + dY) (‖uY‖ + ‖UY - uY‖) ‖UX - uX‖ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hs3
    (norm_nonneg _) hdX
  have hu4 := P5.umul_scale dY nX ‖uX‖ ‖UY - uY‖ (norm_nonneg _) hnX (norm_nonneg _) hdY
  have hprod : ‖uY‖ * (‖uX‖ * (ε * (1 + ε) / (1 - ε) + θ)) = (ε * (1 + ε) / (1 - ε) + θ) * ‖uX‖ * ‖uY‖ := by ring
  rw [hprod] at hu2
  calc _ = (TM.lower (ctxOf iv) (TM.mul (ctxOf iv) fX[0]! fY[0]! + TM.mul (ctxOf iv) fX[1]! fY[1]! +
          TM.mul (ctxOf iv) fX[2]! fY[2]!) : ℝ) / 2 ^ Q -
        (((umul (umul (efBOf iv + thBOf iv) nX) nY : ℤ) : ℝ) / 2 ^ Q + ((umul dX (nY + dY) : ℤ) : ℝ) / 2 ^ Q +
          ((umul dY nX : ℤ) : ℝ) / 2 ^ Q) := by
        push_cast
        ring
    _ ≤ _ := by linarith [hcore, hT, hu2, hu3, hu4]

end G2Num.CertSJ3Y.S10
