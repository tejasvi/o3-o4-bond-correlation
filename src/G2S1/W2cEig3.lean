/-
G2S1.W2cEig3 (W2c part 3;: the eigen-data of the four-state block at N = 3 (§A.8 with the
proof of Lemma A.2): the ranges Rg3 of the N = 3 entries (W2cData3) and the N = 3 versions of W2cEig's lemmas. The constants are
the N = 3 ones (checked in exact arithmetic by); the generic algebra (W2cAlg) and the generic helpers
of W2cEig (sP, sQ, sS, phi1, frac_lo, frac_hi, sqrt2_bounds, sqrt_one_sub_ge) are reused.
-/
import G2S1.W2cEig

noncomputable section
open Real

namespace G2S1W

/-- the ranges of the N = 3 entries (W2cData3): d = k_0^5, a, b, κ = κ_1, h_+, h_1, ω, h_-, and a²/(κ_1 J²) -/
structure Rg3 (J d a b κ hp h1 om hm : ℝ) : Prop where
  hJ : 0 < J
  hJ1 : J ≤ 1 / 100
  d_lo : 1 + 5 / 6 * J ^ 2 ≤ d
  d_hi : d ≤ 1 + 416683 / 500000 * J ^ 2
  a_lo : 54433 / 200000 * J ^ 2 ≤ a
  a_hi : a ≤ 54437 / 200000 * J ^ 2
  b_lo : 1283 / 20000 * J ^ 3 ≤ b
  b_hi : b ≤ 12831 / 200000 * J ^ 3
  k_lo : 111111 / 1000000 * J ^ 2 ≤ κ
  k_hi : κ ≤ 27779 / 250000 * J ^ 2
  hp_lo : 1 + 799999 / 1000000 * J ^ 2 ≤ hp
  hp_hi : hp ≤ 1 + 160003 / 200000 * J ^ 2
  h1_lo : 1 + 33333 / 100000 * J ^ 2 ≤ h1
  h1_hi : h1 ≤ 1 + 166671 / 500000 * J ^ 2
  om_lo : 117851 / 250000 * J ≤ om
  om_hi : om ≤ 7366 / 15625 * J
  hm_lo : 1 + 66663 / 500000 * J ^ 2 ≤ hm
  hm_hi : hm ≤ 1 + 66671 / 500000 * J ^ 2
  a2_lo : 333333 / 500000 * κ * J ^ 2 ≤ a ^ 2
  a2_hi : a ^ 2 ≤ 41671 / 62500 * κ * J ^ 2

theorem sqrt3_bounds : 173205080 / 100000000 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 173205081 / 100000000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

section
variable {J d a b κ hp h1 om hm : ℝ} (h : Rg3 J d a b κ hp h1 om hm)
include h

theorem Rg3.J2 : J ^ 2 ≤ 1 / 10000 := by nlinarith [h.hJ1, h.hJ]
theorem Rg3.kpos : 0 < κ := by nlinarith [h.k_lo, h.hJ]
theorem Rg3.apos : 0 < a := by nlinarith [h.a_lo, h.hJ]
theorem Rg3.bpos : 0 < b := by have := pow_pos h.hJ 3; nlinarith [h.b_lo]
theorem Rg3.d_ge : 1 ≤ d := by nlinarith [h.d_lo, sq_nonneg J]

/-- d - z ≥ 1 on z ≤ κ(1 + 0.6J) (at N = 3, d - 1 ≥ 5J²/6 exceeds κ(1 + 0.6J) ≤ 0.1118 J²) -/
theorem Rg3.dz_ge1 {z : ℝ} (hz : z ≤ κ * (1 + 3 / 5 * J)) : 1 ≤ d - z := by
  have h2 := h.k_hi; have h3 := h.hJ1; have h4 := h.hJ; have h5 := h.d_lo
  nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 1 + 3 / 5 * J by linarith), sq_nonneg J]

theorem Rg3.dz_hi {z : ℝ} (hz : κ * (1 - 3 / 5 * J) ≤ z) : d - z ≤ 1 + 416683 / 500000 * J ^ 2 := by
  have h1 := h.kpos; have h3 := h.hJ1
  nlinarith [h.d_hi, mul_pos h1 (show (0 : ℝ) < 1 - 3 / 5 * J by linarith)]

theorem Rg3.dz_pos {z : ℝ} (hz : z ≤ κ * (1 + 3 / 5 * J)) : 0 < d - z := by
  have := h.dz_ge1 hz; linarith

theorem Rg3.ab_hi : a * b ≤ 1572 / 10000 * κ * J ^ 3 := by
  have ha := h.a_hi; have hb := h.b_hi; have ha0 := h.apos.le; have hb0 := h.bpos.le; have hk := h.k_lo
  have hJ0 := h.hJ
  have e1 : a * b ≤ (54437 / 200000 * J ^ 2) * (12831 / 200000 * J ^ 3) := mul_le_mul ha hb hb0 (by positivity)
  have hJ3 : 0 ≤ J ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 1572 / 10000 * J ^ 3 by positivity)]

theorem Rg3.b2_hi : b ^ 2 ≤ 3705 / 100000 * κ * J ^ 4 := by
  have hb := h.b_hi; have hb0 := h.bpos.le; have hk := h.k_lo; have hJ0 := h.hJ
  have e1 : b ^ 2 ≤ (12831 / 200000 * J ^ 3) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  nlinarith [mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 3705 / 100000 * J ^ 4 by positivity)]

/-- the entries of S(z) on Z -/
theorem Rg3.sP_bounds {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (1 + 133263 / 1000000 * J ^ 2) ≤ sP d a κ hp z ∧ sP d a κ hp z ≤ κ * (1 + 133405 / 1000000 * J ^ 2) := by
  have hD := h.dz_ge1 hz2; have hD2 := h.dz_hi hz1; have hDp := h.dz_pos hz2
  have hk := h.kpos; have hJ2 := h.J2
  have ha2 := h.a2_hi; have ha2' := h.a2_lo
  unfold sP
  constructor
  · have : a ^ 2 / (d - z) ≤ a ^ 2 := div_le_self (sq_nonneg a) hD
    nlinarith [h.hp_lo, mul_le_mul_of_nonneg_left h.hp_lo hk.le]
  · have : 66661 / 100000 * κ * J ^ 2 ≤ a ^ 2 / (d - z) := by
      rw [le_div_iff₀ hDp]
      nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le (sq_nonneg J)),
        mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 66661 / 100000 * κ * J ^ 2 by positivity)]
    nlinarith [h.hp_hi, mul_le_mul_of_nonneg_left h.hp_hi hk.le]

theorem Rg3.sS_bounds {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (1 + 3333262 / 10000000 * J ^ 2) ≤ sS d b κ h1 z ∧ sS d b κ h1 z ≤ κ * (1 + 166671 / 500000 * J ^ 2) := by
  have hD := h.dz_ge1 hz2; have hDp := h.dz_pos hz2
  have hk := h.kpos; have hJ2 := h.J2; have hb2 := h.b2_hi; have hb0 := h.bpos
  unfold sS
  constructor
  · have e1 : b ^ 2 / (d - z) ≤ b ^ 2 := div_le_self (sq_nonneg b) hD
    have hJ4 : J ^ 4 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J]
    have e2 : b ^ 2 ≤ 38 / 10000000 * κ * J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hJ4 (show (0 : ℝ) ≤ 3705 / 100000 * κ by positivity)]
    nlinarith [h.h1_lo, mul_le_mul_of_nonneg_left h.h1_lo hk.le]
  · have : 0 ≤ b ^ 2 / (d - z) := div_nonneg (sq_nonneg b) hDp.le
    nlinarith [h.h1_hi, mul_le_mul_of_nonneg_left h.h1_hi hk.le]

theorem Rg3.sQ_bounds {z : ℝ} (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (4713882 / 10000000 * J) ≤ sQ d a b κ om z ∧ sQ d a b κ om z ≤ κ * (7366 / 15625 * J) := by
  have hD := h.dz_ge1 hz2; have hDp := h.dz_pos hz2
  have hk := h.kpos; have hJ2 := h.J2; have hab := h.ab_hi; have hJ0 := h.hJ
  unfold sQ
  constructor
  · have e1 : a * b / (d - z) ≤ a * b := div_le_self (mul_nonneg h.apos.le h.bpos.le) hD
    have hJ3 : J ^ 3 ≤ J / 10000 := by nlinarith [sq_nonneg J]
    have e2 : a * b ≤ 1572 / 100000000 * κ * J := by
      nlinarith [mul_le_mul_of_nonneg_left hJ3 (show (0 : ℝ) ≤ 1572 / 10000 * κ by positivity)]
    nlinarith [h.om_lo, mul_le_mul_of_nonneg_left h.om_lo hk.le]
  · have : 0 ≤ a * b / (d - z) := div_nonneg (mul_nonneg h.apos.le h.bpos.le) hDp.le
    nlinarith [h.om_hi, mul_le_mul_of_nonneg_left h.om_hi hk.le]

/-- self-consistency: both eigenvalues of S(z) stay in Z for z ∈ Z -/
theorem Rg3.lamP_mem {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (1 - 3 / 5 * J) ≤ lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) ∧
      lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) ≤ κ * (1 + 3 / 5 * J) := by
  obtain ⟨p1, p2⟩ := h.sP_bounds hz1 hz2
  obtain ⟨s1, s2⟩ := h.sS_bounds hz1 hz2
  obtain ⟨q1, q2⟩ := h.sQ_bounds hz2
  have hk := h.kpos; have hJ0 := h.hJ; have hJ1 := h.hJ1; have hJ2 := h.J2
  have hq0 : 0 ≤ sQ d a b κ om z := le_trans (by positivity) q1
  have lo := lamP_ge (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  have hi := lamP_le (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  rw [abs_of_nonneg hq0] at lo hi
  constructor
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le]
  · have hm : max (sP d a κ hp z) (sS d b κ h1 z) ≤ κ * (1 + 166671 / 500000 * J ^ 2) :=
      max_le (le_trans p2 (by nlinarith [mul_nonneg hk.le (sq_nonneg J)])) s2
    nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le, mul_le_mul_of_nonneg_left hJ2 hk.le]

theorem Rg3.lamM_mem {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (1 - 3 / 5 * J) ≤ lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) ∧
      lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) ≤ κ * (1 + 3 / 5 * J) := by
  obtain ⟨p1, p2⟩ := h.sP_bounds hz1 hz2
  obtain ⟨s1, s2⟩ := h.sS_bounds hz1 hz2
  obtain ⟨q1, q2⟩ := h.sQ_bounds hz2
  have hk := h.kpos; have hJ0 := h.hJ; have hJ1 := h.hJ1; have hJ2 := h.J2
  have hq0 : 0 ≤ sQ d a b κ om z := le_trans (by positivity) q1
  have lo := lamM_ge (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  have hi := lamM_le (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  rw [abs_of_nonneg hq0] at lo hi
  constructor
  · have hm : κ * 1 ≤ min (sP d a κ hp z) (sS d b κ h1 z) :=
      le_min (le_trans (by nlinarith [mul_nonneg hk.le (sq_nonneg J)]) p1)
        (le_trans (by nlinarith [mul_nonneg hk.le (sq_nonneg J)]) s1)
    nlinarith [mul_nonneg hk.le hJ0.le]
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le, mul_le_mul_of_nonneg_left hJ2 hk.le]

/-- continuity of the Schur entries on Z -/
theorem Rg3.cont_lam :
    ContinuousOn (fun z => lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)) (Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) ∧
    ContinuousOn (fun z => lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)) (Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) := by
  have hden : ∀ z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)), d - z ≠ 0 := fun z hz => (h.dz_pos hz.2).ne'
  have hc : ContinuousOn (fun z => d - z) (Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) :=
    (continuous_const.sub continuous_id).continuousOn
  have cP : ContinuousOn (fun z => sP d a κ hp z) _ := continuousOn_const.sub (continuousOn_const.div hc hden)
  have cQ : ContinuousOn (fun z => sQ d a b κ om z) _ := continuousOn_const.sub (continuousOn_const.div hc hden)
  have cS : ContinuousOn (fun z => sS d b κ h1 z) _ := continuousOn_const.sub (continuousOn_const.div hc hden)
  have cR : ContinuousOn (fun z => Real.sqrt (((sP d a κ hp z - sS d b κ h1 z) / 2) ^ 2 + sQ d a b κ om z ^ 2)) _ :=
    Real.continuous_sqrt.comp_continuousOn ((((cP.sub cS).div_const 2).pow 2).add (cQ.pow 2))
  exact ⟨((cP.add cS).div_const 2).add cR, ((cP.add cS).div_const 2).sub cR⟩

/-- the cluster eigenvalues: fixed points z_± ∈ Z of z ↦ λ_±(S(z)) -/
theorem Rg3.fixed_points :
    (∃ z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)),
      lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) ∧
    (∃ z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)),
      lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) := by
  have hk := h.kpos; have hJ0 := h.hJ
  have h12 : κ * (1 - 3 / 5 * J) ≤ κ * (1 + 3 / 5 * J) := by nlinarith [mul_nonneg hk.le hJ0.le]
  obtain ⟨c1, c2⟩ := h.cont_lam
  exact ⟨fixed_point_Icc h12 c1 fun z hz => h.lamP_mem hz.1 hz.2,
    fixed_point_Icc h12 c2 fun z hz => h.lamM_mem hz.1 hz.2⟩

theorem Rg3.p_small : κ * hp ≤ 12 / 1000000 := by
  have := h.J2; have := h.kpos; nlinarith [h.k_hi, h.hp_hi, mul_le_mul_of_nonneg_left h.hp_hi h.kpos.le]
theorem Rg3.s_small : κ * h1 ≤ 12 / 1000000 := by
  have := h.J2; have := h.kpos; nlinarith [h.k_hi, h.h1_hi, mul_le_mul_of_nonneg_left h.h1_hi h.kpos.le]
theorem Rg3.q_small : κ * om ≤ 1 / 10000000 := by
  have := h.J2; have := h.kpos; have := h.hJ1; have := h.hJ
  nlinarith [h.k_hi, h.om_hi, mul_le_mul_of_nonneg_left h.om_hi h.kpos.le]
theorem Rg3.p_pos : 0 < κ * hp := mul_pos h.kpos (by nlinarith [h.hp_lo, sq_nonneg J])
theorem Rg3.s_pos : 0 < κ * h1 := mul_pos h.kpos (by nlinarith [h.h1_lo, sq_nonneg J])
theorem Rg3.q_pos : 0 < κ * om := mul_pos h.kpos (by nlinarith [h.om_lo, h.hJ])
theorem Rg3.ab2_small : a ^ 2 + b ^ 2 ≤ 1 / 10000000 := by
  have := h.J2; have := h.kpos
  nlinarith [h.a2_hi, h.b2_hi, h.k_hi, sq_nonneg J, mul_nonneg h.kpos.le (sq_nonneg J), pow_nonneg (sq_nonneg J) 2]

theorem Rg3.D_pos {t : ℝ} (ht : d ≤ t) : 99996 / 100000 ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by
  have hd := h.d_ge; have hp1 := h.p_small; have hs1 := h.s_small; have hq1 := h.q_small; have hq0 := h.q_pos
  have e1 : 999988 / 1000000 ≤ t - κ * hp := by linarith
  have e2 : 999988 / 1000000 ≤ t - κ * h1 := by linarith
  have e3 : (κ * om) ^ 2 ≤ 1 / 100000000000000 := by nlinarith
  nlinarith [mul_le_mul e1 e2 (by norm_num) (by linarith)]

/-- the fixed point μ_1 ∈ [d, d + 2(a² + b²)] -/
theorem Rg3.mu1_fixed : ∃ t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2)),
    phi1 d a b (κ * hp) (κ * om) (κ * h1) t = t := by
  have hd := h.d_ge; have hp1 := h.p_small; have hs1 := h.s_small; have hq1 := h.q_small
  have hp0 := h.p_pos; have hs0 := h.s_pos; have hq0 := h.q_pos; have ha0 := h.apos; have hb0 := h.bpos
  have hB := h.ab2_small
  have hB0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h12 : d ≤ d + 2 * (a ^ 2 + b ^ 2) := by linarith
  refine fixed_point_Icc h12 ?_ ?_
  · have hden : ∀ t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2)), (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ≠ 0 :=
      fun t ht => (lt_of_lt_of_le (by norm_num) (h.D_pos ht.1)).ne'
    unfold phi1
    exact continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) hden)
  · intro t ht
    have hD := h.D_pos ht.1
    have hDp : 0 < (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := lt_of_lt_of_le (by norm_num) hD
    have e1 : 0 < t - κ * hp := by linarith [ht.1]
    have e2 : 0 < t - κ * h1 := by linarith [ht.1]
    have ht2 : t ≤ 1 + 1 / 1000 := by nlinarith [ht.2, h.d_hi, h.J2]
    have hnum0 : 0 ≤ a ^ 2 * (t - κ * h1) + 2 * a * b * (κ * om) + b ^ 2 * (t - κ * hp) := by positivity
    unfold phi1
    constructor
    · have := div_nonneg hnum0 hDp.le
      linarith
    · have hab : 2 * a * b * (κ * om) ≤ (a ^ 2 + b ^ 2) * (1 / 10000000) := by
        nlinarith [two_mul_le_add_sq a b, mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ 2 * a * b by positivity)]
      have hnum : a ^ 2 * (t - κ * h1) + 2 * a * b * (κ * om) + b ^ 2 * (t - κ * hp)
          ≤ (a ^ 2 + b ^ 2) * (1 + 1 / 1000 + 1 / 10000000) := by
        nlinarith [mul_le_mul_of_nonneg_left (show t - κ * h1 ≤ 1 + 1 / 1000 by linarith) (sq_nonneg a),
          mul_le_mul_of_nonneg_left (show t - κ * hp ≤ 1 + 1 / 1000 by linarith) (sq_nonneg b)]
      have : (a ^ 2 * (t - κ * h1) + 2 * a * b * (κ * om) + b ^ 2 * (t - κ * hp)) /
          ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) ≤ 2 * (a ^ 2 + b ^ 2) := by
        rw [div_le_iff₀ hDp]
        nlinarith [mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * (a ^ 2 + b ^ 2) by positivity)]
      linarith

/-- (a) μ_1 -/
theorem Rg3.t_bounds {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    1 + 5 / 6 * J ^ 2 ≤ t ∧ t ≤ 1 + 8334 / 10000 * J ^ 2 := by
  have hk := h.kpos; have hJ2 := h.J2
  have e1 : a ^ 2 + b ^ 2 ≤ 41671 / 62500 * κ * J ^ 2 + 3705 / 100000 * κ * J ^ 4 := by linarith [h.a2_hi, h.b2_hi]
  have e2 : κ * J ^ 2 ≤ 27779 / 250000 * J ^ 4 := by nlinarith [h.k_hi, sq_nonneg J]
  have e3 : κ * J ^ 4 ≤ 27779 / 250000 * J ^ 6 := by nlinarith [h.k_hi, pow_nonneg (sq_nonneg J) 2]
  have e4 : J ^ 4 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J]
  have e5 : J ^ 6 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J, pow_nonneg (sq_nonneg J) 2]
  exact ⟨by linarith [ht.1, h.d_lo], by nlinarith [ht.2, h.d_hi]⟩

/-- (b) the upper cluster eigenvalue z_+ -/
theorem Rg3.zp_bounds {z : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)))
    (hfix : lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) :
    κ * (1 + 4713882 / 10000000 * J) ≤ z ∧ z ≤ κ * (1 + 48 / 100 * J) := by
  obtain ⟨p1, p2⟩ := h.sP_bounds hz.1 hz.2
  obtain ⟨s1, s2⟩ := h.sS_bounds hz.1 hz.2
  obtain ⟨q1, q2⟩ := h.sQ_bounds hz.2
  have hk := h.kpos; have hJ0 := h.hJ; have hJ2 := h.J2; have hJ1 := h.hJ1
  have hq0 : 0 ≤ sQ d a b κ om z := le_trans (by positivity) q1
  have lo := lamP_ge (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  have hi := lamP_le (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  rw [abs_of_nonneg hq0, hfix] at lo hi
  have hm : max (sP d a κ hp z) (sS d b κ h1 z) ≤ κ * (1 + 166671 / 500000 * J ^ 2) :=
    max_le (le_trans p2 (by nlinarith [mul_nonneg hk.le (sq_nonneg J)])) s2
  constructor
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le]
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le, mul_le_mul_of_nonneg_left hJ2 hk.le]

/-- (b) the lower cluster eigenvalue z_- -/
theorem Rg3.zm_bounds {z : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)))
    (hfix : lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) :
    κ * (1 - 48 / 100 * J) ≤ z ∧ z ≤ κ * (1 + 2333735 / 10000000 * J ^ 2 - 4713882 / 10000000 * J) := by
  obtain ⟨p1, p2⟩ := h.sP_bounds hz.1 hz.2
  obtain ⟨s1, s2⟩ := h.sS_bounds hz.1 hz.2
  obtain ⟨q1, q2⟩ := h.sQ_bounds hz.2
  have hk := h.kpos; have hJ0 := h.hJ; have hJ2 := h.J2
  have hq0 : 0 ≤ sQ d a b κ om z := le_trans (by positivity) q1
  have lo := lamM_ge (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  have hi := lamM_le (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  rw [abs_of_nonneg hq0, hfix] at lo hi
  have hmn : κ * 1 ≤ min (sP d a κ hp z) (sS d b κ h1 z) :=
    le_min (le_trans (by nlinarith [mul_nonneg hk.le (sq_nonneg J)]) p1)
      (le_trans (by nlinarith [mul_nonneg hk.le (sq_nonneg J)]) s1)
  constructor
  · nlinarith [mul_nonneg hk.le hJ0.le]
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le]

/-- (c) the 2×2 solve of ψ_1: common facts on [d, d + 2(a² + b²)] -/
theorem Rg3.uv_facts {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    1 ≤ t - κ * hp ∧ t - κ * hp ≤ 1 + 8334 / 10000 * J ^ 2 ∧ 1 ≤ t - κ * h1 ∧ t - κ * h1 ≤ 1 + 8334 / 10000 * J ^ 2 ∧
    (t - κ * hp) * (t - κ * h1) * (1 - 1 / 10000000000000) ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ∧
    (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ≤ (t - κ * hp) * (t - κ * h1) := by
  obtain ⟨tl, th⟩ := h.t_bounds ht
  have hk := h.kpos; have hJ2 := h.J2; have hq1 := h.q_small; have hq0 := h.q_pos
  have hp0 := h.p_pos; have hs0 := h.s_pos
  have hpl : κ * hp ≤ 1112 / 10000 * J ^ 2 := by
    have := mul_le_mul h.k_hi h.hp_hi (by nlinarith [h.hp_lo, sq_nonneg J]) (by positivity)
    nlinarith [sq_nonneg J, pow_nonneg (sq_nonneg J) 2]
  have hsl : κ * h1 ≤ 1112 / 10000 * J ^ 2 := by
    have := mul_le_mul h.k_hi h.h1_hi (by nlinarith [h.h1_lo, sq_nonneg J]) (by positivity)
    nlinarith [sq_nonneg J, pow_nonneg (sq_nonneg J) 2]
  have tp1 : 1 ≤ t - κ * hp := by nlinarith
  have ts1 : 1 ≤ t - κ * h1 := by nlinarith
  have hq2 : (κ * om) ^ 2 ≤ 1 / 100000000000000 := by nlinarith
  have huv : 1 ≤ (t - κ * hp) * (t - κ * h1) := by nlinarith
  refine ⟨tp1, by linarith, ts1, by linarith, by nlinarith, by nlinarith [sq_nonneg (κ * om)]⟩

/-- (b) μ_1 - d by Cramer, with t - κh_+ ≥ 1 and t - κh_1 ≥ 1 -/
theorem Rg3.t_sub_d {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2)))
    (hfix : phi1 d a b (κ * hp) (κ * om) (κ * h1) t = t) : t - d ≤ 6667400 / 10000000 * κ * J ^ 2 := by
  obtain ⟨tp1, -, ts1, -, hDl, -⟩ := h.uv_facts ht
  have hk := h.kpos; have hJ2 := h.J2; have hq1 := h.q_small; have hq0 := h.q_pos
  have ha0 := h.apos; have hb0 := h.bpos
  set u := t - κ * hp with hu
  set v := t - κ * h1 with hv
  have huv : 1 ≤ u * v := by nlinarith
  have hDp : 0 < u * v - (κ * om) ^ 2 := by nlinarith
  unfold phi1 at hfix
  have e : t - d = (a ^ 2 * v + 2 * a * b * (κ * om) + b ^ 2 * u) / (u * v - (κ * om) ^ 2) := by
    rw [hu, hv]; linarith
  rw [e, div_le_iff₀ hDp]
  have hab : 2 * a * b * (κ * om) ≤ (a ^ 2 + b ^ 2) * (1 / 10000000) := by
    nlinarith [two_mul_le_add_sq a b, mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ 2 * a * b by positivity)]
  have hab0 : 0 ≤ 2 * a * b * (κ * om) := by positivity
  have hc : a ^ 2 + b ^ 2 ≤ 66673971 / 100000000 * κ * J ^ 2 := by
    have := h.a2_hi; have := h.b2_hi
    nlinarith [mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le (sq_nonneg J))]
  have hcp : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  -- numerator ≤ (a² + b² + 2abq) u v
  have n1 : a ^ 2 * v ≤ a ^ 2 * (u * v) := by
    have : v ≤ u * v := by nlinarith
    exact mul_le_mul_of_nonneg_left this (sq_nonneg a)
  have n2 : b ^ 2 * u ≤ b ^ 2 * (u * v) := by
    have : u ≤ u * v := by nlinarith
    exact mul_le_mul_of_nonneg_left this (sq_nonneg b)
  have n3 : 2 * a * b * (κ * om) ≤ 2 * a * b * (κ * om) * (u * v) := by nlinarith
  have hsum : a ^ 2 + b ^ 2 + 2 * a * b * (κ * om) ≤ 6667400 / 10000000 * κ * J ^ 2 * (1 - 1 / 10000000000000) := by
    have hkJ : 0 ≤ κ * J ^ 2 := mul_nonneg hk.le (sq_nonneg J)
    nlinarith
  have hkJ : 0 ≤ 6667400 / 10000000 * κ * J ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hDl hkJ, mul_le_mul_of_nonneg_right hsum (show (0 : ℝ) ≤ u * v by linarith)]

/-- (c) β = x_1/√2 ∈ (√3J²/9)[0.9998, 1.0002] -/
theorem Rg3.beta_bounds {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) ≤
      (a * (t - κ * h1) + b * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) / Real.sqrt 2 ∧
    (a * (t - κ * h1) + b * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) / Real.sqrt 2 ≤
      Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000) := by
  obtain ⟨tp1, tp2, ts1, ts2, hDl, hDu⟩ := h.uv_facts ht
  have hDp : 0 < (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by nlinarith
  have ha0 := h.apos; have hb0 := h.bpos; have hq0 := h.q_pos; have hq1 := h.q_small; have hJ2 := h.J2
  have hJ0 := h.hJ
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  obtain ⟨w1, w2⟩ := sqrt3_bounds
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have p_hi : Real.sqrt 3 * Real.sqrt 2 ≤ 173205081 / 100000000 * (141421357 / 100000000) :=
    mul_le_mul w2 r2 hr0.le (by norm_num)
  have p_lo : 173205080 / 100000000 * (141421356 / 100000000) ≤ Real.sqrt 3 * Real.sqrt 2 :=
    mul_le_mul w1 r1 (by norm_num) hw0.le
  have hJ2' : 0 ≤ J ^ 2 := sq_nonneg J
  constructor
  · rw [le_div_iff₀ hr0]
    have e1 := frac_lo ha0.le hb0.le hq0.le tp1 hDp hDu
    have e2 : a / (1 + 8334 / 10000 * J ^ 2) ≤ a / (t - κ * hp) := div_le_div_of_nonneg_left ha0.le (by linarith) tp2
    have e3 : 173205081 / 100000000 * (141421357 / 100000000) / 9 * J ^ 2 * (9998 / 10000) ≤ a / (1 + 8334 / 10000 * J ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h.a_lo, mul_nonneg (sq_nonneg J) (sq_nonneg J)]
    have e4 : Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) * Real.sqrt 2 ≤
        173205081 / 100000000 * (141421357 / 100000000) / 9 * J ^ 2 * (9998 / 10000) := by
      have : Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) * Real.sqrt 2 = Real.sqrt 3 * Real.sqrt 2 * (J ^ 2 * (9998 / 10000) / 9) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right p_hi (show (0 : ℝ) ≤ J ^ 2 * (9998 / 10000) / 9 by positivity)
      linarith
    linarith
  · rw [div_le_iff₀ hr0]
    have e1 := frac_hi (x := a) (y := b) (q := κ * om) ha0.le hb0.le hq0.le tp1 ts1 hDl
    have hb1 : b ≤ 12831 / 200000 / 100 * J ^ 2 := by nlinarith [h.b_hi, h.hJ1, sq_nonneg J]
    have hbq : b * (κ * om) ≤ 1 / 10000000000 * J ^ 2 := by
      nlinarith [mul_le_mul hb1 hq1 hq0.le (by positivity)]
    have e2 : (a + b * (κ * om)) * (1 + 1 / 1000000000000) ≤
        173205080 / 100000000 * (141421356 / 100000000) / 9 * J ^ 2 * (10002 / 10000) := by
      nlinarith [h.a_hi, sq_nonneg J]
    have e3 : 173205080 / 100000000 * (141421356 / 100000000) / 9 * J ^ 2 * (10002 / 10000) ≤
        Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000) * Real.sqrt 2 := by
      have : Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000) * Real.sqrt 2 = Real.sqrt 3 * Real.sqrt 2 * (J ^ 2 * (10002 / 10000) / 9) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right p_lo (show (0 : ℝ) ≤ J ^ 2 * (10002 / 10000) / 9 by positivity)
      linarith
    linarith

/-- (c) γ = x_2 ∈ (√3J³/27)[0.9998, 1.0002] -/
theorem Rg3.gamma_bounds {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) ≤
      (b * (t - κ * hp) + a * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) ∧
    (b * (t - κ * hp) + a * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) ≤
      Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000) := by
  obtain ⟨tp1, tp2, ts1, ts2, hDl, hDu⟩ := h.uv_facts ht
  have hDp : 0 < (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by nlinarith
  have ha0 := h.apos; have hb0 := h.bpos; have hq0 := h.q_pos; have hq1 := h.q_small; have hJ2 := h.J2
  have hJ0 := h.hJ
  have hJ3 : 0 < J ^ 3 := by positivity
  obtain ⟨w1, w2⟩ := sqrt3_bounds
  have hDu' : (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ≤ (t - κ * h1) * (t - κ * hp) := by linarith [mul_comm (t - κ * hp) (t - κ * h1)]
  have hDl' : (t - κ * h1) * (t - κ * hp) * (1 - 1 / 10000000000000) ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by
    linarith [mul_comm (t - κ * hp) (t - κ * h1)]
  constructor
  · have e1 := frac_lo hb0.le ha0.le hq0.le ts1 hDp hDu'
    have e2 : b / (1 + 8334 / 10000 * J ^ 2) ≤ b / (t - κ * h1) := div_le_div_of_nonneg_left hb0.le (by linarith) ts2
    have e3 : 173205081 / 100000000 / 27 * J ^ 3 * (9998 / 10000) ≤ b / (1 + 8334 / 10000 * J ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h.b_lo, mul_nonneg hJ3.le (sq_nonneg J)]
    have e4 : Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) ≤ 173205081 / 100000000 / 27 * J ^ 3 * (9998 / 10000) := by
      have := mul_le_mul_of_nonneg_right w2 (show (0 : ℝ) ≤ J ^ 3 * (9998 / 10000) / 27 by positivity)
      nlinarith
    linarith
  · have e1 := frac_hi (x := b) (y := a) (q := κ * om) hb0.le ha0.le hq0.le ts1 tp1 hDl'
    have hom : κ * om ≤ 5239 / 100000 * J ^ 3 := by
      have := mul_le_mul h.k_hi h.om_hi (by nlinarith [h.om_lo]) (by positivity)
      nlinarith
    have haq : a * (κ * om) ≤ 15 / 10000000 * J ^ 3 := by
      have := mul_le_mul h.a_hi hom hq0.le (by positivity)
      nlinarith [mul_nonneg hJ3.le (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hJ3.le (sq_nonneg J))]
    have e4 : 173205080 / 100000000 / 27 * J ^ 3 * (10002 / 10000) ≤ Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000) := by
      have := mul_le_mul_of_nonneg_right w1 (show (0 : ℝ) ≤ J ^ 3 * (10002 / 10000) / 27 by positivity)
      nlinarith
    nlinarith [h.b_hi]

/-- |x_0| ≤ PH J² (PH = 0.272188377807, psi0w bound) for x_0 = (a c + b s)/(z - d), c² + s² = 1, z ∈ Z -/
theorem Rg3.x0_sq {z c s : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) (hcs : c ^ 2 + s ^ 2 = 1) :
    ((a * c + b * s) / (z - d)) ^ 2 ≤ (272188377807 / 1000000000000 * J ^ 2) ^ 2 := by
  have hD := h.dz_ge1 hz.2; have hDp := h.dz_pos hz.2; have hJ2 := h.J2; have hJ0 := h.hJ
  have ha0 := h.apos; have hb0 := h.bpos
  have hcs2 : (a * c + b * s) ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a * s - b * c)]
  have ha2 : a ^ 2 ≤ (54437 / 200000 * J ^ 2) ^ 2 := pow_le_pow_left₀ ha0.le h.a_hi 2
  have hb2 : b ^ 2 ≤ (12831 / 200000 * J ^ 3) ^ 2 := pow_le_pow_left₀ hb0.le h.b_hi 2
  have hD2 : 1 ≤ (d - z) ^ 2 := by nlinarith
  rw [div_pow, div_le_iff₀ (by rw [show (z - d) ^ 2 = (d - z) ^ 2 by ring]; positivity),
    show (z - d) ^ 2 = (d - z) ^ 2 by ring]
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hJ6 : J ^ 6 ≤ J ^ 4 / 10000 := by nlinarith [pow_nonneg (sq_nonneg J) 2]
  nlinarith [mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ (272188377807 / 1000000000000 * J ^ 2) ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hJ2 hJ4]

/-- ψ_k(0) and ν_k from x_0 at N = 3 -/
theorem Rg3.psi0_nu {z c s : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) (hcs : c ^ 2 + s ^ 2 = 1) :
    |(a * c + b * s) / (z - d) / Real.sqrt (1 + ((a * c + b * s) / (z - d)) ^ 2)| ≤ 272188377807 / 1000000000000 * J ^ 2 ∧
    1 - J ^ 4 / 26 ≤ Real.sqrt (1 - ((a * c + b * s) / (z - d) / Real.sqrt (1 + ((a * c + b * s) / (z - d)) ^ 2)) ^ 2) := by
  set x := (a * c + b * s) / (z - d)
  have hx := h.x0_sq hz hcs
  have hJ2 := h.J2
  have hr : 1 ≤ Real.sqrt (1 + x ^ 2) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg x]
  have hr0 : 0 < Real.sqrt (1 + x ^ 2) := by linarith
  have hp2 : (x / Real.sqrt (1 + x ^ 2)) ^ 2 ≤ x ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact div_le_self (sq_nonneg x) (by nlinarith [sq_nonneg x])
  have hpx : (x / Real.sqrt (1 + x ^ 2)) ^ 2 ≤ (272188377807 / 1000000000000 * J ^ 2) ^ 2 := le_trans hp2 hx
  constructor
  · exact abs_le_of_sq_le_sq' hpx (by positivity) |>.2 |> fun h2 => abs_le.mpr ⟨(abs_le_of_sq_le_sq' hpx (by positivity)).1, h2⟩
  · set y := (x / Real.sqrt (1 + x ^ 2)) ^ 2
    have hy0 : 0 ≤ y := sq_nonneg _
    have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith [sq_nonneg J]
    have hy1 : y ≤ 740866 / 10000000 * J ^ 4 := by nlinarith
    have hy2 : y ≤ 1 := by nlinarith [pow_nonneg (sq_nonneg J) 2]
    have := sqrt_one_sub_ge hy0 hy2
    nlinarith [mul_le_mul hy1 hy1 hy0 (by positivity), pow_nonneg (sq_nonneg J) 2]

end

end G2S1W
