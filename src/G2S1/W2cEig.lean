/-
G2S1.W2cEig (W2c of the Theorem 6.5 assembly;: the eigen-data of the four-state block at
N = 4 (proof of Lemma A.2, tex l.2826-2834). On the ranges of the entries (structure Rg, from W2cData): the Schur complement
S(z) of E_3 onto (e_+, e_101) maps the z-range Z = κ_1[1 - 0.6J, 1 + 0.6J] into itself through both of its eigenvalues
(self-consistency), so the intermediate value theorem gives the cluster eigenvalues z_± ∈ Z; the scalar Schur map gives μ_1.
-/
import G2S1.W2cFrame

noncomputable section
open Real

namespace G2S1W

/-- the ranges of the N = 4 entries (W2cData): d = k_0^5, a, b, κ = κ_1, h_+, h_1, ω, h_- -/
structure Rg (J d a b κ hp h1 om hm : ℝ) : Prop where
  hJ : 0 < J
  hJ1 : J ≤ 1 / 100
  d_lo : 1 + 5 / 8 * J ^ 2 ≤ d
  d_hi : d ≤ 1 + 625019 / 1000000 * J ^ 2
  a_lo : 22097 / 125000 * J ^ 2 ≤ a
  a_hi : a ≤ 176787 / 1000000 * J ^ 2
  b_lo : 1 / 32 * J ^ 3 ≤ b
  b_hi : b ≤ 7813 / 250000 * J ^ 3
  k_lo : 1 / 16 * J ^ 2 ≤ κ
  k_hi : κ ≤ 31251 / 500000 * J ^ 2
  hp_lo : 1 + 5 / 8 * J ^ 2 ≤ hp
  hp_hi : hp ≤ 1 + 62501 / 100000 * J ^ 2
  h1_lo : 1 + 124999 / 500000 * J ^ 2 ≤ h1
  h1_hi : h1 ≤ 1 + 50001 / 200000 * J ^ 2
  om_lo : 353553 / 1000000 * J ≤ om
  om_hi : om ≤ 176783 / 500000 * J
  hm_lo : 1 + 1249 / 10000 * J ^ 2 ≤ hm
  hm_hi : hm ≤ 1 + 127 / 1000 * J ^ 2

/-- the entries of S(z) = [[p, q], [q, s]] - (a, b)(a, b)ᵀ/(d - z), p = κ h_+, q = κ ω, s = κ h_1 -/
def sP (d a κ hp z : ℝ) : ℝ := κ * hp - a ^ 2 / (d - z)
def sQ (d a b κ om z : ℝ) : ℝ := κ * om - a * b / (d - z)
def sS (d b κ h1 z : ℝ) : ℝ := κ * h1 - b ^ 2 / (d - z)
/-- φ(t) = d + cᵀ(t - M')⁻¹c, c = (a, b), M' = [[p, q], [q, s]]: the scalar Schur map of μ_1 -/
def phi1 (d a b p q s t : ℝ) : ℝ := d + (a ^ 2 * (t - s) + 2 * a * b * q + b ^ 2 * (t - p)) / ((t - p) * (t - s) - q ^ 2)

section
variable {J d a b κ hp h1 om hm : ℝ} (h : Rg J d a b κ hp h1 om hm)
include h

theorem Rg.J2 : J ^ 2 ≤ 1 / 10000 := by nlinarith [h.hJ1, h.hJ]
theorem Rg.kpos : 0 < κ := by nlinarith [h.k_lo, h.hJ]
theorem Rg.apos : 0 < a := by nlinarith [h.a_lo, h.hJ]
theorem Rg.bpos : 0 < b := by have := pow_pos h.hJ 3; nlinarith [h.b_lo]
theorem Rg.d_ge : 1 ≤ d := by nlinarith [h.d_lo, sq_nonneg J]

/-- d - z ≥ 1 - 0.0629 J² on z ≤ κ(1 + 0.6J) -/
theorem Rg.dz_lo {z : ℝ} (hz : z ≤ κ * (1 + 3 / 5 * J)) : 1 - 629 / 10000 * J ^ 2 ≤ d - z := by
  have h1 := h.d_ge; have h2 := h.k_hi; have h3 := h.hJ1; have h4 := h.hJ
  nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 1 + 3 / 5 * J by linarith), sq_nonneg J]

theorem Rg.dz_hi {z : ℝ} (hz : κ * (1 - 3 / 5 * J) ≤ z) : d - z ≤ 1 + 625019 / 1000000 * J ^ 2 := by
  have h1 := h.kpos; have h3 := h.hJ1
  nlinarith [h.d_hi, mul_pos h1 (show (0 : ℝ) < 1 - 3 / 5 * J by linarith)]

theorem Rg.dz_pos {z : ℝ} (hz : z ≤ κ * (1 + 3 / 5 * J)) : 0 < d - z := by
  have := h.dz_lo hz; have := h.J2; linarith

/-- bounds of a², ab, b² relative to κ J² -/
theorem Rg.a2_hi : a ^ 2 ≤ 5000583 / 10000000 * κ * J ^ 2 := by
  have ha := h.a_hi; have ha0 := h.apos.le; have hk := h.k_lo
  have e1 : a ^ 2 ≤ (176787 / 1000000 * J ^ 2) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  nlinarith [mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 5000583 / 10000000 * J ^ 2 by positivity)]

theorem Rg.a2_lo : 4999799 / 10000000 * κ * J ^ 2 ≤ a ^ 2 := by
  have ha := h.a_lo; have hk := h.k_hi; have hJ0 := h.hJ
  have e1 : (22097 / 125000 * J ^ 2) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  nlinarith [mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 4999799 / 10000000 * J ^ 2 by positivity)]

theorem Rg.ab_hi : a * b ≤ 885 / 10000 * κ * J ^ 3 := by
  have ha := h.a_hi; have hb := h.b_hi; have ha0 := h.apos.le; have hb0 := h.bpos.le; have hk := h.k_lo
  have hJ0 := h.hJ
  have e1 : a * b ≤ (176787 / 1000000 * J ^ 2) * (7813 / 250000 * J ^ 3) := mul_le_mul ha hb hb0 (by positivity)
  have hJ3 : 0 ≤ J ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 885 / 10000 * J ^ 3 by positivity)]

theorem Rg.b2_hi : b ^ 2 ≤ 157 / 10000 * κ * J ^ 4 := by
  have hb := h.b_hi; have hb0 := h.bpos.le; have hk := h.k_lo; have hJ0 := h.hJ
  have e1 : b ^ 2 ≤ (7813 / 250000 * J ^ 3) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  nlinarith [mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 157 / 10000 * J ^ 4 by positivity)]

/-- the entries of S(z) on Z -/
theorem Rg.sP_bounds {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (1 + 12493 / 100000 * J ^ 2) ≤ sP d a κ hp z ∧ sP d a κ hp z ≤ κ * (1 + 1250620 / 10000000 * J ^ 2) := by
  have hD := h.dz_lo hz2; have hD2 := h.dz_hi hz1; have hDp := h.dz_pos hz2
  have hk := h.kpos; have hJ2 := h.J2
  have ha2 := h.a2_hi; have ha2' := h.a2_lo
  unfold sP
  constructor
  · rw [show κ * hp - a ^ 2 / (d - z) = κ * hp - a ^ 2 / (d - z) from rfl]
    have : a ^ 2 / (d - z) ≤ 5000616 / 10000000 * κ * J ^ 2 := by
      rw [div_le_iff₀ hDp]
      nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le (sq_nonneg J)),
        mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 5000616 / 10000000 * κ * J ^ 2
        by positivity)]
    nlinarith [h.hp_lo, mul_le_mul_of_nonneg_left h.hp_lo hk.le]
  · have : 4999480 / 10000000 * κ * J ^ 2 ≤ a ^ 2 / (d - z) := by
      rw [le_div_iff₀ hDp]
      nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le (sq_nonneg J)),
        mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 4999480 / 10000000 * κ * J ^ 2
        by positivity)]
    nlinarith [h.hp_hi, mul_le_mul_of_nonneg_left h.hp_hi hk.le]

theorem Rg.sS_bounds {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (1 + 2499964 / 10000000 * J ^ 2) ≤ sS d b κ h1 z ∧ sS d b κ h1 z ≤ κ * (1 + 50001 / 200000 * J ^ 2) := by
  have hD := h.dz_lo hz2; have hDp := h.dz_pos hz2
  have hk := h.kpos; have hJ2 := h.J2; have hb2 := h.b2_hi; have hb0 := h.bpos
  unfold sS
  constructor
  · have : b ^ 2 / (d - z) ≤ 16 / 10000000 * κ * J ^ 2 := by
      rw [div_le_iff₀ hDp]
      have hJ4 : J ^ 4 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J]
      nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le (sq_nonneg J)),
        mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 16 / 10000000 * κ * J ^ 2
        by positivity), mul_le_mul_of_nonneg_left hJ4 (show (0 : ℝ) ≤ 157 / 10000 * κ by positivity)]
    nlinarith [h.h1_lo, mul_le_mul_of_nonneg_left h.h1_lo hk.le]
  · have : 0 ≤ b ^ 2 / (d - z) := div_nonneg (sq_nonneg b) hDp.le
    nlinarith [h.h1_hi, mul_le_mul_of_nonneg_left h.h1_hi hk.le]

theorem Rg.sQ_bounds {z : ℝ} (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
    κ * (35354414 / 100000000 * J) ≤ sQ d a b κ om z ∧ sQ d a b κ om z ≤ κ * (176783 / 500000 * J) := by
  have hD := h.dz_lo hz2; have hDp := h.dz_pos hz2
  have hk := h.kpos; have hJ2 := h.J2; have hab := h.ab_hi; have hJ0 := h.hJ
  unfold sQ
  constructor
  · have : a * b / (d - z) ≤ 8851 / 1000000000 * κ * J := by
      rw [div_le_iff₀ hDp]
      have hJ3 : J ^ 3 ≤ J / 10000 := by nlinarith [sq_nonneg J]
      nlinarith [mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 8851 / 1000000000 * κ * J by positivity),
        mul_le_mul_of_nonneg_left hJ3 (show (0 : ℝ) ≤ 885 / 10000 * κ by positivity), mul_nonneg hk.le (sq_nonneg J),
        mul_nonneg (mul_nonneg hk.le hJ0.le) (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le hJ0.le)]
    nlinarith [h.om_lo, mul_le_mul_of_nonneg_left h.om_lo hk.le]
  · have : 0 ≤ a * b / (d - z) := div_nonneg (mul_nonneg h.apos.le h.bpos.le) hDp.le
    nlinarith [h.om_hi, mul_le_mul_of_nonneg_left h.om_hi hk.le]

/-- self-consistency: both eigenvalues of S(z) stay in Z for z ∈ Z -/
theorem Rg.lamP_mem {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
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
  · have hm : max (sP d a κ hp z) (sS d b κ h1 z) ≤ κ * (1 + 50001 / 200000 * J ^ 2) :=
      max_le (le_trans p2 (by nlinarith [mul_nonneg hk.le (sq_nonneg J)])) s2
    nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le, mul_le_mul_of_nonneg_left hJ2 hk.le]

theorem Rg.lamM_mem {z : ℝ} (hz1 : κ * (1 - 3 / 5 * J) ≤ z) (hz2 : z ≤ κ * (1 + 3 / 5 * J)) :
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
theorem Rg.cont_lam :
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
theorem Rg.fixed_points :
    (∃ z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)),
      lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) ∧
    (∃ z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)),
      lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) := by
  have hk := h.kpos; have hJ0 := h.hJ
  have h12 : κ * (1 - 3 / 5 * J) ≤ κ * (1 + 3 / 5 * J) := by nlinarith [mul_nonneg hk.le hJ0.le]
  obtain ⟨c1, c2⟩ := h.cont_lam
  exact ⟨fixed_point_Icc h12 c1 fun z hz => h.lamP_mem hz.1 hz.2,
    fixed_point_Icc h12 c2 fun z hz => h.lamM_mem hz.1 hz.2⟩


/-! ### μ_1: the scalar Schur map -/

theorem Rg.p_small : κ * hp ≤ 1 / 100000 := by
  have := h.J2; have := h.kpos; nlinarith [h.k_hi, h.hp_hi, mul_le_mul_of_nonneg_left h.hp_hi h.kpos.le]
theorem Rg.s_small : κ * h1 ≤ 1 / 100000 := by
  have := h.J2; have := h.kpos; nlinarith [h.k_hi, h.h1_hi, mul_le_mul_of_nonneg_left h.h1_hi h.kpos.le]
theorem Rg.q_small : κ * om ≤ 1 / 10000000 := by
  have := h.J2; have := h.kpos; have := h.hJ1; have := h.hJ
  nlinarith [h.k_hi, h.om_hi, mul_le_mul_of_nonneg_left h.om_hi h.kpos.le]
theorem Rg.p_pos : 0 < κ * hp := mul_pos h.kpos (by nlinarith [h.hp_lo, sq_nonneg J])
theorem Rg.s_pos : 0 < κ * h1 := mul_pos h.kpos (by nlinarith [h.h1_lo, sq_nonneg J])
theorem Rg.q_pos : 0 < κ * om := mul_pos h.kpos (by nlinarith [h.om_lo, h.hJ])
theorem Rg.ab2_small : a ^ 2 + b ^ 2 ≤ 1 / 10000000 := by
  have := h.J2; have := h.kpos
  nlinarith [h.a2_hi, h.b2_hi, h.k_hi, sq_nonneg J, mul_nonneg h.kpos.le (sq_nonneg J), pow_nonneg (sq_nonneg J) 2]

theorem Rg.D_pos {t : ℝ} (ht : d ≤ t) : 99996 / 100000 ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by
  have hd := h.d_ge; have hp1 := h.p_small; have hs1 := h.s_small; have hq1 := h.q_small; have hq0 := h.q_pos
  have e1 : 99999 / 100000 ≤ t - κ * hp := by linarith
  have e2 : 99999 / 100000 ≤ t - κ * h1 := by linarith
  have e3 : (κ * om) ^ 2 ≤ 1 / 100000000000000 := by nlinarith
  nlinarith [mul_le_mul e1 e2 (by norm_num) (by linarith)]

/-- the fixed point μ_1 ∈ [d, d + 2(a² + b²)] -/
theorem Rg.mu1_fixed : ∃ t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2)),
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

end


/-! ### The numbers of Lemma A.2 on the ranges -/

theorem sqrt2_bounds : 141421356 / 100000000 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 141421357 / 100000000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

section
variable {J d a b κ hp h1 om hm : ℝ} (h : Rg J d a b κ hp h1 om hm)
include h

/-- (a) μ_1 -/
theorem Rg.t_bounds {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    1 + 5 / 8 * J ^ 2 ≤ t ∧ t ≤ 1 + 6253 / 10000 * J ^ 2 := by
  have hk := h.kpos; have hJ2 := h.J2
  have e1 : a ^ 2 + b ^ 2 ≤ 5000583 / 10000000 * κ * J ^ 2 + 157 / 10000 * κ * J ^ 4 := by linarith [h.a2_hi, h.b2_hi]
  have e2 : κ * J ^ 2 ≤ 31251 / 500000 * J ^ 4 := by nlinarith [h.k_hi, sq_nonneg J]
  have e3 : κ * J ^ 4 ≤ 31251 / 500000 * J ^ 6 := by nlinarith [h.k_hi, pow_nonneg (sq_nonneg J) 2]
  have e4 : J ^ 4 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J]
  have e5 : J ^ 6 ≤ J ^ 2 / 10000 := by nlinarith [sq_nonneg J, pow_nonneg (sq_nonneg J) 2]
  exact ⟨by linarith [ht.1, h.d_lo], by nlinarith [ht.2, h.d_hi]⟩

/-- (b) the upper cluster eigenvalue z_+ -/
theorem Rg.zp_bounds {z : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)))
    (hfix : lamP (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) :
    κ * (1 + 35354414 / 100000000 * J) ≤ z ∧ z ≤ κ * (1 + 36 / 100 * J) := by
  obtain ⟨p1, p2⟩ := h.sP_bounds hz.1 hz.2
  obtain ⟨s1, s2⟩ := h.sS_bounds hz.1 hz.2
  obtain ⟨q1, q2⟩ := h.sQ_bounds hz.2
  have hk := h.kpos; have hJ0 := h.hJ; have hJ2 := h.J2; have hJ1 := h.hJ1
  have hq0 : 0 ≤ sQ d a b κ om z := le_trans (by positivity) q1
  have lo := lamP_ge (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  have hi := lamP_le (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z)
  rw [abs_of_nonneg hq0, hfix] at lo hi
  have hm : max (sP d a κ hp z) (sS d b κ h1 z) ≤ κ * (1 + 50001 / 200000 * J ^ 2) :=
    max_le (le_trans p2 (by nlinarith [mul_nonneg hk.le (sq_nonneg J)])) s2
  constructor
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le]
  · nlinarith [mul_nonneg hk.le (sq_nonneg J), mul_nonneg hk.le hJ0.le, mul_le_mul_of_nonneg_left hJ2 hk.le]

/-- (b) the lower cluster eigenvalue z_- -/
theorem Rg.zm_bounds {z : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J)))
    (hfix : lamM (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) = z) :
    κ * (1 - 36 / 100 * J) ≤ z ∧ z ≤ κ * (1 + 1875335 / 10000000 * J ^ 2 - 35354414 / 100000000 * J) := by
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

/-- (b) μ_1 - d by Cramer -/
theorem Rg.t_sub_d {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2)))
    (hfix : phi1 d a b (κ * hp) (κ * om) (κ * h1) t = t) : t - d ≤ 5001 / 10000 * κ * J ^ 2 := by
  have hD := h.D_pos ht.1
  have hDp : 0 < (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := lt_of_lt_of_le (by norm_num) hD
  have hk := h.kpos; have hJ2 := h.J2; have hq1 := h.q_small; have hq0 := h.q_pos
  have hp1 := h.p_small; have hs1 := h.s_small; have hp0 := h.p_pos; have hs0 := h.s_pos
  have ha0 := h.apos; have hb0 := h.bpos
  have htd := ht.1; have hd := h.d_ge
  have ht1 : t ≤ 1 + 1 / 1000 := by nlinarith [ht.2, h.d_hi, h.ab2_small]
  unfold phi1 at hfix
  have e : t - d = (a ^ 2 * (t - κ * h1) + 2 * a * b * (κ * om) + b ^ 2 * (t - κ * hp)) /
      ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) := by linarith
  rw [e, div_le_iff₀ hDp]
  -- the denominator is at least t² (1 - 3·10⁻⁵) and the numerator at most (a² + b²) t + 2abq
  have hden : t ^ 2 * (1 - 3 / 100000) ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp1 (show (0 : ℝ) ≤ t by linarith),
      mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ t by linarith), mul_pos hp0 hs0]
  have hab : 2 * a * b * (κ * om) ≤ (a ^ 2 + b ^ 2) * (1 / 10000000) := by
    nlinarith [two_mul_le_add_sq a b, mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ 2 * a * b by positivity)]
  have hnum : a ^ 2 * (t - κ * h1) + 2 * a * b * (κ * om) + b ^ 2 * (t - κ * hp) ≤ (a ^ 2 + b ^ 2) * (t + 1 / 10000000) := by
    nlinarith [mul_le_mul_of_nonneg_left (show t - κ * h1 ≤ t by linarith) (sq_nonneg a),
      mul_le_mul_of_nonneg_left (show t - κ * hp ≤ t by linarith) (sq_nonneg b)]
  have hc : a ^ 2 + b ^ 2 ≤ 5000599 / 10000000 * κ * J ^ 2 := by
    have := h.a2_hi; have := h.b2_hi
    nlinarith [mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hk.le (sq_nonneg J))]
  have hcp : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hkJ : 0 ≤ κ * J ^ 2 := mul_nonneg hk.le (sq_nonneg J)
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have s2 : 5000599 / 10000000 * (t + 1 / 10000000) ≤ 5001 / 10000 * (t ^ 2 * (1 - 3 / 100000)) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 5001 / 10000 * κ * J ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ t + 1 / 10000000 by linarith), mul_le_mul_of_nonneg_left s2 hkJ]

/-- (c) the 2×2 solve of ψ_1: common facts on [d, d + 2(a² + b²)] -/
theorem Rg.uv_facts {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    1 ≤ t - κ * hp ∧ t - κ * hp ≤ 1 + 6253 / 10000 * J ^ 2 ∧ 1 ≤ t - κ * h1 ∧ t - κ * h1 ≤ 1 + 6253 / 10000 * J ^ 2 ∧
    (t - κ * hp) * (t - κ * h1) * (1 - 1 / 10000000000000) ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ∧
    (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ≤ (t - κ * hp) * (t - κ * h1) := by
  obtain ⟨tl, th⟩ := h.t_bounds ht
  have hk := h.kpos; have hJ2 := h.J2; have hq1 := h.q_small; have hq0 := h.q_pos
  have hp0 := h.p_pos; have hs0 := h.s_pos
  have hpl : κ * hp ≤ 626 / 10000 * J ^ 2 := by
    have := mul_le_mul h.k_hi h.hp_hi (by nlinarith [h.hp_lo, sq_nonneg J]) (by positivity)
    nlinarith [sq_nonneg J, pow_nonneg (sq_nonneg J) 2]
  have hsl : κ * h1 ≤ 626 / 10000 * J ^ 2 := by
    have := mul_le_mul h.k_hi h.h1_hi (by nlinarith [h.h1_lo, sq_nonneg J]) (by positivity)
    nlinarith [sq_nonneg J, pow_nonneg (sq_nonneg J) 2]
  have tp1 : 1 ≤ t - κ * hp := by nlinarith
  have ts1 : 1 ≤ t - κ * h1 := by nlinarith
  have hq2 : (κ * om) ^ 2 ≤ 1 / 100000000000000 := by nlinarith
  have huv : 1 ≤ (t - κ * hp) * (t - κ * h1) := by nlinarith
  refine ⟨tp1, by linarith, ts1, by linarith, by nlinarith, by nlinarith [sq_nonneg (κ * om)]⟩

omit h in
theorem frac_lo {x y u v q D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hu : 1 ≤ u) (hDp : 0 < D)
    (hDu : D ≤ u * v) : x / u ≤ (x * v + y * q) / D := by
  rw [div_le_div_iff₀ (by linarith) hDp]
  nlinarith [mul_le_mul_of_nonneg_left hDu hx, mul_nonneg (mul_nonneg hy hq) (show (0 : ℝ) ≤ u by linarith)]

omit h in
theorem frac_hi {x y u v q D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hDl : u * v * (1 - 1 / 10000000000000) ≤ D) : (x * v + y * q) / D ≤ (x + y * q) * (1 + 1 / 1000000000000) := by
  have huv : 1 ≤ u * v := by nlinarith
  have hDp : 0 < D := by nlinarith
  have hD1 : 1 ≤ (1 + 1 / 1000000000000) * D := by nlinarith
  have hDv : v ≤ (1 + 1 / 1000000000000) * D := by nlinarith [mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ v by linarith)]
  rw [div_le_iff₀ hDp]
  nlinarith [mul_le_mul_of_nonneg_left hDv hx, mul_le_mul_of_nonneg_left hD1 (mul_nonneg hy hq)]

/-- (c) β = x_1/√2 ∈ (J²/8)[0.9999, 1.0001] -/
theorem Rg.beta_bounds {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    J ^ 2 / 8 * (9999 / 10000) ≤ (a * (t - κ * h1) + b * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) / Real.sqrt 2 ∧
    (a * (t - κ * h1) + b * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) / Real.sqrt 2 ≤ J ^ 2 / 8 * (10001 / 10000) := by
  obtain ⟨tp1, tp2, ts1, ts2, hDl, hDu⟩ := h.uv_facts ht
  have hDp : 0 < (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by nlinarith
  have ha0 := h.apos; have hb0 := h.bpos; have hq0 := h.q_pos; have hq1 := h.q_small; have hJ2 := h.J2
  have hJ0 := h.hJ
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [le_div_iff₀ hr0]
    have e1 := frac_lo ha0.le hb0.le hq0.le tp1 hDp hDu
    have e2 : a / (1 + 6253 / 10000 * J ^ 2) ≤ a / (t - κ * hp) := div_le_div_of_nonneg_left ha0.le (by linarith) tp2
    have e3 : J ^ 2 / 8 * (9999 / 10000) * (141421357 / 100000000) ≤ a / (1 + 6253 / 10000 * J ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h.a_lo, mul_nonneg (sq_nonneg J) (sq_nonneg J)]
    have e4 : J ^ 2 / 8 * (9999 / 10000) * Real.sqrt 2 ≤ J ^ 2 / 8 * (9999 / 10000) * (141421357 / 100000000) :=
      mul_le_mul_of_nonneg_left r2 (by positivity)
    linarith
  · rw [div_le_iff₀ hr0]
    have e1 := frac_hi (x := a) (y := b) (q := κ * om) ha0.le hb0.le hq0.le tp1 ts1 hDl
    have hb1 : b ≤ 7813 / 250000 / 100 * J ^ 2 := by nlinarith [h.b_hi, h.hJ1, sq_nonneg J]
    have hbq : b * (κ * om) ≤ 1 / 10000000000 * J ^ 2 := by
      nlinarith [mul_le_mul hb1 hq1 hq0.le (by positivity)]
    have e2 : (a + b * (κ * om)) * (1 + 1 / 1000000000000) ≤ J ^ 2 / 8 * (10001 / 10000) * (141421356 / 100000000) := by
      nlinarith [h.a_hi, sq_nonneg J]
    have e3 : J ^ 2 / 8 * (10001 / 10000) * (141421356 / 100000000) ≤ J ^ 2 / 8 * (10001 / 10000) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

/-- (c) γ = x_2 ∈ (J³/32)[0.99986, 1.0003] -/
theorem Rg.gamma_bounds {t : ℝ} (ht : t ∈ Set.Icc d (d + 2 * (a ^ 2 + b ^ 2))) :
    J ^ 3 / 32 * (99986 / 100000) ≤ (b * (t - κ * hp) + a * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) ∧
    (b * (t - κ * hp) + a * (κ * om)) / ((t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2) ≤ J ^ 3 / 32 * (10003 / 10000) := by
  obtain ⟨tp1, tp2, ts1, ts2, hDl, hDu⟩ := h.uv_facts ht
  have hDp : 0 < (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by nlinarith
  have ha0 := h.apos; have hb0 := h.bpos; have hq0 := h.q_pos; have hq1 := h.q_small; have hJ2 := h.J2
  have hJ0 := h.hJ
  have hJ3 : 0 < J ^ 3 := by positivity
  have hDu' : (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 ≤ (t - κ * h1) * (t - κ * hp) := by linarith [mul_comm (t - κ * hp) (t - κ * h1)]
  have hDl' : (t - κ * h1) * (t - κ * hp) * (1 - 1 / 10000000000000) ≤ (t - κ * hp) * (t - κ * h1) - (κ * om) ^ 2 := by
    linarith [mul_comm (t - κ * hp) (t - κ * h1)]
  constructor
  · have e1 := frac_lo hb0.le ha0.le hq0.le ts1 hDp hDu'
    have e2 : b / (1 + 6253 / 10000 * J ^ 2) ≤ b / (t - κ * h1) := div_le_div_of_nonneg_left hb0.le (by linarith) ts2
    have e3 : J ^ 3 / 32 * (99986 / 100000) ≤ b / (1 + 6253 / 10000 * J ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h.b_lo, mul_nonneg hJ3.le (sq_nonneg J)]
    linarith
  · have e1 := frac_hi (x := b) (y := a) (q := κ * om) hb0.le ha0.le hq0.le ts1 tp1 hDl'
    have hom : κ * om ≤ 2210 / 100000 * J ^ 3 := by
      have := mul_le_mul h.k_hi h.om_hi (by nlinarith [h.om_lo]) (by positivity)
      nlinarith
    have haq : a * (κ * om) ≤ 4 / 10000000 * J ^ 3 := by
      have := mul_le_mul h.a_hi hom hq0.le (by positivity)
      nlinarith [mul_nonneg hJ3.le (sq_nonneg J), mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hJ3.le (sq_nonneg J))]
    nlinarith [h.b_hi]

end


/-! ### The components ψ_k(0), ν_k and the angles ε_k -/

theorem sqrt_one_sub_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 1 - y / 2 - y ^ 2 / 2 ≤ Real.sqrt (1 - y) := by
  rcases le_or_gt (1 - y / 2 - y ^ 2 / 2) 0 with hn | hp
  · exact le_trans hn (Real.sqrt_nonneg _)
  · rw [Real.le_sqrt hp.le (by linarith)]
    nlinarith [mul_nonneg hy0 hy0, mul_nonneg (mul_nonneg hy0 hy0) hy0, mul_nonneg (mul_nonneg hy0 hy0) (mul_nonneg hy0 hy0)]

section
variable {J d a b κ hp h1 om hm : ℝ} (h : Rg J d a b κ hp h1 om hm)
include h

/-- |x_0| ≤ 0.1768 J² for x_0 = (a c + b s)/(z - d), c² + s² = 1, z ∈ Z -/
theorem Rg.x0_sq {z c s : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) (hcs : c ^ 2 + s ^ 2 = 1) :
    ((a * c + b * s) / (z - d)) ^ 2 ≤ (1768 / 10000 * J ^ 2) ^ 2 := by
  have hD := h.dz_lo hz.2; have hDp := h.dz_pos hz.2; have hJ2 := h.J2; have hJ0 := h.hJ
  have ha0 := h.apos; have hb0 := h.bpos
  have hcs2 : (a * c + b * s) ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a * s - b * c)]
  have ha2 : a ^ 2 ≤ (176787 / 1000000 * J ^ 2) ^ 2 := pow_le_pow_left₀ ha0.le h.a_hi 2
  have hb2 : b ^ 2 ≤ (7813 / 250000 * J ^ 3) ^ 2 := pow_le_pow_left₀ hb0.le h.b_hi 2
  have hD2 : 1 - 1258 / 10000 * J ^ 2 ≤ (d - z) ^ 2 := by nlinarith [sq_nonneg (629 / 10000 * J ^ 2)]
  rw [div_pow, div_le_iff₀ (by rw [show (z - d) ^ 2 = (d - z) ^ 2 by ring]; positivity),
    show (z - d) ^ 2 = (d - z) ^ 2 by ring]
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hJ6 : J ^ 6 ≤ J ^ 4 / 10000 := by nlinarith [pow_nonneg (sq_nonneg J) 2]
  nlinarith [mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ (1768 / 10000 * J ^ 2) ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hJ2 hJ4]

/-- ψ_k(0) and ν_k from x_0 -/
theorem Rg.psi0_nu {z c s : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) (hcs : c ^ 2 + s ^ 2 = 1) :
    |(a * c + b * s) / (z - d) / Real.sqrt (1 + ((a * c + b * s) / (z - d)) ^ 2)| ≤ 1768 / 10000 * J ^ 2 ∧
    1 - J ^ 4 / 63 ≤ Real.sqrt (1 - ((a * c + b * s) / (z - d) / Real.sqrt (1 + ((a * c + b * s) / (z - d)) ^ 2)) ^ 2) := by
  set x := (a * c + b * s) / (z - d)
  have hx := h.x0_sq hz hcs
  have hJ2 := h.J2
  have hr : 1 ≤ Real.sqrt (1 + x ^ 2) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg x]
  have hr0 : 0 < Real.sqrt (1 + x ^ 2) := by linarith
  have hp2 : (x / Real.sqrt (1 + x ^ 2)) ^ 2 ≤ x ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact div_le_self (sq_nonneg x) (by nlinarith [sq_nonneg x])
  have hpx : (x / Real.sqrt (1 + x ^ 2)) ^ 2 ≤ (1768 / 10000 * J ^ 2) ^ 2 := le_trans hp2 hx
  constructor
  · exact abs_le_of_sq_le_sq' hpx (by positivity) |>.2 |> fun h2 => abs_le.mpr ⟨(abs_le_of_sq_le_sq' hpx (by positivity)).1, h2⟩
  · set y := (x / Real.sqrt (1 + x ^ 2)) ^ 2
    have hy0 : 0 ≤ y := sq_nonneg _
    have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith [sq_nonneg J]
    have hy1 : y ≤ 31259 / 1000000 * J ^ 4 := by nlinarith
    have hy2 : y ≤ 1 := by nlinarith [pow_nonneg (sq_nonneg J) 2]
    have := sqrt_one_sub_ge hy0 hy2
    nlinarith [mul_le_mul hy1 hy1 hy0 (by positivity), pow_nonneg (sq_nonneg J) 2]

/-- the angle offsets ε_k ∈ J[0.0866, 0.0886] at z ∈ Z -/
theorem Rg.eps_bounds {z : ℝ} (hz : z ∈ Set.Icc (κ * (1 - 3 / 5 * J)) (κ * (1 + 3 / 5 * J))) :
    866 / 10000 * J ≤ epsA (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) ∧
      epsA (sP d a κ hp z) (sQ d a b κ om z) (sS d b κ h1 z) ≤ 886 / 10000 * J := by
  obtain ⟨p1, p2⟩ := h.sP_bounds hz.1 hz.2
  obtain ⟨s1, s2⟩ := h.sS_bounds hz.1 hz.2
  obtain ⟨q1, q2⟩ := h.sQ_bounds hz.2
  have hk := h.kpos; have hJ0 := h.hJ; have hJ2 := h.J2; have hJ1 := h.hJ1
  set P := sP d a κ hp z; set Q := sQ d a b κ om z; set S := sS d b κ h1 z
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) q1
  have hkJ : 0 < κ * J := mul_pos hk hJ0
  have hu1 : 1766 / 10000 * J ≤ (S - P) / (2 * Q) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left q2 (show (0 : ℝ) ≤ 2 * (1766 / 10000 * J) by positivity)]
  have hu2 : (S - P) / (2 * Q) ≤ 177 / 1000 * J := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left q1 (show (0 : ℝ) ≤ 2 * (177 / 1000 * J) by positivity)]
  set u := (S - P) / (2 * Q)
  have hu0 : 0 ≤ u := le_trans (by positivity) hu1
  obtain ⟨e1, e2⟩ := epsA_bounds P Q S hu0
  have hsq : Real.sqrt (1 + u ^ 2) ≤ 1001 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hsq0 : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · have : 866 / 10000 * J ≤ u / (2 * Real.sqrt (1 + u ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 866 / 10000 * J * 2 by positivity)]
    linarith
  · linarith

end

end G2S1W
