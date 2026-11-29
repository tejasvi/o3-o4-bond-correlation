/-
G2Num.WeakE2E5N3: the steps (E2), (E4), (E5) of Lemma A.4 and the pair estimates of §A.6 at N = 3 (paper v3, G2_PAPER_v4_43p16b_release.tex
a8625d03, §A.8 table l.2945-2958 and text l.2959-2964), as real-variable lemmas over the quoted constants (kernel-only), mirroring
G2Num.WeakE0E5N4 (E2_horizontal, E2_vertical, E4_gram, E4_q5, E5_bounds) and G2Num.WeakA4N4 (pair_overlap, pair_remainder, pair_convexity,
pair_p2p4, pair_F0); W3 box request B6. Inputs at N = 3: ‖R_τ K^{1/2} Q‖ ≤ J (5/29) (B1,
G2Num.WeakW3N3.Q1_paper); ρ2 ≤ 2.014 J²; κ2 ≤ (J⁴/135)(1 + 0.3 J²); ‖XW1‖² = 14/45; the E0-E1 constants of G2Num.WeakE0E1N3 and
G2Num.WeakE0E5N4.E0_chi_N3; the Lemma A.3(a) boxes at N = 3 (G2Num.WeakW2cN3 / WeakW2cFixN3: |δ| ≤ 0.36856 J for the top and bottom types,
δ2^a ≥ 0.3621 J, δ4^a ≤ -0.36433 J; h type |δ| ≤ 0.21546 J). The c_e part of (E2) and the O(J⁴) part of the vertical (E2) enter as named
hypotheses (`hce` ≤ 27 J⁵, `hrv` ≤ 0.19 J⁴), as at N = 4. Overlaps at N = 3 are in units of √3 J/18 = J/(6√3).
-/
import Mathlib.Tactic

namespace G2Num.WeakE2E5N3

variable {J : ℝ}

theorem jpow (h0 : 0 < J) (h1 : J ≤ 1 / 100) (k : ℕ) : J ^ k ≤ (1 / 100) ^ k := pow_le_pow_left₀ h0.le h1 k

theorem sqrt3_le : Real.sqrt 3 ≤ 17321 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- (E2), horizontal edges, N = 3: ‖R_τ K^{1/2} Q‖ ‖Q V 1‖/⟨φ1, b⟩ + (the c_e part) ≤ 0.35 J³, with ‖R_τ K^{1/2} Q‖ ≤ J (5/29) (B1),
‖Q V 1‖ ≤ ρ2 ≤ 2.014 J², ⟨φ1, b⟩ ≥ 0.9999 and the c_e part at most 27 J⁵ (`hce`) -/
theorem E2_horizontal_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {r q g ce : ℝ} (hrn : 0 ≤ r) (hqn : 0 ≤ q) (hr : r ≤ J * (5 / 29))
    (hq : q ≤ 2014 / 1000 * J ^ 2) (hg : 9999 / 10000 ≤ g) (hce : ce ≤ 27 * J ^ 5) : r * q / g + ce ≤ 35 / 100 * J ^ 3 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : 0 < J ^ 3 := by positivity
  have hrq : r * q ≤ J * (5 / 29) * (2014 / 1000 * J ^ 2) := mul_le_mul hr hq hqn (by positivity)
  have h1' : r * q / g ≤ J * (5 / 29) * (2014 / 1000 * J ^ 2) / (9999 / 10000) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ J * (5 / 29) * (2014 / 1000 * J ^ 2)), mul_nonneg hrn hqn]
  have h2 : J * (5 / 29) * (2014 / 1000 * J ^ 2) / (9999 / 10000) = J ^ 3 * (5 * 2014 * 10000 / (29 * 1000 * 9999)) := by ring
  have h3 : 27 * J ^ 5 = J ^ 3 * (27 * J ^ 2) := by ring
  rw [h2] at h1'
  rw [h3] at hce
  have hin : (5 * 2014 * 10000 / (29 * 1000 * 9999) : ℝ) + 27 * J ^ 2 ≤ 35 / 100 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hin hJ3.le]

/-- (E2), vertical edges, N = 3: κ2^{1/2} J ‖XW1‖ + (the O(J⁴) part) ≤ 0.05 J³, with κ2 ≤ (J⁴/135)(1 + 0.3 J²), ‖XW1‖² = 14/45, and the
O(J⁴) part at most 0.19 J⁴ (`hrv`) -/
theorem E2_vertical_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {k2 rv : ℝ} (hk2n : 0 ≤ k2) (hk2 : k2 ≤ J ^ 4 / 135 * (1 + 3 / 10 * J ^ 2))
    (hrv : rv ≤ 19 / 100 * J ^ 4) : Real.sqrt k2 * J * Real.sqrt (14 / 45) + rv ≤ 5 / 100 * J ^ 3 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hs2 : Real.sqrt k2 ≤ J ^ 2 / (116 / 10) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J ^ 2 / (116 / 10)) ^ 2 = J ^ 4 / (13456 / 100) := by ring
    rw [this]
    have hJ4 : 0 ≤ J ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hJ4]
  have hs3 : Real.sqrt (14 / 45) ≤ 5578 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hJ3 : 0 < J ^ 3 := by positivity
  have e : Real.sqrt k2 * J * Real.sqrt (14 / 45) ≤ J ^ 2 / (116 / 10) * J * (5578 / 10000) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hs2 h0.le) hs3 (Real.sqrt_nonneg _) (by positivity)
  have h4 : 19 / 100 * J ^ 4 = J ^ 3 * (19 / 100 * J) := by ring
  have h5 : J ^ 2 / (116 / 10) * J * (5578 / 10000) = J ^ 3 * (5578 / 116000) := by ring
  rw [h4] at hrv; rw [h5] at e
  have hin : (5578 / 116000 : ℝ) + 19 / 100 * J ≤ 5 / 100 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hin hJ3.le]

/-- (E4), N = 3: max(‖χ1‖² + ‖χ2‖² + ‖χ4‖², ‖χ3‖²)^{1/2} ≤ 0.75 J² (‖χ1‖ ≤ 0.174 J⁴, ‖χ_k‖ ≤ 0.53 J²) -/
theorem E4_gram_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {x1 x2 x3 x4 : ℝ} (hx1n : 0 ≤ x1) (hx2n : 0 ≤ x2) (hx3n : 0 ≤ x3) (hx4n : 0 ≤ x4)
    (hx1 : x1 ≤ 174 / 1000 * J ^ 4) (hx2 : x2 ≤ 53 / 100 * J ^ 2) (hx3 : x3 ≤ 53 / 100 * J ^ 2) (hx4 : x4 ≤ 53 / 100 * J ^ 2) :
    Real.sqrt (max (x1 ^ 2 + x2 ^ 2 + x4 ^ 2) (x3 ^ 2)) ≤ 75 / 100 * J ^ 2 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  rw [Real.sqrt_le_left (by positivity)]
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have a1 : x1 ^ 2 ≤ (174 / 1000 * J ^ 4) ^ 2 := pow_le_pow_left₀ hx1n hx1 2
  have a2 : x2 ^ 2 ≤ (53 / 100 * J ^ 2) ^ 2 := pow_le_pow_left₀ hx2n hx2 2
  have a3 : x3 ^ 2 ≤ (53 / 100 * J ^ 2) ^ 2 := pow_le_pow_left₀ hx3n hx3 2
  have a4 : x4 ^ 2 ≤ (53 / 100 * J ^ 2) ^ 2 := pow_le_pow_left₀ hx4n hx4 2
  have hJ8 : (174 / 1000 * J ^ 4) ^ 2 = J ^ 4 * ((174 / 1000) ^ 2 * J ^ 4) := by ring
  have hq : J ^ 4 ≤ 1 / 100000000 := by have := jpow h0 h1 4; norm_num at this; linarith
  apply max_le
  · have e : (75 / 100 * J ^ 2) ^ 2 = J ^ 4 * (75 / 100) ^ 2 := by ring
    have e2 : (53 / 100 * J ^ 2) ^ 2 = J ^ 4 * (53 / 100) ^ 2 := by ring
    rw [e]; rw [hJ8] at a1; rw [e2] at a2 a4
    have hin : (174 / 1000) ^ 2 * J ^ 4 + 2 * (53 / 100 : ℝ) ^ 2 ≤ (75 / 100) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hin hJ4]
  · nlinarith

/-- (E4), N = 3 (§A.8 text): ‖Q5 ũ‖ ≤ 0.75 J² · 0.28 J + 0.35 J³ ≤ 0.56 J³ ≤ 0.59 J³ (the table value) -/
theorem E4_q5_N3 (h0 : 0 < J) : 75 / 100 * J ^ 2 * (28 / 100 * J) + 35 / 100 * J ^ 3 ≤ 56 / 100 * J ^ 3 ∧
    (56 / 100 : ℝ) * J ^ 3 ≤ 59 / 100 * J ^ 3 := by
  have hJ3 : 0 < J ^ 3 := by positivity
  constructor
  · have e : 75 / 100 * J ^ 2 * (28 / 100 * J) + 35 / 100 * J ^ 3 = J ^ 3 * (75 * 28 / 10000 + 35 / 100) := by ring
    rw [e]; nlinarith
  · nlinarith

/-- (E5), N = 3, the boundary shift of the model in units of √3 J/18: (18/√3) ρ ‖P ε_L‖/J = 6√3 ρ ‖P ε_L‖/J ≤ 0.0224 J
(ρ ≤ 1/J, ‖ε_L‖ ≤ 0.215 J⁴) -/
theorem shift_boundary_N3 {ρ e : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / J) (he0 : 0 ≤ e)
    (he : e ≤ 215 / 1000 * J ^ 4) : 6 * Real.sqrt 3 * ρ * e / J ≤ 224 / 10000 * J := by
  have hs := sqrt3_le
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  rw [div_le_iff₀ h0]
  have hρe : ρ * e ≤ 1 / J * (215 / 1000 * J ^ 4) := mul_le_mul hρ he he0 (by positivity)
  have e1 : 1 / J * (215 / 1000 * J ^ 4) = 215 / 1000 * J ^ 3 := by field_simp
  rw [e1] at hρe
  have hρe0 : 0 ≤ ρ * e := mul_nonneg hρ0 he0
  have t : 6 * Real.sqrt 3 * ρ * e ≤ 6 * (17321 / 10000) * (215 / 1000 * J ^ 3) := by
    have := mul_le_mul hs hρe hρe0 (by norm_num)
    nlinarith
  have hJ3 : J ^ 3 = J * J ^ 2 := by ring
  rw [hJ3] at t
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg J)]

/-- (E5), N = 3, the rotation within the cluster: 6√3 ‖w_l‖ ‖Pũ‖/J ≤ 0.0028 J (‖w_l‖ ≤ 9.3 J³, ‖Pũ‖ ≤ 0.28 J) -/
theorem shift_rotation_N3 {w u : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hw0 : 0 ≤ w) (hw : w ≤ 93 / 10 * J ^ 3) (hu0 : 0 ≤ u)
    (hu : u ≤ 28 / 100 * J) : 6 * Real.sqrt 3 * w * u / J ≤ 28 / 10000 * J := by
  have hs := sqrt3_le
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  rw [div_le_iff₀ h0]
  have hwu : w * u ≤ 93 / 10 * J ^ 3 * (28 / 100 * J) := mul_le_mul hw hu hu0 (by positivity)
  have hwu0 : 0 ≤ w * u := mul_nonneg hw0 hu0
  have t : 6 * Real.sqrt 3 * w * u ≤ 6 * (17321 / 10000) * (93 / 10 * J ^ 3 * (28 / 100 * J)) := by
    have := mul_le_mul hs hwu hwu0 (by norm_num)
    nlinarith
  have e : 6 * (17321 / 10000) * (93 / 10 * J ^ 3 * (28 / 100 * J)) = J * J * (J ^ 2 * (6 * 17321 * 93 * 28 / 10000000)) := by ring
  rw [e] at t
  have hJJ : 0 ≤ J * J := by positivity
  have : J ^ 2 * (6 * 17321 * 93 * 28 / 10000000 : ℝ) ≤ 28 / 10000 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hJJ]

/-- (E5), N = 3, the model difference: 6√3 ((‖χ_l‖² + ‖w_l‖²) ‖Pũ‖ + d + ‖χ_l‖ ‖Qũ‖)/J ≤ 7 J⁴ (‖χ_l‖ ≤ 0.53 J², ‖w_l‖ ≤ 9.3 J³,
‖Pũ‖ ≤ 0.28 J, d ≤ 0.4 J⁵, ‖Qũ‖ ≤ 0.35 J³) -/
theorem shift_model_N3 {x w u d q : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hx0 : 0 ≤ x) (hx : x ≤ 53 / 100 * J ^ 2) (hw0 : 0 ≤ w)
    (hw : w ≤ 93 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 28 / 100 * J) (hd0 : 0 ≤ d) (hd : d ≤ 4 / 10 * J ^ 5) (hq0 : 0 ≤ q)
    (hq : q ≤ 35 / 100 * J ^ 3) : 6 * Real.sqrt 3 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J ≤ 7 * J ^ 4 := by
  have hs := sqrt3_le
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  rw [div_le_iff₀ h0]
  have ax : x ^ 2 ≤ (53 / 100) ^ 2 * J ^ 4 := by have := mul_le_mul hx hx hx0 (by positivity); nlinarith
  have aw : w ^ 2 ≤ (93 / 10) ^ 2 * J ^ 6 := by have := mul_le_mul hw hw hw0 (by positivity); nlinarith
  have s1 : x ^ 2 + w ^ 2 ≤ J ^ 4 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) := by nlinarith
  have s1n : 0 ≤ x ^ 2 + w ^ 2 := by positivity
  have t1 : (x ^ 2 + w ^ 2) * u ≤ J ^ 4 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) * (28 / 100 * J) := mul_le_mul s1 hu hu0 (by positivity)
  have t3 : x * q ≤ 53 / 100 * J ^ 2 * (35 / 100 * J ^ 3) := mul_le_mul hx hq hq0 (by positivity)
  have hsum : (x ^ 2 + w ^ 2) * u + d + x * q ≤ J ^ 5 * (28 / 100 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) + 4 / 10 + 53 / 100 * 35 / 100) := by
    nlinarith
  have hsumn : 0 ≤ (x ^ 2 + w ^ 2) * u + d + x * q := by positivity
  have t : 6 * Real.sqrt 3 * ((x ^ 2 + w ^ 2) * u + d + x * q) ≤
      6 * (17321 / 10000) * (J ^ 5 * (28 / 100 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) + 4 / 10 + 53 / 100 * 35 / 100)) := by
    have := mul_le_mul hs hsum hsumn (by norm_num)
    nlinarith
  have hin : 6 * (17321 / 10000) * (28 / 100 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) + 4 / 10 + 53 / 100 * 35 / 100) ≤ (7 : ℝ) := by
    nlinarith
  have hJ5 : 0 ≤ J ^ 5 := by positivity
  have e : 7 * J ^ 4 * J = J ^ 5 * 7 := by ring
  rw [e]
  have e2 : 6 * (17321 / 10000) * (J ^ 5 * (28 / 100 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) + 4 / 10 + 53 / 100 * 35 / 100)) =
      J ^ 5 * (6 * (17321 / 10000) * (28 / 100 * ((53 / 100) ^ 2 + (93 / 10) ^ 2 * J ^ 2) + 4 / 10 + 53 / 100 * 35 / 100)) := by ring
  rw [e2] at t
  nlinarith [mul_le_mul_of_nonneg_left hin hJ5]

/-- (E5), N = 3 (table: |δ_l| ≤ 0.4 J for the top and bottom types, δ2 - δ4 ≥ 0.67 J; h type derived, 0.241 J): the Lemma A.3(a) values
(0.36856 J, h 0.21546 J, δ2^a - δ4^a ≥ 0.3621 J + 0.36433 J) plus the three shifts 0.0224 J, 0.0028 J and 7 J⁴ -/
theorem E5_bounds_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    36856 / 100000 * J + 224 / 10000 * J + 28 / 10000 * J + 7 * J ^ 4 ≤ 4 / 10 * J ∧
    21546 / 100000 * J + 224 / 10000 * J + 28 / 10000 * J + 7 * J ^ 4 ≤ 241 / 1000 * J ∧
    67 / 100 * J ≤ (3621 / 10000 + 36433 / 100000) * J - 2 * (224 / 10000 * J + 28 / 10000 * J + 7 * J ^ 4) := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by have := jpow h0 h1 3; norm_num at this; linarith
  have e : J ^ 4 = J * J ^ 3 := by ring
  rw [e]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hJ3 h0.le], by nlinarith [mul_le_mul_of_nonneg_left hJ3 h0.le],
    by nlinarith [mul_le_mul_of_nonneg_left hJ3 h0.le]⟩

/-- §A.6 at N = 3: (1 - 0.4 J)² ≥ 0.992, so â_l b̂_l ≥ 0.992 (√3 J/18)² for l = 2, 4 -/
theorem pair_overlap_N3 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 992 / 1000 ≤ (1 - 4 / 10 * J) ^ 2 := by nlinarith

/-- §A.6 at N = 3 (table: remainder/main 19 J⁴ for pairs that are not top-bottom): |S_∞| ≤ (λ5/λ1)^m (0.59 J³)², |R_CE| ≤
(λ2/λ1)^{2m} (0.28 J)² (0.215 J⁴)², S_cl ≥ 1.984 (√3 J/18)² (λ4/λ1)^m, (√3 J/18)² = J²/108 -/
theorem pair_remainder_N3 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (59 / 100 : ℝ) ^ 2 ≤ 3481 / 10000 ∧ (28 / 100 : ℝ) ^ 2 * (215 / 1000) ^ 2 ≤ 3625 / 1000000 ∧
      3481 / 10000 * J ^ 6 + 3625 / 1000000 * J ^ 10 ≤ 19 * J ^ 4 * (1984 / 1000 * (J ^ 2 / 108)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by
    have : J ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ h0 h1 4
    linarith [show ((1 : ℝ) / 100) ^ 4 = 1 / 100000000 by norm_num]
  have hJ6 : 0 ≤ J ^ 6 := by positivity
  have e : J ^ 10 = J ^ 6 * J ^ 4 := by ring
  have e2 : 19 * J ^ 4 * (1984 / 1000 * (J ^ 2 / 108)) = 19 * 1984 / 1000 / 108 * J ^ 6 := by ring
  rw [e, e2]
  nlinarith [mul_le_mul_of_nonneg_left hJ4 hJ6]

/-- §A.6 at N = 3, top-bottom pairs: λ2 + λ4 - 2λ3 ≥ 0.1999 κ1 J² - 4 · 0.484 J⁶ ≥ 0.1999 (J²/9) J² - 1.94 J⁶ > 0 -/
theorem pair_convexity_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    4 * (484 / 1000 : ℝ) ≤ 194 / 100 ∧ 0 < 1999 / 10000 * (J ^ 2 / 9) * J ^ 2 - 194 / 100 * J ^ 6 := by
  refine ⟨by norm_num, ?_⟩
  have hJ4 : 0 < J ^ 4 := by positivity
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have e : 1999 / 10000 * (J ^ 2 / 9) * J ^ 2 - 194 / 100 * J ^ 6 = J ^ 4 * (1999 / 90000 - 194 / 100 * J ^ 2) := by ring
  rw [e]; apply mul_pos hJ4; nlinarith

/-- §A.6 at N = 3: p2 - p4 ≥ (√3 J/18)² (2 · 0.67 J - 2 · 0.4² J²) > 0 -/
theorem pair_p2p4_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) : 0 < 2 * (67 / 100) * J - 2 * (4 / 10) ^ 2 * J ^ 2 := by nlinarith

/-- §A.8 at N = 3 (table: remainder/main 85.5 J² for top-bottom pairs): (0.3481 + 0.003625 J⁴)/(0.99/243) ≤ 85.5, and 85.5 J² ≤ 0.00855 -/
theorem pair_tb_N3 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (3481 / 10000 + 3625 / 1000000 * J ^ 4) / (99 / 100 / 243) ≤ 855 / 10 ∧ 855 / 10 * J ^ 2 ≤ 855 / 100000 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by
    have : J ^ 4 = (J ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg J]
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

end G2Num.WeakE2E5N3
