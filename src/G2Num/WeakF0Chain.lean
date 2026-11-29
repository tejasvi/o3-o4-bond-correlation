/-
G2Num.WeakF0Chain: the arithmetic of the F(0) chain of Appendix A.6/A.8 (paper v3, G2_PAPER_v4_43p16b_release.tex a8625d03, l.2914-2918
at N = 4 and l.2961-2984 at N = 3), W3 box request B6 (F(0) part, N = 3) and B7 (the N = 4 chain), kernel-only. Each lemma is the inequality
of one step, with the inputs of the step as hypotheses (their sources in the docstrings: the E0-E1 lemmas of G2Num.WeakA4N4,
G2Num.WeakE0E5N4, G2Num.WeakE0E1N3, the boxes of G2Num.WeakW3N4/N3 (B2) and G2Num.WeakW3bN4/N3 (μ2 ≤ tr T4 - k0⁵, ‖P1 ψ1‖)).
The step formulas follow the text of §A.8: ψ̂1 - ψ1 = w1 + (‖χ1‖² + ‖w1‖² part); g - g_m = ⟨ψ̂1 - ψ1, Pb⟩ + ⟨χ1, Qb⟩ and
d0 = Pb (g_m - g)/(g g_m) - (ψ̂1 - ψ1); the recursion d_i = (T4 d_{i-1} + C* Q ε_L(i-1))/λ1 on ψ1^⊥ with ⟨ψ1, d_i⟩ = ⟨ψ1 - ψ̂1, P ε_L(i)⟩
- ⟨χ1, Q ε_L(i)⟩, and e_i = (ψ̂1 - ψ1) + d_i; c_e - c_m = ⟨ψ̂1 - ψ1, R_τ P g_i⟩ + ⟨R_τ ψ1, e_i⟩ + ⟨χ1, R_τ Q g_i⟩ with the last term
≤ ‖K^{1/2} R_τ K^{1/2}‖_{level ≥ 2} (2.015 J²)²; the horizontal model difference ‖R_τ - c_m‖_P ‖e_i‖ + |c_e - c_m| ‖P g_i‖ (c_m ∈ [r0, r1]);
|⟨Pũ, Pṽ⟩ - f(0)| ≤ d (‖Pṽ‖ + ‖ũ_m‖); ‖QT_X P‖ ≤ κ2^{1/2}(κ0^{1/2}(J ‖XW1‖ + ρ2) + κ1^{1/2} e^{2J}); ‖Qb‖ ≤ κ2^{1/2} ρ2.
Finding (reported to main): the cross terms ‖Q ũ‖ ‖Q P_cl P‖ ‖P ṽ‖ with ‖Qũ‖ from (E2), ‖Q P_cl P‖ ≤ max(‖χ2‖² + ‖χ4‖², ‖χ3‖²)^{1/2}
and ‖Pṽ‖ from (E3) give 0.0735 J⁶ at N = 3 (printed 0.072 J⁶) and 0.0479 J⁶ at N = 4 (printed 0.047 J⁶); the printed values follow with
the leading model norms 0.2722 J and 0.1768 J. The F(0) budgets still close (`F0_budget_N3_alt`, `F0_budget_N4_alt`).
-/
import Mathlib.Tactic

namespace G2Num.WeakF0Chain

variable {J : ℝ}

theorem jsq (h0 : 0 < J) (h1 : J ≤ 1 / 100) : J ^ 2 ≤ 1 / 10000 := by nlinarith

theorem jpow (h0 : 0 < J) (h1 : J ≤ 1 / 100) (k : ℕ) : J ^ k ≤ (1 / 100) ^ k := pow_le_pow_left₀ h0.le h1 k

/-! ### N = 3 -/

/-- ‖ψ̂1 - ψ1‖ ≤ ‖w1‖ + ‖χ1‖² + ‖w1‖² ≤ 0.085 J⁸ (‖w1‖ ≤ 0.054 J⁸: E0_w1_N3; ‖χ1‖ ≤ 0.174 J⁴: E0_chi1_N3) -/
theorem psihat_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {w x : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 54 / 1000 * J ^ 8) (hx0 : 0 ≤ x)
    (hx : x ≤ 174 / 1000 * J ^ 4) : w + x ^ 2 + w ^ 2 ≤ 85 / 1000 * J ^ 8 := by
  have hJ8 : J ^ 8 ≤ 1 / 10000000000000000 := by have := jpow h0 h1 8; norm_num at this; linarith
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hx2 : x ^ 2 ≤ (174 / 1000) ^ 2 * J ^ 8 := by
    have := mul_le_mul hx hx hx0 (by positivity); nlinarith
  have hw2 : w ^ 2 ≤ (54 / 1000) ^ 2 * J ^ 8 * J ^ 8 := by
    have := mul_le_mul hw hw hw0 (by positivity); nlinarith
  have hw2' : w ^ 2 ≤ (54 / 1000) ^ 2 * J ^ 8 * (1 / 10000000000000000) := by
    nlinarith [mul_le_mul_of_nonneg_left hJ8 (by positivity : (0 : ℝ) ≤ (54 / 1000) ^ 2 * J ^ 8)]
  nlinarith

/-- ‖Qb‖ ≤ κ2^{1/2} ρ2 ≤ 0.174 J⁴ with κ2 ≤ (J⁴/135)(1 + 0.3 J²) and ρ2 ≤ 2.014 J² -/
theorem Qb_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {k2 r : ℝ} (hk2n : 0 ≤ k2) (hk2 : k2 ≤ J ^ 4 / 135 * (1 + 3 / 10 * J ^ 2))
    (hrn : 0 ≤ r) (hr : r ≤ 2014 / 1000 * J ^ 2) : Real.sqrt k2 * r ≤ 174 / 1000 * J ^ 4 := by
  have hJ2 := jsq h0 h1
  have hs2 : Real.sqrt k2 ≤ J ^ 2 / (116 / 10) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J ^ 2 / (116 / 10)) ^ 2 = J ^ 4 / (13456 / 100) := by ring
    rw [this]
    have hJ4 : 0 ≤ J ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hJ4]
  have := mul_le_mul hs2 hr hrn (by positivity)
  have e : J ^ 2 / (116 / 10) * (2014 / 1000 * J ^ 2) = 2014 / 11600 * J ^ 4 := by ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  nlinarith

/-- ‖d0‖ ≤ ‖Pb‖ (‖ψ̂1 - ψ1‖ ‖Pb‖ + ‖χ1‖ ‖Qb‖)/(g g_m) + ‖ψ̂1 - ψ1‖ ≤ 0.21 J⁸, with ‖Pb‖ ≤ 1.0001, g = ⟨φ1, b⟩ ≥ 0.9999,
g_m = ⟨ψ1, Pb⟩ ≥ 0.9999 -/
theorem d0_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {pb dp x qb g gm : ℝ} (hpb0 : 0 ≤ pb) (hpb : pb ≤ 10001 / 10000) (hdp0 : 0 ≤ dp)
    (hdp : dp ≤ 85 / 1000 * J ^ 8) (hx0 : 0 ≤ x) (hx : x ≤ 174 / 1000 * J ^ 4) (hqb0 : 0 ≤ qb) (hqb : qb ≤ 174 / 1000 * J ^ 4)
    (hg : 9999 / 10000 ≤ g) (hgm : 9999 / 10000 ≤ gm) : pb * (dp * pb + x * qb) / (g * gm) + dp ≤ 21 / 100 * J ^ 8 := by
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hggm : (9999 / 10000) ^ 2 ≤ g * gm := by nlinarith
  have hn1 : dp * pb ≤ 85 / 1000 * J ^ 8 * (10001 / 10000) := mul_le_mul hdp hpb hpb0 (by positivity)
  have hn2 : x * qb ≤ 174 / 1000 * J ^ 4 * (174 / 1000 * J ^ 4) := mul_le_mul hx hqb hqb0 (by positivity)
  have e8 : 174 / 1000 * J ^ 4 * (174 / 1000 * J ^ 4) = (174 / 1000) ^ 2 * J ^ 8 := by ring
  have hin : dp * pb + x * qb ≤ J ^ 8 * (85 / 1000 * (10001 / 10000) + (174 / 1000) ^ 2) := by nlinarith
  have hnn : 0 ≤ dp * pb + x * qb := by positivity
  have hnum : pb * (dp * pb + x * qb) ≤ 10001 / 10000 * (J ^ 8 * (85 / 1000 * (10001 / 10000) + (174 / 1000) ^ 2)) :=
    mul_le_mul hpb hin hnn (by norm_num)
  have hfrac : pb * (dp * pb + x * qb) / (g * gm) ≤ 10001 / 10000 * (J ^ 8 * (85 / 1000 * (10001 / 10000) + (174 / 1000) ^ 2)) / (9999 / 10000) ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    have hpos : 0 ≤ pb * (dp * pb + x * qb) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hggm hpos, mul_le_mul_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ (9999 / 10000) ^ 2)]
  have e : 10001 / 10000 * (J ^ 8 * (85 / 1000 * (10001 / 10000) + (174 / 1000) ^ 2)) / (9999 / 10000) ^ 2 =
      J ^ 8 * (10001 / 10000 * (85 / 1000 * (10001 / 10000) + (174 / 1000) ^ 2) / (9999 / 10000) ^ 2) := by ring
  rw [e] at hfrac
  have hc : (10001 / 10000 * (85 / 1000 * (10001 / 10000) + (174 / 1000) ^ 2) / (9999 / 10000) ^ 2 : ℝ) + 85 / 1000 ≤ 21 / 100 := by
    norm_num
  nlinarith [mul_le_mul_of_nonneg_left hc hJ8n]

/-- the step of the recursion for d_i (§A.8): (μ2 D + c ‖ε_L‖)/λ1 + ‖ψ̂1 - ψ1‖ ‖ε_L‖ + ‖χ1‖ ‖ε_L‖ ≤ 0.21 J⁸ when D ≤ 0.21 J⁸,
μ2 ≤ 0.34 J², c ≤ 0.2313 J⁴, ‖ε_L‖ ≤ 0.215 J⁴, ‖ψ̂1 - ψ1‖ ≤ 0.085 J⁸, ‖χ1‖ ≤ 0.174 J⁴, λ1 ≥ 1; so sup_i ‖d_i‖ ≤ 0.21 J⁸ with `d0_N3` -/
theorem dstep_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {m D c eL dp x lam : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 34 / 100 * J ^ 2) (hD0 : 0 ≤ D)
    (hD : D ≤ 21 / 100 * J ^ 8) (hc0 : 0 ≤ c) (hc : c ≤ 2313 / 10000 * J ^ 4) (heL0 : 0 ≤ eL) (heL : eL ≤ 215 / 1000 * J ^ 4)
    (hdp0 : 0 ≤ dp) (hdp : dp ≤ 85 / 1000 * J ^ 8) (hx0 : 0 ≤ x) (hx : x ≤ 174 / 1000 * J ^ 4) (hlam : 1 ≤ lam) :
    (m * D + c * eL) / lam + dp * eL + x * eL ≤ 21 / 100 * J ^ 8 := by
  have hJ2 := jsq h0 h1
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by have := jpow h0 h1 4; norm_num at this; linarith
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hJ4n : 0 ≤ J ^ 4 := by positivity
  have hJ2n : 0 ≤ J ^ 2 := by positivity
  have hnum0 : 0 ≤ m * D + c * eL := by positivity
  have hd1 : (m * D + c * eL) / lam ≤ m * D + c * eL := div_le_self hnum0 hlam
  have a1 : m * D ≤ 34 / 100 * J ^ 2 * (21 / 100 * J ^ 8) := mul_le_mul hm hD hD0 (by positivity)
  have a2 : c * eL ≤ 2313 / 10000 * J ^ 4 * (215 / 1000 * J ^ 4) := mul_le_mul hc heL heL0 (by positivity)
  have a3 : dp * eL ≤ 85 / 1000 * J ^ 8 * (215 / 1000 * J ^ 4) := mul_le_mul hdp heL heL0 (by positivity)
  have a4 : x * eL ≤ 174 / 1000 * J ^ 4 * (215 / 1000 * J ^ 4) := mul_le_mul hx heL heL0 (by positivity)
  have e1 : 34 / 100 * J ^ 2 * (21 / 100 * J ^ 8) = J ^ 8 * (34 / 100 * 21 / 100 * J ^ 2) := by ring
  have e2 : 2313 / 10000 * J ^ 4 * (215 / 1000 * J ^ 4) = J ^ 8 * (2313 / 10000 * 215 / 1000) := by ring
  have e3 : 85 / 1000 * J ^ 8 * (215 / 1000 * J ^ 4) = J ^ 8 * (85 / 1000 * 215 / 1000 * J ^ 4) := by ring
  have e4 : 174 / 1000 * J ^ 4 * (215 / 1000 * J ^ 4) = J ^ 8 * (174 / 1000 * 215 / 1000) := by ring
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  have hc' : 34 / 100 * 21 / 100 * J ^ 2 + 2313 / 10000 * 215 / 1000 + 85 / 1000 * 215 / 1000 * J ^ 4 + 174 / 1000 * 215 / 1000 ≤ (21 / 100 : ℝ) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc' hJ8n]

/-- ‖e_i‖ ≤ ‖ψ̂1 - ψ1‖ + ‖d_i‖ ≤ 0.085 J⁸ + 0.21 J⁸ ≤ 0.375 J⁸ (printed 0.375 J⁸; this chain gives 0.295 J⁸) -/
theorem e_N3 {dp D : ℝ} (hdp : dp ≤ 85 / 1000 * J ^ 8) (hD : D ≤ 21 / 100 * J ^ 8) : dp + D ≤ 375 / 1000 * J ^ 8 := by
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  nlinarith

/-- |c_e - c_m| ≤ ‖ψ̂1 - ψ1‖ ‖R_τ P‖ ‖P g_i‖ + ‖R_τ ψ1‖ ‖e_i‖ + ‖K^{1/2} R_τ K^{1/2}‖_{level ≥ 2} v1 v2 ≤ 0.146 J⁷, with
J ‖R_τ P‖ ≤ 1 + J²/5 (r1 ≤ 1/J + J(1 + J²)/6), ‖P g_i‖ ≤ 1.0001, ‖R_τ ψ1‖ ≤ 0.6 J, ‖e_i‖ ≤ 0.375 J⁸, the B2 value 0.0149 J³ and
v1, v2 ≤ 2.015 J² (as in (E2)) -/
theorem cecm_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {dp rP pg rp e kk v1 v2 : ℝ} (hdp0 : 0 ≤ dp) (hdp : dp ≤ 85 / 1000 * J ^ 8)
    (hrP0 : 0 ≤ rP) (hrP : J * rP ≤ 1 + J ^ 2 / 5) (hpg0 : 0 ≤ pg) (hpg : pg ≤ 10001 / 10000) (hrp0 : 0 ≤ rp) (hrp : rp ≤ 6 / 10 * J)
    (he0 : 0 ≤ e) (he : e ≤ 375 / 1000 * J ^ 8) (hkk0 : 0 ≤ kk) (hkk : kk ≤ 149 / 10000 * J ^ 3) (hv10 : 0 ≤ v1)
    (hv1 : v1 ≤ 2015 / 1000 * J ^ 2) (hv20 : 0 ≤ v2) (hv2 : v2 ≤ 2015 / 1000 * J ^ 2) :
    dp * rP * pg + rp * e + kk * v1 * v2 ≤ 146 / 1000 * J ^ 7 := by
  have hJ2 := jsq h0 h1
  have hJ7n : 0 ≤ J ^ 7 := by positivity
  have hJn : 0 ≤ J := h0.le
  -- first term: dp rP pg ≤ 0.085 J⁷ (1 + J²/5)(1.0001)
  have t1 : dp * rP ≤ 85 / 1000 * J ^ 7 * (1 + J ^ 2 / 5) := by
    have : dp * (J * rP) ≤ 85 / 1000 * J ^ 8 * (1 + J ^ 2 / 5) := mul_le_mul hdp hrP (by positivity) (by positivity)
    have e : 85 / 1000 * J ^ 8 * (1 + J ^ 2 / 5) = J * (85 / 1000 * J ^ 7 * (1 + J ^ 2 / 5)) := by ring
    rw [e] at this
    have : J * (dp * rP) ≤ J * (85 / 1000 * J ^ 7 * (1 + J ^ 2 / 5)) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have t1' : dp * rP * pg ≤ 85 / 1000 * J ^ 7 * (1 + J ^ 2 / 5) * (10001 / 10000) :=
    mul_le_mul t1 hpg hpg0 (by positivity)
  have t2 : rp * e ≤ 6 / 10 * J * (375 / 1000 * J ^ 8) := mul_le_mul hrp he he0 (by positivity)
  have t3a : kk * v1 ≤ 149 / 10000 * J ^ 3 * (2015 / 1000 * J ^ 2) := mul_le_mul hkk hv1 hv10 (by positivity)
  have t3 : kk * v1 * v2 ≤ 149 / 10000 * J ^ 3 * (2015 / 1000 * J ^ 2) * (2015 / 1000 * J ^ 2) :=
    mul_le_mul t3a hv2 hv20 (by positivity)
  have e1 : 85 / 1000 * J ^ 7 * (1 + J ^ 2 / 5) * (10001 / 10000) = J ^ 7 * (85 / 1000 * (10001 / 10000) * (1 + J ^ 2 / 5)) := by ring
  have e2 : 6 / 10 * J * (375 / 1000 * J ^ 8) = J ^ 7 * (6 / 10 * 375 / 1000 * J ^ 2) := by ring
  have e3 : 149 / 10000 * J ^ 3 * (2015 / 1000 * J ^ 2) * (2015 / 1000 * J ^ 2) = J ^ 7 * (149 / 10000 * (2015 / 1000) ^ 2) := by ring
  rw [e1] at t1'; rw [e2] at t2; rw [e3] at t3
  have hc : 85 / 1000 * (10001 / 10000) * (1 + J ^ 2 / 5) + 6 / 10 * 375 / 1000 * J ^ 2 + 149 / 10000 * (2015 / 1000) ^ 2 ≤ (146 / 1000 : ℝ) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ7n]

/-- the horizontal model difference ‖R_τ - c_m‖_P ‖e_i‖ + |c_e - c_m| ‖P g_i‖ ≤ 0.53 J⁷, with J ‖R_τ - c_m‖_P ≤ 1 + J²/5 -/
theorem mdiff_h_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {rc e ce pg : ℝ} (hrc0 : 0 ≤ rc) (hrc : J * rc ≤ 1 + J ^ 2 / 5) (he0 : 0 ≤ e)
    (he : e ≤ 375 / 1000 * J ^ 8) (hce0 : 0 ≤ ce) (hce : ce ≤ 146 / 1000 * J ^ 7) (hpg0 : 0 ≤ pg) (hpg : pg ≤ 10001 / 10000) :
    rc * e + ce * pg ≤ 53 / 100 * J ^ 7 := by
  have hJ2 := jsq h0 h1
  have hJ7n : 0 ≤ J ^ 7 := by positivity
  have t1 : rc * e ≤ (1 + J ^ 2 / 5) * (375 / 1000 * J ^ 7) := by
    have : (J * rc) * e ≤ (1 + J ^ 2 / 5) * (375 / 1000 * J ^ 8) := mul_le_mul hrc he he0 (by positivity)
    have e' : (1 + J ^ 2 / 5) * (375 / 1000 * J ^ 8) = J * ((1 + J ^ 2 / 5) * (375 / 1000 * J ^ 7)) := by ring
    rw [e'] at this
    have : J * (rc * e) ≤ J * ((1 + J ^ 2 / 5) * (375 / 1000 * J ^ 7)) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have t2 : ce * pg ≤ 146 / 1000 * J ^ 7 * (10001 / 10000) := mul_le_mul hce hpg hpg0 (by positivity)
  have hc : (1 + J ^ 2 / 5) * (375 / 1000) + 146 / 1000 * (10001 / 10000) ≤ (53 / 100 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ7n]

/-- |⟨Pũ, Pṽ⟩ - f(0)| ≤ d_X ‖Pṽ‖ + ‖ũ_m‖ d_Y ≤ 0.53 J⁷ (0.56 J + 0.53 J⁷) ≤ 0.3 J⁸, with ‖Pṽ‖ ≤ ‖ṽ_m‖ + d_Y and ‖ũ_m‖, ‖ṽ_m‖ ≤ 0.28 J -/
theorem pairdev_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {dX dY uX vY : ℝ} (hdX0 : 0 ≤ dX) (hdX : dX ≤ 53 / 100 * J ^ 7) (hdY0 : 0 ≤ dY)
    (hdY : dY ≤ 53 / 100 * J ^ 7) (huX0 : 0 ≤ uX) (huX : uX ≤ 28 / 100 * J) (hvY0 : 0 ≤ vY) (hvY : vY ≤ 28 / 100 * J) :
    dX * (vY + dY) + uX * dY ≤ 3 / 10 * J ^ 8 := by
  have hJ2 := jsq h0 h1
  have hJ6 : J ^ 6 ≤ 1 / 1000000000000 := by have := jpow h0 h1 6; norm_num at this; linarith
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have t1 : dX * (vY + dY) ≤ 53 / 100 * J ^ 7 * (28 / 100 * J + 53 / 100 * J ^ 7) :=
    mul_le_mul hdX (by linarith) (by positivity) (by positivity)
  have t2 : uX * dY ≤ 28 / 100 * J * (53 / 100 * J ^ 7) := mul_le_mul huX hdY hdY0 (by positivity)
  have e : 53 / 100 * J ^ 7 * (28 / 100 * J + 53 / 100 * J ^ 7) + 28 / 100 * J * (53 / 100 * J ^ 7) =
      J ^ 8 * (53 / 100 * 56 / 100 + (53 / 100) ^ 2 * J ^ 6) := by ring
  have hc : 53 / 100 * 56 / 100 + (53 / 100) ^ 2 * J ^ 6 ≤ (3 / 10 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ8n]

/-- ‖QT_X P‖ ≤ κ2^{1/2} (κ0^{1/2} (J ‖XW1‖ + ρ2) + κ1^{1/2} e^{2J}) ≤ 0.08 J³ at N = 3, with κ2 ≤ (J⁴/135)(1 + 0.3 J²),
κ0 = k0³ ≤ 1 + 0.51 J², ‖XW1‖² = 14/45, ρ2 ≤ 2.014 J², κ1 ≤ (J²/9)(1 + 0.4 J²), e^{2J} ≤ 1.0203 -/
theorem QTXP_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {k2 k0 r k1 ex : ℝ} (hk2n : 0 ≤ k2) (hk2 : k2 ≤ J ^ 4 / 135 * (1 + 3 / 10 * J ^ 2))
    (hk0n : 0 ≤ k0) (hk0 : k0 ≤ 1 + 51 / 100 * J ^ 2) (hrn : 0 ≤ r) (hr : r ≤ 2014 / 1000 * J ^ 2) (hk1n : 0 ≤ k1)
    (hk1 : k1 ≤ J ^ 2 / 9 * (1 + 4 / 10 * J ^ 2)) (hexn : 0 ≤ ex) (hex : ex ≤ 10203 / 10000) :
    Real.sqrt k2 * (Real.sqrt k0 * (J * Real.sqrt (14 / 45) + r) + Real.sqrt k1 * ex) ≤ 8 / 100 * J ^ 3 := by
  have hJ2 := jsq h0 h1
  have hs2 : Real.sqrt k2 ≤ J ^ 2 / (116 / 10) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J ^ 2 / (116 / 10)) ^ 2 = J ^ 4 / (13456 / 100) := by ring
    rw [this]
    have hJ4 : 0 ≤ J ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hJ4]
  have hs0 : Real.sqrt k0 ≤ 1 + 26 / 100 * J ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [pow_nonneg (sq_nonneg J) 2]
  have hs1 : Real.sqrt k1 ≤ J / 3 * (1 + 2 / 10 * J ^ 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J / 3 * (1 + 2 / 10 * J ^ 2)) ^ 2 = J ^ 2 / 9 * (1 + 4 / 10 * J ^ 2 + 4 / 100 * J ^ 4) := by ring
    rw [this]; nlinarith [pow_nonneg (sq_nonneg J) 2]
  have hsx : Real.sqrt (14 / 45) ≤ 5578 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hin1 : J * Real.sqrt (14 / 45) + r ≤ J * (5578 / 10000) + 2014 / 1000 * J ^ 2 := by nlinarith
  have hin1n : 0 ≤ J * Real.sqrt (14 / 45) + r := by positivity
  have hA : Real.sqrt k0 * (J * Real.sqrt (14 / 45) + r) ≤ (1 + 26 / 100 * J ^ 2) * (J * (5578 / 10000) + 2014 / 1000 * J ^ 2) :=
    mul_le_mul hs0 hin1 hin1n (by positivity)
  have hB : Real.sqrt k1 * ex ≤ J / 3 * (1 + 2 / 10 * J ^ 2) * (10203 / 10000) := mul_le_mul hs1 hex hexn (by positivity)
  have hsum : Real.sqrt k0 * (J * Real.sqrt (14 / 45) + r) + Real.sqrt k1 * ex ≤
      J * ((1 + 26 / 100 * J ^ 2) * (5578 / 10000 + 2014 / 1000 * J) + (1 + 2 / 10 * J ^ 2) * (10203 / 30000)) := by nlinarith
  have hsn : 0 ≤ Real.sqrt k0 * (J * Real.sqrt (14 / 45) + r) + Real.sqrt k1 * ex := by positivity
  have hprod := mul_le_mul hs2 hsum hsn (by positivity)
  have hc : (1 + 26 / 100 * J ^ 2) * (5578 / 10000 + 2014 / 1000 * J) + (1 + 2 / 10 * J ^ 2) * (10203 / 30000) ≤ (8 / 100 : ℝ) * (116 / 10) := by
    nlinarith
  have e : J ^ 2 / (116 / 10) * (J * ((1 + 26 / 100 * J ^ 2) * (5578 / 10000 + 2014 / 1000 * J) + (1 + 2 / 10 * J ^ 2) * (10203 / 30000))) =
      J ^ 3 / (116 / 10) * ((1 + 26 / 100 * J ^ 2) * (5578 / 10000 + 2014 / 1000 * J) + (1 + 2 / 10 * J ^ 2) * (10203 / 30000)) := by ring
  rw [e] at hprod
  have hJ3n : 0 ≤ J ^ 3 / (116 / 10) := by positivity
  have : J ^ 3 / (116 / 10) * ((1 + 26 / 100 * J ^ 2) * (5578 / 10000 + 2014 / 1000 * J) + (1 + 2 / 10 * J ^ 2) * (10203 / 30000)) ≤
      J ^ 3 / (116 / 10) * ((8 / 100 : ℝ) * (116 / 10)) := mul_le_mul_of_nonneg_left hc hJ3n
  have e2 : J ^ 3 / (116 / 10) * ((8 / 100 : ℝ) * (116 / 10)) = 8 / 100 * J ^ 3 := by ring
  linarith

/-- ‖PP_cl P - (1 - ψ1 ψ1ᵀ)‖ ≤ Σ_{k ≤ 4} ‖χ_k‖² + 2 ‖ψ̂1 - ψ1‖ ≤ 0.85 J⁴ (‖χ1‖ ≤ 0.174 J⁴, ‖χ_k‖ ≤ 0.53 J², ‖ψ̂1 - ψ1‖ ≤ 0.085 J⁸) -/
theorem PPcl_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {x1 x2 x3 x4 dp : ℝ} (hx10 : 0 ≤ x1) (hx1 : x1 ≤ 174 / 1000 * J ^ 4) (hx20 : 0 ≤ x2)
    (hx2 : x2 ≤ 53 / 100 * J ^ 2) (hx30 : 0 ≤ x3) (hx3 : x3 ≤ 53 / 100 * J ^ 2) (hx40 : 0 ≤ x4) (hx4 : x4 ≤ 53 / 100 * J ^ 2)
    (hdp : dp ≤ 85 / 1000 * J ^ 8) : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + 2 * dp ≤ 85 / 100 * J ^ 4 := by
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by have := jpow h0 h1 4; norm_num at this; linarith
  have hJ4n : 0 ≤ J ^ 4 := by positivity
  have a1 : x1 ^ 2 ≤ (174 / 1000) ^ 2 * J ^ 8 := by have := mul_le_mul hx1 hx1 hx10 (by positivity); nlinarith
  have a2 : x2 ^ 2 ≤ (53 / 100) ^ 2 * J ^ 4 := by have := mul_le_mul hx2 hx2 hx20 (by positivity); nlinarith
  have a3 : x3 ^ 2 ≤ (53 / 100) ^ 2 * J ^ 4 := by have := mul_le_mul hx3 hx3 hx30 (by positivity); nlinarith
  have a4 : x4 ^ 2 ≤ (53 / 100) ^ 2 * J ^ 4 := by have := mul_le_mul hx4 hx4 hx40 (by positivity); nlinarith
  have e8 : J ^ 8 = J ^ 4 * J ^ 4 := by ring
  rw [e8] at a1 hdp
  have hc : (174 / 1000) ^ 2 * J ^ 4 + 3 * (53 / 100) ^ 2 + 2 * (85 / 1000) * J ^ 4 ≤ (85 / 100 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ4n]

/-- cross terms ‖Qũ‖ ‖Q P_cl P‖ ‖Pṽ‖ ≤ 0.35 J³ · 0.75 J² · 0.28 J ≤ 0.0735 J⁶ (printed: 0.072 J⁶; see the header) -/
theorem cross_N3 (h0 : 0 < J) {q c p : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 35 / 100 * J ^ 3) (hc0 : 0 ≤ c) (hc : c ≤ 75 / 100 * J ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ 28 / 100 * J) : q * c * p ≤ 735 / 10000 * J ^ 6 := by
  have t1 : q * c ≤ 35 / 100 * J ^ 3 * (75 / 100 * J ^ 2) := mul_le_mul hq hc hc0 (by positivity)
  have t2 : q * c * p ≤ 35 / 100 * J ^ 3 * (75 / 100 * J ^ 2) * (28 / 100 * J) := mul_le_mul t1 hp hp0 (by positivity)
  have e : 35 / 100 * J ^ 3 * (75 / 100 * J ^ 2) * (28 / 100 * J) = 735 / 10000 * J ^ 6 := by ring
  linarith

/-- the F(0) budget with the printed constants (§A.8): 0.85 J⁴ (0.28 J)² + 2 · 0.072 J⁶ + 0.1225 J⁶ + 0.3 J⁸ ≤ 0.34 J⁶, and
F(0) ≥ 0.9994 J⁴/243 - 0.34 J⁶ ≥ 0.99 J⁴/243 -/
theorem F0_budget_N3 (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    85 / 100 * J ^ 4 * (28 / 100 * J) ^ 2 + 2 * (72 / 1000 * J ^ 6) + 1225 / 10000 * J ^ 6 + 3 / 10 * J ^ 8 ≤ 34 / 100 * J ^ 6 ∧
      99 / 100 * J ^ 4 / 243 ≤ 9994 / 10000 * J ^ 4 / 243 - 34 / 100 * J ^ 6 := by
  have hJ2 := jsq h0 h1
  have hJ6n : 0 ≤ J ^ 6 := by positivity
  have hJ4n : 0 ≤ J ^ 4 := by positivity
  constructor
  · have e : 85 / 100 * J ^ 4 * (28 / 100 * J) ^ 2 + 2 * (72 / 1000 * J ^ 6) + 1225 / 10000 * J ^ 6 + 3 / 10 * J ^ 8 =
        J ^ 6 * (85 / 100 * (28 / 100) ^ 2 + 2 * (72 / 1000) + 1225 / 10000 + 3 / 10 * J ^ 2) := by ring
    rw [e]
    have hc : 85 / 100 * (28 / 100) ^ 2 + 2 * (72 / 1000) + 1225 / 10000 + 3 / 10 * J ^ 2 ≤ (34 / 100 : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hc hJ6n]
  · have e : 9994 / 10000 * J ^ 4 / 243 - 34 / 100 * J ^ 6 - 99 / 100 * J ^ 4 / 243 = J ^ 4 * ((9994 / 10000 - 99 / 100) / 243 - 34 / 100 * J ^ 2) := by
      ring
    have hc : 0 ≤ (9994 / 10000 - 99 / 100) / 243 - 34 / 100 * J ^ 2 := by nlinarith
    nlinarith [mul_nonneg hJ4n hc]

/-- the same budget with the cross terms of `cross_N3` (0.0735 J⁶): still ≤ 0.34 J⁶ -/
theorem F0_budget_N3_alt (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    85 / 100 * J ^ 4 * (28 / 100 * J) ^ 2 + 2 * (735 / 10000 * J ^ 6) + 1225 / 10000 * J ^ 6 + 3 / 10 * J ^ 8 ≤ 34 / 100 * J ^ 6 := by
  have hJ2 := jsq h0 h1
  have hJ6n : 0 ≤ J ^ 6 := by positivity
  have e : 85 / 100 * J ^ 4 * (28 / 100 * J) ^ 2 + 2 * (735 / 10000 * J ^ 6) + 1225 / 10000 * J ^ 6 + 3 / 10 * J ^ 8 =
      J ^ 6 * (85 / 100 * (28 / 100) ^ 2 + 2 * (735 / 10000) + 1225 / 10000 + 3 / 10 * J ^ 2) := by ring
  rw [e]
  have hc : 85 / 100 * (28 / 100) ^ 2 + 2 * (735 / 10000) + 1225 / 10000 + 3 / 10 * J ^ 2 ≤ (34 / 100 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ6n]

/-! ### N = 4 (B7: the intermediate constants of the chain that the paper prints only through its results) -/

/-- ‖w1‖ ≤ 0.0171 J⁸ at N = 4: g ≤ 0.017 J⁸ (E0_top), δ1 = μ1 - μ2 ≥ 1 - 0.19 J² (μ1 ≥ 1, μ2 ≤ 0.19 J²: box trT4 of
G2Num.WeakW3bN4), |λ1 - μ1| ≤ 0.017 J⁸, ‖ψ̂1‖ ≤ 1 -/
theorem w1_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {g δ d ψ : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 17 / 1000 * J ^ 8) (hδ : 1 - 19 / 100 * J ^ 2 ≤ δ)
    (hd : d ≤ 17 / 1000 * J ^ 8) (_hψ0 : 0 ≤ ψ) (hψ : ψ ≤ 1) : g * ψ / (δ - d) ≤ 171 / 10000 * J ^ 8 := by
  have hJ2 := jsq h0 h1
  have hJ8 : J ^ 8 ≤ 1 / 10000000000000000 := by have := jpow h0 h1 8; norm_num at this; linarith
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hden : 1 - 19 / 100 * J ^ 2 - 17 / 1000 * J ^ 8 ≤ δ - d := by linarith
  have hdenpos : 0 < 1 - 19 / 100 * J ^ 2 - 17 / 1000 * J ^ 8 := by nlinarith
  rw [div_le_iff₀ (lt_of_lt_of_le hdenpos hden)]
  have hgψ : g * ψ ≤ 17 / 1000 * J ^ 8 := by nlinarith
  calc g * ψ ≤ 17 / 1000 * J ^ 8 := hgψ
    _ ≤ 171 / 10000 * J ^ 8 * (1 - 19 / 100 * J ^ 2 - 17 / 1000 * J ^ 8) := by
        have key : (17 / 1000 : ℝ) ≤ 171 / 10000 * (1 - 19 / 100 * J ^ 2 - 17 / 1000 * J ^ 8) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left key hJ8n]
    _ ≤ 171 / 10000 * J ^ 8 * (δ - d) := by apply mul_le_mul_of_nonneg_left hden; positivity

/-- ‖ψ̂1 - ψ1‖ ≤ ‖w1‖ + ‖χ1‖² + ‖w1‖² ≤ 0.028 J⁸ at N = 4 (‖w1‖ ≤ 0.0171 J⁸, ‖χ1‖ ≤ 0.103 J⁴) -/
theorem psihat_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {w x : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 171 / 10000 * J ^ 8) (hx0 : 0 ≤ x)
    (hx : x ≤ 103 / 1000 * J ^ 4) : w + x ^ 2 + w ^ 2 ≤ 28 / 1000 * J ^ 8 := by
  have hJ8 : J ^ 8 ≤ 1 / 10000000000000000 := by have := jpow h0 h1 8; norm_num at this; linarith
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hx2 : x ^ 2 ≤ (103 / 1000) ^ 2 * J ^ 8 := by have := mul_le_mul hx hx hx0 (by positivity); nlinarith
  have hw2' : w ^ 2 ≤ (171 / 10000) ^ 2 * J ^ 8 * (1 / 10000000000000000) := by
    have := mul_le_mul hw hw hw0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hJ8 (by positivity : (0 : ℝ) ≤ (171 / 10000) ^ 2 * J ^ 8)]
  nlinarith

/-- ‖Qb‖ ≤ κ2^{1/2} ρ2 ≤ 0.1033 J⁴ at N = 4 (κ2 ≤ (J⁴/384)(1 + 0.24 J²), ρ2 ≤ 2.014 J²) -/
theorem Qb_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {k2 r : ℝ} (hk2n : 0 ≤ k2) (hk2 : k2 ≤ J ^ 4 / 384 * (1 + 24 / 100 * J ^ 2))
    (hrn : 0 ≤ r) (hr : r ≤ 2014 / 1000 * J ^ 2) : Real.sqrt k2 * r ≤ 1033 / 10000 * J ^ 4 := by
  have hJ2 := jsq h0 h1
  have hs2 : Real.sqrt k2 ≤ J ^ 2 / (195 / 10) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J ^ 2 / (195 / 10)) ^ 2 = J ^ 4 / (38025 / 100) := by ring
    rw [this]
    have hJ4 : 0 ≤ J ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hJ4]
  have := mul_le_mul hs2 hr hrn (by positivity)
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have e : J ^ 2 / (195 / 10) * (2014 / 1000 * J ^ 2) = 2014 / 19500 * J ^ 4 := by ring
  nlinarith

/-- ‖d0‖ ≤ 0.067 J⁸ at N = 4 (as `d0_N3` with ‖ψ̂1 - ψ1‖ ≤ 0.028 J⁸, ‖χ1‖ ≤ 0.103 J⁴, ‖Qb‖ ≤ 0.1033 J⁴) -/
theorem d0_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {pb dp x qb g gm : ℝ} (hpb0 : 0 ≤ pb) (hpb : pb ≤ 10001 / 10000) (hdp0 : 0 ≤ dp)
    (hdp : dp ≤ 28 / 1000 * J ^ 8) (hx0 : 0 ≤ x) (hx : x ≤ 103 / 1000 * J ^ 4) (hqb0 : 0 ≤ qb) (hqb : qb ≤ 1033 / 10000 * J ^ 4)
    (hg : 9999 / 10000 ≤ g) (hgm : 9999 / 10000 ≤ gm) : pb * (dp * pb + x * qb) / (g * gm) + dp ≤ 67 / 1000 * J ^ 8 := by
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hggm : (9999 / 10000) ^ 2 ≤ g * gm := by nlinarith
  have hn1 : dp * pb ≤ 28 / 1000 * J ^ 8 * (10001 / 10000) := mul_le_mul hdp hpb hpb0 (by positivity)
  have hn2 : x * qb ≤ 103 / 1000 * J ^ 4 * (1033 / 10000 * J ^ 4) := mul_le_mul hx hqb hqb0 (by positivity)
  have e8 : 103 / 1000 * J ^ 4 * (1033 / 10000 * J ^ 4) = 103 / 1000 * (1033 / 10000) * J ^ 8 := by ring
  have hin : dp * pb + x * qb ≤ J ^ 8 * (28 / 1000 * (10001 / 10000) + 103 / 1000 * (1033 / 10000)) := by nlinarith
  have hnn : 0 ≤ dp * pb + x * qb := by positivity
  have hnum : pb * (dp * pb + x * qb) ≤ 10001 / 10000 * (J ^ 8 * (28 / 1000 * (10001 / 10000) + 103 / 1000 * (1033 / 10000))) :=
    mul_le_mul hpb hin hnn (by norm_num)
  have hfrac : pb * (dp * pb + x * qb) / (g * gm) ≤
      10001 / 10000 * (J ^ 8 * (28 / 1000 * (10001 / 10000) + 103 / 1000 * (1033 / 10000))) / (9999 / 10000) ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    have hpos : 0 ≤ pb * (dp * pb + x * qb) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hggm hpos, mul_le_mul_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ (9999 / 10000) ^ 2)]
  have e : 10001 / 10000 * (J ^ 8 * (28 / 1000 * (10001 / 10000) + 103 / 1000 * (1033 / 10000))) / (9999 / 10000) ^ 2 =
      J ^ 8 * (10001 / 10000 * (28 / 1000 * (10001 / 10000) + 103 / 1000 * (1033 / 10000)) / (9999 / 10000) ^ 2) := by ring
  rw [e] at hfrac
  have hc : (10001 / 10000 * (28 / 1000 * (10001 / 10000) + 103 / 1000 * (1033 / 10000)) / (9999 / 10000) ^ 2 : ℝ) + 28 / 1000 ≤ 67 / 1000 := by
    norm_num
  nlinarith [mul_le_mul_of_nonneg_left hc hJ8n]

/-- the step of the recursion for d_i at N = 4 (as `dstep_N3`): μ2 ≤ 0.19 J², D ≤ 0.067 J⁸, c ≤ 0.1286 J⁴, ‖ε_L‖ ≤ 0.102 J⁴,
‖ψ̂1 - ψ1‖ ≤ 0.028 J⁸, ‖χ1‖ ≤ 0.103 J⁴, λ1 ≥ 1 -/
theorem dstep_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {m D c eL dp x lam : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 19 / 100 * J ^ 2) (hD0 : 0 ≤ D)
    (hD : D ≤ 67 / 1000 * J ^ 8) (hc0 : 0 ≤ c) (hc : c ≤ 1286 / 10000 * J ^ 4) (heL0 : 0 ≤ eL) (heL : eL ≤ 102 / 1000 * J ^ 4)
    (hdp0 : 0 ≤ dp) (hdp : dp ≤ 28 / 1000 * J ^ 8) (hx0 : 0 ≤ x) (hx : x ≤ 103 / 1000 * J ^ 4) (hlam : 1 ≤ lam) :
    (m * D + c * eL) / lam + dp * eL + x * eL ≤ 67 / 1000 * J ^ 8 := by
  have hJ2 := jsq h0 h1
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by have := jpow h0 h1 4; norm_num at this; linarith
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  have hJ4n : 0 ≤ J ^ 4 := by positivity
  have hJ2n : 0 ≤ J ^ 2 := by positivity
  have hnum0 : 0 ≤ m * D + c * eL := by positivity
  have hd1 : (m * D + c * eL) / lam ≤ m * D + c * eL := div_le_self hnum0 hlam
  have a1 : m * D ≤ 19 / 100 * J ^ 2 * (67 / 1000 * J ^ 8) := mul_le_mul hm hD hD0 (by positivity)
  have a2 : c * eL ≤ 1286 / 10000 * J ^ 4 * (102 / 1000 * J ^ 4) := mul_le_mul hc heL heL0 (by positivity)
  have a3 : dp * eL ≤ 28 / 1000 * J ^ 8 * (102 / 1000 * J ^ 4) := mul_le_mul hdp heL heL0 (by positivity)
  have a4 : x * eL ≤ 103 / 1000 * J ^ 4 * (102 / 1000 * J ^ 4) := mul_le_mul hx heL heL0 (by positivity)
  have e1 : 19 / 100 * J ^ 2 * (67 / 1000 * J ^ 8) = J ^ 8 * (19 / 100 * 67 / 1000 * J ^ 2) := by ring
  have e2 : 1286 / 10000 * J ^ 4 * (102 / 1000 * J ^ 4) = J ^ 8 * (1286 / 10000 * 102 / 1000) := by ring
  have e3 : 28 / 1000 * J ^ 8 * (102 / 1000 * J ^ 4) = J ^ 8 * (28 / 1000 * 102 / 1000 * J ^ 4) := by ring
  have e4 : 103 / 1000 * J ^ 4 * (102 / 1000 * J ^ 4) = J ^ 8 * (103 / 1000 * 102 / 1000) := by ring
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  have hc' : 19 / 100 * 67 / 1000 * J ^ 2 + 1286 / 10000 * 102 / 1000 + 28 / 1000 * 102 / 1000 * J ^ 4 + 103 / 1000 * 102 / 1000 ≤ (67 / 1000 : ℝ) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc' hJ8n]

/-- ‖e_i‖ ≤ 0.028 J⁸ + 0.067 J⁸ ≤ 0.095 J⁸ at N = 4 -/
theorem e_N4 {dp D : ℝ} (hdp : dp ≤ 28 / 1000 * J ^ 8) (hD : D ≤ 67 / 1000 * J ^ 8) : dp + D ≤ 95 / 1000 * J ^ 8 := by
  have hJ8n : 0 ≤ J ^ 8 := by positivity
  nlinarith

/-- |c_e - c_m| ≤ 0.05 J⁷ at N = 4 (as `cecm_N3` with ‖ψ̂1 - ψ1‖ ≤ 0.028 J⁸, ‖R_τ ψ1‖ ≤ 0.4 J, ‖e_i‖ ≤ 0.095 J⁸ and the B2 value
0.0053 J³ of G2Num.WeakW3N4.Q2_paper) -/
theorem cecm_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {dp rP pg rp e kk v1 v2 : ℝ} (hdp0 : 0 ≤ dp) (hdp : dp ≤ 28 / 1000 * J ^ 8)
    (hrP0 : 0 ≤ rP) (hrP : J * rP ≤ 1 + J ^ 2 / 5) (hpg0 : 0 ≤ pg) (hpg : pg ≤ 10001 / 10000) (hrp0 : 0 ≤ rp) (hrp : rp ≤ 4 / 10 * J)
    (he0 : 0 ≤ e) (he : e ≤ 95 / 1000 * J ^ 8) (hkk0 : 0 ≤ kk) (hkk : kk ≤ 53 / 10000 * J ^ 3) (hv10 : 0 ≤ v1)
    (hv1 : v1 ≤ 2015 / 1000 * J ^ 2) (hv20 : 0 ≤ v2) (hv2 : v2 ≤ 2015 / 1000 * J ^ 2) :
    dp * rP * pg + rp * e + kk * v1 * v2 ≤ 5 / 100 * J ^ 7 := by
  have hJ2 := jsq h0 h1
  have hJ7n : 0 ≤ J ^ 7 := by positivity
  have hJn : 0 ≤ J := h0.le
  have t1 : dp * rP ≤ 28 / 1000 * J ^ 7 * (1 + J ^ 2 / 5) := by
    have : dp * (J * rP) ≤ 28 / 1000 * J ^ 8 * (1 + J ^ 2 / 5) := mul_le_mul hdp hrP (by positivity) (by positivity)
    have e : 28 / 1000 * J ^ 8 * (1 + J ^ 2 / 5) = J * (28 / 1000 * J ^ 7 * (1 + J ^ 2 / 5)) := by ring
    rw [e] at this
    have : J * (dp * rP) ≤ J * (28 / 1000 * J ^ 7 * (1 + J ^ 2 / 5)) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have t1' : dp * rP * pg ≤ 28 / 1000 * J ^ 7 * (1 + J ^ 2 / 5) * (10001 / 10000) :=
    mul_le_mul t1 hpg hpg0 (by positivity)
  have t2 : rp * e ≤ 4 / 10 * J * (95 / 1000 * J ^ 8) := mul_le_mul hrp he he0 (by positivity)
  have t3a : kk * v1 ≤ 53 / 10000 * J ^ 3 * (2015 / 1000 * J ^ 2) := mul_le_mul hkk hv1 hv10 (by positivity)
  have t3 : kk * v1 * v2 ≤ 53 / 10000 * J ^ 3 * (2015 / 1000 * J ^ 2) * (2015 / 1000 * J ^ 2) :=
    mul_le_mul t3a hv2 hv20 (by positivity)
  have e1 : 28 / 1000 * J ^ 7 * (1 + J ^ 2 / 5) * (10001 / 10000) = J ^ 7 * (28 / 1000 * (10001 / 10000) * (1 + J ^ 2 / 5)) := by ring
  have e2 : 4 / 10 * J * (95 / 1000 * J ^ 8) = J ^ 7 * (4 / 10 * 95 / 1000 * J ^ 2) := by ring
  have e3 : 53 / 10000 * J ^ 3 * (2015 / 1000 * J ^ 2) * (2015 / 1000 * J ^ 2) = J ^ 7 * (53 / 10000 * (2015 / 1000) ^ 2) := by ring
  rw [e1] at t1'; rw [e2] at t2; rw [e3] at t3
  have hc : 28 / 1000 * (10001 / 10000) * (1 + J ^ 2 / 5) + 4 / 10 * 95 / 1000 * J ^ 2 + 53 / 10000 * (2015 / 1000) ^ 2 ≤ (5 / 100 : ℝ) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ7n]

/-- the horizontal model difference at N = 4: ≤ 0.15 J⁷ (printed result d ≤ 0.17 J⁷, l.2896) -/
theorem mdiff_h_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {rc e ce pg : ℝ} (hrc0 : 0 ≤ rc) (hrc : J * rc ≤ 1 + J ^ 2 / 5) (he0 : 0 ≤ e)
    (he : e ≤ 95 / 1000 * J ^ 8) (hce0 : 0 ≤ ce) (hce : ce ≤ 5 / 100 * J ^ 7) (hpg0 : 0 ≤ pg) (hpg : pg ≤ 10001 / 10000) :
    rc * e + ce * pg ≤ 15 / 100 * J ^ 7 := by
  have hJ2 := jsq h0 h1
  have hJ7n : 0 ≤ J ^ 7 := by positivity
  have t1 : rc * e ≤ (1 + J ^ 2 / 5) * (95 / 1000 * J ^ 7) := by
    have : (J * rc) * e ≤ (1 + J ^ 2 / 5) * (95 / 1000 * J ^ 8) := mul_le_mul hrc he he0 (by positivity)
    have e' : (1 + J ^ 2 / 5) * (95 / 1000 * J ^ 8) = J * ((1 + J ^ 2 / 5) * (95 / 1000 * J ^ 7)) := by ring
    rw [e'] at this
    have : J * (rc * e) ≤ J * ((1 + J ^ 2 / 5) * (95 / 1000 * J ^ 7)) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have t2 : ce * pg ≤ 5 / 100 * J ^ 7 * (10001 / 10000) := mul_le_mul hce hpg hpg0 (by positivity)
  have hc : (1 + J ^ 2 / 5) * (95 / 1000) + 5 / 100 * (10001 / 10000) ≤ (15 / 100 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ7n]

/-- ‖QT_X P‖ ≤ 0.037 J³ at N = 4 (κ2 ≤ (J⁴/384)(1 + 0.24 J²), κ0 ≤ 1 + 0.3751 J², ‖XW1‖² = 3/16, ρ2 ≤ 2.014 J²,
κ1 ≤ (J²/16)(1 + 0.3 J²), e^{2J} ≤ 1.0203) -/
theorem QTXP_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {k2 k0 r k1 ex : ℝ} (hk2n : 0 ≤ k2) (hk2 : k2 ≤ J ^ 4 / 384 * (1 + 24 / 100 * J ^ 2))
    (hk0n : 0 ≤ k0) (hk0 : k0 ≤ 1 + 3751 / 10000 * J ^ 2) (hrn : 0 ≤ r) (hr : r ≤ 2014 / 1000 * J ^ 2) (hk1n : 0 ≤ k1)
    (hk1 : k1 ≤ J ^ 2 / 16 * (1 + 3 / 10 * J ^ 2)) (hexn : 0 ≤ ex) (hex : ex ≤ 10203 / 10000) :
    Real.sqrt k2 * (Real.sqrt k0 * (J * Real.sqrt (3 / 16) + r) + Real.sqrt k1 * ex) ≤ 37 / 1000 * J ^ 3 := by
  have hJ2 := jsq h0 h1
  have hs2 : Real.sqrt k2 ≤ J ^ 2 / (195 / 10) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J ^ 2 / (195 / 10)) ^ 2 = J ^ 4 / (38025 / 100) := by ring
    rw [this]
    have hJ4 : 0 ≤ J ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hJ4]
  have hs0 : Real.sqrt k0 ≤ 1 + 19 / 100 * J ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [pow_nonneg (sq_nonneg J) 2]
  have hs1 : Real.sqrt k1 ≤ J / 4 * (1 + 15 / 100 * J ^ 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (J / 4 * (1 + 15 / 100 * J ^ 2)) ^ 2 = J ^ 2 / 16 * (1 + 3 / 10 * J ^ 2 + 225 / 10000 * J ^ 4) := by ring
    rw [this]; nlinarith [pow_nonneg (sq_nonneg J) 2]
  have hsx : Real.sqrt (3 / 16) ≤ 4331 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hin1 : J * Real.sqrt (3 / 16) + r ≤ J * (4331 / 10000) + 2014 / 1000 * J ^ 2 := by nlinarith
  have hin1n : 0 ≤ J * Real.sqrt (3 / 16) + r := by positivity
  have hA : Real.sqrt k0 * (J * Real.sqrt (3 / 16) + r) ≤ (1 + 19 / 100 * J ^ 2) * (J * (4331 / 10000) + 2014 / 1000 * J ^ 2) :=
    mul_le_mul hs0 hin1 hin1n (by positivity)
  have hB : Real.sqrt k1 * ex ≤ J / 4 * (1 + 15 / 100 * J ^ 2) * (10203 / 10000) := mul_le_mul hs1 hex hexn (by positivity)
  have hsum : Real.sqrt k0 * (J * Real.sqrt (3 / 16) + r) + Real.sqrt k1 * ex ≤
      J * ((1 + 19 / 100 * J ^ 2) * (4331 / 10000 + 2014 / 1000 * J) + (1 + 15 / 100 * J ^ 2) * (10203 / 40000)) := by nlinarith
  have hsn : 0 ≤ Real.sqrt k0 * (J * Real.sqrt (3 / 16) + r) + Real.sqrt k1 * ex := by positivity
  have hprod := mul_le_mul hs2 hsum hsn (by positivity)
  have hc : (1 + 19 / 100 * J ^ 2) * (4331 / 10000 + 2014 / 1000 * J) + (1 + 15 / 100 * J ^ 2) * (10203 / 40000) ≤ (37 / 1000 : ℝ) * (195 / 10) := by
    nlinarith
  have e : J ^ 2 / (195 / 10) * (J * ((1 + 19 / 100 * J ^ 2) * (4331 / 10000 + 2014 / 1000 * J) + (1 + 15 / 100 * J ^ 2) * (10203 / 40000))) =
      J ^ 3 / (195 / 10) * ((1 + 19 / 100 * J ^ 2) * (4331 / 10000 + 2014 / 1000 * J) + (1 + 15 / 100 * J ^ 2) * (10203 / 40000)) := by ring
  rw [e] at hprod
  have hJ3n : 0 ≤ J ^ 3 / (195 / 10) := by positivity
  have : J ^ 3 / (195 / 10) * ((1 + 19 / 100 * J ^ 2) * (4331 / 10000 + 2014 / 1000 * J) + (1 + 15 / 100 * J ^ 2) * (10203 / 40000)) ≤
      J ^ 3 / (195 / 10) * ((37 / 1000 : ℝ) * (195 / 10)) := mul_le_mul_of_nonneg_left hc hJ3n
  have e2 : J ^ 3 / (195 / 10) * ((37 / 1000 : ℝ) * (195 / 10)) = 37 / 1000 * J ^ 3 := by ring
  linarith

/-- ‖PP_cl P - (1 - ψ1 ψ1ᵀ)‖ ≤ 0.54 J⁴ at N = 4 (‖χ1‖ ≤ 0.103 J⁴, ‖χ_k‖ ≤ 0.415 J², ‖ψ̂1 - ψ1‖ ≤ 0.028 J⁸) -/
theorem PPcl_N4 (h0 : 0 < J) (h1 : J ≤ 1 / 100) {x1 x2 x3 x4 dp : ℝ} (hx10 : 0 ≤ x1) (hx1 : x1 ≤ 103 / 1000 * J ^ 4) (hx20 : 0 ≤ x2)
    (hx2 : x2 ≤ 415 / 1000 * J ^ 2) (hx30 : 0 ≤ x3) (hx3 : x3 ≤ 415 / 1000 * J ^ 2) (hx40 : 0 ≤ x4) (hx4 : x4 ≤ 415 / 1000 * J ^ 2)
    (hdp : dp ≤ 28 / 1000 * J ^ 8) : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + 2 * dp ≤ 54 / 100 * J ^ 4 := by
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by have := jpow h0 h1 4; norm_num at this; linarith
  have hJ4n : 0 ≤ J ^ 4 := by positivity
  have a1 : x1 ^ 2 ≤ (103 / 1000) ^ 2 * J ^ 8 := by have := mul_le_mul hx1 hx1 hx10 (by positivity); nlinarith
  have a2 : x2 ^ 2 ≤ (415 / 1000) ^ 2 * J ^ 4 := by have := mul_le_mul hx2 hx2 hx20 (by positivity); nlinarith
  have a3 : x3 ^ 2 ≤ (415 / 1000) ^ 2 * J ^ 4 := by have := mul_le_mul hx3 hx3 hx30 (by positivity); nlinarith
  have a4 : x4 ^ 2 ≤ (415 / 1000) ^ 2 * J ^ 4 := by have := mul_le_mul hx4 hx4 hx40 (by positivity); nlinarith
  have e8 : J ^ 8 = J ^ 4 * J ^ 4 := by ring
  rw [e8] at a1 hdp
  have hc : (103 / 1000) ^ 2 * J ^ 4 + 3 * (415 / 1000) ^ 2 + 2 * (28 / 1000) * J ^ 4 ≤ (54 / 100 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ4n]

/-- cross terms at N = 4: 0.45 J³ · 0.587 J² · 0.181 J ≤ 0.0479 J⁶ (printed: 0.047 J⁶; see the header) -/
theorem cross_N4 (h0 : 0 < J) {q c p : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3) (hc0 : 0 ≤ c) (hc : c ≤ 587 / 1000 * J ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ 181 / 1000 * J) : q * c * p ≤ 479 / 10000 * J ^ 6 := by
  have t1 : q * c ≤ 45 / 100 * J ^ 3 * (587 / 1000 * J ^ 2) := mul_le_mul hq hc hc0 (by positivity)
  have t2 : q * c * p ≤ 45 / 100 * J ^ 3 * (587 / 1000 * J ^ 2) * (181 / 1000 * J) := mul_le_mul t1 hp hp0 (by positivity)
  have hJ6n : 0 ≤ J ^ 6 := by positivity
  have e : 45 / 100 * J ^ 3 * (587 / 1000 * J ^ 2) * (181 / 1000 * J) = 45 * 587 * 181 / 100000000 * J ^ 6 := by ring
  nlinarith

/-- the N = 4 F(0) budget of §A.6 (tex l.2914-2918) with the cross terms of `cross_N4` (0.0479 J⁶): 0.54 J⁴ (0.181 J)² + 2 · 0.0479 J⁶
+ 0.21 J⁶ + 0.0023 J⁶ + 0.4 J⁸ ≤ 0.33 J⁶ (the printed budget, with 0.047, is G2Num.WeakA4N4.pair_F0) -/
theorem F0_budget_N4_alt (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    54 / 100 * J ^ 4 * (181 / 1000 * J) ^ 2 + 2 * (479 / 10000 * J ^ 6) + 21 / 100 * J ^ 6 + 23 / 10000 * J ^ 6 + 4 / 10 * J ^ 8 ≤ 33 / 100 * J ^ 6 := by
  have hJ2 := jsq h0 h1
  have hJ6n : 0 ≤ J ^ 6 := by positivity
  have e : 54 / 100 * J ^ 4 * (181 / 1000 * J) ^ 2 + 2 * (479 / 10000 * J ^ 6) + 21 / 100 * J ^ 6 + 23 / 10000 * J ^ 6 + 4 / 10 * J ^ 8 =
      J ^ 6 * (54 / 100 * (181 / 1000) ^ 2 + 2 * (479 / 10000) + 21 / 100 + 23 / 10000 + 4 / 10 * J ^ 2) := by ring
  rw [e]
  have hc : 54 / 100 * (181 / 1000) ^ 2 + 2 * (479 / 10000) + 21 / 100 + 23 / 10000 + 4 / 10 * J ^ 2 ≤ (33 / 100 : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hJ6n]

end G2Num.WeakF0Chain
