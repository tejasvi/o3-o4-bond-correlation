/-
G2Num.WeakA2PaperN3 (generated 3): the paper-facing statements of Appendix A, §A.2 at N = 3
(tex l.2756-2776; at N = 3 the table of §A.6, tex l.2893-2905), each proved from a box of G2Num.WeakA2N3 by one key identity.
kappa0 = k0³, kappa1 = k1² k0 and kappa2 = k1² k2 (the paper's definitions, l.2768); rho = m2/k1 - k1/k0 is r1 - r0 by
k0' = k1 and k1' = m2 (termwise differentiation; glue, not proved here); rho2 = e^{2J} - 1 - 2J. The operator-norm inequalities
tau_inf <= e^{2J} kappa2, c0 <= rho2 sqrt(kappa0 kappa2), c1 <= (2J + rho2) sqrt(kappa1 kappa2) are the glue of S4(d); here
their right-hand sides are bounded.
-/
import G2Num.WeakA2N3

namespace G2Num.WeakA2PaperN3

open G2Num G2Num.WeakN3 G2Num.WeakA2N3

variable {J : ℝ}

theorem hK0 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : K0r 3 J = (1 / 6 : ℝ) + J ^ 2 * ser 3 2 4 (J ^ 2) := by
  have hs : ser 3 1 2 (J ^ 2) = ((cf 3 1 2 0 : ℚ) : ℝ) + J ^ 2 * ser 3 2 4 (J ^ 2) :=
    ser_shift (by norm_num) 1 2 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 3 1 2 0 : ℚ) = ((1 : ℚ) / 6) := by decide +kernel
  unfold K0r; rw [hs, hc]; push_cast; ring

theorem hK1rr (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : K1rr 3 J = (1 / 30 : ℝ) + J ^ 2 * ser 3 3 5 (J ^ 2) := by
  have hs : ser 3 2 3 (J ^ 2) = ((cf 3 2 3 0 : ℚ) : ℝ) + J ^ 2 * ser 3 3 5 (J ^ 2) :=
    ser_shift (by norm_num) 2 3 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 3 2 3 0 : ℚ) = ((1 : ℚ) / 30) := by decide +kernel
  unfold K1rr; rw [hs, hc]; push_cast; ring

theorem hK1 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : K1r 3 J = (1 / 3 : ℝ) + J ^ 2 * ((1 / 30 : ℝ) + J ^ 2 * ser 3 3 5 (J ^ 2)) := by
  rw [K1r_rem (by norm_num) (jsq_le_one h0 h1), hK1rr h0 h1]; push_cast; ring

theorem hM2 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : M2r 3 J = (1 / 10 : ℝ) + J ^ 2 * ser 3 3 4 (J ^ 2) := by
  have hs : ser 3 2 2 (J ^ 2) = ((cf 3 2 2 0 : ℚ) : ℝ) + J ^ 2 * ser 3 3 4 (J ^ 2) :=
    ser_shift (by norm_num) 2 2 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 3 2 2 0 : ℚ) = ((1 : ℚ) / 10) := by decide +kernel
  unfold M2r; rw [hs, hc]; push_cast; ring

theorem hM3 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : M3r 3 J = (1 / 5 : ℝ) + J ^ 2 * ser 3 3 3 (J ^ 2) := by
  have hs : ser 3 2 1 (J ^ 2) = ((cf 3 2 1 0 : ℚ) : ℝ) + J ^ 2 * ser 3 3 3 (J ^ 2) :=
    ser_shift (by norm_num) 2 1 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 3 2 1 0 : ℚ) = ((1 : ℚ) / 5) := by decide +kernel
  unfold M3r; rw [hs, hc]; push_cast; ring

theorem hk2 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : k2 3 J = J ^ 2 * ((3 * M2r 3 J - K0r 3 J) / 2) := by
  rw [k2_rem (by norm_num) (jsq_le_one h0 h1)]; push_cast; ring

theorem hexp (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : Real.exp (2 * J) = 1 + 2 * J + 4 * J ^ 2 * eser 2 (2 * J) := by
  rw [exp_rem2 (x := 2 * J) (by linarith) (by linarith)]; ring

theorem rem_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    0 ≤ ser 3 2 4 (J ^ 2) ∧ 0 ≤ ser 3 3 5 (J ^ 2) ∧ 0 ≤ ser 3 3 4 (J ^ 2) ∧ 0 ≤ ser 3 3 3 (J ^ 2) ∧ 0 ≤ eser 2 (2 * J) ∧
      0 ≤ K0r 3 J ∧ 0 ≤ K1r 3 J ∧ 0 ≤ K1rr 3 J ∧ 0 ≤ M2r 3 J := by
  refine ⟨le_trans (by norm_num) (K0rr_encl h0 h1).1, le_trans (by norm_num) (K1rrr_encl h0 h1).1,
    le_trans (by norm_num) (M2rr_encl h0 h1).1, le_trans (by norm_num) (M3rr_encl h0 h1).1,
    le_trans (by norm_num) (E2_encl h0 h1).1, le_trans (by norm_num) (K0r_encl h0 h1).1,
    le_trans (by norm_num) (K1r_encl h0 h1).1, le_trans (by norm_num) (K1rr_encl h0 h1).1,
    le_trans (by norm_num) (M2r_encl h0 h1).1⟩

/-- §A.2 (tex l.2770; N = 3: the table of §A.6): J⁴/135 ≤ kappa2 = k1² k2 ≤ (J⁴/135)(1 + 3 / 10 J²) -/
theorem kappa2_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    J ^ 4 / 135 ≤ k1 3 J ^ 2 * k2 3 J ∧ k1 3 J ^ 2 * k2 3 J ≤ J ^ 4 / 135 * (1 + 3 / 10 * J ^ 2) := by
  obtain ⟨hl, hb⟩ := box_kappa2_R1 h0 h1
  have key : 135 * (k1 3 J ^ 2 * k2 3 J) - J ^ 4 = J ^ 6 * e_kappa2_R1.eval (ρ12 J) := by
    rw [k1_eq, hk2 h0 h1, hK1 h0 h1, hM2 h0 h1, hK0 h0 h1]
    simp only [e_kappa2_R1]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ6 : 0 ≤ J ^ 6 := by positivity
  have hl' : 0 ≤ e_kappa2_R1.eval (ρ12 J) := le_trans (by norm_num) hl
  have hb' : e_kappa2_R1.eval (ρ12 J) ≤ 3 / 10 := le_trans hb (by norm_num)
  constructor
  · nlinarith [mul_nonneg hJ6 hl']
  · nlinarith [mul_le_mul_of_nonneg_left hb' hJ6]

/-- §A.2 (tex l.2772; N = 3: §A.6): the bound of tau_inf, e^{2J} kappa2 ≤ J⁴/132 -/
theorem tau_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : Real.exp (2 * J) * (k1 3 J ^ 2 * k2 3 J) ≤ J ^ 4 / 132 := by
  obtain ⟨-, hb⟩ := box_tau h0 h1
  have key : Real.exp (2 * J) * (k1 3 J ^ 2 * k2 3 J) = J ^ 4 * e_tau.eval (ρ12 J) := by
    rw [hexp h0 h1, k1_eq, hk2 h0 h1]; simp only [e_tau]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hb' : e_tau.eval (ρ12 J) ≤ 1 / 132 := le_trans hb (by norm_num)
  rw [key]; nlinarith [mul_le_mul_of_nonneg_left hb' hJ4]

theorem kappa2_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 0 ≤ k1 3 J ^ 2 * k2 3 J := by
  have h := (kappa2_bounds h0 h1).1
  have : 0 ≤ J ^ 4 / 135 := by positivity
  linarith

theorem kappa0_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 0 ≤ k0 3 J ^ 3 := by
  obtain ⟨-, -, -, -, -, hK, -, -, -⟩ := rem_nonneg h0 h1
  rw [k0_rem (by norm_num) (jsq_le_one h0 h1)]; positivity

theorem kappa1_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 0 ≤ k1 3 J ^ 2 * k0 3 J := by
  obtain ⟨-, -, -, -, -, hK, -, -, -⟩ := rem_nonneg h0 h1
  rw [k0_rem (by norm_num) (jsq_le_one h0 h1)]; positivity

/-- §A.2 (tex l.2773; N = 3: §A.6): the bound of c0, (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J)) ≤ 34659/200000 J⁴ -/
theorem c0_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J)) ≤ (34659 / 200000 : ℝ) * J ^ 4 := by
  obtain ⟨-, hb⟩ := box_c0sq h0 h1
  obtain ⟨-, -, -, -, hE, -, -, -, -⟩ := rem_nonneg h0 h1
  have hX : 0 ≤ k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J) := mul_nonneg (kappa0_nonneg h0 h1) (kappa2_nonneg h0 h1)
  have hP : 0 ≤ (Real.exp (2 * J) - 1 - 2 * J) := by
    rw [hexp h0 h1]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg J)) hE
    linarith
  have key : ((Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J))) ^ 2 = J ^ 8 * e_c0sq.eval (ρ12 J) := by
    rw [mul_pow, Real.sq_sqrt hX, hexp h0 h1, k1_eq, hk2 h0 h1, k0_rem (by norm_num) (jsq_le_one h0 h1)]
    simp only [e_c0sq]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ8 : 0 ≤ J ^ 8 := by positivity
  have hb' : e_c0sq.eval (ρ12 J) ≤ (34659 / 200000 : ℝ) ^ 2 := le_trans hb (by norm_num)
  have hsq : ((Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J))) ^ 2 ≤ ((34659 / 200000 : ℝ) * J ^ 4) ^ 2 := by
    rw [key]; nlinarith [mul_le_mul_of_nonneg_left hb' hJ8]
  have hL : 0 ≤ (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J)) := mul_nonneg hP (Real.sqrt_nonneg _)
  have hR : 0 ≤ (34659 / 200000 : ℝ) * J ^ 4 := by positivity
  exact (pow_le_pow_iff_left₀ hL hR (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- §A.2 (tex l.2773; N = 3: §A.6): the bound of c1, (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J)) ≤ 28983/500000 J⁴ -/
theorem c1_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J)) ≤ (28983 / 500000 : ℝ) * J ^ 4 := by
  obtain ⟨-, hb⟩ := box_c1sq h0 h1
  obtain ⟨-, -, -, -, hE, -, -, -, -⟩ := rem_nonneg h0 h1
  have hX : 0 ≤ (k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J) := mul_nonneg (kappa1_nonneg h0 h1) (kappa2_nonneg h0 h1)
  have hP : 0 ≤ (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) := by
    rw [hexp h0 h1]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg J)) hE
    linarith
  have key : ((2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J))) ^ 2 = J ^ 8 * e_c1sq.eval (ρ12 J) := by
    rw [mul_pow, Real.sq_sqrt hX, hexp h0 h1, k1_eq, hk2 h0 h1, k0_rem (by norm_num) (jsq_le_one h0 h1)]
    simp only [e_c1sq]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ8 : 0 ≤ J ^ 8 := by positivity
  have hb' : e_c1sq.eval (ρ12 J) ≤ (28983 / 500000 : ℝ) ^ 2 := le_trans hb (by norm_num)
  have hsq : ((2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J))) ^ 2 ≤ ((28983 / 500000 : ℝ) * J ^ 4) ^ 2 := by
    rw [key]; nlinarith [mul_le_mul_of_nonneg_left hb' hJ8]
  have hL : 0 ≤ (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J)) := mul_nonneg hP (Real.sqrt_nonneg _)
  have hR : 0 ≤ (28983 / 500000 : ℝ) * J ^ 4 := by positivity
  exact (pow_le_pow_iff_left₀ hL hR (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- §A.2 (tex l.2774; N = 3: §A.6): c ≤ c0 + c1 ≤ 2313/10000 J⁴ -/
theorem c_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 3 J ^ 3 * (k1 3 J ^ 2 * k2 3 J)) +
      (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 3 J ^ 2 * k0 3 J) * (k1 3 J ^ 2 * k2 3 J)) ≤ (2313 / 10000 : ℝ) * J ^ 4 := by
  have a := c0_bound h0 h1
  have b := c1_bound h0 h1
  nlinarith [pow_nonneg h0 4]

end G2Num.WeakA2PaperN3
