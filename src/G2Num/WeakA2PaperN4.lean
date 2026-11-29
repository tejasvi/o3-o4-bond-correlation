/-
G2Num.WeakA2PaperN4 (generated 4): the paper-facing statements of Appendix A, §A.2 at N = 4
(tex l.2756-2776; at N = 3 the table of §A.6, tex l.2893-2905), each proved from a box of G2Num.WeakA2N4 by one key identity.
kappa0 = k0³, kappa1 = k1² k0 and kappa2 = k1² k2 (the paper's definitions, l.2768); rho = m2/k1 - k1/k0 is r1 - r0 by
k0' = k1 and k1' = m2 (termwise differentiation; glue, not proved here); rho2 = e^{2J} - 1 - 2J. The operator-norm inequalities
tau_inf <= e^{2J} kappa2, c0 <= rho2 sqrt(kappa0 kappa2), c1 <= (2J + rho2) sqrt(kappa1 kappa2) are the glue of S4(d); here
their right-hand sides are bounded.
-/
import G2Num.WeakA2N4

namespace G2Num.WeakA2PaperN4

open G2Num G2Num.WeakN4 G2Num.WeakA2N4

variable {J : ℝ}

theorem hK0 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : K0r 4 J = (1 / 8 : ℝ) + J ^ 2 * ser 4 2 4 (J ^ 2) := by
  have hs : ser 4 1 2 (J ^ 2) = ((cf 4 1 2 0 : ℚ) : ℝ) + J ^ 2 * ser 4 2 4 (J ^ 2) :=
    ser_shift (by norm_num) 1 2 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 4 1 2 0 : ℚ) = ((1 : ℚ) / 8) := by decide +kernel
  unfold K0r; rw [hs, hc]; push_cast; ring

theorem hK1rr (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : K1rr 4 J = (1 / 48 : ℝ) + J ^ 2 * ser 4 3 5 (J ^ 2) := by
  have hs : ser 4 2 3 (J ^ 2) = ((cf 4 2 3 0 : ℚ) : ℝ) + J ^ 2 * ser 4 3 5 (J ^ 2) :=
    ser_shift (by norm_num) 2 3 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 4 2 3 0 : ℚ) = ((1 : ℚ) / 48) := by decide +kernel
  unfold K1rr; rw [hs, hc]; push_cast; ring

theorem hK1 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : K1r 4 J = (1 / 4 : ℝ) + J ^ 2 * ((1 / 48 : ℝ) + J ^ 2 * ser 4 3 5 (J ^ 2)) := by
  rw [K1r_rem (by norm_num) (jsq_le_one h0 h1), hK1rr h0 h1]; push_cast; ring

theorem hM2 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : M2r 4 J = (1 / 16 : ℝ) + J ^ 2 * ser 4 3 4 (J ^ 2) := by
  have hs : ser 4 2 2 (J ^ 2) = ((cf 4 2 2 0 : ℚ) : ℝ) + J ^ 2 * ser 4 3 4 (J ^ 2) :=
    ser_shift (by norm_num) 2 2 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 4 2 2 0 : ℚ) = ((1 : ℚ) / 16) := by decide +kernel
  unfold M2r; rw [hs, hc]; push_cast; ring

theorem hM3 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : M3r 4 J = (1 / 8 : ℝ) + J ^ 2 * ser 4 3 3 (J ^ 2) := by
  have hs : ser 4 2 1 (J ^ 2) = ((cf 4 2 1 0 : ℚ) : ℝ) + J ^ 2 * ser 4 3 3 (J ^ 2) :=
    ser_shift (by norm_num) 2 1 (sq_nonneg J) (jsq_le_one h0 h1)
  have hc : (cf 4 2 1 0 : ℚ) = ((1 : ℚ) / 8) := by decide +kernel
  unfold M3r; rw [hs, hc]; push_cast; ring

theorem hk2 (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : k2 4 J = J ^ 2 * ((4 * M2r 4 J - K0r 4 J) / 3) := by
  rw [k2_rem (by norm_num) (jsq_le_one h0 h1)]; push_cast; ring

theorem hexp (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : Real.exp (2 * J) = 1 + 2 * J + 4 * J ^ 2 * eser 2 (2 * J) := by
  rw [exp_rem2 (x := 2 * J) (by linarith) (by linarith)]; ring

theorem rem_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    0 ≤ ser 4 2 4 (J ^ 2) ∧ 0 ≤ ser 4 3 5 (J ^ 2) ∧ 0 ≤ ser 4 3 4 (J ^ 2) ∧ 0 ≤ ser 4 3 3 (J ^ 2) ∧ 0 ≤ eser 2 (2 * J) ∧
      0 ≤ K0r 4 J ∧ 0 ≤ K1r 4 J ∧ 0 ≤ K1rr 4 J ∧ 0 ≤ M2r 4 J := by
  refine ⟨le_trans (by norm_num) (K0rr_encl h0 h1).1, le_trans (by norm_num) (K1rrr_encl h0 h1).1,
    le_trans (by norm_num) (M2rr_encl h0 h1).1, le_trans (by norm_num) (M3rr_encl h0 h1).1,
    le_trans (by norm_num) (E2_encl h0 h1).1, le_trans (by norm_num) (K0r_encl h0 h1).1,
    le_trans (by norm_num) (K1r_encl h0 h1).1, le_trans (by norm_num) (K1rr_encl h0 h1).1,
    le_trans (by norm_num) (M2r_encl h0 h1).1⟩

/-- §A.2 (tex l.2763): 1 + J²/8 ≤ k0 ≤ 1 + J²/8 + J⁴/190 -/
theorem k0_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 1 + J ^ 2 / 8 ≤ k0 4 J ∧ k0 4 J ≤ 1 + J ^ 2 / 8 + J ^ 4 / 190 := by
  obtain ⟨hl, -, -, -, -, -, -, -, -⟩ := rem_nonneg h0 h1
  have hu : ser 4 2 4 (J ^ 2) ≤ 1 / 190 := le_trans (K0rr_encl h0 h1).2 (by norm_num)
  have hk : k0 4 J = 1 + J ^ 2 / 8 + J ^ 4 * ser 4 2 4 (J ^ 2) := by
    rw [k0_rem (by norm_num) (jsq_le_one h0 h1), hK0 h0 h1]; ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  rw [hk]
  constructor
  · nlinarith [mul_nonneg hJ4 hl]
  · nlinarith [mul_le_mul_of_nonneg_left hu hJ4]

/-- §A.2 (tex l.2763): J/4 ≤ k1 ≤ J/4 + J³/47 -/
theorem k1_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : J / 4 ≤ k1 4 J ∧ k1 4 J ≤ J / 4 + J ^ 3 / 47 := by
  obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := rem_nonneg h0 h1
  have hu : K1rr 4 J ≤ 1 / 47 := le_trans (K1rr_encl h0 h1).2 (by norm_num)
  have hk : k1 4 J = J / 4 + J ^ 3 * K1rr 4 J := by
    rw [k1_eq, K1r_rem (by norm_num) (jsq_le_one h0 h1)]; push_cast; ring
  have hJ3 : 0 ≤ J ^ 3 := by positivity
  rw [hk]
  constructor
  · nlinarith [mul_nonneg hJ3 hl]
  · nlinarith [mul_le_mul_of_nonneg_left hu hJ3]

/-- §A.2 (tex l.2763): 1/4 ≤ m2 ≤ 1/4 + J²/15.9 -/
theorem m2_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 1 / 4 ≤ m2 4 J ∧ m2 4 J ≤ 1 / 4 + J ^ 2 * (10 / 159) := by
  obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := rem_nonneg h0 h1
  have hu : M2r 4 J ≤ 10 / 159 := le_trans (M2r_encl h0 h1).2 (by norm_num)
  have hk : m2 4 J = 1 / 4 + J ^ 2 * M2r 4 J := by
    rw [m2_rem (by norm_num) (jsq_le_one h0 h1)]; push_cast; ring
  have hJ2 : 0 ≤ J ^ 2 := by positivity
  rw [hk]
  constructor
  · nlinarith [mul_nonneg hJ2 hl]
  · nlinarith [mul_le_mul_of_nonneg_left hu hJ2]

/-- §A.2 (tex l.2764): J/8 ≤ m3 ≤ J/8 + J³/76 -/
theorem m3_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : J / 8 ≤ m3 4 J ∧ m3 4 J ≤ J / 8 + J ^ 3 / 76 := by
  obtain ⟨-, -, -, hl, -, -, -, -, -⟩ := rem_nonneg h0 h1
  have hu : ser 4 3 3 (J ^ 2) ≤ 1 / 76 := le_trans (M3rr_encl h0 h1).2 (by norm_num)
  have hk : m3 4 J = J / 8 + J ^ 3 * ser 4 3 3 (J ^ 2) := by
    rw [m3_eq, hM3 h0 h1]; ring
  have hJ3 : 0 ≤ J ^ 3 := by positivity
  rw [hk]
  constructor
  · nlinarith [mul_nonneg hJ3 hl]
  · nlinarith [mul_le_mul_of_nonneg_left hu hJ3]

/-- §A.2 (tex l.2764): k2 ≤ (J²/24)(1 + J²/15.9) -/
theorem k2_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : k2 4 J ≤ J ^ 2 / 24 * (1 + J ^ 2 * (10 / 159)) := by
  obtain ⟨-, hb⟩ := box_k2_R h0 h1
  have key : k2 4 J - J ^ 2 / 24 = J ^ 4 * e_k2_R.eval (ρ12 J) := by
    rw [hk2 h0 h1, hM2 h0 h1, hK0 h0 h1]; simp only [e_k2_R]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hb' : e_k2_R.eval (ρ12 J) ≤ 10 / 3816 := le_trans hb (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hb' hJ4]

/-- §A.2 (tex l.2767): e^{2J} ≤ 1.0203 and rho2 = e^{2J} - 1 - 2J ≤ 2.014 J² -/
theorem exp_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    Real.exp (2 * J) ≤ 10203 / 10000 ∧ Real.exp (2 * J) - 1 - 2 * J ≤ 2014 / 1000 * J ^ 2 := by
  obtain ⟨-, -, -, -, hE, -, -, -, -⟩ := rem_nonneg h0 h1
  have hu : eser 2 (2 * J) ≤ 5035 / 10000 := le_trans (E2_encl h0 h1).2 (by norm_num)
  rw [hexp h0 h1]
  have hJ2 : 0 ≤ J ^ 2 := by positivity
  have hJ2u : J ^ 2 ≤ 1 / 10000 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu hJ2, mul_le_mul_of_nonneg_right hJ2u hE]
  · nlinarith [mul_le_mul_of_nonneg_left hu hJ2]

/-- §A.2 (tex l.2770): kappa0 = k0³ ≤ 1 + 0.3751 J² -/
theorem kappa0_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : k0 4 J ^ 3 ≤ 1 + 3751 / 10000 * J ^ 2 := by
  obtain ⟨-, hb⟩ := box_kappa0 h0 h1
  have key : k0 4 J ^ 3 - 1 = J ^ 2 * e_kappa0.eval (ρ12 J) := by
    rw [k0_rem (by norm_num) (jsq_le_one h0 h1)]; simp only [e_kappa0]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ2 : 0 ≤ J ^ 2 := by positivity
  have hb' : e_kappa0.eval (ρ12 J) ≤ 3751 / 10000 := le_trans hb (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hb' hJ2]

/-- §A.2 (tex l.2770): J²/16 ≤ kappa1 = k1² k0 ≤ (J²/16)(1 + 0.3 J²) -/
theorem kappa1_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    J ^ 2 / 16 ≤ k1 4 J ^ 2 * k0 4 J ∧ k1 4 J ^ 2 * k0 4 J ≤ J ^ 2 / 16 * (1 + 3 / 10 * J ^ 2) := by
  obtain ⟨hl, hb⟩ := box_kappa1_R1 h0 h1
  have key : 16 * (k1 4 J ^ 2 * k0 4 J) - J ^ 2 = J ^ 4 * e_kappa1_R1.eval (ρ12 J) := by
    rw [k1_eq, k0_rem (by norm_num) (jsq_le_one h0 h1), hK1 h0 h1, hK0 h0 h1]
    simp only [e_kappa1_R1]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hl' : 0 ≤ e_kappa1_R1.eval (ρ12 J) := le_trans (by norm_num) hl
  have hb' : e_kappa1_R1.eval (ρ12 J) ≤ 3 / 10 := le_trans hb (by norm_num)
  constructor
  · nlinarith [mul_nonneg hJ4 hl']
  · nlinarith [mul_le_mul_of_nonneg_left hb' hJ4]

/-- §A.2 (tex l.2770; N = 3: the table of §A.6): J⁴/384 ≤ kappa2 = k1² k2 ≤ (J⁴/384)(1 + 24 / 100 J²) -/
theorem kappa2_bounds (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    J ^ 4 / 384 ≤ k1 4 J ^ 2 * k2 4 J ∧ k1 4 J ^ 2 * k2 4 J ≤ J ^ 4 / 384 * (1 + 24 / 100 * J ^ 2) := by
  obtain ⟨hl, hb⟩ := box_kappa2_R1 h0 h1
  have key : 384 * (k1 4 J ^ 2 * k2 4 J) - J ^ 4 = J ^ 6 * e_kappa2_R1.eval (ρ12 J) := by
    rw [k1_eq, hk2 h0 h1, hK1 h0 h1, hM2 h0 h1, hK0 h0 h1]
    simp only [e_kappa2_R1]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ6 : 0 ≤ J ^ 6 := by positivity
  have hl' : 0 ≤ e_kappa2_R1.eval (ρ12 J) := le_trans (by norm_num) hl
  have hb' : e_kappa2_R1.eval (ρ12 J) ≤ 24 / 100 := le_trans hb (by norm_num)
  constructor
  · nlinarith [mul_nonneg hJ6 hl']
  · nlinarith [mul_le_mul_of_nonneg_left hb' hJ6]

/-- §A.2 (tex l.2772; N = 3: §A.6): the bound of tau_inf, e^{2J} kappa2 ≤ J⁴/376 -/
theorem tau_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : Real.exp (2 * J) * (k1 4 J ^ 2 * k2 4 J) ≤ J ^ 4 / 376 := by
  obtain ⟨-, hb⟩ := box_tau h0 h1
  have key : Real.exp (2 * J) * (k1 4 J ^ 2 * k2 4 J) = J ^ 4 * e_tau.eval (ρ12 J) := by
    rw [hexp h0 h1, k1_eq, hk2 h0 h1]; simp only [e_tau]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hb' : e_tau.eval (ρ12 J) ≤ 1 / 376 := le_trans hb (by norm_num)
  rw [key]; nlinarith [mul_le_mul_of_nonneg_left hb' hJ4]

theorem kappa2_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 0 ≤ k1 4 J ^ 2 * k2 4 J := by
  have h := (kappa2_bounds h0 h1).1
  have : 0 ≤ J ^ 4 / 384 := by positivity
  linarith

theorem kappa0_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 0 ≤ k0 4 J ^ 3 := by
  obtain ⟨-, -, -, -, -, hK, -, -, -⟩ := rem_nonneg h0 h1
  rw [k0_rem (by norm_num) (jsq_le_one h0 h1)]; positivity

theorem kappa1_nonneg (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : 0 ≤ k1 4 J ^ 2 * k0 4 J := by
  obtain ⟨-, -, -, -, -, hK, -, -, -⟩ := rem_nonneg h0 h1
  rw [k0_rem (by norm_num) (jsq_le_one h0 h1)]; positivity

/-- §A.2 (tex l.2773; N = 3: §A.6): the bound of c0, (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J)) ≤ 257/2500 J⁴ -/
theorem c0_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J)) ≤ (257 / 2500 : ℝ) * J ^ 4 := by
  obtain ⟨-, hb⟩ := box_c0sq h0 h1
  obtain ⟨-, -, -, -, hE, -, -, -, -⟩ := rem_nonneg h0 h1
  have hX : 0 ≤ k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J) := mul_nonneg (kappa0_nonneg h0 h1) (kappa2_nonneg h0 h1)
  have hP : 0 ≤ (Real.exp (2 * J) - 1 - 2 * J) := by
    rw [hexp h0 h1]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg J)) hE
    linarith
  have key : ((Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J))) ^ 2 = J ^ 8 * e_c0sq.eval (ρ12 J) := by
    rw [mul_pow, Real.sq_sqrt hX, hexp h0 h1, k1_eq, hk2 h0 h1, k0_rem (by norm_num) (jsq_le_one h0 h1)]
    simp only [e_c0sq]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ8 : 0 ≤ J ^ 8 := by positivity
  have hb' : e_c0sq.eval (ρ12 J) ≤ (257 / 2500 : ℝ) ^ 2 := le_trans hb (by norm_num)
  have hsq : ((Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J))) ^ 2 ≤ ((257 / 2500 : ℝ) * J ^ 4) ^ 2 := by
    rw [key]; nlinarith [mul_le_mul_of_nonneg_left hb' hJ8]
  have hL : 0 ≤ (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J)) := mul_nonneg hP (Real.sqrt_nonneg _)
  have hR : 0 ≤ (257 / 2500 : ℝ) * J ^ 4 := by positivity
  exact (pow_le_pow_iff_left₀ hL hR (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- §A.2 (tex l.2773; N = 3: §A.6): the bound of c1, (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J)) ≤ 129/5000 J⁴ -/
theorem c1_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J)) ≤ (129 / 5000 : ℝ) * J ^ 4 := by
  obtain ⟨-, hb⟩ := box_c1sq h0 h1
  obtain ⟨-, -, -, -, hE, -, -, -, -⟩ := rem_nonneg h0 h1
  have hX : 0 ≤ (k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J) := mul_nonneg (kappa1_nonneg h0 h1) (kappa2_nonneg h0 h1)
  have hP : 0 ≤ (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) := by
    rw [hexp h0 h1]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg J)) hE
    linarith
  have key : ((2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J))) ^ 2 = J ^ 8 * e_c1sq.eval (ρ12 J) := by
    rw [mul_pow, Real.sq_sqrt hX, hexp h0 h1, k1_eq, hk2 h0 h1, k0_rem (by norm_num) (jsq_le_one h0 h1)]
    simp only [e_c1sq]; simp only [ρ12, Ex.eval, nthR]; push_cast; ring
  have hJ8 : 0 ≤ J ^ 8 := by positivity
  have hb' : e_c1sq.eval (ρ12 J) ≤ (129 / 5000 : ℝ) ^ 2 := le_trans hb (by norm_num)
  have hsq : ((2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J))) ^ 2 ≤ ((129 / 5000 : ℝ) * J ^ 4) ^ 2 := by
    rw [key]; nlinarith [mul_le_mul_of_nonneg_left hb' hJ8]
  have hL : 0 ≤ (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J)) := mul_nonneg hP (Real.sqrt_nonneg _)
  have hR : 0 ≤ (129 / 5000 : ℝ) * J ^ 4 := by positivity
  exact (pow_le_pow_iff_left₀ hL hR (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- §A.2 (tex l.2774; N = 3: §A.6): c ≤ c0 + c1 ≤ 643/5000 J⁴ -/
theorem c_bound (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (Real.exp (2 * J) - 1 - 2 * J) * Real.sqrt (k0 4 J ^ 3 * (k1 4 J ^ 2 * k2 4 J)) +
      (2 * J + (Real.exp (2 * J) - 1 - 2 * J)) * Real.sqrt ((k1 4 J ^ 2 * k0 4 J) * (k1 4 J ^ 2 * k2 4 J)) ≤ (643 / 5000 : ℝ) * J ^ 4 := by
  have a := c0_bound h0 h1
  have b := c1_bound h0 h1
  nlinarith [pow_nonneg h0 4]

/-- §A.2 (tex l.2766): rho := r1 - r0 = m2/k1 - k1/k0 ∈ [1/J - J/12 - J³, 1/J - J/12 + J³] for J ∈ (0, 1/100] -/
theorem rho_bounds (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    1 / J - J / 12 - J ^ 3 ≤ m2 4 J / k1 4 J - k1 4 J / k0 4 J ∧
      m2 4 J / k1 4 J - k1 4 J / k0 4 J ≤ 1 / J - J / 12 + J ^ 3 := by
  have h0' := h0.le
  obtain ⟨hl, hb⟩ := box_rho_R h0' h1
  obtain ⟨hA, hB, hC, -, -, hK0p, hK1p, -, -⟩ := rem_nonneg h0' h1
  have hJ : J ≠ 0 := ne_of_gt h0
  have hK1n : (1 / 4 + J ^ 2 * (1 / 48 + J ^ 2 * ser 4 3 5 (J ^ 2)) : ℝ) ≠ 0 := by positivity
  have hk0n : (1 + J ^ 2 * (1 / 8 + J ^ 2 * ser 4 2 4 (J ^ 2)) : ℝ) ≠ 0 := by positivity
  have key : J * (m2 4 J / k1 4 J - k1 4 J / k0 4 J) - 1 + J ^ 2 / 12 = J ^ 4 * e_rho_R.eval (ρ12 J) := by
    rw [m2_rem (by norm_num) (jsq_le_one h0' h1), k1_eq, k0_rem (by norm_num) (jsq_le_one h0' h1)]
    simp only [e_rho_R]; simp only [ρ12, Ex.eval, nthR]
    rw [hM2 h0' h1, hK1 h0' h1, hK0 h0' h1]
    push_cast
    field_simp
    ring
  have hJ4 : 0 ≤ J ^ 4 := by positivity
  have hl' : -1 ≤ e_rho_R.eval (ρ12 J) := le_trans (by norm_num) hl
  have hb' : e_rho_R.eval (ρ12 J) ≤ 1 := le_trans hb (by norm_num)
  have e1 : m2 4 J / k1 4 J - k1 4 J / k0 4 J = (1 - J ^ 2 / 12 + J ^ 4 * e_rho_R.eval (ρ12 J)) / J := by
    rw [eq_div_iff hJ]; linear_combination key
  rw [e1]
  have hlow : 1 - J ^ 2 / 12 - J ^ 4 ≤ 1 - J ^ 2 / 12 + J ^ 4 * e_rho_R.eval (ρ12 J) := by nlinarith [mul_le_mul_of_nonneg_left hl' hJ4]
  have hup : 1 - J ^ 2 / 12 + J ^ 4 * e_rho_R.eval (ρ12 J) ≤ 1 - J ^ 2 / 12 + J ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hb' hJ4]
  have m1 : (1 / J - J / 12 - J ^ 3) * J = 1 - J ^ 2 / 12 - J ^ 4 := by field_simp
  have m2' : (1 / J - J / 12 + J ^ 3) * J = 1 - J ^ 2 / 12 + J ^ 4 := by field_simp
  constructor
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith

end G2Num.WeakA2PaperN4
