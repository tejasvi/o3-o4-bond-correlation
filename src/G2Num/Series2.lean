/-
G2Num.Series2: the further series of Appendix A, §A.2 ("Scalar and level bounds", tex l.2756-2776): the coefficient k2, the
exponential family behind e^{2J} and ρ2 = e^{2J} - 1 - 2J, and their enclosures (kernel-only).

- `k2 N J = (N m2 - k0)/(N - 1)`: the paper's k2 (its series, enclosures.py "K2r", is (N E X^{2p+4} - E X^{2p+2})/((N-1)(2p+2)!)
  in J^{2p+2}; this is the C̃_2(t) = (N t² - 1)/(N - 1) moment). `k2_rem`: k2 = J² ((N M2r - K0r)/(N - 1)).
- `ecf s q = 1/(q+s)!`, `eser s x = Σ_q ecf s q x^q`; `exp_eq_eser`: Real.exp x = eser 0 x; `eser_shift`; `eser_encl` (one
  rational inequality, for `decide +kernel`).
-/
import G2Num.Series
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace G2Num

open Finset

/-! ### k2 -/

/-- k2 = (N m2 - k0)/(N - 1) (App. A: k2 is the moment of C̃_2(X) = (N X² - 1)/(N - 1) against e^{JX}) -/
noncomputable def k2 (N : ℕ) (J : ℝ) : ℝ := (N * m2 N J - k0 N J) / (N - 1)

theorem k2_rem {N : ℕ} (hN : 2 ≤ N) {J : ℝ} (hJ : J ^ 2 ≤ 1) :
    k2 N J = J ^ 2 * ((N * M2r N J - K0r N J) / (N - 1)) := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have hN1R : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold k2
  rw [m2_rem hN1 hJ, k0_rem hN1 hJ]
  field_simp
  ring

/-! ### The exponential family -/

/-- 1/(q+s)! -/
def ecf (s q : ℕ) : ℚ := 1 / ((q + s).factorial : ℚ)

theorem ecf_nonneg (s q : ℕ) : 0 ≤ ecf s q := by
  unfold ecf
  positivity

theorem ecf_shift (s q : ℕ) : ecf s (q + 1) = ecf (s + 1) q := by
  unfold ecf
  rw [show q + 1 + s = q + (s + 1) by ring]

theorem ecf_succ_le (s q : ℕ) : ecf s (q + 1) ≤ ecf s q := by
  unfold ecf
  have h1 : (0 : ℚ) < ((q + s).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : ((q + s).factorial : ℚ) ≤ ((q + 1 + s).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  exact one_div_le_one_div_of_le h1 h2

/-- Σ_q x^q/(q+s)! -/
noncomputable def eser (s : ℕ) (x : ℝ) : ℝ := ∑' q : ℕ, ((ecf s q : ℚ) : ℝ) * x ^ q

theorem eser_props (s : ℕ) {x0 : ℝ} (h0 : 0 ≤ x0) (h1 : x0 ≤ 1 / 2) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x0) :
    Summable (fun q => ((ecf s q : ℚ) : ℝ) * x ^ q) ∧ ((ecf s 0 : ℚ) : ℝ) ≤ eser s x ∧
      eser s x ≤ (∑ q ∈ range (n + 1), ((ecf s q : ℚ) : ℝ) * x0 ^ q) + ((ecf s n : ℚ) : ℝ) * x0 ^ n := by
  have ha : ∀ q, (0 : ℝ) ≤ ((ecf s q : ℚ) : ℝ) := fun q => by exact_mod_cast ecf_nonneg s q
  have hr : ∀ q, n ≤ q → ((ecf s (q + 1) : ℚ) : ℝ) * x0 ≤ ((ecf s q : ℚ) : ℝ) / 2 := by
    intro q _
    have h := ecf_succ_le s q
    have h' : ((ecf s (q + 1) : ℚ) : ℝ) ≤ ((ecf s q : ℚ) : ℝ) := by exact_mod_cast h
    calc ((ecf s (q + 1) : ℚ) : ℝ) * x0 ≤ ((ecf s q : ℚ) : ℝ) * (1 / 2) :=
          mul_le_mul h' h1 h0 (ha q)
      _ = ((ecf s q : ℚ) : ℝ) / 2 := by ring
  exact series_encl _ ha h0 n hr hx hxx

/-- the enclosure of `eser s` on [0, x0], x0 ≤ 1/2: one rational inequality (`decide +kernel`) -/
theorem eser_encl (s n : ℕ) (x0 L U : ℚ) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1 / 2) (hL : L ≤ ecf s 0)
    (hU : psum (fun q => ecf s q * x0 ^ q) (n + 1) + ecf s n * x0 ^ n ≤ U) {x : ℝ} (hx : 0 ≤ x)
    (hxx : x ≤ (x0 : ℝ)) : (L : ℝ) ≤ eser s x ∧ eser s x ≤ (U : ℝ) := by
  have h0' : (0 : ℝ) ≤ (x0 : ℝ) := by exact_mod_cast h0
  have h1' : (x0 : ℝ) ≤ 1 / 2 := by
    have : ((x0 : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using this
  obtain ⟨_, hl, hu⟩ := eser_props s h0' h1' n hx hxx
  refine ⟨le_trans (by exact_mod_cast hL) hl, le_trans hu ?_⟩
  have hU' : ((psum (fun q => ecf s q * x0 ^ q) (n + 1) + ecf s n * x0 ^ n : ℚ) : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast hU
  rw [Rat.cast_add, psum_cast] at hU'
  push_cast at hU'
  exact hU'

theorem eser_shift (s : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    eser s x = ((ecf s 0 : ℚ) : ℝ) + x * eser (s + 1) x := by
  obtain ⟨hsum, _, _⟩ := eser_props s (x0 := 1 / 2) (by norm_num) (le_refl _) 0 hx hx1
  unfold eser
  rw [hsum.tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro q
  rw [ecf_shift, pow_succ]
  ring

/-- Real.exp x = Σ_q x^q/q! -/
theorem exp_eq_eser (x : ℝ) : Real.exp x = eser 0 x := by
  rw [congrFun Real.exp_eq_exp_ℝ x, ← (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq]
  unfold eser ecf
  apply tsum_congr
  intro q
  push_cast
  rw [add_zero]
  ring

/-- e^x = 1 + x + x² · eser 2 x on [0, 1/2] -/
theorem exp_rem2 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.exp x = 1 + x + x ^ 2 * eser 2 x := by
  rw [exp_eq_eser, eser_shift 0 hx hx1, eser_shift 1 hx hx1]
  unfold ecf
  push_cast
  simp
  ring

end G2Num
