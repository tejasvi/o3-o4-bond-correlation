/-
G2S1.W2cData3 (W2c part 3;: the entry bounds of the even block E_3 and of μ_3 = κ_1 h_- at
N = 3 from boxes of G2Num.WeakN3 (§A.8, the N = 3 analog of W2cData's N = 4 section), plus the bound of a²/(κ_1 J²)
(box a2kw) used for the tight N = 3 margins.
-/
import G2S1.W2cData
import G2Num.WeakN3

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

theorem momJ3_ser {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    momJ 3 0 J = 1 + J ^ 2 * G2Num.K0r 3 J ∧ momJ 3 1 J = J * G2Num.K1r 3 J ∧
      momJ 3 2 J = 1 / 3 + J ^ 2 * G2Num.M2r 3 J := by
  have hJ2 : J ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [momJ_zero_eq (by norm_num), ← k0_eq_kConc (by norm_num), G2Num.k0_rem (by norm_num) hJ2]
  · rw [momJ_one_eq (by norm_num), ← k1_eq_kConc (by norm_num), G2Num.k1_eq]
  · rw [momJ_two_eq (by norm_num) hJ, G2Num.m2_rem (by norm_num) hJ2]
    norm_num

/-- the environment of N = 3 boxes -/
def envN3 (J : ℝ) : List ℝ :=
  [J, J ^ 2, G2Num.K0r 3 J, G2Num.K1r 3 J, G2Num.K1rr 3 J, G2Num.M2r 3 J, G2Num.M3r 3 J]

theorem dE_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 5 / 6 * J ^ 2 ≤ dE 3 J ∧ dE 3 J ≤ 1 + 416683 / 500000 * J ^ 2 := by
  obtain ⟨e0, -, -⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_e_k05 hJ.le hJ1
  have key : dE 3 J = 1 + J ^ 2 * G2Num.WeakN3.e_e_k05.eval (envN3 J) := by
    rw [dE, e0]
    simp only [envN3, G2Num.WeakN3.e_e_k05, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  have hK := (G2Num.WeakN3.K0r_encl hJ.le hJ1).1
  norm_num at hK
  constructor
  · rw [dE, e0]
    set x := J ^ 2 * G2Num.K0r 3 J with hx
    have hx0 : J ^ 2 * (1 / 6) ≤ x := mul_le_mul_of_nonneg_left hK (sq_nonneg J)
    have hxp : 0 ≤ x := le_trans (by positivity) hx0
    have e : (1 + x) ^ 5 = 1 + 5 * x + (10 * x ^ 2 + 10 * x ^ 3 + 5 * x ^ 4 + x ^ 5) := by ring
    rw [e]
    have : 0 ≤ 10 * x ^ 2 + 10 * x ^ 3 + 5 * x ^ 4 + x ^ 5 := by positivity
    linarith
  · rw [key]
    simp only [envN3]
    norm_num at hb
    nlinarith [hb.1, hb.2, sq_nonneg J]

theorem aE_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    54433 / 200000 * J ^ 2 ≤ aE 3 J ∧ aE 3 J ≤ 54437 / 200000 * J ^ 2 := by
  obtain ⟨e0, e1, -⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_aw hJ.le hJ1
  have key : aE 3 J = J ^ 2 * G2Num.WeakN3.e_aw.eval (envN3 J) := by
    rw [aE, e0, e1]
    simp only [envN3, G2Num.WeakN3.e_aw, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    norm_num
    ring
  rw [key]
  simp only [envN3]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem bE_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1283 / 20000 * J ^ 3 ≤ bE 3 J ∧ bE 3 J ≤ 12831 / 200000 * J ^ 3 := by
  obtain ⟨e0, e1, -⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_bJ3 hJ.le hJ1
  have key : bE 3 J = J ^ 3 * G2Num.WeakN3.e_bJ3.eval (envN3 J) := by
    rw [bE, e0, e1]
    simp only [envN3, G2Num.WeakN3.e_bJ3, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    norm_num
    ring
  rw [key]
  simp only [envN3]
  norm_num at hb
  have hJ3 : 0 < J ^ 3 := by positivity
  constructor <;> nlinarith [hb.1, hb.2]

theorem kapE_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    111111 / 1000000 * J ^ 2 ≤ kapE 3 J ∧ kapE 3 J ≤ 27779 / 250000 * J ^ 2 := by
  obtain ⟨e0, e1, -⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_k1w hJ.le hJ1
  have key : kapE 3 J = J ^ 2 * G2Num.WeakN3.e_k1w.eval (envN3 J) := by
    rw [kapE, e0, e1]
    simp only [envN3, G2Num.WeakN3.e_k1w, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN3]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem hPE_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 799999 / 1000000 * J ^ 2 ≤ hPE 3 J ∧ hPE 3 J ≤ 1 + 160003 / 200000 * J ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_e_hp hJ.le hJ1
  have key : hPE 3 J = 1 + J ^ 2 * G2Num.WeakN3.e_e_hp.eval (envN3 J) := by
    rw [hPE, e0, e1, e2]
    simp only [envN3, G2Num.WeakN3.e_e_hp, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN3]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem h1E_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 33333 / 100000 * J ^ 2 ≤ h1E 3 J ∧ h1E 3 J ≤ 1 + 166671 / 500000 * J ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_e_h1 hJ.le hJ1
  have key : h1E 3 J = 1 + J ^ 2 * G2Num.WeakN3.e_e_h1.eval (envN3 J) := by
    rw [h1E, AJ, BJ, e0, e2]
    simp only [envN3, G2Num.WeakN3.e_e_h1, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN3]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem omE_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    117851 / 250000 * J ≤ omE 3 J ∧ omE 3 J ≤ 7366 / 15625 * J := by
  obtain ⟨-, e1, e2⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_omJ hJ.le hJ1
  have key : omE 3 J = J * G2Num.WeakN3.e_omJ.eval (envN3 J) := by
    rw [omE, e1, e2]
    simp only [envN3, G2Num.WeakN3.e_omJ, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN3]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2]

theorem hME_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 66663 / 500000 * J ^ 2 ≤ hME 3 J ∧ hME 3 J ≤ 1 + 66671 / 500000 * J ^ 2 := by
  have hb := G2Num.WeakN3.hminus_encl hJ hJ1
  have e0 : momJ 3 0 J = G2Num.k0 3 J := by rw [momJ_zero_eq (by norm_num), k0_eq_kConc (by norm_num)]
  have e1 : momJ 3 1 J = G2Num.k1 3 J := by rw [momJ_one_eq (by norm_num), k1_eq_kConc (by norm_num)]
  have e2 : momJ 3 2 J = G2Num.m2 3 J := momJ_two_eq (by norm_num) hJ
  have key : hME 3 J = 1 + J ^ 2 * ((3 * (G2Num.k0 3 J * G2Num.m2 3 J - G2Num.k1 3 J ^ 2) - 1) / J ^ 2) := by
    rw [hME, e0, e1, e2]
    field_simp
    push_cast
    ring
  rw [key]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

/-- a² relative to κ_1 J² (box a2kw: a²/(κ_1 J²) = 2N k_0^5 (k_1/J)²) -/
theorem a2_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    333333 / 500000 * kapE 3 J * J ^ 2 ≤ aE 3 J ^ 2 ∧ aE 3 J ^ 2 ≤ 41671 / 62500 * kapE 3 J * J ^ 2 := by
  obtain ⟨e0, e1, -⟩ := momJ3_ser hJ hJ1
  have hb := G2Num.WeakN3.box_a2kw hJ.le hJ1
  have key : aE 3 J ^ 2 = kapE 3 J * J ^ 2 * G2Num.WeakN3.e_a2kw.eval (envN3 J) := by
    rw [aE, kapE, e0, e1, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [envN3, G2Num.WeakN3.e_a2kw, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  have hk : 0 ≤ kapE 3 J * J ^ 2 := mul_nonneg (le_trans (by positivity) (kapE_bounds3 hJ hJ1).1) (sq_nonneg J)
  rw [key]
  simp only [envN3]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, mul_le_mul_of_nonneg_left hb.1 hk, mul_le_mul_of_nonneg_left hb.2 hk]

end G2S1W
