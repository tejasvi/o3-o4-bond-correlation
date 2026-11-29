/-
G2S1.W2cData (W2c of the Theorem 6.5 assembly;: the entries of the even block E_3 and the
odd eigenvalue μ_3 = κ_1 h_- of T_4 (tex l.2741-2751), B = k_2 and m_2 = m2, and the entry bounds at N = 4 from
boxes of G2Num.WeakN4 (§A.3 "The four-state eigen-data", proof of Lemma A.2).
-/
import G2S1.W2Num

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Definitions -/

/-- the entries of E_3 and μ_3 (l.2741-2751): k_0 = momJ N 0 J, k_1 = momJ N 1 J, m_2 = momJ N 2 J -/
def dE (N : ℕ) (J : ℝ) : ℝ := momJ N 0 J ^ 5
def aE (N : ℕ) (J : ℝ) : ℝ := Real.sqrt (2 * N) * momJ N 0 J ^ 3 * momJ N 1 J ^ 2
def bE (N : ℕ) (J : ℝ) : ℝ := Real.sqrt N * momJ N 0 J ^ 2 * momJ N 1 J ^ 3
def kapE (N : ℕ) (J : ℝ) : ℝ := momJ N 1 J ^ 2 * momJ N 0 J
def hPE (N : ℕ) (J : ℝ) : ℝ := N * (momJ N 0 J * momJ N 2 J + momJ N 1 J ^ 2)
def hME (N : ℕ) (J : ℝ) : ℝ := N * (momJ N 0 J * momJ N 2 J - momJ N 1 J ^ 2)
def omE (N : ℕ) (J : ℝ) : ℝ := Real.sqrt 2 * N * momJ N 1 J * momJ N 2 J
def h1E (N : ℕ) (J : ℝ) : ℝ := N * (N * AJ N J ^ 2 + 2 * AJ N J * BJ N J + BJ N J ^ 2)

/-- coordinates in the basis (e_0, e_110, e_101, e_011) -/
def v4 (x0 x1 x2 x3 : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x0, x1, x2, x3]

/-! ### B = k_2 and m_2 -/

/-- B = k_2: (N m_2 - k_0)/(N - 1) is S0's kConc N 2 (Funk-Hecke for C̃_2) -/
theorem BJ_eq_kConc (hN : 2 ≤ N) (J : ℝ) : BJ N J = kConc N 2 J := by
  have hN0 : 0 < N := by omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  set m := e0pt N hN0
  rw [kConc_eq_integral hN 2 J m]
  have hc : ∀ t : ℝ, CConc N 2 t = ((N : ℝ) * t ^ 2 - 1) / ((N : ℝ) - 1) := by
    intro t
    show ((2 * (((0 : ℕ) : ℝ) + 1) + ((N : ℝ) - 2)) * t * CConc N (0 + 1) t - (((0 : ℕ) : ℝ) + 1) * CConc N 0 t) /
      ((((0 : ℕ) : ℝ) + 1) + ((N : ℝ) - 2)) = _
    simp only [CConc, Nat.cast_zero]
    ring_nf
  have e : ∀ z : Sph N, Real.exp (J * dot m z) * CConc N 2 (dot m z)
      = ((N : ℝ) * (dot z m ^ 2 * Real.exp (J * dot z m)) - dot z m ^ 0 * Real.exp (J * dot z m)) / ((N : ℝ) - 1) := by
    intro z
    rw [hc, dot_comm m z]
    ring
  have hi2 : Integrable (fun z : Sph N => (N : ℝ) * (dot z m ^ 2 * Real.exp (J * dot z m))) (omega N) :=
    w1_integrable hN0 (by
      have := w1_dot_cont (N := N) m
      fun_prop)
  have hi0 : Integrable (fun z : Sph N => dot z m ^ 0 * Real.exp (J * dot z m)) (omega N) :=
    w1_integrable hN0 (by
      have := w1_dot_cont (N := N) m
      fun_prop)
  simp only [e]
  rw [integral_div, integral_sub hi2 hi0, integral_const_mul, ← momJ_eq hN0 2 J m, ← momJ_eq hN0 0 J m]
  rfl

/-- m_2 = series m2 -/
theorem momJ_two_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : momJ N 2 J = G2Num.m2 N J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hB := BJ_eq_kConc hN J
  have h3 := kConc_three_term N hN 0 J
  push_cast at h3
  rw [m2_eq_k0_k1 hN hJ, k0_eq_kConc hN, k1_eq_kConc hN]
  unfold BJ at hB
  rw [momJ_zero_eq hN, div_eq_iff hN1] at hB
  have hJ0 : J ≠ 0 := hJ.ne'
  field_simp
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  apply mul_left_cancel₀ hN0
  linear_combination J * hB - ((N : ℝ) - 1) * h3

/-! ### The entries at N = 4 -/

theorem momJ4_ser {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    momJ 4 0 J = 1 + J ^ 2 * G2Num.K0r 4 J ∧ momJ 4 1 J = J * G2Num.K1r 4 J ∧
      momJ 4 2 J = 1 / 4 + J ^ 2 * G2Num.M2r 4 J := by
  have hJ2 : J ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [momJ_zero_eq (by norm_num), ← k0_eq_kConc (by norm_num), G2Num.k0_rem (by norm_num) hJ2]
  · rw [momJ_one_eq (by norm_num), ← k1_eq_kConc (by norm_num), G2Num.k1_eq]
  · rw [momJ_two_eq (by norm_num) hJ, G2Num.m2_rem (by norm_num) hJ2]
    norm_num

/-- the environment of boxes -/
def envN4 (J : ℝ) : List ℝ :=
  [J, J ^ 2, G2Num.K0r 4 J, G2Num.K1r 4 J, G2Num.K1rr 4 J, G2Num.M2r 4 J, G2Num.M3r 4 J]

theorem dE_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 5 / 8 * J ^ 2 ≤ dE 4 J ∧ dE 4 J ≤ 1 + 625019 / 1000000 * J ^ 2 := by
  obtain ⟨e0, -, -⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_e_k05 hJ.le hJ1
  have key : dE 4 J = 1 + J ^ 2 * G2Num.WeakN4.e_e_k05.eval (envN4 J) := by
    rw [dE, e0]
    simp only [envN4, G2Num.WeakN4.e_e_k05, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem aE_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    22097 / 125000 * J ^ 2 ≤ aE 4 J ∧ aE 4 J ≤ 176787 / 1000000 * J ^ 2 := by
  obtain ⟨e0, e1, -⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_aw hJ.le hJ1
  have key : aE 4 J = J ^ 2 * G2Num.WeakN4.e_aw.eval (envN4 J) := by
    rw [aE, e0, e1]
    simp only [envN4, G2Num.WeakN4.e_aw, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    norm_num
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem bE_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 / 32 * J ^ 3 ≤ bE 4 J ∧ bE 4 J ≤ 7813 / 250000 * J ^ 3 := by
  obtain ⟨e0, e1, -⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_bJ3 hJ.le hJ1
  have key : bE 4 J = J ^ 3 * G2Num.WeakN4.e_bJ3.eval (envN4 J) := by
    rw [bE, e0, e1]
    simp only [envN4, G2Num.WeakN4.e_bJ3, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    norm_num
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  have hJ3 : 0 < J ^ 3 := by positivity
  constructor <;> nlinarith [hb.1, hb.2]

theorem kapE_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 / 16 * J ^ 2 ≤ kapE 4 J ∧ kapE 4 J ≤ 31251 / 500000 * J ^ 2 := by
  obtain ⟨e0, e1, -⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_k1w hJ.le hJ1
  have key : kapE 4 J = J ^ 2 * G2Num.WeakN4.e_k1w.eval (envN4 J) := by
    rw [kapE, e0, e1]
    simp only [envN4, G2Num.WeakN4.e_k1w, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem hPE_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 5 / 8 * J ^ 2 ≤ hPE 4 J ∧ hPE 4 J ≤ 1 + 62501 / 100000 * J ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_e_hp hJ.le hJ1
  have key : hPE 4 J = 1 + J ^ 2 * G2Num.WeakN4.e_e_hp.eval (envN4 J) := by
    rw [hPE, e0, e1, e2]
    simp only [envN4, G2Num.WeakN4.e_e_hp, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem h1E_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 124999 / 500000 * J ^ 2 ≤ h1E 4 J ∧ h1E 4 J ≤ 1 + 50001 / 200000 * J ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_e_h1 hJ.le hJ1
  have key : h1E 4 J = 1 + J ^ 2 * G2Num.WeakN4.e_e_h1.eval (envN4 J) := by
    rw [h1E, AJ, BJ, e0, e2]
    simp only [envN4, G2Num.WeakN4.e_e_h1, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

theorem omE_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    353553 / 1000000 * J ≤ omE 4 J ∧ omE 4 J ≤ 176783 / 500000 * J := by
  obtain ⟨-, e1, e2⟩ := momJ4_ser hJ hJ1
  have hb := G2Num.WeakN4.box_omJ hJ.le hJ1
  have key : omE 4 J = J * G2Num.WeakN4.e_omJ.eval (envN4 J) := by
    rw [omE, e1, e2]
    simp only [envN4, G2Num.WeakN4.e_omJ, G2Num.Ex.eval, G2Num.nthR]
    push_cast
    ring
  rw [key]
  simp only [envN4]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2]

theorem hME_bounds {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 + 1249 / 10000 * J ^ 2 ≤ hME 4 J ∧ hME 4 J ≤ 1 + 127 / 1000 * J ^ 2 := by
  have hb := G2Num.WeakN4.hminus_encl hJ hJ1
  have e0 : momJ 4 0 J = G2Num.k0 4 J := by rw [momJ_zero_eq (by norm_num), k0_eq_kConc (by norm_num)]
  have e1 : momJ 4 1 J = G2Num.k1 4 J := by rw [momJ_one_eq (by norm_num), k1_eq_kConc (by norm_num)]
  have e2 : momJ 4 2 J = G2Num.m2 4 J := momJ_two_eq (by norm_num) hJ
  have key : hME 4 J = 1 + J ^ 2 * ((4 * (G2Num.k0 4 J * G2Num.m2 4 J - G2Num.k1 4 J ^ 2) - 1) / J ^ 2) := by
    rw [hME, e0, e1, e2]
    field_simp
    push_cast
    ring
  rw [key]
  norm_num at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg J]

end G2S1W
