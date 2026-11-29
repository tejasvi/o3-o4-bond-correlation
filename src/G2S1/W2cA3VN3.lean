/-
G2S1.W2cA3VN3 (W2c part 3, the N = 3 port of G2S1.W2cA3V by with hand patches for the
√N, β_0, γ_0 and unit steps;: the vertical types of Lemma A.3 at N = 3. Here: the third moment
m_3 = k_1 - (N m_2 - k_0)/J (Funk-Hecke for C̃_3 with the three-term recurrence), its series form m_3 = J·M3r with
M3r = K1r - N M2r + K0r, and the matrix of T_{X,4} = MXw through W1's TX4_entry.
-/
import G2S1.W2cA3HN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

/-- m_3 = k_1 - (N m_2 - k_0)/J -/
theorem momJ_three_eq3 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    momJ N 3 J = momJ N 1 J - ((N : ℝ) * momJ N 2 J - momJ N 0 J) / J := by
  have hN0 : 0 < N := by omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) + 2 ≠ 0 := by linarith
  have hJ0 : J ≠ 0 := hJ.ne'
  set m := e0pt N hN0
  have hc2 : ∀ t : ℝ, CConc N 2 t = ((N : ℝ) * t ^ 2 - 1) / ((N : ℝ) - 1) := by
    intro t
    show ((2 * (((0 : ℕ) : ℝ) + 1) + ((N : ℝ) - 2)) * t * CConc N (0 + 1) t - (((0 : ℕ) : ℝ) + 1) * CConc N 0 t) /
      ((((0 : ℕ) : ℝ) + 1) + ((N : ℝ) - 2)) = _
    simp only [CConc, Nat.cast_zero]
    ring_nf
  have hc : ∀ t : ℝ, CConc N 3 t = (((N : ℝ) + 2) * t ^ 3 - 3 * t) / ((N : ℝ) - 1) := by
    intro t
    show ((2 * (((1 : ℕ) : ℝ) + 1) + ((N : ℝ) - 2)) * t * CConc N (1 + 1) t - (((1 : ℕ) : ℝ) + 1) * CConc N 1 t) /
      ((((1 : ℕ) : ℝ) + 1) + ((N : ℝ) - 2)) = _
    rw [hc2]
    simp only [CConc, Nat.cast_one]
    have hNN : (1 : ℝ) + 1 + ((N : ℝ) - 2) ≠ 0 := by linarith
    field_simp
    ring
  have h3 : kConc N 3 J = (((N : ℝ) + 2) * momJ N 3 J - 3 * momJ N 1 J) / ((N : ℝ) - 1) := by
    rw [kConc_eq_integral hN 3 J m]
    have e : ∀ z : Sph N, Real.exp (J * dot m z) * CConc N 3 (dot m z)
        = (((N : ℝ) + 2) * (dot z m ^ 3 * Real.exp (J * dot z m)) - 3 * (dot z m ^ 1 * Real.exp (J * dot z m))) /
          ((N : ℝ) - 1) := by
      intro z; rw [hc, dot_comm m z]; ring
    have hi3 : Integrable (fun z : Sph N => ((N : ℝ) + 2) * (dot z m ^ 3 * Real.exp (J * dot z m))) (omega N) :=
      w1_integrable hN0 (by
        have := w1_dot_cont (N := N) m
        fun_prop)
    have hi1 : Integrable (fun z : Sph N => 3 * (dot z m ^ 1 * Real.exp (J * dot z m))) (omega N) :=
      w1_integrable hN0 (by
        have := w1_dot_cont (N := N) m
        fun_prop)
    simp only [e]
    rw [integral_div, integral_sub hi3 hi1, integral_const_mul, integral_const_mul, ← momJ_eq hN0 3 J m,
      ← momJ_eq hN0 1 J m]
  have ht := kConc_three_term N hN 1 J
  simp only [Nat.cast_one, Nat.reduceAdd] at ht
  have e1 : ((N : ℝ) - 1) * kConc N 3 J = ((N : ℝ) + 2) * momJ N 3 J - 3 * momJ N 1 J := by rw [h3]; field_simp
  have e2 : ((N : ℝ) - 1) * kConc N 2 J = (N : ℝ) * momJ N 2 J - momJ N 0 J := by
    rw [← BJ_eq_kConc hN J, BJ]; field_simp
  have e3 : J * (momJ N 1 J - kConc N 3 J) = (2 * 1 + (N : ℝ)) * kConc N 2 J := by rw [momJ_one_eq hN]; exact ht
  have key : ((N : ℝ) + 2) * (J * momJ N 3 J - (J * momJ N 1 J - ((N : ℝ) * momJ N 2 J - momJ N 0 J))) = 0 := by
    linear_combination (-J) * e1 - ((N : ℝ) + 2) * e2 - ((N : ℝ) - 1) * e3
  have key' := (mul_eq_zero.mp key).resolve_left hN2
  field_simp
  linarith

/-- the series form: M3r = K1r - N M2r + K0r (termwise, from the moment recurrence) -/
theorem M3r_eq3 (hN : 2 ≤ N) (J : ℝ) : M3r N J = K1r N J - (N : ℝ) * M2r N J + K0r N J := by
  have hN1 : 1 ≤ N := by omega
  have s11 := summable_cf hN1 1 1 (J ^ 2)
  have s22 := summable_cf hN1 2 2 (J ^ 2)
  have s12 := summable_cf hN1 1 2 (J ^ 2)
  unfold M3r K1r M2r K0r ser
  rw [← tsum_mul_left, ← s11.tsum_sub (s22.mul_left _), ← (s11.sub (s22.mul_left _)).tsum_add s12]
  congr 1
  funext p
  have hcf : ((cf N 2 1 p : ℚ) : ℝ) = ((cf N 1 1 p : ℚ) : ℝ) - (N : ℝ) * ((cf N 2 2 p : ℚ) : ℝ) + ((cf N 1 2 p : ℚ) : ℝ) := by
    have hN0 : (0 : ℝ) < (2 * (p : ℝ) + 2 + N) := by positivity
    have hN0' : (0 : ℝ) < (2 * (p : ℝ) + N) := by positivity
    simp only [cf]
    have hf : ((2 * p + 2).factorial : ℚ) = (2 * (p : ℚ) + 2) * ((2 * p + 1).factorial : ℚ) := by
      rw [show 2 * p + 2 = (2 * p + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    rw [hf]
    simp only [mom]
    push_cast
    have hF : (0 : ℝ) < ((2 * p + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring
  rw [hcf]
  ring

/-- m_3 at N = 3 through the series: m_3 = J·M3r -/
theorem momJ33_ser {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : momJ 3 3 J = J * M3r 3 J := by
  rw [momJ_three_eq3 (by norm_num) hJ, (momJ3_ser hJ hJ1).1, (momJ3_ser hJ hJ1).2.1, (momJ3_ser hJ hJ1).2.2,
    M3r_eq3 (by norm_num) J]
  have hJ0 : J ≠ 0 := hJ.ne'
  push_cast
  field_simp
  ring

/-- the matrix of T_{X,4} -/
theorem MXw_apply3 (J : ℝ) (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    MXw N J u i = ∑ j, ⟪eL N i, TX N J (eL N j)⟫_ℝ * u j := rfl

theorem MXw_entry3 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    MXw N J u i = ∑ j, Real.sqrt (kap N J i) * XV4 N J i j * Real.sqrt (kap N J j) * u j := by
  rw [MXw_apply3]
  congr 1; funext j
  rw [TX4_entry hN hJ i j]


/-- the rows of T_{X,4} at N = 3 (√κ_i √κ_j = k_0³, k_0² k_1, k_1² k_0) -/
theorem MXw_v43 {J : ℝ} (hJ : 0 < J) (a b c d : ℝ) :
    MXw 3 J (v4 a b c d) = v4
      (momJ 3 0 J ^ 3 * (momJ 3 0 J * momJ 3 1 J) * a + momJ 3 0 J ^ 2 * momJ 3 1 J *
        (Real.sqrt 3 * momJ 3 0 J * momJ 3 2 J * b + Real.sqrt 3 * momJ 3 1 J * momJ 3 2 J * c + Real.sqrt 3 * momJ 3 1 J ^ 2 * d))
      (momJ 3 0 J ^ 2 * momJ 3 1 J * (Real.sqrt 3 * momJ 3 0 J * momJ 3 2 J) * a + momJ 3 1 J ^ 2 * momJ 3 0 J *
        (3 * momJ 3 0 J * momJ 3 3 J * b + 3 * momJ 3 1 J * momJ 3 3 J * c + 3 * momJ 3 1 J * momJ 3 2 J * d))
      (momJ 3 0 J ^ 2 * momJ 3 1 J * (Real.sqrt 3 * momJ 3 1 J * momJ 3 2 J) * a + momJ 3 1 J ^ 2 * momJ 3 0 J *
        (3 * momJ 3 1 J * momJ 3 3 J * b + 3 * (3 * AJ 3 J * ApJ 3 J + ApJ 3 J * BJ 3 J + AJ 3 J * BpJ 3 J +
          BJ 3 J * BpJ 3 J) * c + 3 * momJ 3 2 J ^ 2 * d))
      (momJ 3 0 J ^ 2 * momJ 3 1 J * (Real.sqrt 3 * momJ 3 1 J ^ 2) * a + momJ 3 1 J ^ 2 * momJ 3 0 J *
        (3 * momJ 3 1 J * momJ 3 2 J * b + 3 * momJ 3 2 J ^ 2 * c + 3 * momJ 3 1 J * momJ 3 2 J * d)) := by
  have hk0 : 0 < momJ 3 0 J := by rw [momJ_zero_eq (by norm_num)]; exact kConc_pos (by norm_num) 0 hJ
  have hk1 : 0 < momJ 3 1 J := by rw [momJ_one_eq (by norm_num)]; exact kConc_pos (by norm_num) 1 hJ
  have h00 : Real.sqrt (momJ 3 0 J ^ 3) * Real.sqrt (momJ 3 0 J ^ 3) = momJ 3 0 J ^ 3 :=
    Real.mul_self_sqrt (by positivity)
  have h11 : Real.sqrt (momJ 3 1 J ^ 2 * momJ 3 0 J) * Real.sqrt (momJ 3 1 J ^ 2 * momJ 3 0 J) =
      momJ 3 1 J ^ 2 * momJ 3 0 J := Real.mul_self_sqrt (by positivity)
  have h01 : Real.sqrt (momJ 3 0 J ^ 3) * Real.sqrt (momJ 3 1 J ^ 2 * momJ 3 0 J) = momJ 3 0 J ^ 2 * momJ 3 1 J := by
    rw [← Real.sqrt_mul (by positivity), show momJ 3 0 J ^ 3 * (momJ 3 1 J ^ 2 * momJ 3 0 J) =
      (momJ 3 0 J ^ 2 * momJ 3 1 J) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ext i
  fin_cases i <;>
    simp only [MXw_entry3 (N := 3) (by norm_num) hJ, Fin.sum_univ_four, kap, XV4, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, v4_0, v4_1,
      v4_2, v4_3, Nat.cast_ofNat]
  · linear_combination (momJ 3 0 J * momJ 3 1 J * a) * h00 +
      (Real.sqrt 3 * momJ 3 0 J * momJ 3 2 J * b + Real.sqrt 3 * momJ 3 1 J * momJ 3 2 J * c + Real.sqrt 3 * momJ 3 1 J ^ 2 * d) * h01
  · linear_combination (Real.sqrt 3 * momJ 3 0 J * momJ 3 2 J * a) * h01 +
      (3 * momJ 3 0 J * momJ 3 3 J * b + 3 * momJ 3 1 J * momJ 3 3 J * c + 3 * momJ 3 1 J * momJ 3 2 J * d) * h11
  · linear_combination (Real.sqrt 3 * momJ 3 1 J * momJ 3 2 J * a) * h01 +
      (3 * momJ 3 1 J * momJ 3 3 J * b + 3 * (3 * AJ 3 J * ApJ 3 J + ApJ 3 J * BJ 3 J + AJ 3 J * BpJ 3 J +
          BJ 3 J * BpJ 3 J) * c + 3 * momJ 3 2 J ^ 2 * d) * h11
  · linear_combination (Real.sqrt 3 * momJ 3 1 J ^ 2 * a) * h01 +
      (3 * momJ 3 1 J * momJ 3 2 J * b + 3 * momJ 3 2 J ^ 2 * c + 3 * momJ 3 1 J * momJ 3 2 J * d) * h11

/-- the components of ũ^(a) for ψ_1 = n (1, β, γ, β) an eigenvector of T_4 with eigenvalue μ -/
theorem uaE_v43 {J μ n β γ : ℝ} (he : Mw 3 J (n • v4 1 β γ β) = μ • (n • v4 1 β γ β)) (hμ : μ ≠ 0) :
    uaE 3 J μ (n • v4 1 β γ β) = v4
      (n / μ * (MXw 3 J (v4 1 β γ β) 0 - n ^ 2 * (MXw 3 J (v4 1 β γ β) 0 + β * MXw 3 J (v4 1 β γ β) 1 +
        γ * MXw 3 J (v4 1 β γ β) 2 + β * MXw 3 J (v4 1 β γ β) 3)))
      (n / μ * (MXw 3 J (v4 1 β γ β) 1 - n ^ 2 * (MXw 3 J (v4 1 β γ β) 0 + β * MXw 3 J (v4 1 β γ β) 1 +
        γ * MXw 3 J (v4 1 β γ β) 2 + β * MXw 3 J (v4 1 β γ β) 3) * β))
      (n / μ * (MXw 3 J (v4 1 β γ β) 2 - n ^ 2 * (MXw 3 J (v4 1 β γ β) 0 + β * MXw 3 J (v4 1 β γ β) 1 +
        γ * MXw 3 J (v4 1 β γ β) 2 + β * MXw 3 J (v4 1 β γ β) 3) * γ))
      (n / μ * (MXw 3 J (v4 1 β γ β) 3 - n ^ 2 * (MXw 3 J (v4 1 β γ β) 0 + β * MXw 3 J (v4 1 β γ β) 1 +
        γ * MXw 3 J (v4 1 β γ β) 2 + β * MXw 3 J (v4 1 β γ β) 3) * β)) := by
  have hP := v4_eta (MXw 3 J (v4 1 β γ β))
  rw [uaE, he, map_smul, hP, v4_smul, v4_smul, v4_smul, inner_v4, v4_smul, v4_sub, v4_smul]
  simp only [v4_0, v4_1, v4_2, v4_3]
  congr 1 <;> field_simp <;> ring


section vals4
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v3_AJ : AJ 3 J = PyN3.A_ ρ := by
  rw [AJ, PyN3.A_, PyN3.Ar, h.e1, h.e2, h.e5, (momJ3_ser hJ hJ1).1, (momJ3_ser hJ hJ1).2.2]
  simp only [PyN3.cq]; push_cast; ring
theorem v3_BJ : BJ 3 J = PyN3.B_ ρ := by
  rw [BJ, PyN3.B_, PyN3.Br, h.e1, h.e2, h.e5, (momJ3_ser hJ hJ1).1, (momJ3_ser hJ hJ1).2.2]
  simp only [PyN3.cq]; push_cast; ring
theorem v3_ApJ : ApJ 3 J = J * PyN3.Apr ρ := by
  rw [ApJ, PyN3.Apr, h.e3, h.e6, (momJ3_ser hJ hJ1).2.1, momJ33_ser hJ hJ1]
  simp only [PyN3.cq]; push_cast; ring
theorem v3_BpJ : BpJ 3 J = J * PyN3.Bpr ρ := by
  rw [BpJ, PyN3.Bpr, h.e3, h.e6, (momJ3_ser hJ hJ1).2.1, momJ33_ser hJ hJ1]
  simp only [PyN3.cq]; push_cast; ring

theorem v3_N1sq : PyN3.N1 ρ ^ 2 = 1 / (1 + 2 * (J ^ 2 * PyN3.betaw ρ) ^ 2 + (J ^ 3 * PyN3.gamJ3 ρ) ^ 2) := by
  have hpos : 0 ≤ 1 + 2 * (J ^ 2 * PyN3.betaw ρ) ^ 2 + (J ^ 2 * J * PyN3.gamJ3 ρ) ^ 2 := by positivity
  rw [PyN3.N1, h.e1, h.e0]
  simp only [PyN3.cq, Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, div_one, one_mul, inv_pow,
    Real.sq_sqrt hpos]
  rw [one_div]; congr 1 <;> ring

theorem v3_X1 (hμ : PyN3.mu1 ρ ≠ 0) (hdet : PyN3.det ρ ≠ 0) :
    PyN3.X1 ρ = (PyN3.k0 ρ ^ 3 / PyN3.mu1 ρ - PyN3.betaw ρ / (Real.sqrt 3 * nthR ρ 3 ^ 2)) / J ^ 2 := by
  have hK : nthR ρ 3 ≠ 0 := by
    rw [h.e3]; have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN3.k0 ρ ≠ 0 := by
    rw [v3_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have haw : PyN3.aw ρ = Real.sqrt 2 * Real.sqrt 3 * PyN3.k0 ρ ^ 3 * nthR ρ 3 ^ 2 := by
    rw [PyN3.aw]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hD : PyN3.det ρ = (PyN3.mu1 ρ - PyN3.k1_ ρ * PyN3.hp ρ) * (PyN3.mu1 ρ - PyN3.k1_ ρ * PyN3.h1 ρ) -
      PyN3.k1_ ρ ^ 2 * PyN3.om ρ ^ 2 := by rw [PyN3.det]
  have hk1_ : PyN3.k1_ ρ = J ^ 2 * PyN3.k1w ρ := by rw [PyN3.k1_, h.e1]
  have hkey : PyN3.k0 ρ ^ 3 / PyN3.mu1 ρ - PyN3.betaw ρ / (Real.sqrt 3 * nthR ρ 3 ^ 2) = J ^ 2 * PyN3.X1 ρ := by
    rw [PyN3.betaw, PyN3.X1, h.e1, PyN3.s2]
    simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
    rw [haw]
    field_simp
    rw [hD, hk1_]
    ring
  rw [hkey]; field_simp

theorem v3_X2 (hμ : PyN3.mu1 ρ ≠ 0) (hdet : PyN3.det ρ ≠ 0) :
    PyN3.X2 ρ = (1 / PyN3.mu1 ρ - PyN3.gamJ3 ρ / (Real.sqrt 3 * PyN3.k0 ρ ^ 2 * nthR ρ 3 ^ 3)) / J ^ 2 := by
  have hK : nthR ρ 3 ≠ 0 := by
    rw [h.e3]; have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN3.k0 ρ ≠ 0 := by
    rw [v3_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hbJ3 : PyN3.bJ3 ρ = Real.sqrt 3 * PyN3.k0 ρ ^ 2 * nthR ρ 3 ^ 3 := by
    rw [PyN3.bJ3, PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  have hsN : PyN3.sN ρ = Real.sqrt 3 := by rw [PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  have hD : PyN3.det ρ = (PyN3.mu1 ρ - PyN3.k1_ ρ * PyN3.hp ρ) * (PyN3.mu1 ρ - PyN3.k1_ ρ * PyN3.h1 ρ) -
      PyN3.k1_ ρ ^ 2 * PyN3.om ρ ^ 2 := by rw [PyN3.det]
  have hk1_ : PyN3.k1_ ρ = J ^ 2 * PyN3.k1w ρ := by rw [PyN3.k1_, h.e1]
  have hkey : 1 / PyN3.mu1 ρ - PyN3.gamJ3 ρ / (Real.sqrt 3 * PyN3.k0 ρ ^ 2 * nthR ρ 3 ^ 3) = J ^ 2 * PyN3.X2 ρ := by
    rw [PyN3.gamJ3, PyN3.X2, h.e1, hsN, hbJ3]
    field_simp
    rw [hD, hk1_]
    ring
  rw [hkey]; field_simp

end vals4

end G2S1W
