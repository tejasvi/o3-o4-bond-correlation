/-
G2S1.W1Block (W1 of the Theorem 6.5 assembly): the four-state block of Appendix A.
e_0 = 1, e_110 = √N X, e_101 = √N σ_T·σ_B, e_011 = √N Y are orthonormal eigenvectors of K^{1/2} (eigenvalues √κ_0, √κ_1, √κ_1,
√κ_1), so ⟨e_i, T e_j⟩ = √κ_i ⟨e_i, V e_j⟩ √κ_j, and ⟨e_i, V e_j⟩ is a column integral (G2S1.W1Col): T_4 = D^{1/2} V_4 D^{1/2},
and the same for T_X and T_XY with (XV)_4 and (XYV)_4 (tex l.2688-2723).
-/
import G2S1.W1Col

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Definitions (Appendix A's notation) -/

/-- A, B, A', B' of Appendix A -/
def AJ (N : ℕ) (J : ℝ) : ℝ := (momJ N 0 J - momJ N 2 J) / ((N : ℝ) - 1)
def BJ (N : ℕ) (J : ℝ) : ℝ := ((N : ℝ) * momJ N 2 J - momJ N 0 J) / ((N : ℝ) - 1)
def ApJ (N : ℕ) (J : ℝ) : ℝ := (momJ N 1 J - momJ N 3 J) / ((N : ℝ) - 1)
def BpJ (N : ℕ) (J : ℝ) : ℝ := ((N : ℝ) * momJ N 3 J - momJ N 1 J) / ((N : ℝ) - 1)

/-- Z = σ_T·σ_B -/
def ZC (N : ℕ) : C(Col N, ℝ) := ⟨Zf, continuous_Zf⟩

/-- e_0 = 1, e_110 = √N X, e_101 = √N σ_T·σ_B, e_011 = √N Y (index 0, 1, 2, 3) -/
def eFn (N : ℕ) : Fin 4 → C(Col N, ℝ) := ![1, Real.sqrt N • XC N, Real.sqrt N • ZC N, Real.sqrt N • YC N]

def eL (N : ℕ) (i : Fin 4) : Lp ℝ 2 (mu3 N) := toL2 (mu3 N) (eFn N i)

/-- D = diag(κ_0, κ_1, κ_1, κ_1), κ_0 = k_0³, κ_1 = k_1² k_0 -/
def kap (N : ℕ) (J : ℝ) : Fin 4 → ℝ := ![momJ N 0 J ^ 3, momJ N 1 J ^ 2 * momJ N 0 J, momJ N 1 J ^ 2 * momJ N 0 J,
  momJ N 1 J ^ 2 * momJ N 0 J]

/-- V_4 (tex l.2697) -/
def V4 (N : ℕ) (J : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![momJ N 0 J ^ 2, Real.sqrt N * momJ N 0 J * momJ N 1 J, Real.sqrt N * momJ N 1 J ^ 2,
      Real.sqrt N * momJ N 0 J * momJ N 1 J;
    Real.sqrt N * momJ N 0 J * momJ N 1 J, N * momJ N 0 J * momJ N 2 J, N * momJ N 1 J * momJ N 2 J,
      N * momJ N 1 J ^ 2;
    Real.sqrt N * momJ N 1 J ^ 2, N * momJ N 1 J * momJ N 2 J,
      N * (N * AJ N J ^ 2 + 2 * AJ N J * BJ N J + BJ N J ^ 2), N * momJ N 1 J * momJ N 2 J;
    Real.sqrt N * momJ N 0 J * momJ N 1 J, N * momJ N 1 J ^ 2, N * momJ N 1 J * momJ N 2 J,
      N * momJ N 0 J * momJ N 2 J]

/-- (XV)_4 (tex l.2705) -/
def XV4 (N : ℕ) (J : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![momJ N 0 J * momJ N 1 J, Real.sqrt N * momJ N 0 J * momJ N 2 J, Real.sqrt N * momJ N 1 J * momJ N 2 J,
      Real.sqrt N * momJ N 1 J ^ 2;
    Real.sqrt N * momJ N 0 J * momJ N 2 J, N * momJ N 0 J * momJ N 3 J, N * momJ N 1 J * momJ N 3 J,
      N * momJ N 1 J * momJ N 2 J;
    Real.sqrt N * momJ N 1 J * momJ N 2 J, N * momJ N 1 J * momJ N 3 J,
      N * (N * AJ N J * ApJ N J + ApJ N J * BJ N J + AJ N J * BpJ N J + BJ N J * BpJ N J), N * momJ N 2 J ^ 2;
    Real.sqrt N * momJ N 1 J ^ 2, N * momJ N 1 J * momJ N 2 J, N * momJ N 2 J ^ 2, N * momJ N 1 J * momJ N 2 J]

/-- (XYV)_4 (tex l.2715) -/
def XYV4 (N : ℕ) (J : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![momJ N 1 J ^ 2, Real.sqrt N * momJ N 2 J * momJ N 1 J, Real.sqrt N * momJ N 2 J ^ 2,
      Real.sqrt N * momJ N 2 J * momJ N 1 J;
    Real.sqrt N * momJ N 2 J * momJ N 1 J, N * momJ N 3 J * momJ N 1 J, N * momJ N 3 J * momJ N 2 J,
      N * momJ N 2 J ^ 2;
    Real.sqrt N * momJ N 2 J ^ 2, N * momJ N 3 J * momJ N 2 J,
      N * (N * ApJ N J ^ 2 + 2 * ApJ N J * BpJ N J + BpJ N J ^ 2), N * momJ N 2 J * momJ N 3 J;
    Real.sqrt N * momJ N 2 J * momJ N 1 J, N * momJ N 2 J ^ 2, N * momJ N 2 J * momJ N 3 J,
      N * momJ N 3 J * momJ N 1 J]

/-! ### The states as monomials -/

def sc (N : ℕ) : Fin 4 → ℝ := ![1, Real.sqrt N, Real.sqrt N, Real.sqrt N]
def dX : Fin 4 → ℕ := ![0, 1, 0, 0]
def dZ : Fin 4 → ℕ := ![0, 0, 1, 0]
def dY : Fin 4 → ℕ := ![0, 0, 0, 1]

theorem eFn_apply (i : Fin 4) (x : Col N) : eFn N i x = sc N i * Xf x ^ dX i * Zf x ^ dZ i * Yf x ^ dY i := by
  fin_cases i <;> simp [eFn, sc, dX, dY, dZ, XC, YC, ZC]

theorem dZ_le (i : Fin 4) : dZ i ≤ 1 := by fin_cases i <;> decide

/-- the block integrals -/
theorem blockInt (hN : 2 ≤ N) (J : ℝ) (sX sY : ℕ) (i j : Fin 4) :
    ∫ x, eFn N i x * (Real.exp (J * (Xf x + Yf x)) * Xf x ^ sX * Yf x ^ sY * eFn N j x) ∂(mu3 N)
      = sc N i * sc N j * colVal N J (dX i + dX j + sX) (dY i + dY j + sY) (dZ i + dZ j) := by
  have e : ∀ x : Col N, eFn N i x * (Real.exp (J * (Xf x + Yf x)) * Xf x ^ sX * Yf x ^ sY * eFn N j x)
      = sc N i * sc N j * (Xf x ^ (dX i + dX j + sX) * Yf x ^ (dY i + dY j + sY) * Zf x ^ (dZ i + dZ j)
        * Real.exp (J * (Xf x + Yf x))) := by
    intro x
    rw [eFn_apply, eFn_apply]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul,
    col_mom hN J _ _ _ (by have := dZ_le i; have := dZ_le j; omega)]

/-! ### Moments at J = 0 and the link to k_l -/

theorem momJ_zero_J0 (hN : 0 < N) : momJ N 0 0 = 1 := by
  have := omega_isProbabilityMeasure N hN
  simp [momJ, dif_pos hN]

theorem momJ_one_J0 (hN : 0 < N) : momJ N 1 0 = 0 := by
  have hc : Continuous fun σ : Sph N => (σ : Amb N) ⟨0, hN⟩ := w1_coord_cont _
  have h := int_iso hN (reflC ⟨0, hN⟩) hc
  have e : ∀ σ : Sph N, ((sphMap (reflC ⟨0, hN⟩) σ : Sph N) : Amb N) ⟨0, hN⟩ = -(σ : Amb N) ⟨0, hN⟩ := by
    intro σ
    show (reflC ⟨0, hN⟩ (σ : Amb N)) ⟨0, hN⟩ = _
    rw [reflC_apply, if_pos rfl]
  simp only [e, integral_neg] at h
  simp only [momJ, dif_pos hN, pow_one, zero_mul, Real.exp_zero, mul_one]
  linarith

theorem momJ_two_J0 (hN : 2 ≤ N) : momJ N 2 0 = 1 / (N : ℝ) := by
  have hN0 : 0 < N := by omega
  have := omega_isProbabilityMeasure N hN0
  set z : Fin N := ⟨0, hN0⟩
  set o : Fin N := ⟨1, by omega⟩
  have hoz : o ≠ z := by simp [o, z, Fin.ext_iff]
  have hsw : ∫ σ, (σ : Amb N) z * (σ : Amb N) z * (fun _ : ℝ => (1 : ℝ)) ((σ : Amb N) z) ∂(omega N)
      = ∫ σ, (σ : Amb N) o * (σ : Amb N) o * (fun _ : ℝ => (1 : ℝ)) ((σ : Amb N) z) ∂(omega N) := by
    have hc : Continuous fun σ : Sph N => (σ : Amb N) o * (σ : Amb N) o * (1 : ℝ) :=
      ((w1_coord_cont o).mul (w1_coord_cont o)).mul continuous_const
    have h := int_iso hN0 (swapC z o) hc
    have e : ∀ σ : Sph N, ((sphMap (swapC z o) σ : Sph N) : Amb N) o * ((sphMap (swapC z o) σ : Sph N) : Amb N) o * (1 : ℝ)
        = (σ : Amb N) z * (σ : Amb N) z * 1 := by
      intro σ
      show (swapC z o (σ : Amb N)) o * (swapC z o (σ : Amb N)) o * (1 : ℝ) = _
      simp only [swapC_apply, Equiv.swap_apply_right]
    simp only [e] at h
    exact h
  have hd := coord_diag hN (f := fun _ : ℝ => (1 : ℝ)) continuous_const hoz
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hsw hd
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h2 : momJ N 2 0 = ∫ σ, (σ : Amb N) z * (σ : Amb N) z ∂(omega N) := by
    simp only [momJ, dif_pos hN0, zero_mul, Real.exp_zero, mul_one, sq]
    rfl
  rw [h2]
  rw [← hsw] at hd
  field_simp at hd ⊢
  linarith

theorem momJ_zero_eq (hN : 2 ≤ N) (J : ℝ) : momJ N 0 J = kConc N 0 J := by
  have hN0 : 0 < N := by omega
  rw [kConc_eq_integral hN 0 J (e0pt N hN0), momJ_eq hN0 0 J (e0pt N hN0)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  show dot σ (e0pt N hN0) ^ 0 * Real.exp (J * dot σ (e0pt N hN0))
    = Real.exp (J * dot (e0pt N hN0) σ) * CConc N 0 (dot (e0pt N hN0) σ)
  rw [dot_comm (e0pt N hN0) σ]
  simp [CConc]

theorem momJ_one_eq (hN : 2 ≤ N) (J : ℝ) : momJ N 1 J = kConc N 1 J := by
  have hN0 : 0 < N := by omega
  rw [kConc_eq_integral hN 1 J (e0pt N hN0), momJ_eq hN0 1 J (e0pt N hN0)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  show dot σ (e0pt N hN0) ^ 1 * Real.exp (J * dot σ (e0pt N hN0))
    = Real.exp (J * dot (e0pt N hN0) σ) * CConc N 1 (dot (e0pt N hN0) σ)
  rw [dot_comm (e0pt N hN0) σ]
  have h1 : CConc N 1 (dot σ (e0pt N hN0)) = dot σ (e0pt N hN0) := rfl
  rw [h1]
  ring

/-! ### Orthonormality -/

theorem inner_eL_toL2 (i : Fin 4) (g : C(Col N, ℝ)) :
    ⟪eL N i, toL2 (mu3 N) g⟫_ℝ = ∫ x, eFn N i x * g x ∂(mu3 N) := by
  rw [eL, inner_toL2_left]
  exact integral_congr_ae ((toL2_ae (mu3 N) g).mono fun x hx => by beta_reduce; rw [hx])

theorem eL_orthonormal (hN : 2 ≤ N) (i j : Fin 4) : ⟪eL N i, eL N j⟫_ℝ = if i = j then 1 else 0 := by
  have hN0 : 0 < N := by omega
  rw [show eL N j = toL2 (mu3 N) (eFn N j) from rfl, inner_eL_toL2]
  have e : ∀ x : Col N, eFn N i x * eFn N j x
      = eFn N i x * (Real.exp (0 * (Xf x + Yf x)) * Xf x ^ 0 * Yf x ^ 0 * eFn N j x) := by
    intro x
    simp
  rw [integral_congr_ae (Filter.Eventually.of_forall e), blockInt hN 0 0 0 i j]
  have m0 := momJ_zero_J0 hN0
  have m1 := momJ_one_J0 hN0
  have m2 := momJ_two_J0 hN
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN' : (N : ℝ) ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;> simp [sc, dX, dY, dZ, colVal, m0, m1, m2, hs] <;> field_simp <;> ring

/-! ### K^{1/2} on the states -/

theorem int_gHalf0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (x : Sph N) :
    ∫ w, gHalf N J x w ∂(omega N) = Real.sqrt (kConc N 0 J) := by
  have h := zonal_gHalf hN hJ 0 x x
  have hz : ∀ u v : Sph N, zonal N 0 u v = 1 := fun u v => by simp [zonal, dConc_zero, CConc]
  simp only [hz, one_mul, mul_one] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [gHalf]
  exact zser_symm _ _ _

theorem int_gHalf1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (x : Sph N) (k : Fin N) :
    ∫ w, gHalf N J x w * (w : Amb N) k ∂(omega N) = Real.sqrt (kConc N 1 J) * (x : Amb N) k := by
  set ek : Sph N := ⟨EuclideanSpace.single k 1, by simp⟩
  have h := zonal_gHalf hN hJ 1 ek x
  have hd : ∀ v : Sph N, dot ek v = (v : Amb N) k := by
    intro v
    rw [dot_comm]
    simp [dot, ek, EuclideanSpace.inner_single_right]
  have hz : ∀ v : Sph N, zonal N 1 ek v = (N : ℝ) * (v : Amb N) k := by
    intro v
    simp only [zonal, dConc_one hN, hd]
    rfl
  simp only [hz] at h
  have hN' : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2 : ∫ w, (N : ℝ) * (w : Amb N) k * gHalf N J w x ∂(omega N)
      = (N : ℝ) * ∫ w, gHalf N J x w * (w : Amb N) k ∂(omega N) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [gHalf]
    rw [zser_symm]
    ring
  rw [h2] at h
  have := mul_left_cancel₀ hN' (h.trans (by ring : Real.sqrt (kConc N 1 J) * ((N : ℝ) * (x : Amb N) k)
    = (N : ℝ) * (Real.sqrt (kConc N 1 J) * (x : Amb N) k)))
  exact this

theorem int_prod3 (F G H : Sph N → ℝ) :
    ∫ y, F (y 0) * G (y 1) * H (y 2) ∂(mu3 N)
      = (∫ w, F w ∂(omega N)) * (∫ w, G w ∂(omega N)) * (∫ w, H w ∂(omega N)) := by
  have h : ∫ y, ∏ τ : Fin 3, ![F, G, H] τ (y τ) ∂(Measure.pi fun _ : Fin 3 => omega N)
      = ∏ τ : Fin 3, ∫ w, ![F, G, H] τ w ∂(omega N) := integral_fintype_prod_eq_prod _
  simp only [Fin.prod_univ_three] at h
  exact h

theorem kerC_empty (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Col N) :
    kerC N J ∅ (x, y) = gHalf N J (x 0) (y 0) * gHalf N J (x 1) (y 1) * gHalf N J (x 2) (y 2) := by
  rw [kerC_apply hN hJ]
  simp [kerFn, rowK, Fin.prod_univ_three]

/-- the three products for a pair of rows -/
theorem kint_pair (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Col N) (F : Fin N → Col N → ℝ)
    (hF : ∀ y : Col N, ∀ k, F k y = gHalf N J (x 0) (y 0) * gHalf N J (x 1) (y 1) * gHalf N J (x 2) (y 2)
      * ((y 0 : Amb N) k * (y 1 : Amb N) k)) :
    ∫ y, ∑ k, F k y ∂(mu3 N) = Real.sqrt (kConc N 1 J) ^ 2 * Real.sqrt (kConc N 0 J) * dot (x 0) (x 1) := by
  have hN0 : 0 < N := by omega
  have := omega_isProbabilityMeasure N hN0
  have hJ0 := hJ.le
  rw [integral_finset_sum]
  · have e : ∀ k, ∫ y, F k y ∂(mu3 N) = (Real.sqrt (kConc N 1 J) * (x 0 : Amb N) k)
        * (Real.sqrt (kConc N 1 J) * (x 1 : Amb N) k) * Real.sqrt (kConc N 0 J) := by
      intro k
      have e1 : ∀ y : Col N, F k y = (gHalf N J (x 0) (y 0) * (y 0 : Amb N) k) * (gHalf N J (x 1) (y 1) * (y 1 : Amb N) k)
          * gHalf N J (x 2) (y 2) := fun y => by rw [hF]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall e1),
        int_prod3 (fun w => gHalf N J (x 0) w * (w : Amb N) k) (fun w => gHalf N J (x 1) w * (w : Amb N) k)
          (fun w => gHalf N J (x 2) w),
        int_gHalf1 hN hJ0, int_gHalf1 hN hJ0, int_gHalf0 hN hJ0]
    simp only [e]
    rw [show dot (x 0) (x 1) = ∑ k, (x 0 : Amb N) k * (x 1 : Amb N) k from inner_eq_sum _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro k _
    refine integrable_of_continuous_compact _ ?_
    have : F k = fun y : Col N => gHalf N J (x 0) (y 0) * gHalf N J (x 1) (y 1) * gHalf N J (x 2) (y 2)
        * ((y 0 : Amb N) k * (y 1 : Amb N) k) := funext fun y => hF y k
    rw [this]
    have hg : ∀ τ : Fin 3, Continuous fun y : Col N => gHalf N J (x τ) (y τ) := by
      intro τ
      have h1 : Continuous fun p : Col N × Col N => kerC N J ∅ p := (kerC N J ∅).continuous
      have hc := continuous_zser hN (sqk N J) (summable_sqk hN hJ0)
      exact hc.comp (continuous_const.prodMk (continuous_apply τ))
    exact (((hg 0).mul (hg 1)).mul (hg 2)).mul
      (((w1_coord_cont k).comp (continuous_apply 0)).mul ((w1_coord_cont k).comp (continuous_apply 1)))

end G2S1W
