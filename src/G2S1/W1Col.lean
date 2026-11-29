/-
G2S1.W1Col (W1 of the Theorem 6.5 assembly): the column integrals ∫ X^p Y^q Z^r e^{J(X+Y)} dμ_3, r ≤ 2
, tools). X = σ_T·σ_M, Y = σ_M·σ_B, Z = σ_T·σ_B; σ_M is integrated outside, σ_B and σ_T inside, with the
moments of W1Sphere.
-/
import G2S1.W1Sphere

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- m_p(J) = E[X^p e^{JX}], X a coordinate of a uniform point of S^{N-1} (k_0 = m_0, k_1 = m_1 in Appendix A) -/
def momJ (N p : ℕ) (J : ℝ) : ℝ :=
  if h : 0 < N then ∫ σ : Sph N, (σ : Amb N) ⟨0, h⟩ ^ p * Real.exp (J * (σ : Amb N) ⟨0, h⟩) ∂(omega N) else 0

theorem cont_powexp (p : ℕ) (J : ℝ) : Continuous fun t : ℝ => t ^ p * Real.exp (J * t) :=
  (continuous_pow p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

theorem momJ_eq (hN : 0 < N) (p : ℕ) (J : ℝ) (m : Sph N) :
    momJ N p J = ∫ σ, dot σ m ^ p * Real.exp (J * dot σ m) ∂(omega N) := by
  rw [momJ, dif_pos hN, ← sph_indep hN (cont_powexp p J) (e0pt N hN) m]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  show (σ : Amb N) ⟨0, hN⟩ ^ p * Real.exp (J * (σ : Amb N) ⟨0, hN⟩)
    = dot σ (e0pt N hN) ^ p * Real.exp (J * dot σ (e0pt N hN))
  rw [dot_e0pt]

/-- Z = σ_T · σ_B -/
def Zf (x : Col N) : ℝ := dot (x 0) (x 2)

theorem continuous_Zf : Continuous (Zf : Col N → ℝ) := by
  unfold Zf dot
  exact (continuous_subtype_val.comp (continuous_apply 0)).inner (continuous_subtype_val.comp (continuous_apply 2))

/-- the column (a, m, b) as the Fubini maps produce it -/
def colx (m a b : Sph N) : Col N := Fin.insertNth (1 : Fin 3) m (MeasurableEquiv.finTwoArrow.symm (a, b))

theorem colx_0 (m a b : Sph N) : colx m a b 0 = a := rfl
theorem colx_1 (m a b : Sph N) : colx m a b 1 = m := rfl
theorem colx_2 (m a b : Sph N) : colx m a b 2 = b := rfl

/-- Fubini on a column: σ_M outside, then σ_T, then σ_B -/
theorem col_fubini (hN : 0 < N) (F : Col N → ℝ) (hF : Continuous F) :
    ∫ x, F x ∂(mu3 N) = ∫ m, ∫ a, ∫ b, F (colx m a b) ∂(omega N) ∂(omega N) ∂(omega N) := by
  have := omega_isProbabilityMeasure N hN
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Sph N) 1
  have hmp : MeasurePreserving e (mu3 N) ((omega N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => omega N) 1
  have hmp' := MeasurePreserving.symm e hmp
  have hint : Integrable (fun p => F (e.symm p)) ((omega N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_compact _ hF)
  rw [← hmp'.integral_comp e.symm.measurableEmbedding F, integral_prod _ hint]
  refine integral_congr_ae (hint.prod_right_ae.mono fun m hm => ?_)
  let e2 := MeasurableEquiv.finTwoArrow (α := Sph N)
  have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin 2 => omega N) ((omega N).prod (omega N)) :=
    measurePreserving_finTwoArrow (omega N)
  have hmp2' := MeasurePreserving.symm e2 hmp2
  have hint2 : Integrable (fun q => F (e.symm (m, e2.symm q))) ((omega N).prod (omega N)) :=
    (hmp2'.integrable_comp_emb e2.symm.measurableEmbedding).mpr hm
  beta_reduce
  rw [← hmp2'.integral_comp e2.symm.measurableEmbedding (fun z => F (e.symm (m, z))), integral_prod _ hint2]
  rfl

/-! ### The inner integrals -/

/-- the values of the inner (σ_B) integral: r = 0, 1, 2 -/
def innerVal (N : ℕ) (J : ℝ) (q r : ℕ) (t : ℝ) : ℝ :=
  match r with
  | 0 => momJ N q J
  | 1 => t * momJ N (q + 1) J
  | _ => (momJ N q J - momJ N (q + 2) J) / ((N : ℝ) - 1)
      + ((N : ℝ) * momJ N (q + 2) J - momJ N q J) / ((N : ℝ) - 1) * t ^ 2

theorem inner_b (hN : 2 ≤ N) (J : ℝ) (m a : Sph N) (q r : ℕ) (hr : r ≤ 2) :
    ∫ b, dot m b ^ q * dot a b ^ r * Real.exp (J * dot m b) ∂(omega N) = innerVal N J q r (dot a m) := by
  have hN0 : 0 < N := by omega
  have hdm : ∀ b : Sph N, dot m b = dot b m := fun b => dot_comm m b
  have hda : ∀ b : Sph N, dot a b = ⟪(b : Amb N), (a : Amb N)⟫_ℝ := fun b => by rw [dot_comm]; rfl
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · simp only [innerVal, pow_zero, mul_one]
    rw [momJ_eq hN0 q J m]
    exact integral_congr_ae (Filter.Eventually.of_forall fun b => by simp only [hdm])
  · have h := sph_vec hN0 (cont_powexp q J) m (a : Amb N)
    simp only [innerVal]
    have e : ∀ b : Sph N, dot m b ^ q * dot a b ^ 1 * Real.exp (J * dot m b)
        = ⟪(b : Amb N), (a : Amb N)⟫_ℝ * (dot b m ^ q * Real.exp (J * dot b m)) := by
      intro b
      rw [hdm, hda]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), h, momJ_eq hN0 (q + 1) J m]
    have e2 : ∀ b : Sph N, dot b m * (dot b m ^ q * Real.exp (J * dot b m)) = dot b m ^ (q + 1) * Real.exp (J * dot b m) :=
      fun b => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e2)]
    rfl
  · have h := sph_mat hN (cont_powexp q J) m (a : Amb N) (a : Amb N)
    simp only [innerVal]
    have e : ∀ b : Sph N, dot m b ^ q * dot a b ^ 2 * Real.exp (J * dot m b)
        = ⟪(b : Amb N), (a : Amb N)⟫_ℝ * ⟪(b : Amb N), (a : Amb N)⟫_ℝ * (dot b m ^ q * Real.exp (J * dot b m)) := by
      intro b
      rw [hdm, hda]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), h]
    have e2 : ∀ b : Sph N, dot b m ^ 2 * (dot b m ^ q * Real.exp (J * dot b m)) = dot b m ^ (q + 2) * Real.exp (J * dot b m) :=
      fun b => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e2), ← momJ_eq hN0 q J m, ← momJ_eq hN0 (q + 2) J m,
      w1_inner_self a]
    have hdot : ⟪(a : Amb N), (m : Amb N)⟫_ℝ = dot a m := rfl
    rw [hdot]
    ring

/-- the column integral values -/
def colVal (N : ℕ) (J : ℝ) (p q r : ℕ) : ℝ :=
  match r with
  | 0 => momJ N p J * momJ N q J
  | 1 => momJ N (p + 1) J * momJ N (q + 1) J
  | _ => (momJ N q J - momJ N (q + 2) J) / ((N : ℝ) - 1) * momJ N p J
      + ((N : ℝ) * momJ N (q + 2) J - momJ N q J) / ((N : ℝ) - 1) * momJ N (p + 2) J

theorem outer_a (hN : 2 ≤ N) (J : ℝ) (m : Sph N) (p q r : ℕ) (hr : r ≤ 2) :
    ∫ a, dot a m ^ p * Real.exp (J * dot a m) * innerVal N J q r (dot a m) ∂(omega N) = colVal N J p q r := by
  have hN0 : 0 < N := by omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · simp only [innerVal, colVal]
    rw [integral_mul_const, ← momJ_eq hN0 p J m]
  · simp only [innerVal, colVal]
    have e : ∀ a : Sph N, dot a m ^ p * Real.exp (J * dot a m) * (dot a m * momJ N (q + 1) J)
        = momJ N (q + 1) J * (dot a m ^ (p + 1) * Real.exp (J * dot a m)) := fun a => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul, ← momJ_eq hN0 (p + 1) J m]
    ring
  · simp only [innerVal, colVal]
    set α := (momJ N q J - momJ N (q + 2) J) / ((N : ℝ) - 1)
    set β := ((N : ℝ) * momJ N (q + 2) J - momJ N q J) / ((N : ℝ) - 1)
    have e : ∀ a : Sph N, dot a m ^ p * Real.exp (J * dot a m) * (α + β * dot a m ^ 2)
        = α * (dot a m ^ p * Real.exp (J * dot a m)) + β * (dot a m ^ (p + 2) * Real.exp (J * dot a m)) :=
      fun a => by ring
    have c1 : Continuous fun a : Sph N => α * (dot a m ^ p * Real.exp (J * dot a m)) :=
      continuous_const.mul ((cont_powexp p J).comp (w1_dot_cont m))
    have c2 : Continuous fun a : Sph N => β * (dot a m ^ (p + 2) * Real.exp (J * dot a m)) :=
      continuous_const.mul ((cont_powexp (p + 2) J).comp (w1_dot_cont m))
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add (w1_integrable hN0 c1) (w1_integrable hN0 c2),
      integral_const_mul, integral_const_mul, ← momJ_eq hN0 p J m, ← momJ_eq hN0 (p + 2) J m]

/-- **the column integrals** -/
theorem col_mom (hN : 2 ≤ N) (J : ℝ) (p q r : ℕ) (hr : r ≤ 2) :
    ∫ x, Xf x ^ p * Yf x ^ q * Zf x ^ r * Real.exp (J * (Xf x + Yf x)) ∂(mu3 N) = colVal N J p q r := by
  have hN0 : 0 < N := by omega
  have := omega_isProbabilityMeasure N hN0
  have hF : Continuous fun x : Col N => Xf x ^ p * Yf x ^ q * Zf x ^ r * Real.exp (J * (Xf x + Yf x)) :=
    ((continuous_Xf.pow p).mul (continuous_Yf.pow q)).mul (continuous_Zf.pow r) |>.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_Xf.add continuous_Yf)))
  rw [col_fubini hN0 _ hF]
  have hin : ∀ m a : Sph N, ∫ b, Xf (colx m a b) ^ p * Yf (colx m a b) ^ q * Zf (colx m a b) ^ r
      * Real.exp (J * (Xf (colx m a b) + Yf (colx m a b))) ∂(omega N)
      = dot a m ^ p * Real.exp (J * dot a m) * innerVal N J q r (dot a m) := by
    intro m a
    have e : ∀ b : Sph N, Xf (colx m a b) ^ p * Yf (colx m a b) ^ q * Zf (colx m a b) ^ r
        * Real.exp (J * (Xf (colx m a b) + Yf (colx m a b)))
        = dot a m ^ p * Real.exp (J * dot a m) * (dot m b ^ q * dot a b ^ r * Real.exp (J * dot m b)) := by
      intro b
      simp only [Xf, Yf, Zf, colx_0, colx_1, colx_2]
      rw [mul_add, Real.exp_add]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul, inner_b hN J m a q r hr]
  simp_rw [hin, outer_a hN J _ p q r hr]
  simp

end G2S1W
