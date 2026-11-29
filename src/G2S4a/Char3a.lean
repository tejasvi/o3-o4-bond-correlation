/-
G2S4a.Char3a (Phase 3 stage B, §2 and §4): the tools for N = 3. ℝ³ = Im ℍ and the rotations
cRot x : v ↦ x v x̄ (placed here, not in Quat, so that Quat and Char4 stay as compiled); the Legendre polynomials P_l,
with C̃_l = P_l at N = 3, P_{l+2}' - P_l' = (2l+3) P_{l+1} and P_l(1) = 1; the S² moments ∫ v₀^{2k} = 1/(2k+1); and the
identity (2l+1) ∫₀¹ P_l(c + (1-c)t²) dt = U_{2l}(x) for c = 2x² - 1, from one integration by parts (the derivative of
t P(c + (1-c)t²)), which gives the recurrence of U_{2l} in steps of two.
-/
import G2S4a.Char4

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion Polynomial

namespace G2S4a

open G2Kernel

/-! ### ℝ³ = Im ℍ -/

/-- v ↦ v₀ i + v₁ j + v₂ k -/
def imOf : Amb 3 →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp [PiLp.add_apply]
  map_smul' c v := by ext <;> simp [PiLp.smul_apply]

/-- q ↦ (q₁, q₂, q₃) -/
def imPr : ℍ →ₗ[ℝ] Amb 3 where
  toFun q := WithLp.toLp 2 (fun i : Fin 3 => qE q i.succ)
  map_add' p q := by ext i; simp [PiLp.add_apply]
  map_smul' c q := by ext i; simp [PiLp.smul_apply]

theorem imOf_apply (v : Amb 3) : imOf v = ⟨0, v 0, v 1, v 2⟩ := rfl
theorem re_imOf (v : Amb 3) : (imOf v).re = 0 := rfl
theorem imPr_apply_zero (q : ℍ) : imPr q 0 = q.imI := rfl
theorem imPr_apply_one (q : ℍ) : imPr q 1 = q.imJ := rfl
theorem imPr_apply_two (q : ℍ) : imPr q 2 = q.imK := rfl

theorem imPr_imOf (v : Amb 3) : imPr (imOf v) = v := by
  ext i
  fin_cases i <;> rfl

theorem imOf_imPr {q : ℍ} (hq : q.re = 0) : imOf (imPr q) = q := by
  ext
  · exact hq.symm
  · rfl
  · rfl
  · rfl

theorem imOf_inj {v w : Amb 3} (h : imOf v = imOf w) : v = w := by
  rw [← imPr_imOf v, h, imPr_imOf]

theorem norm_imOf (v : Amb 3) : ‖imOf v‖ = ‖v‖ := by
  rw [← LinearIsometryEquiv.norm_map qE (imOf v), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four,
    Fin.sum_univ_three]
  congr 1
  simp only [qE_apply_zero, qE_apply_one, qE_apply_two, qE_apply_three, imOf_apply]
  simp

theorem norm_imPr {q : ℍ} (hq : q.re = 0) : ‖imPr q‖ = ‖q‖ := by
  rw [← LinearIsometryEquiv.norm_map qE q, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four,
    Fin.sum_univ_three]
  congr 1
  simp only [qE_apply_zero, qE_apply_one, qE_apply_two, qE_apply_three, imPr_apply_zero, imPr_apply_one,
    imPr_apply_two, hq]
  simp

/-- conjugation keeps Im ℍ -/
theorem re_conj_eq_zero (p w : ℍ) (hw : w.re = 0) : (p * w * star p).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hw]
  ring

/-- ★ the rotation v ↦ x v x̄ of ℝ³ = Im ℍ -/
def cRot (x : Sph 4) : Amb 3 ≃ₗᵢ[ℝ] Amb 3 :=
  { toFun := fun v => imPr (qOf x * imOf v * star (qOf x))
    invFun := fun v => imPr (star (qOf x) * imOf v * qOf x)
    map_add' := fun v w => by simp only [map_add, mul_add, add_mul]
    map_smul' := fun c v => by simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
    left_inv := fun v => by
      show imPr (star (qOf x) * imOf (imPr (qOf x * imOf v * star (qOf x))) * qOf x) = v
      rw [imOf_imPr (re_conj_eq_zero _ _ (re_imOf v))]
      calc imPr (star (qOf x) * (qOf x * imOf v * star (qOf x)) * qOf x)
          = imPr ((star (qOf x) * qOf x) * imOf v * (star (qOf x) * qOf x)) := by congr 1; noncomm_ring
        _ = v := by rw [star_mul_self_of_norm (norm_qOf x), one_mul, mul_one, imPr_imOf]
    right_inv := fun v => by
      show imPr (qOf x * imOf (imPr (star (qOf x) * imOf v * qOf x)) * star (qOf x)) = v
      have h := re_conj_eq_zero (star (qOf x)) (imOf v) (re_imOf v)
      rw [star_star] at h
      rw [imOf_imPr h]
      calc imPr (qOf x * (star (qOf x) * imOf v * qOf x) * star (qOf x))
          = imPr ((qOf x * star (qOf x)) * imOf v * (qOf x * star (qOf x))) := by congr 1; noncomm_ring
        _ = v := by rw [self_mul_star_of_norm (norm_qOf x), one_mul, mul_one, imPr_imOf]
    norm_map' := fun v => by
      show ‖imPr (qOf x * imOf v * star (qOf x))‖ = ‖v‖
      rw [norm_imPr (re_conj_eq_zero _ _ (re_imOf v)), norm_mul, norm_mul, norm_star, norm_qOf, norm_imOf, one_mul,
        mul_one] }

theorem cRot_apply (x : Sph 4) (v : Amb 3) : cRot x v = imPr (qOf x * imOf v * star (qOf x)) := rfl

theorem imOf_cRot (x : Sph 4) (v : Amb 3) : imOf (cRot x v) = qOf x * imOf v * star (qOf x) :=
  imOf_imPr (re_conj_eq_zero _ _ (re_imOf v))

theorem imOf_cRot_symm (x : Sph 4) (v : Amb 3) : imOf ((cRot x).symm v) = star (qOf x) * imOf v * qOf x := by
  have h := re_conj_eq_zero (star (qOf x)) (imOf v) (re_imOf v)
  rw [star_star] at h
  exact imOf_imPr h

/-- ★ (cRot x)⁻¹ cRot y = cRot (x̄ y) -/
theorem cRot_symm_cRot (x y : Sph 4) (v : Amb 3) : (cRot x).symm (cRot y v) = cRot (qDiv x y) v := by
  apply imOf_inj
  rw [imOf_cRot_symm, imOf_cRot, imOf_cRot, qOf_qDiv, star_mul, star_star]
  noncomm_ring

theorem continuous_imOf : Continuous imOf := imOf.continuous_of_finiteDimensional

theorem continuous_imPr : Continuous imPr := imPr.continuous_of_finiteDimensional

theorem continuous_cRot : Continuous fun p : Sph 4 × Amb 3 => cRot p.1 p.2 := by
  have h : Continuous fun p : Sph 4 × Amb 3 => imPr (qOf p.1 * imOf p.2 * star (qOf p.1)) :=
    continuous_imPr.comp (((continuous_qOf.comp continuous_fst).mul (continuous_imOf.comp continuous_snd)).mul
      (continuous_star.comp (continuous_qOf.comp continuous_fst)))
  exact h

theorem cRot_conj (x y : Sph 4) :
    ((cRot y).trans (cRot x)).trans (cRot y).symm =
      cRot (sOf (star (qOf y) * qOf x * qOf y) (by simp [norm_qOf])) := by
  ext1 v
  apply imOf_inj
  show imOf ((cRot y).symm (cRot x (cRot y v))) = _
  rw [imOf_cRot_symm, imOf_cRot, imOf_cRot, imOf_cRot, qOf_sOf, star_mul, star_mul, star_star]
  noncomm_ring

/-- for x ∈ ℝ + ℝi: v · (x v x̄) = (x₀² - x₁²) + 2 x₁² v₀² on S² -/
theorem dot_cRot_torus (x : Sph 4) (hx : (qOf x).imJ = 0 ∧ (qOf x).imK = 0) (v : Sph 3) :
    dot v (rotS (cRot x) v) = ((qOf x).re ^ 2 - (qOf x).imI ^ 2) + 2 * (qOf x).imI ^ 2 * (v : Amb 3) 0 ^ 2 := by
  have hv : (v : Amb 3) 0 ^ 2 + (v : Amb 3) 1 ^ 2 + (v : Amb 3) 2 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere v
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hdot : dot v (rotS (cRot x) v) = ∑ i : Fin 3, (v : Amb 3) i * (cRot x (v : Amb 3)) i := by
    show @inner ℝ (Amb 3) _ (v : Amb 3) (cRot x (v : Amb 3)) = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    try exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hdot, Fin.sum_univ_three, cRot_apply]
  obtain ⟨h2, h3⟩ := hx
  simp only [imPr_apply_zero, imPr_apply_one, imPr_apply_two, imOf_apply]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, h2, h3]
  linear_combination ((qOf x).re ^ 2 - (qOf x).imI ^ 2) * hv

/-! ### The Legendre polynomials -/

/-- P_0 = 1, P_1 = X, (n+2) P_{n+2} = (2n+3) X P_{n+1} - (n+1) P_n -/
def legP : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.C (((n : ℝ) + 2)⁻¹) *
      ((2 * (n : ℝ[X]) + 3) * Polynomial.X * legP (n + 1) - ((n : ℝ[X]) + 1) * legP n)

theorem natCast_add_two_eq_C (n : ℕ) : ((n : ℝ[X]) + 2) = Polynomial.C ((n : ℝ) + 2) := by
  rw [map_add, Polynomial.C_eq_natCast, Polynomial.C_ofNat]

theorem legP_rec (n : ℕ) : ((n : ℝ[X]) + 2) * legP (n + 2) =
    (2 * (n : ℝ[X]) + 3) * Polynomial.X * legP (n + 1) - ((n : ℝ[X]) + 1) * legP n := by
  have h : ((n : ℝ[X]) + 2) * Polynomial.C (((n : ℝ) + 2)⁻¹) = 1 := by
    rw [natCast_add_two_eq_C n, ← Polynomial.C_mul, mul_inv_cancel₀ (by positivity), Polynomial.C_1]
  rw [legP, ← mul_assoc, h, one_mul]

/-- C̃_l = P_l at N = 3 -/
theorem CConc_three_eq : ∀ (l : ℕ) (t : ℝ), CConc 3 l t = (legP l).eval t
  | 0, t => by simp [CConc, legP]
  | 1, t => by simp [CConc, legP]
  | n + 2, t => by
    rw [CConc, CConc_three_eq (n + 1) t, CConc_three_eq n t, legP]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one]
    push_cast
    ring

theorem legP_deriv_aux : ∀ n : ℕ,
    Polynomial.derivative (legP (n + 1)) = ((n : ℝ[X]) + 1) * legP n + Polynomial.X * Polynomial.derivative (legP n) ∧
    Polynomial.X * Polynomial.derivative (legP (n + 1)) - Polynomial.derivative (legP n) =
      ((n : ℝ[X]) + 1) * legP (n + 1)
  | 0 => by
    refine ⟨?_, ?_⟩ <;> simp [legP]
  | n + 1 => by
    show Polynomial.derivative (legP (n + 2)) = (((n + 1 : ℕ) : ℝ[X]) + 1) * legP (n + 1) +
        Polynomial.X * Polynomial.derivative (legP (n + 1)) ∧
      Polynomial.X * Polynomial.derivative (legP (n + 2)) - Polynomial.derivative (legP (n + 1)) =
        (((n + 1 : ℕ) : ℝ[X]) + 1) * legP (n + 2)
    obtain ⟨hA, hB⟩ := legP_deriv_aux n
    have hr := legP_rec n
    have hd := congrArg Polynomial.derivative hr
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_natCast, Polynomial.derivative_ofNat,
      Polynomial.derivative_one] at hd
    have hne : ((n : ℝ[X]) + 2) ≠ 0 := by
      rw [natCast_add_two_eq_C n]
      exact Polynomial.C_ne_zero.mpr (by positivity)
    have hA' : Polynomial.derivative (legP (n + 2)) =
        (((n + 1 : ℕ) : ℝ[X]) + 1) * legP (n + 1) + Polynomial.X * Polynomial.derivative (legP (n + 1)) := by
      have h0 : ((n : ℝ[X]) + 2) * (Polynomial.derivative (legP (n + 2)) -
          ((((n + 1 : ℕ) : ℝ[X]) + 1) * legP (n + 1) + Polynomial.X * Polynomial.derivative (legP (n + 1)))) = 0 := by
        push_cast
        linear_combination hd + ((n : ℝ[X]) + 1) * hB
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
    refine ⟨hA', ?_⟩
    push_cast at hA' ⊢
    linear_combination Polynomial.X * hA' - hr + Polynomial.X * hB - hA

/-- P_{n+2}' - P_n' = (2n+3) P_{n+1} -/
theorem legP_deriv_diff (n : ℕ) : Polynomial.derivative (legP (n + 2)) - Polynomial.derivative (legP n) =
    (2 * (n : ℝ[X]) + 3) * legP (n + 1) := by
  have h1 : Polynomial.derivative (legP (n + 2)) = (((n + 1 : ℕ) : ℝ[X]) + 1) * legP (n + 1) +
      Polynomial.X * Polynomial.derivative (legP (n + 1)) := (legP_deriv_aux (n + 1)).1
  have h0 := (legP_deriv_aux n).2
  push_cast at h1
  linear_combination h1 + h0

theorem legP_eval_one (n : ℕ) : (legP n).eval 1 = 1 := by
  rw [← CConc_three_eq, CConc_one 3 (by norm_num)]

/-! ### The S² moments -/

theorem muMom_three (k : ℕ) : muMom 3 (2 * k) = 1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp [muMom_zero (N := 3) (by norm_num)]
  | succ k ih =>
    have e := muMom_succ2 (N := 3) (by norm_num) (2 * k)
    rw [ih] at e
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    push_cast at e ⊢
    have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [one_div_mul_cancel h2] at e
    rw [eq_div_iff (by positivity)]
    linear_combination e

/-- ∫_{S²} v₀^{2k} = 1/(2k+1) -/
theorem sphere3_moment (k : ℕ) : ∫ v : Sph 3, (v : Amb 3) 0 ^ (2 * k) ∂(omega 3) = 1 / (2 * (k : ℝ) + 1) := by
  have h := sphere_moment (N := 3) (by norm_num) (EuclideanSpace.single 0 1) (2 * k)
  rw [EuclideanSpace.norm_single, norm_one, one_pow, one_mul, muMom_three] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [EuclideanSpace.inner_single_left]

/-- ∫_{S²} p(v₀²) = ∫₀¹ p(t²) dt for a polynomial p -/
theorem sphere3_poly (p : ℝ[X]) :
    ∫ v : Sph 3, p.eval ((v : Amb 3) 0 ^ 2) ∂(omega 3) = ∫ t in (0 : ℝ)..1, p.eval (t ^ 2) := by
  have h3 := omega_isProbabilityMeasure 3 (by norm_num)
  simp only [Polynomial.eval_eq_sum_range]
  have hc : ∀ i : ℕ, Continuous fun v : Sph 3 => p.coeff i * ((v : Amb 3) 0 ^ 2) ^ i := fun i =>
    continuous_const.mul (((continuous_coord (N := 3) 0).pow 2).pow i)
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous_compact _ (hc i),
    intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  simp only [← pow_mul]
  rw [sphere3_moment, integral_pow]
  simp

/-! ### The integral identity -/

/-- the t-integral of P_l(c + (1-c)t²) -/
def tau (c : ℝ) (l : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, (legP l).eval (c + (1 - c) * t ^ 2)

theorem continuous_sq_path (c : ℝ) : Continuous fun t : ℝ => c + (1 - c) * t ^ 2 :=
  continuous_const.add (continuous_const.mul (continuous_pow 2))

/-- ∫₀¹ (Q(s) + 2(1-c)t² Q'(s)) dt = Q(1) for s = c + (1-c)t², by d/dt (t Q(s)) -/
theorem ibp_poly (c : ℝ) (Q : ℝ[X]) :
    ∫ t in (0 : ℝ)..1, (Q.eval (c + (1 - c) * t ^ 2) +
      2 * ((1 - c) * t ^ 2) * (Polynomial.derivative Q).eval (c + (1 - c) * t ^ 2)) = Q.eval 1 := by
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t * Q.eval (c + (1 - c) * t ^ 2))
      (Q.eval (c + (1 - c) * t ^ 2) + 2 * ((1 - c) * t ^ 2) * (Polynomial.derivative Q).eval (c + (1 - c) * t ^ 2))
      t := by
    intro t _
    have h1 := ((hp t).const_mul (1 - c)).const_add c
    have h2 := (Q.hasDerivAt (c + (1 - c) * t ^ 2)).comp t h1
    have h3 := (hasDerivAt_id t).mul h2
    refine h3.congr_deriv ?_
    simp only [id_eq, Function.comp_apply]
    ring
  have hcont : Continuous fun t : ℝ => Q.eval (c + (1 - c) * t ^ 2) +
      2 * ((1 - c) * t ^ 2) * (Polynomial.derivative Q).eval (c + (1 - c) * t ^ 2) :=
    (Q.continuous.comp (continuous_sq_path c)).add ((continuous_const.mul (continuous_const.mul (continuous_pow 2))).mul
      ((Polynomial.derivative Q).continuous.comp (continuous_sq_path c)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp

/-- (2l+5) τ_{l+2} - 2c (2l+3) τ_{l+1} + (2l+1) τ_l = 0 -/
theorem tau_rec (c : ℝ) (l : ℕ) :
    (2 * (l : ℝ) + 5) * tau c (l + 2) - 2 * c * (2 * (l : ℝ) + 3) * tau c (l + 1) + (2 * (l : ℝ) + 1) * tau c l = 0 := by
  have hi : ∀ p : ℝ[X], IntervalIntegrable (fun t => p.eval (c + (1 - c) * t ^ 2)) volume 0 1 :=
    fun p => (p.continuous.comp (continuous_sq_path c)).intervalIntegrable 0 1
  have key := ibp_poly c (legP (l + 2) - legP l)
  have e : ∀ t : ℝ, (legP (l + 2) - legP l).eval (c + (1 - c) * t ^ 2) +
      2 * ((1 - c) * t ^ 2) * (Polynomial.derivative (legP (l + 2) - legP l)).eval (c + (1 - c) * t ^ 2) =
      (2 * (l : ℝ) + 5) * (legP (l + 2)).eval (c + (1 - c) * t ^ 2) -
        2 * c * (2 * (l : ℝ) + 3) * (legP (l + 1)).eval (c + (1 - c) * t ^ 2) +
        (2 * (l : ℝ) + 1) * (legP l).eval (c + (1 - c) * t ^ 2) := by
    intro t
    have hr := congrArg (Polynomial.eval (c + (1 - c) * t ^ 2)) (legP_rec l)
    have hd := congrArg (Polynomial.eval (c + (1 - c) * t ^ 2)) (legP_deriv_diff l)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_natCast,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hr hd
    simp only [Polynomial.derivative_sub, Polynomial.eval_sub]
    linear_combination (2 * ((1 - c) * t ^ 2)) * hd - 2 * hr
  simp only [e] at key
  rw [intervalIntegral.integral_add (((hi _).const_mul _).sub ((hi _).const_mul _)) ((hi _).const_mul _),
    intervalIntegral.integral_sub ((hi _).const_mul _) ((hi _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Polynomial.eval_sub, legP_eval_one,
    legP_eval_one, sub_self] at key
  exact key

theorem Ucheb_two_step (n : ℕ) (x : ℝ) : Ucheb (n + 4) x = (4 * x ^ 2 - 2) * Ucheb (n + 2) x - Ucheb n x := by
  have h4 : Ucheb (n + 4) x = 2 * x * Ucheb (n + 3) x - Ucheb (n + 2) x := Ucheb_succ_succ (n + 2) x
  have h3 : Ucheb (n + 3) x = 2 * x * Ucheb (n + 2) x - Ucheb (n + 1) x := Ucheb_succ_succ (n + 1) x
  have h2 : Ucheb (n + 2) x = 2 * x * Ucheb (n + 1) x - Ucheb n x := Ucheb_succ_succ n x
  rw [h4, h3]
  linear_combination h2

theorem tau_zero (c : ℝ) : tau c 0 = 1 := by
  simp [tau, legP, intervalIntegral.integral_const]

theorem tau_one (c : ℝ) : tau c 1 = c + (1 - c) / 3 := by
  unfold tau
  simp only [legP, Polynomial.eval_X]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
    (((continuous_pow 2).intervalIntegrable 0 1).const_mul (1 - c)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  try ring

/-- ★ (2l+1) ∫₀¹ P_l(c + (1-c)t²) dt = U_{2l}(x) for c = 2x² - 1 -/
theorem tau_eq (x : ℝ) : ∀ l : ℕ, (2 * (l : ℝ) + 1) * tau (2 * x ^ 2 - 1) l = Ucheb (2 * l) x
  | 0 => by
    rw [tau_zero]
    simp [Ucheb_zero]
  | 1 => by
    have hU2 : Ucheb (2 * 1) x = 4 * x ^ 2 - 1 := by
      show 2 * x * (2 * x) - 1 = 4 * x ^ 2 - 1
      ring
    rw [tau_one, hU2]
    push_cast
    ring
  | l + 2 => by
    have h1 := tau_eq x (l + 1)
    have h0 := tau_eq x l
    have hr := tau_rec (2 * x ^ 2 - 1) l
    have hU : Ucheb (2 * (l + 2)) x = (4 * x ^ 2 - 2) * Ucheb (2 * (l + 1)) x - Ucheb (2 * l) x := by
      have h := Ucheb_two_step (2 * l) x
      have e1 : 2 * (l + 2) = 2 * l + 4 := by ring
      have e2 : 2 * (l + 1) = 2 * l + 2 := by ring
      rw [e1, e2]
      exact h
    rw [hU, ← h1, ← h0]
    push_cast
    linear_combination hr

end G2S4a
