/-
G2S4a.Spin (Phase 3 stage C, §3): complex coordinates on S³ = SU(2). For q = α + β j (α = re + i imI,
β = imJ + i imK): α(pq) = α(p) α(q) - β(p) conj β(q), β(pq) = α(p) β(q) + β(p) conj α(q), α(q̄) = conj α(q), β(q̄) = -β(q).
The complex moments ∫ α^p ᾱ^q β^r β̄^s dω = [p = q, r = s] p! r!/(p+r+1)!: the rotations u ↦ e^{iφ} u e^{-iθ} multiply α by
e^{i(φ-θ)} and β by e^{i(φ+θ)}, which kills the unbalanced monomials, and |α|² = u₀² + u₁² is uniform on [0,1]
(sphere4_poly) with the Beta integral for the balanced ones.
-/
import G2S4a.Hub

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Complex coordinates -/

/-- q = α + β j: α = re + i imI -/
def alphaQ (q : ℍ) : ℂ := ⟨q.re, q.imI⟩

/-- β = imJ + i imK -/
def betaQ (q : ℍ) : ℂ := ⟨q.imJ, q.imK⟩

theorem alphaQ_mul (p q : ℍ) : alphaQ (p * q) = alphaQ p * alphaQ q - betaQ p * conj (betaQ q) := by
  apply Complex.ext <;>
    simp only [alphaQ, betaQ, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Quaternion.re_mul, Quaternion.imI_mul] <;> ring

theorem betaQ_mul (p q : ℍ) : betaQ (p * q) = alphaQ p * betaQ q + betaQ p * conj (alphaQ q) := by
  apply Complex.ext <;>
    simp only [alphaQ, betaQ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem alphaQ_star (q : ℍ) : alphaQ (star q) = conj (alphaQ q) := by
  apply Complex.ext <;> simp [alphaQ]

theorem betaQ_star (q : ℍ) : betaQ (star q) = -betaQ q := by
  apply Complex.ext <;> simp [betaQ]

theorem normSq_alphaQ (q : ℍ) : Complex.normSq (alphaQ q) = q.re ^ 2 + q.imI ^ 2 := by
  simp only [alphaQ, Complex.normSq_apply]
  ring

theorem normSq_betaQ (q : ℍ) : Complex.normSq (betaQ q) = q.imJ ^ 2 + q.imK ^ 2 := by
  simp only [betaQ, Complex.normSq_apply]
  ring

theorem continuous_alphaQ : Continuous fun a : Sph 4 => alphaQ (qOf a) := by
  have h1 : Continuous fun a : Sph 4 => (qOf a).re := Quaternion.continuous_re.comp continuous_qOf
  have h2 : Continuous fun a : Sph 4 => (qOf a).imI := Quaternion.continuous_imI.comp continuous_qOf
  have e : (fun a : Sph 4 => alphaQ (qOf a)) = fun a => ((qOf a).re : ℂ) + ((qOf a).imI : ℂ) * Complex.I := by
    funext a
    apply Complex.ext <;> simp [alphaQ]
  rw [e]
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)

theorem continuous_betaQ : Continuous fun a : Sph 4 => betaQ (qOf a) := by
  have h1 : Continuous fun a : Sph 4 => (qOf a).imJ := Quaternion.continuous_imJ.comp continuous_qOf
  have h2 : Continuous fun a : Sph 4 => (qOf a).imK := Quaternion.continuous_imK.comp continuous_qOf
  have e : (fun a : Sph 4 => betaQ (qOf a)) = fun a => ((qOf a).imJ : ℂ) + ((qOf a).imK : ℂ) * Complex.I := by
    funext a
    apply Complex.ext <;> simp [betaQ]
  rw [e]
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)

/-- change of variables for ℂ-valued continuous integrands -/
theorem integral_comp_mpC {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (φ : X → X) (hφ : MeasurePreserving φ μ μ) (g : X → ℂ) (hg : Continuous g) :
    ∫ y, g (φ y) ∂μ = ∫ y, g y ∂μ := by
  have h := integral_map (μ := μ) hφ.measurable.aemeasurable (f := g) (by rw [hφ.map_eq]; exact hg.aestronglyMeasurable)
  rw [hφ.map_eq] at h
  exact h.symm

/-! ### The Beta integral -/

theorem beta_integral : ∀ (r p : ℕ),
    ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ r = (p.factorial * r.factorial : ℝ) / ((p + r + 1).factorial : ℝ)
  | 0, p => by
    simp only [pow_zero, mul_one]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero p), sub_zero, Nat.factorial_zero, add_zero,
      Nat.factorial_succ]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  | r + 1, p => by
    have e : ∀ x : ℝ, x ^ p * (1 - x) ^ (r + 1) = x ^ p * (1 - x) ^ r - x ^ (p + 1) * (1 - x) ^ r := fun x => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), beta_integral r p, beta_integral r (p + 1),
      show p + 1 + r + 1 = p + r + 1 + 1 by ring, show p + (r + 1) + 1 = p + r + 1 + 1 by ring,
      Nat.factorial_succ (p + r + 1), Nat.factorial_succ p, Nat.factorial_succ r]
    push_cast
    have h1 : ((p + r + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((p : ℝ) + r + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring

/-! ### Phase rotations -/

/-- the unit quaternion cos ψ + i sin ψ -/
def eI (ψ : ℝ) : Sph 4 :=
  sOf ⟨Real.cos ψ, Real.sin ψ, 0, 0⟩ (by
    have h : ‖(⟨Real.cos ψ, Real.sin ψ, 0, 0⟩ : ℍ)‖ * ‖(⟨Real.cos ψ, Real.sin ψ, 0, 0⟩ : ℍ)‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [Real.cos_sq_add_sin_sq]
    exact (mul_self_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (⟨Real.cos ψ, Real.sin ψ, 0, 0⟩ : ℍ)]))

theorem alphaQ_eI (ψ : ℝ) : alphaQ (qOf (eI ψ)) = Complex.exp (ψ * Complex.I) := by
  rw [eI, qOf_sOf, Complex.exp_mul_I]
  apply Complex.ext <;> simp [alphaQ, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem betaQ_eI (ψ : ℝ) : betaQ (qOf (eI ψ)) = 0 := by
  rw [eI, qOf_sOf]
  apply Complex.ext <;> simp [betaQ]

theorem qOf_qRot (a b u : Sph 4) : qOf (rotS (qRot a b) u) = qOf a * qOf u * star (qOf b) := by
  show qE.symm (qE (qOf a * qE.symm (u : Amb 4) * star (qOf b))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem alphaQ_rot (φ θ : ℝ) (u : Sph 4) :
    alphaQ (qOf (rotS (qRot (eI φ) (eI θ)) u)) = Complex.exp (φ * Complex.I) * conj (Complex.exp (θ * Complex.I)) *
      alphaQ (qOf u) := by
  rw [qOf_qRot, alphaQ_mul, alphaQ_mul, betaQ_star, alphaQ_star, alphaQ_eI, alphaQ_eI, betaQ_eI, betaQ_eI]
  simp only [neg_zero, map_zero, map_neg, mul_zero, sub_zero, zero_mul]
  ring

theorem betaQ_rot (φ θ : ℝ) (u : Sph 4) :
    betaQ (qOf (rotS (qRot (eI φ) (eI θ)) u)) = Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I) *
      betaQ (qOf u) := by
  rw [qOf_qRot, betaQ_mul, betaQ_mul, betaQ_star, alphaQ_star, alphaQ_eI, alphaQ_eI, betaQ_eI, betaQ_eI]
  simp only [neg_zero, mul_zero, zero_mul, zero_add, add_zero, Complex.conj_conj]
  ring

/-- the moment monomial -/
def momF (p q r s : ℕ) (a : Sph 4) : ℂ :=
  alphaQ (qOf a) ^ p * conj (alphaQ (qOf a)) ^ q * betaQ (qOf a) ^ r * conj (betaQ (qOf a)) ^ s

theorem continuous_momF (p q r s : ℕ) : Continuous (momF p q r s) := by
  unfold momF
  exact (((continuous_alphaQ.pow p).mul ((Complex.continuous_conj.comp continuous_alphaQ).pow q)).mul
    (continuous_betaQ.pow r)).mul ((Complex.continuous_conj.comp continuous_betaQ).pow s)

theorem integral_momF_rot (p q r s : ℕ) (φ θ : ℝ) :
    ∫ u, momF p q r s u ∂(omega 4) =
      ((Complex.exp (φ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ p *
        conj (Complex.exp (φ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ q *
        (Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I)) ^ r *
        conj (Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I)) ^ s) * ∫ u, momF p q r s u ∂(omega 4) := by
  have hmp : MeasurePreserving (rotS (qRot (eI φ) (eI θ))) (omega 4) (omega 4) := hSphereIso_holds 4 _
  conv_lhs => rw [← integral_comp_mpC _ hmp _ (continuous_momF p q r s)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show momF p q r s (rotS (qRot (eI φ) (eI θ)) u) = _ * momF p q r s u
  unfold momF
  rw [alphaQ_rot, betaQ_rot]
  simp only [map_mul, mul_pow]
  ring

theorem exp_pow_conj_pow (x : ℝ) (m n : ℕ) :
    Complex.exp (x * Complex.I) ^ m * conj (Complex.exp (x * Complex.I)) ^ n =
      Complex.exp ((x * ((m : ℝ) - n) : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem exp_mul_conj_exp (φ θ : ℝ) : Complex.exp (φ * Complex.I) * conj (Complex.exp (θ * Complex.I)) =
    Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem exp_mul_exp (φ θ : ℝ) : Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I) =
    Complex.exp (((φ + θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem factor_eq (p q r s : ℕ) (φ θ : ℝ) :
    (Complex.exp (φ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ p *
      conj (Complex.exp (φ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ q *
      (Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I)) ^ r *
      conj (Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I)) ^ s =
    Complex.exp ((((φ - θ) * ((p : ℝ) - q) + (φ + θ) * ((r : ℝ) - s) : ℝ) : ℂ) * Complex.I) := by
  rw [exp_mul_conj_exp, exp_mul_exp]
  rw [show ∀ X Y Z W : ℂ, X * Y * Z * W = (X * Y) * (Z * W) from fun X Y Z W => by ring]
  rw [exp_pow_conj_pow, exp_pow_conj_pow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- ★ the complex moments of S³ -/
theorem cplx_moment (p q r s : ℕ) :
    ∫ w : Sph 4, alphaQ (qOf w) ^ p * conj (alphaQ (qOf w)) ^ q * betaQ (qOf w) ^ r *
      conj (betaQ (qOf w)) ^ s ∂(omega 4) =
      if p = q ∧ r = s then ((p.factorial * r.factorial : ℕ) : ℂ) / ((p + r + 1).factorial : ℂ) else 0 := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  show ∫ w, momF p q r s w ∂(omega 4) = _
  split_ifs with hpq
  · obtain ⟨rfl, rfl⟩ := hpq
    have e : ∀ w : Sph 4, momF p p r r w =
        ((((qOf w).re ^ 2 + (qOf w).imI ^ 2) ^ p * (1 - ((qOf w).re ^ 2 + (qOf w).imI ^ 2)) ^ r : ℝ) : ℂ) := by
      intro w
      have h1 := sum_sq_qOf w
      have e0 : momF p p r r w = (alphaQ (qOf w) * conj (alphaQ (qOf w))) ^ p *
          (betaQ (qOf w) * conj (betaQ (qOf w))) ^ r := by
        unfold momF
        ring
      rw [e0, Complex.mul_conj, Complex.mul_conj, normSq_alphaQ, normSq_betaQ,
        show (qOf w).imJ ^ 2 + (qOf w).imK ^ 2 = 1 - ((qOf w).re ^ 2 + (qOf w).imI ^ 2) by linarith]
      push_cast
      ring
    simp only [e]
    rw [integral_complex_ofReal]
    have hp := sphere4_poly (Polynomial.X ^ p * (1 - Polynomial.X) ^ r)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one] at hp
    have hq : ∀ u : Sph 4, (u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2 = (qOf u).re ^ 2 + (qOf u).imI ^ 2 := fun u => rfl
    simp only [hq] at hp
    rw [hp, beta_integral r p]
    push_cast
    ring
  · have key : ∀ φ θ : ℝ, (φ - θ) * ((p : ℝ) - q) + (φ + θ) * ((r : ℝ) - s) = Real.pi →
        ∫ w, momF p q r s w ∂(omega 4) = 0 := by
      intro φ θ hφθ
      have hI := integral_momF_rot p q r s φ θ
      rw [factor_eq, hφθ, Complex.exp_pi_mul_I] at hI
      have h2 : (2 : ℂ) * ∫ w, momF p q r s w ∂(omega 4) = 0 := by linear_combination hI
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    by_cases h1 : p = q
    · have h2 : r ≠ s := fun h => hpq ⟨h1, h⟩
      have hrs : ((r : ℝ) - s) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
      refine key (Real.pi / ((r : ℝ) - s) / 2) (Real.pi / ((r : ℝ) - s) / 2) ?_
      have e1 : Real.pi / ((r : ℝ) - s) / 2 + Real.pi / ((r : ℝ) - s) / 2 = Real.pi / ((r : ℝ) - s) := by ring
      rw [h1, sub_self, sub_self, zero_mul, zero_add, e1, div_mul_cancel₀ _ hrs]
    · have hpq' : ((p : ℝ) - q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
      refine key (Real.pi / ((p : ℝ) - q) / 2) (-(Real.pi / ((p : ℝ) - q) / 2)) ?_
      have e1 : Real.pi / ((p : ℝ) - q) / 2 - -(Real.pi / ((p : ℝ) - q) / 2) = Real.pi / ((p : ℝ) - q) := by ring
      have e2 : Real.pi / ((p : ℝ) - q) / 2 + -(Real.pi / ((p : ℝ) - q) / 2) = 0 := by ring
      rw [e1, e2, zero_mul, add_zero, div_mul_cancel₀ _ hpq']

end G2S4a
