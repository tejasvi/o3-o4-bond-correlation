/-
G2S4a.RacA (Phase 3 stage C, §1 (A)): the invariance step. With ι_3 written by vertex_integral_Lf,
Fubini and the Haar invariance of Measure.pi (omega 4) under left translation by g⁻¹ in every coordinate remove g:
the spinors move by the SU(2) matrix of g⁻¹ (spin (g w) = U_g spin w, also at rJ), the three other vertex tensors are
invariant (brk is), and Lf ξ (U_g⁻¹ z) g = Lf ξ z 1. So the vertex-3 tensor is replaced by the product of powers of three
fixed linear forms.
-/
import G2S4a.RacB2

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### The SU(2) action on spinors -/

/-- the matrix of a quaternion acting on C² -/
def uActQ (q : ℍ) (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![alphaQ q * z 0 + betaQ q * z 1, -conj (betaQ q) * z 0 + conj (alphaQ q) * z 1]

/-- the spinor of a quaternion -/
def spinQ (q : ℍ) : Fin 2 → ℂ := ![alphaQ q, -conj (betaQ q)]

theorem spinQ_mul (p q : ℍ) : spinQ (p * q) = uActQ p (spinQ q) := by
  funext i
  fin_cases i
  · simp only [spinQ, uActQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, alphaQ_mul, Fin.zero_eta]
    ring
  · simp only [spinQ, uActQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, betaQ_mul, map_add, map_mul,
      Complex.conj_conj, Fin.mk_one]
    ring

theorem uActQ_mul (p q : ℍ) (z : Fin 2 → ℂ) : uActQ p (uActQ q z) = uActQ (p * q) z := by
  funext i
  fin_cases i
  · simp only [uActQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, alphaQ_mul, betaQ_mul, Fin.zero_eta]
    ring
  · simp only [uActQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, alphaQ_mul, betaQ_mul, map_add,
      map_sub, map_mul, map_neg, Complex.conj_conj, Fin.mk_one]
    ring

theorem uActQ_one (z : Fin 2 → ℂ) : uActQ 1 z = z := by
  have ha : alphaQ 1 = 1 := by apply Complex.ext <;> simp [alphaQ]
  have hb : betaQ 1 = 0 := by apply Complex.ext <;> simp [betaQ]
  funext i
  fin_cases i <;> simp [uActQ, ha, hb]

theorem alphaQ_conj_add (q : ℍ) (hq : ‖q‖ = 1) :
    alphaQ q * conj (alphaQ q) + betaQ q * conj (betaQ q) = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj, normSq_alphaQ, normSq_betaQ]
  have h : q.re ^ 2 + q.imI ^ 2 + (q.imJ ^ 2 + q.imK ^ 2) = 1 := by
    have h1 : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
    rw [Quaternion.normSq_def'] at h1
    linarith
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h

theorem brk_uActQ (q : ℍ) (hq : ‖q‖ = 1) (z z' : Fin 2 → ℂ) : brk (uActQ q z) (uActQ q z') = brk z z' := by
  have hn := alphaQ_conj_add q hq
  simp only [brk, uActQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (z 0 * z' 1 - z 1 * z' 0) * hn

theorem iotaB_uActQ (q : ℍ) (hq : ‖q‖ = 1) (l1 l2 l3 : ℕ) (z1 z2 z3 : Fin 2 → ℂ) :
    iotaB l1 l2 l3 (uActQ q z1) (uActQ q z2) (uActQ q z3) = iotaB l1 l2 l3 z1 z2 z3 := by
  unfold iotaB
  rw [brk_uActQ q hq, brk_uActQ q hq, brk_uActQ q hq]

theorem spin_lmul (g w : Sph 4) : spin (lmul g w) = uActQ (qOf g) (spin w) := by
  show spinQ (qOf (lmul g w)) = uActQ (qOf g) (spinQ (qOf w))
  rw [qOf_lmul, spinQ_mul]

theorem spin_rJ_lmul (g w : Sph 4) : spin (rJ (lmul g w)) = uActQ (qOf g) (spin (rJ w)) := by
  show spinQ (qOf (rJ (lmul g w))) = uActQ (qOf g) (spinQ (qOf (rJ w)))
  rw [qOf_rJ, qOf_lmul, mul_assoc, spinQ_mul, ← qOf_rJ]

/-- the inverse point -/
def ginv (g : Sph 4) : Sph 4 := sOf (star (qOf g)) (by rw [norm_star, norm_qOf])

theorem qOf_ginv (g : Sph 4) : qOf (ginv g) = star (qOf g) := qOf_sOf _ _

theorem Lf_uAct (ξ z : Fin 2 → ℂ) (g : Sph 4) :
    Lf ξ z g = conj (ξ 0) * uActQ (qOf g) z 0 + conj (ξ 1) * uActQ (qOf g) z 1 := by
  simp only [Lf, uActQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem Lf_ginv (ξ z : Fin 2 → ℂ) (g : Sph 4) : Lf ξ (uActQ (qOf (ginv g)) z) g = Lf ξ z one4 := by
  rw [Lf_uAct, Lf_uAct, uActQ_mul, qOf_ginv, qOf_one4, uActQ_one]
  have hu : qOf g * star (qOf g) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_qOf, one_mul]
    rfl
  rw [hu, uActQ_one]

theorem norm_qOf_ginv (g : Sph 4) : ‖qOf (ginv g)‖ = 1 := norm_qOf _

/-! ### The invariance identity -/

/-- the first three vertex tensors of Yfun -/
def Y3fun (a b c d e f : ℕ) (w : Fin 6 → Sph 4) : ℂ :=
  iotaB a b c (spin (rJ (w 0))) (spin (rJ (w 1))) (spin (rJ (w 2))) *
    iotaB a e f (spin (w 0)) (spin (rJ (w 4))) (spin (rJ (w 5))) * iotaB d b f (spin (rJ (w 3))) (spin (w 1)) (spin (w 5))

theorem Yfun_eq_Y3 (a b c d e f : ℕ) (w : Fin 6 → Sph 4) :
    Yfun a b c d e f w = Y3fun a b c d e f w * iotaB d e c (spin (w 3)) (spin (w 4)) (spin (w 2)) := rfl

theorem continuous_Y3fun (a b c d e f : ℕ) : Continuous (Y3fun a b c d e f) := by
  have cs : ∀ i : Fin 6, Continuous fun w : Fin 6 → Sph 4 => spin (w i) :=
    fun i => continuous_spin.comp (continuous_apply i)
  have cj : ∀ i : Fin 6, Continuous fun w : Fin 6 → Sph 4 => spin (rJ (w i)) :=
    fun i => continuous_spin.comp (continuous_rJ.comp (continuous_apply i))
  unfold Y3fun
  exact ((continuous_iotaB _ _ _ (cj 0) (cj 1) (cj 2)).mul (continuous_iotaB _ _ _ (cs 0) (cj 4) (cj 5))).mul
    (continuous_iotaB _ _ _ (cj 3) (cs 1) (cs 5))

theorem continuous_Lf' {X : Type*} [TopologicalSpace X] (ξ : Fin 2 → ℂ) {z : X → Fin 2 → ℂ} {g : X → Sph 4}
    (hz : Continuous z) (hg : Continuous g) : Continuous fun p => Lf ξ (z p) (g p) := by
  unfold Lf
  have ca : Continuous fun p => alphaQ (qOf (g p)) := continuous_alphaQ.comp hg
  have cb : Continuous fun p => betaQ (qOf (g p)) := continuous_betaQ.comp hg
  have z0 : Continuous fun p => z p 0 := (continuous_apply 0).comp hz
  have z1 : Continuous fun p => z p 1 := (continuous_apply 1).comp hz
  exact (continuous_const.mul ((ca.mul z0).add (cb.mul z1))).add
    (continuous_const.mul (((Complex.continuous_conj.comp cb).neg.mul z0).add ((Complex.continuous_conj.comp ca).mul z1)))

/-- ★ (A) the invariance identity -/
theorem Yint_invariance (a b c d e f : ℕ) (ξ : Fin 3 → Fin 2 → ℂ) :
    (Cvert d e c : ℂ) * conj (iotaB d e c (ξ 0) (ξ 1) (ξ 2)) * Yint a b c d e f =
      ∫ w, Y3fun a b c d e f w * (Lf (ξ 0) (spin (w 3)) one4 ^ d * Lf (ξ 1) (spin (w 4)) one4 ^ e *
        Lf (ξ 2) (spin (w 2)) one4 ^ c) ∂(Measure.pi fun _ : Fin 6 => omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  -- the integrand with g
  obtain ⟨F, hFdef⟩ : ∃ F : (Fin 6 → Sph 4) → Sph 4 → ℂ, F = fun w g => Y3fun a b c d e f w *
      (Lf (ξ 0) (spin (w 3)) g ^ d * Lf (ξ 1) (spin (w 4)) g ^ e * Lf (ξ 2) (spin (w 2)) g ^ c) := ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    rw [hFdef]
    have cw : Continuous fun p : (Fin 6 → Sph 4) × Sph 4 => p.1 := continuous_fst
    have cg : Continuous fun p : (Fin 6 → Sph 4) × Sph 4 => p.2 := continuous_snd
    have cs : ∀ i : Fin 6, Continuous fun p : (Fin 6 → Sph 4) × Sph 4 => spin (p.1 i) :=
      fun i => continuous_spin.comp ((continuous_apply i).comp cw)
    exact ((continuous_Y3fun a b c d e f).comp cw).mul ((((continuous_Lf' (ξ 0) (cs 3) cg).pow d).mul
      ((continuous_Lf' (ξ 1) (cs 4) cg).pow e)).mul ((continuous_Lf' (ξ 2) (cs 2) cg).pow c))
  -- step 1: ι_3 by the vertex integral
  have hstep1 : (Cvert d e c : ℂ) * conj (iotaB d e c (ξ 0) (ξ 1) (ξ 2)) * Yint a b c d e f =
      ∫ w, ∫ g, F w g ∂(omega 4) ∂(Measure.pi fun _ : Fin 6 => omega 4) := by
    unfold Yint
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hv := vertex_integral_Lf ![d, e, c] ξ ![spin (w 3), spin (w 4), spin (w 2)]
    simp only [Fin.prod_univ_three, Matrix.cons_val] at hv
    show (Cvert d e c : ℂ) * conj (iotaB d e c (ξ 0) (ξ 1) (ξ 2)) * Yfun a b c d e f w = ∫ g, F w g ∂(omega 4)
    rw [hFdef]
    beta_reduce
    rw [integral_const_mul, hv, Yfun_eq_Y3]
    ring
  -- step 2: Fubini
  have hint : Integrable (Function.uncurry F) ((Measure.pi fun _ : Fin 6 => omega 4).prod (omega 4)) :=
    integrable_of_continuous_compactC _ hFc
  rw [hstep1, integral_integral_swap hint]
  -- step 3: for each g, translate by g⁻¹
  have hstep3 : ∀ g : Sph 4, ∫ w, F w g ∂(Measure.pi fun _ : Fin 6 => omega 4) =
      ∫ w, Y3fun a b c d e f w * (Lf (ξ 0) (spin (w 3)) one4 ^ d * Lf (ξ 1) (spin (w 4)) one4 ^ e *
        Lf (ξ 2) (spin (w 2)) one4 ^ c) ∂(Measure.pi fun _ : Fin 6 => omega 4) := by
    intro g
    have hT := measurePreserving_pi (fun _ : Fin 6 => omega 4) (fun _ : Fin 6 => omega 4)
      (fun _ => mp_lmul (ginv g))
    have hFg : Continuous fun w => F w g := hFc.comp (continuous_id.prodMk continuous_const)
    have key := integral_map (μ := Measure.pi fun _ : Fin 6 => omega 4)
      (φ := fun (w : Fin 6 → Sph 4) (i : Fin 6) => lmul (ginv g) (w i)) hT.measurable.aemeasurable
      (f := fun w => F w g) (by rw [hT.map_eq]; exact hFg.aestronglyMeasurable)
    rw [hT.map_eq] at key
    rw [key]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    rw [hFdef]
    beta_reduce
    simp only [spin_lmul, Y3fun, spin_rJ_lmul, iotaB_uActQ _ (norm_qOf_ginv g), Lf_ginv]
  simp only [hstep3]
  rw [integral_const]
  simp

end G2S4a
