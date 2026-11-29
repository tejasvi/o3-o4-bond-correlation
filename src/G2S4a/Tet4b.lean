/-
G2S4a.Tet4b (Phase 3 stage C, §4): tet 4 = Π_e (l_e+1)³ Π_v C_v Y conj Y. The six edge factors go to their
coherent forms (zonal4_coherent) with pairs P e = (u_e, w_e); Fubini puts the four vertex integrals inside; each is a
vertex integral of VertexB (conj α(ū x w) = α(rJ(u)‾ x rJ(w)) at the lower end of an edge); the u- and w-parts separate
(arrowProdEquivProdArrow) into conj Yint and Yint.
-/
import G2S4a.Tet4a

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-- the integrand after the coherent substitution: six edge factors -/
def Fexp (a b c d e f : ℕ) (x : Fin 4 → Sph 4) (P : Fin 6 → Sph 4 × Sph 4) : ℂ :=
  phiE a (x 0) (x 1) (P 0) * phiE b (x 0) (x 2) (P 1) * phiE c (x 0) (x 3) (P 2) * phiE d (x 2) (x 3) (P 3) *
    phiE e (x 1) (x 3) (P 4) * phiE f (x 1) (x 2) (P 5)

theorem continuous_Fexp (a b c d e f : ℕ) :
    Continuous fun q : (Fin 4 → Sph 4) × (Fin 6 → Sph 4 × Sph 4) => Fexp a b c d e f q.1 q.2 := by
  have cx : ∀ i : Fin 4, Continuous fun q : (Fin 4 → Sph 4) × (Fin 6 → Sph 4 × Sph 4) => q.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cp : ∀ i : Fin 6, Continuous fun q : (Fin 4 → Sph 4) × (Fin 6 → Sph 4 × Sph 4) => q.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  unfold Fexp
  exact (((((continuous_phiE a (cx 0) (cx 1) (cp 0)).mul (continuous_phiE b (cx 0) (cx 2) (cp 1))).mul
    (continuous_phiE c (cx 0) (cx 3) (cp 2))).mul (continuous_phiE d (cx 2) (cx 3) (cp 3))).mul
    (continuous_phiE e (cx 1) (cx 3) (cp 4))).mul (continuous_phiE f (cx 1) (cx 2) (cp 5))

/-- step 1: the coherent substitution on all six edges -/
theorem tet4_eq_int_Fexp (a b c d e f : ℕ) :
    ((tet 4 a b c d e f : ℝ) : ℂ) = ((a : ℂ) + 1) ^ 3 * ((b : ℂ) + 1) ^ 3 * ((c : ℂ) + 1) ^ 3 * ((d : ℂ) + 1) ^ 3 *
      ((e : ℂ) + 1) ^ 3 * ((f : ℂ) + 1) ^ 3 *
      ∫ x, ∫ P, Fexp a b c d e f x P ∂(Measure.pi fun _ : Fin 6 => (omega 4).prod (omega 4)) ∂(freeMeasure 4 (Fin 4)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  unfold tet
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have hprod := integral_fintype_prod_eq_prod (ι := Fin 6) (E := fun _ => Sph 4 × Sph 4)
    (μ := fun _ : Fin 6 => (omega 4).prod (omega 4))
    (![fun p => phiE a (x 0) (x 1) p, fun p => phiE b (x 0) (x 2) p, fun p => phiE c (x 0) (x 3) p,
      fun p => phiE d (x 2) (x 3) p, fun p => phiE e (x 1) (x 3) p, fun p => phiE f (x 1) (x 2) p])
  simp only [Fin.prod_univ_six, Matrix.cons_val] at hprod
  have hF : ∫ P, Fexp a b c d e f x P ∂(Measure.pi fun _ : Fin 6 => (omega 4).prod (omega 4)) =
      (∫ p, phiE a (x 0) (x 1) p ∂((omega 4).prod (omega 4))) * (∫ p, phiE b (x 0) (x 2) p ∂((omega 4).prod (omega 4))) *
      (∫ p, phiE c (x 0) (x 3) p ∂((omega 4).prod (omega 4))) * (∫ p, phiE d (x 2) (x 3) p ∂((omega 4).prod (omega 4))) *
      (∫ p, phiE e (x 1) (x 3) p ∂((omega 4).prod (omega 4))) * (∫ p, phiE f (x 1) (x 2) p ∂((omega 4).prod (omega 4))) :=
    hprod
  rw [hF]
  push_cast
  simp only [zonal4_coherent, phiE]
  ac_rfl

/-- the four vertex functions -/
def Gv (a b c d e f : ℕ) (P : Fin 6 → Sph 4 × Sph 4) : Fin 4 → Sph 4 → ℂ :=
  ![fun x => conj (alphaQ (star (qOf (P 0).1) * qOf x * qOf (P 0).2)) ^ a *
      conj (alphaQ (star (qOf (P 1).1) * qOf x * qOf (P 1).2)) ^ b *
      conj (alphaQ (star (qOf (P 2).1) * qOf x * qOf (P 2).2)) ^ c,
    fun x => alphaQ (star (qOf (P 0).1) * qOf x * qOf (P 0).2) ^ a *
      conj (alphaQ (star (qOf (P 4).1) * qOf x * qOf (P 4).2)) ^ e *
      conj (alphaQ (star (qOf (P 5).1) * qOf x * qOf (P 5).2)) ^ f,
    fun x => conj (alphaQ (star (qOf (P 3).1) * qOf x * qOf (P 3).2)) ^ d *
      alphaQ (star (qOf (P 1).1) * qOf x * qOf (P 1).2) ^ b *
      alphaQ (star (qOf (P 5).1) * qOf x * qOf (P 5).2) ^ f,
    fun x => alphaQ (star (qOf (P 3).1) * qOf x * qOf (P 3).2) ^ d *
      alphaQ (star (qOf (P 4).1) * qOf x * qOf (P 4).2) ^ e *
      alphaQ (star (qOf (P 2).1) * qOf x * qOf (P 2).2) ^ c]

theorem Fexp_eq_prod (a b c d e f : ℕ) (x : Fin 4 → Sph 4) (P : Fin 6 → Sph 4 × Sph 4) :
    Fexp a b c d e f x P = ∏ v, Gv a b c d e f P v (x v) := by
  simp only [Fexp, phiE, Gv, Fin.prod_univ_four, Matrix.cons_val]
  ring

/-- step 2: for fixed P, the x-integral is a product of four vertex integrals -/
theorem integral_Fexp_x (a b c d e f : ℕ) (P : Fin 6 → Sph 4 × Sph 4) :
    ∫ x, Fexp a b c d e f x P ∂(freeMeasure 4 (Fin 4)) =
      ((Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c : ℚ) : ℂ) *
        (Yfun a b c d e f (fun i => (P i).2) * conj (Yfun a b c d e f (fun i => (P i).1))) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  simp only [Fexp_eq_prod]
  rw [show freeMeasure 4 (Fin 4) = Measure.pi fun _ : Fin 4 => omega 4 from rfl,
    integral_fintype_prod_eq_prod (ι := Fin 4) (E := fun _ => Sph 4) (μ := fun _ : Fin 4 => omega 4)
      (Gv a b c d e f P), Fin.prod_univ_four]
  have v0 := vertex_integral ![a, b, c] ![rJ (P 0).1, rJ (P 1).1, rJ (P 2).1] ![rJ (P 0).2, rJ (P 1).2, rJ (P 2).2]
  have v1 := vertex_integral ![a, e, f] ![(P 0).1, rJ (P 4).1, rJ (P 5).1] ![(P 0).2, rJ (P 4).2, rJ (P 5).2]
  have v2 := vertex_integral ![d, b, f] ![rJ (P 3).1, (P 1).1, (P 5).1] ![rJ (P 3).2, (P 1).2, (P 5).2]
  have v3 := vertex_integral ![d, e, c] ![(P 3).1, (P 4).1, (P 2).1] ![(P 3).2, (P 4).2, (P 2).2]
  simp only [Fin.prod_univ_three, Matrix.cons_val] at v0 v1 v2 v3
  simp only [Gv, Matrix.cons_val, conj_alphaQ_rJ]
  rw [v0, v1, v2, v3]
  simp only [Yfun, map_mul]
  push_cast
  ring

/-- the u- and w-integrals separate -/
theorem integral_Yfun_pair (a b c d e f : ℕ) :
    ∫ P, Yfun a b c d e f (fun i => (P i).2) * conj (Yfun a b c d e f (fun i => (P i).1))
      ∂(Measure.pi fun _ : Fin 6 => (omega 4).prod (omega 4)) = Yint a b c d e f * conj (Yint a b c d e f) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hmp := measurePreserving_arrowProdEquivProdArrow (Sph 4) (Sph 4) (Fin 6) (fun _ => omega 4) (fun _ => omega 4)
  have h2 : ∫ P, Yfun a b c d e f (fun i => (P i).2) * conj (Yfun a b c d e f (fun i => (P i).1))
      ∂(Measure.pi fun _ : Fin 6 => (omega 4).prod (omega 4)) =
      ∫ q, conj (Yfun a b c d e f q.1) * Yfun a b c d e f q.2
        ∂((Measure.pi fun _ : Fin 6 => omega 4).prod (Measure.pi fun _ : Fin 6 => omega 4)) := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    show _ = conj (Yfun a b c d e f (fun i => (P i).1)) * Yfun a b c d e f (fun i => (P i).2)
    ring
  rw [h2, integral_prod_mul (fun U => conj (Yfun a b c d e f U)) (fun W => Yfun a b c d e f W), integral_conj]
  unfold Yint
  ring

/-- ★ tet 4 = Π_e (l_e+1)³ Π_v C_v Y conj Y -/
theorem tet4_eq_Yint (a b c d e f : ℕ) :
    ((tet 4 a b c d e f : ℝ) : ℂ) = ((a : ℂ) + 1) ^ 3 * ((b : ℂ) + 1) ^ 3 * ((c : ℂ) + 1) ^ 3 * ((d : ℂ) + 1) ^ 3 *
      ((e : ℂ) + 1) ^ 3 * ((f : ℂ) + 1) ^ 3 * ((Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c : ℚ) : ℂ) *
      (Yint a b c d e f * conj (Yint a b c d e f)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [tet4_eq_int_Fexp]
  have hint : Integrable (Function.uncurry (Fexp a b c d e f))
      ((freeMeasure 4 (Fin 4)).prod (Measure.pi fun _ : Fin 6 => (omega 4).prod (omega 4))) :=
    integrable_of_continuous_compactC _ (continuous_Fexp a b c d e f)
  rw [integral_integral_swap hint]
  simp only [integral_Fexp_x]
  rw [integral_const_mul, integral_Yfun_pair]
  ac_rfl

end G2S4a
