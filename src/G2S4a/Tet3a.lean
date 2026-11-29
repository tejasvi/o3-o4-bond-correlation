/-
G2S4a.Tet3a (Phase 3 stage D, §3, D4): tet 3 through the holomorphic tetrahedron at the doubled
labels. tet 3 lifts to (S³)^4 (tet3_lift); each edge factor goes to its coherent form (zonal3_coherent) with one point
u_e; Fubini puts the four vertex integrals inside; at the lower end of an edge conj φ_j(ū x) = (-1)^j φ_j(rJ(u)‾ x);
each vertex integral is vertex_integral3, and the u-integral of the product of the four conj ι is conj Yint(2j).
-/
import G2S4a.Vert3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-- the coherent edge factor at N = 3 -/
def phiE3 (j : ℕ) (x y u : Sph 4) : ℂ := conj (phi3 j (star (qOf u) * qOf x)) * phi3 j (star (qOf u) * qOf y)

theorem continuous_phiE3 {X : Type*} [TopologicalSpace X] (j : ℕ) {x y u : X → Sph 4}
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) : Continuous fun t => phiE3 j (x t) (y t) (u t) := by
  unfold phiE3
  exact (Complex.continuous_conj.comp (continuous_phi3 j ((continuous_star.comp (continuous_qOf.comp hu)).mul
    (continuous_qOf.comp hx)))).mul (continuous_phi3 j ((continuous_star.comp (continuous_qOf.comp hu)).mul
    (continuous_qOf.comp hy)))

/-- conj φ_j(ū x) = (-1)^j φ_j(rJ(u)‾ x) -/
theorem conj_phi3_rJ (j : ℕ) (u x : Sph 4) :
    conj (phi3 j (star (qOf u) * qOf x)) = (-1) ^ j * phi3 j (star (qOf (rJ u)) * qOf x) := by
  have hq : star (qOf (rJ u)) * qOf x = qOf jPt * (star (qOf u) * qOf x) := by
    rw [qOf_rJ, star_mul, star_star, mul_assoc]
  rw [hq]
  set q := star (qOf u) * qOf x
  have ha : alphaQ (qOf jPt * q) = -conj (betaQ q) := by
    rw [alphaQ_mul, alphaQ_jPt, betaQ_jPt]
    ring
  have hb : betaQ (qOf jPt * q) = conj (alphaQ q) := by
    rw [betaQ_mul, alphaQ_jPt, betaQ_jPt]
    ring
  unfold phi3
  rw [ha, hb, map_mul, map_pow, map_pow, neg_pow]
  have h1 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-(conj (alphaQ q)) ^ j * (conj (betaQ q)) ^ j) * h1

/-- the coherent constant (2j+1)² C(2j,j) -/
def cN (j : ℕ) : ℂ := (2 * (j : ℂ) + 1) ^ 2 * (((2 * j).choose j : ℕ) : ℂ)

/-- the vertex constant C_v(2j) iotaMid / Π C(2j_i, j_i) -/
def vc3 (x y z : ℕ) : ℚ :=
  Cvert (2 * x) (2 * y) (2 * z) * (iotaMid x y z : ℚ) /
    (((2 * x).choose x * (2 * y).choose y * (2 * z).choose z : ℕ) : ℚ)

/-- the integrand after the coherent substitution: six edge factors -/
def Fexp3 (j1 j2 j3 j4 j5 j6 : ℕ) (x : Fin 4 → Sph 4) (U : Fin 6 → Sph 4) : ℂ :=
  phiE3 j1 (x 0) (x 1) (U 0) * phiE3 j2 (x 0) (x 2) (U 1) * phiE3 j3 (x 0) (x 3) (U 2) * phiE3 j4 (x 2) (x 3) (U 3) *
    phiE3 j5 (x 1) (x 3) (U 4) * phiE3 j6 (x 1) (x 2) (U 5)

theorem continuous_Fexp3 (j1 j2 j3 j4 j5 j6 : ℕ) :
    Continuous fun q : (Fin 4 → Sph 4) × (Fin 6 → Sph 4) => Fexp3 j1 j2 j3 j4 j5 j6 q.1 q.2 := by
  have cx : ∀ i : Fin 4, Continuous fun q : (Fin 4 → Sph 4) × (Fin 6 → Sph 4) => q.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cu : ∀ i : Fin 6, Continuous fun q : (Fin 4 → Sph 4) × (Fin 6 → Sph 4) => q.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  unfold Fexp3
  exact (((((continuous_phiE3 j1 (cx 0) (cx 1) (cu 0)).mul (continuous_phiE3 j2 (cx 0) (cx 2) (cu 1))).mul
    (continuous_phiE3 j3 (cx 0) (cx 3) (cu 2))).mul (continuous_phiE3 j4 (cx 2) (cx 3) (cu 3))).mul
    (continuous_phiE3 j5 (cx 1) (cx 3) (cu 4))).mul (continuous_phiE3 j6 (cx 1) (cx 2) (cu 5))

/-- step 1: the coherent substitution on all six edges -/
theorem tet3_eq_int_Fexp3 (j1 j2 j3 j4 j5 j6 : ℕ) :
    ((tet 3 j1 j2 j3 j4 j5 j6 : ℝ) : ℂ) = cN j1 * cN j2 * cN j3 * cN j4 * cN j5 * cN j6 *
      ∫ x, ∫ U, Fexp3 j1 j2 j3 j4 j5 j6 x U ∂(Measure.pi fun _ : Fin 6 => omega 4) ∂(freeMeasure 4 (Fin 4)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [tet3_lift, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have hprod := integral_fintype_prod_eq_prod (ι := Fin 6) (E := fun _ => Sph 4) (μ := fun _ : Fin 6 => omega 4)
    (![fun u => phiE3 j1 (x 0) (x 1) u, fun u => phiE3 j2 (x 0) (x 2) u, fun u => phiE3 j3 (x 0) (x 3) u,
      fun u => phiE3 j4 (x 2) (x 3) u, fun u => phiE3 j5 (x 1) (x 3) u, fun u => phiE3 j6 (x 1) (x 2) u])
  simp only [Fin.prod_univ_six, Matrix.cons_val] at hprod
  have hF : ∫ U, Fexp3 j1 j2 j3 j4 j5 j6 x U ∂(Measure.pi fun _ : Fin 6 => omega 4) =
      (∫ u, phiE3 j1 (x 0) (x 1) u ∂(omega 4)) * (∫ u, phiE3 j2 (x 0) (x 2) u ∂(omega 4)) *
      (∫ u, phiE3 j3 (x 0) (x 3) u ∂(omega 4)) * (∫ u, phiE3 j4 (x 2) (x 3) u ∂(omega 4)) *
      (∫ u, phiE3 j5 (x 1) (x 3) u ∂(omega 4)) * (∫ u, phiE3 j6 (x 1) (x 2) u ∂(omega 4)) :=
    hprod
  rw [hF]
  push_cast
  simp only [zonal3_coherent, phiE3, cN]
  ac_rfl

/-- the four vertex functions -/
def Gv3 (j1 j2 j3 j4 j5 j6 : ℕ) (U : Fin 6 → Sph 4) : Fin 4 → Sph 4 → ℂ :=
  ![fun x => conj (phi3 j1 (star (qOf (U 0)) * qOf x)) * conj (phi3 j2 (star (qOf (U 1)) * qOf x)) *
      conj (phi3 j3 (star (qOf (U 2)) * qOf x)),
    fun x => phi3 j1 (star (qOf (U 0)) * qOf x) * conj (phi3 j5 (star (qOf (U 4)) * qOf x)) *
      conj (phi3 j6 (star (qOf (U 5)) * qOf x)),
    fun x => conj (phi3 j4 (star (qOf (U 3)) * qOf x)) * phi3 j2 (star (qOf (U 1)) * qOf x) *
      phi3 j6 (star (qOf (U 5)) * qOf x),
    fun x => phi3 j4 (star (qOf (U 3)) * qOf x) * phi3 j5 (star (qOf (U 4)) * qOf x) *
      phi3 j3 (star (qOf (U 2)) * qOf x)]

theorem Fexp3_eq_prod (j1 j2 j3 j4 j5 j6 : ℕ) (x : Fin 4 → Sph 4) (U : Fin 6 → Sph 4) :
    Fexp3 j1 j2 j3 j4 j5 j6 x U = ∏ v, Gv3 j1 j2 j3 j4 j5 j6 U v (x v) := by
  simp only [Fexp3, phiE3, Gv3, Fin.prod_univ_four, Matrix.cons_val]
  ring

/-- step 2: for fixed U, the x-integral is a product of four vertex integrals -/
theorem integral_Fexp3_x (j1 j2 j3 j4 j5 j6 : ℕ) (U : Fin 6 → Sph 4) :
    ∫ x, Fexp3 j1 j2 j3 j4 j5 j6 x U ∂(freeMeasure 4 (Fin 4)) =
      (-1) ^ (j1 + j2 + j3 + j4 + j5 + j6) * ((vc3 j1 j2 j3 * vc3 j1 j5 j6 * vc3 j4 j2 j6 * vc3 j4 j5 j3 : ℚ) : ℂ) *
        conj (Yfun (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) U) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  simp only [Fexp3_eq_prod]
  rw [show freeMeasure 4 (Fin 4) = Measure.pi fun _ : Fin 4 => omega 4 from rfl,
    integral_fintype_prod_eq_prod (ι := Fin 4) (E := fun _ => Sph 4) (μ := fun _ : Fin 4 => omega 4)
      (Gv3 j1 j2 j3 j4 j5 j6 U), Fin.prod_univ_four]
  have v0 := vertex_integral3 ![j1, j2, j3] ![rJ (U 0), rJ (U 1), rJ (U 2)]
  have v1 := vertex_integral3 ![j1, j5, j6] ![U 0, rJ (U 4), rJ (U 5)]
  have v2 := vertex_integral3 ![j4, j2, j6] ![rJ (U 3), U 1, U 5]
  have v3 := vertex_integral3 ![j4, j5, j3] ![U 3, U 4, U 2]
  simp only [Fin.prod_univ_three, Matrix.cons_val] at v0 v1 v2 v3
  have i0 : ∫ x, Gv3 j1 j2 j3 j4 j5 j6 U 0 x ∂(omega 4) = (-1) ^ (j1 + j2 + j3) *
      ∫ x, phi3 j1 (star (qOf (rJ (U 0))) * qOf x) * phi3 j2 (star (qOf (rJ (U 1))) * qOf x) *
        phi3 j3 (star (qOf (rJ (U 2))) * qOf x) ∂(omega 4) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Gv3, Matrix.cons_val, conj_phi3_rJ]
    ring
  have i1 : ∫ x, Gv3 j1 j2 j3 j4 j5 j6 U 1 x ∂(omega 4) = (-1) ^ (j5 + j6) *
      ∫ x, phi3 j1 (star (qOf (U 0)) * qOf x) * phi3 j5 (star (qOf (rJ (U 4))) * qOf x) *
        phi3 j6 (star (qOf (rJ (U 5))) * qOf x) ∂(omega 4) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Gv3, Matrix.cons_val, conj_phi3_rJ]
    ring
  have i2 : ∫ x, Gv3 j1 j2 j3 j4 j5 j6 U 2 x ∂(omega 4) = (-1) ^ j4 *
      ∫ x, phi3 j4 (star (qOf (rJ (U 3))) * qOf x) * phi3 j2 (star (qOf (U 1)) * qOf x) *
        phi3 j6 (star (qOf (U 5)) * qOf x) ∂(omega 4) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Gv3, Matrix.cons_val, conj_phi3_rJ]
    ring
  have i3 : ∫ x, Gv3 j1 j2 j3 j4 j5 j6 U 3 x ∂(omega 4) =
      ∫ x, phi3 j4 (star (qOf (U 3)) * qOf x) * phi3 j5 (star (qOf (U 4)) * qOf x) *
        phi3 j3 (star (qOf (U 2)) * qOf x) ∂(omega 4) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Gv3, Matrix.cons_val]
  rw [i0, i1, i2, i3, v0, v1, v2, v3]
  simp only [Yfun, map_mul, vc3]
  push_cast
  ring

/-- the weight of the N = 3 tetrahedron -/
def wt3 (j1 j2 j3 j4 j5 j6 : ℕ) : ℚ :=
  (((2 * j1 + 1) ^ 2 * (2 * j2 + 1) ^ 2 * (2 * j3 + 1) ^ 2 * (2 * j4 + 1) ^ 2 * (2 * j5 + 1) ^ 2 * (2 * j6 + 1) ^ 2 : ℕ) : ℚ) /
    (((2 * j1).choose j1 * (2 * j2).choose j2 * (2 * j3).choose j3 * (2 * j4).choose j4 * (2 * j5).choose j5 *
      (2 * j6).choose j6 : ℕ) : ℚ) *
    (Cvert (2 * j1) (2 * j2) (2 * j3) * iotaMid j1 j2 j3) * (Cvert (2 * j1) (2 * j5) (2 * j6) * iotaMid j1 j5 j6) *
    (Cvert (2 * j4) (2 * j2) (2 * j6) * iotaMid j4 j2 j6) * (Cvert (2 * j4) (2 * j5) (2 * j3) * iotaMid j4 j5 j3)

theorem wt3_alg (n1 n2 n3 n4 n5 n6 c1 c2 c3 c4 c5 c6 X0 X1 X2 X3 : ℚ) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : c3 ≠ 0)
    (h4 : c4 ≠ 0) (h5 : c5 ≠ 0) (h6 : c6 ≠ 0) :
    n1 * n2 * n3 * n4 * n5 * n6 / (c1 * c2 * c3 * c4 * c5 * c6) * X0 * X1 * X2 * X3 =
      n1 * c1 * (n2 * c2) * (n3 * c3) * (n4 * c4) * (n5 * c5) * (n6 * c6) *
        (X0 / (c1 * c2 * c3) * (X1 / (c1 * c5 * c6)) * (X2 / (c4 * c2 * c6)) * (X3 / (c4 * c5 * c3))) := by
  field_simp

theorem wt3_eq (j1 j2 j3 j4 j5 j6 : ℕ) : wt3 j1 j2 j3 j4 j5 j6 =
    (((2 * j1 + 1) ^ 2 * (2 * j1).choose j1 * ((2 * j2 + 1) ^ 2 * (2 * j2).choose j2) *
      ((2 * j3 + 1) ^ 2 * (2 * j3).choose j3) * ((2 * j4 + 1) ^ 2 * (2 * j4).choose j4) *
      ((2 * j5 + 1) ^ 2 * (2 * j5).choose j5) * ((2 * j6 + 1) ^ 2 * (2 * j6).choose j6) : ℕ) : ℚ) *
    (vc3 j1 j2 j3 * vc3 j1 j5 j6 * vc3 j4 j2 j6 * vc3 j4 j5 j3) := by
  have hc : ∀ j : ℕ, (((2 * j).choose j : ℕ) : ℚ) ≠ 0 := fun j => by
    exact_mod_cast (Nat.choose_pos (show j ≤ 2 * j by omega)).ne'
  unfold wt3 vc3
  push_cast
  exact wt3_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hc j1) (hc j2) (hc j3) (hc j4) (hc j5) (hc j6)

/-- ★ tet 3 through the holomorphic tetrahedron at the doubled labels -/
theorem tet3_eq_Yint (j1 j2 j3 j4 j5 j6 : ℕ) :
    ((tet 3 j1 j2 j3 j4 j5 j6 : ℝ) : ℂ) = (-1) ^ (j1 + j2 + j3 + j4 + j5 + j6) * ((wt3 j1 j2 j3 j4 j5 j6 : ℚ) : ℂ) *
      conj (Yint (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [tet3_eq_int_Fexp3]
  have hint : Integrable (Function.uncurry (Fexp3 j1 j2 j3 j4 j5 j6))
      ((freeMeasure 4 (Fin 4)).prod (Measure.pi fun _ : Fin 6 => omega 4)) :=
    integrable_of_continuous_compactC _ (continuous_Fexp3 j1 j2 j3 j4 j5 j6)
  rw [integral_integral_swap hint]
  simp only [integral_Fexp3_x]
  rw [integral_const_mul, integral_conj]
  have hY : ∫ U, Yfun (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) U ∂(Measure.pi fun _ : Fin 6 => omega 4) =
      Yint (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) := rfl
  rw [hY, wt3_eq]
  unfold cN
  push_cast
  ring

end G2S4a
