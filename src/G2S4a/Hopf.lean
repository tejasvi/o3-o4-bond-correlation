/-
G2S4a.Hopf (Phase 3 stage D, §3, D1): the Hopf map hopf a = a i ā carries ω on S³ to ω on S².
For continuous f on S²: ∫ f = ∫_a ∫_x f(cRot a x) (cRot a preserves ω on S²) = ∫_x ∫_a f(cRot a x) (Fubini), and for
x = hopf b the inner integral is ∫_a f(hopf (a b)) = ∫ f ∘ hopf (right translation preserves ω on S³); every point of
S² is some hopf b. Hence (omega 4).map hopf = omega 3 (finite Borel measures with the same integrals of bounded
continuous functions), and tet 3 lifts to (S³)^4 by Measure.pi_map_pi.
-/
import G2S4a.RacD

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion

namespace G2S4a

open G2Kernel

/-- the base point (1, 0, 0) of S² -/
def e3 : Sph 3 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- the Hopf map S³ → S², a ↦ a i ā -/
def hopf (a : Sph 4) : Sph 3 := rotS (cRot a) e3

/-- the quaternion i -/
def qI : ℍ := ⟨0, 1, 0, 0⟩

theorem imOf_e3 : imOf (e3 : Amb 3) = qI := by
  rw [imOf_apply]
  simp [e3, qI, EuclideanSpace.single_apply]

theorem imOf_hopf (a : Sph 4) : imOf (hopf a : Amb 3) = qOf a * qI * star (qOf a) := by
  show imOf (cRot a (e3 : Amb 3)) = _
  rw [imOf_cRot, imOf_e3]

theorem continuous_hopf : Continuous hopf := by
  have h : Continuous fun a : Sph 4 => imPr (qOf a * imOf (e3 : Amb 3) * star (qOf a)) :=
    continuous_imPr.comp ((continuous_qOf.mul continuous_const).mul (continuous_star.comp continuous_qOf))
  have e : ∀ a : Sph 4, ((hopf a : Sph 3) : Amb 3) = imPr (qOf a * imOf (e3 : Amb 3) * star (qOf a)) := fun a => by
    show cRot a (e3 : Amb 3) = _
    exact cRot_apply a (e3 : Amb 3)
  refine continuous_induced_rng.2 ?_
  have e2 : ((↑) ∘ hopf : Sph 4 → Amb 3) = fun a => imPr (qOf a * imOf (e3 : Amb 3) * star (qOf a)) := funext e
  rw [e2]
  exact h

/-- ★ the dot product of two Hopf images -/
theorem dot_hopf (a b : Sph 4) : dot (hopf a) (hopf b) =
    Complex.normSq (alphaQ (star (qOf a) * qOf b)) - Complex.normSq (betaQ (star (qOf a) * qOf b)) := by
  have h1 : @inner ℝ (Amb 3) _ (cRot a (e3 : Amb 3)) (cRot b (e3 : Amb 3)) =
      @inner ℝ (Amb 3) _ (e3 : Amb 3) (cRot (qDiv a b) (e3 : Amb 3)) := by
    rw [← cRot_symm_cRot]
    conv_lhs => rw [← LinearIsometryEquiv.apply_symm_apply (cRot a) (cRot b (e3 : Amb 3))]
    exact LinearIsometryEquiv.inner_map_map (cRot a) _ _
  have h2 : @inner ℝ (Amb 3) _ (e3 : Amb 3) (cRot (qDiv a b) (e3 : Amb 3)) = (cRot (qDiv a b) (e3 : Amb 3)) 0 := by
    simp [e3, EuclideanSpace.inner_single_left]
  unfold dot
  show @inner ℝ (Amb 3) _ (cRot a (e3 : Amb 3)) (cRot b (e3 : Amb 3)) = _
  rw [h1, h2, normSq_alphaQ, normSq_betaQ, cRot_apply, imPr_apply_zero, imOf_e3, qOf_qDiv]
  simp only [qI, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem sph3_norm (x : Sph 3) : (x : Amb 3) 0 ^ 2 + (x : Amb 3) 1 ^ 2 + (x : Amb 3) 2 ^ 2 = 1 := by
  have h : ‖(x : Amb 3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h2 : ‖(x : Amb 3)‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

/-- every point of S² is a Hopf image -/
theorem hopf_surj (x : Sph 3) : ∃ b : Sph 4, hopf b = x := by
  have hx := sph3_norm x
  have himx : imOf (x : Amb 3) = ⟨0, (x : Amb 3) 0, (x : Amb 3) 1, (x : Amb 3) 2⟩ := imOf_apply _
  by_cases h0 : (x : Amb 3) 0 = -1
  · refine ⟨jPt, ?_⟩
    have e1 : (x : Amb 3) 1 = 0 := by nlinarith
    have e2 : (x : Amb 3) 2 = 0 := by nlinarith
    apply Subtype.ext
    apply imOf_inj
    rw [imOf_hopf, himx, h0, e1, e2, jPt, qOf_sOf]
    ext <;> simp [qI]
  · have hle : -1 ≤ (x : Amb 3) 0 := by nlinarith
    have hr : 0 < 1 + (x : Amb 3) 0 := by
      rcases lt_or_eq_of_le hle with h | h
      · linarith
      · exact absurd h.symm h0
    set x0 := (x : Amb 3) 0 with hx0
    set x1 := (x : Amb 3) 1 with hx1
    set x2 := (x : Amb 3) 2 with hx2
    set q : ℍ := ⟨1 + x0, 0, -x2, x1⟩ with hq
    set c : ℝ := (Real.sqrt (2 * (1 + x0)))⁻¹ with hc
    have hc2 : c ^ 2 * (2 * (1 + x0)) = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt (by linarith)]
      field_simp
    have hns : Quaternion.normSq ((c : ℍ) * q) = 1 := by
      rw [map_mul, Quaternion.normSq_coe, Quaternion.normSq_def']
      simp only [hq]
      linear_combination hc2 + c ^ 2 * hx
    have hnorm : ‖(c : ℍ) * q‖ = 1 := by
      have h := hns
      rw [Quaternion.normSq_eq_norm_mul_self] at h
      exact (mul_self_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg ((c : ℍ) * q)])
    refine ⟨sOf ((c : ℍ) * q) hnorm, ?_⟩
    apply Subtype.ext
    apply imOf_inj
    rw [imOf_hopf, himx, qOf_sOf]
    ext
    · simp [qI, hq]
      ring
    · simp [qI, hq]
      linear_combination (-c ^ 2) * hx + x0 * hc2
    · simp [qI, hq]
      linear_combination x1 * hc2
    · simp [qI, hq]
      linear_combination x2 * hc2

/-- right translation by b followed by hopf -/
theorem hopf_mulR (a b : Sph 4) : hopf (rotS (qRot one4 (qDiv b one4)) a) = rotS (cRot a) (hopf b) := by
  apply Subtype.ext
  apply imOf_inj
  show imOf (hopf _ : Amb 3) = imOf (cRot a (hopf b : Amb 3))
  rw [imOf_hopf, imOf_cRot, imOf_hopf, qOf_qRot, qOf_qDiv, qOf_one4]
  simp only [star_mul, star_star, one_mul, mul_one]
  noncomm_ring

theorem integral_hopf (f : Sph 3 → ℝ) (hf : Continuous f) :
    ∫ a, f (hopf a) ∂(omega 4) = ∫ x, f x ∂(omega 3) := by
  have h3 := omega_isProbabilityMeasure 3 (by norm_num)
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hF : Continuous fun p : Sph 4 × Sph 3 => f (rotS (cRot p.1) p.2) := by
    refine hf.comp ?_
    exact (continuous_cRot.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have s1 : ∀ a : Sph 4, ∫ x, f (rotS (cRot a) x) ∂(omega 3) = ∫ x, f x ∂(omega 3) := fun a =>
    integral_comp_mp (omega 3) _ (hSphereIso_holds 3 (cRot a)) f hf.aestronglyMeasurable
  have s2 : ∀ x : Sph 3, ∫ a, f (rotS (cRot a) x) ∂(omega 4) = ∫ a, f (hopf a) ∂(omega 4) := fun x => by
    obtain ⟨b, rfl⟩ := hopf_surj x
    have hc := integral_comp_mp (omega 4) (rotS (qRot one4 (qDiv b one4))) (hSphereIso_holds 4 _) (fun a => f (hopf a))
      (hf.comp continuous_hopf).aestronglyMeasurable
    simp only [hopf_mulR] at hc
    exact hc
  have hint : Integrable (Function.uncurry fun (a : Sph 4) (x : Sph 3) => f (rotS (cRot a) x))
      ((omega 4).prod (omega 3)) :=
    integrable_of_continuous_compact _ hF
  calc ∫ a, f (hopf a) ∂(omega 4) = ∫ _x : Sph 3, (∫ a, f (hopf a) ∂(omega 4)) ∂(omega 3) := by
        rw [integral_const]; simp
    _ = ∫ x, ∫ a, f (rotS (cRot a) x) ∂(omega 4) ∂(omega 3) :=
        integral_congr_ae (Eventually.of_forall fun x => (s2 x).symm)
    _ = ∫ a, ∫ x, f (rotS (cRot a) x) ∂(omega 3) ∂(omega 4) := (integral_integral_swap hint).symm
    _ = ∫ _a : Sph 4, (∫ x, f x ∂(omega 3)) ∂(omega 4) := integral_congr_ae (Eventually.of_forall s1)
    _ = ∫ x, f x ∂(omega 3) := by rw [integral_const]; simp

/-- ★ the Hopf map carries ω on S³ to ω on S² -/
theorem omega4_map_hopf : (omega 4).map hopf = omega 3 := by
  have h3 := omega_isProbabilityMeasure 3 (by norm_num)
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map continuous_hopf.aemeasurable f.continuous.aestronglyMeasurable]
  exact integral_hopf f f.continuous

/-- ★ tet 3 as an integral over (S³)^4 -/
theorem tet3_lift (j1 j2 j3 j4 j5 j6 : ℕ) : tet 3 j1 j2 j3 j4 j5 j6 =
    ∫ x : Fin 4 → Sph 4, zonal 3 j1 (hopf (x 0)) (hopf (x 1)) * zonal 3 j2 (hopf (x 0)) (hopf (x 2)) *
      zonal 3 j3 (hopf (x 0)) (hopf (x 3)) * zonal 3 j4 (hopf (x 2)) (hopf (x 3)) *
      zonal 3 j5 (hopf (x 1)) (hopf (x 3)) * zonal 3 j6 (hopf (x 1)) (hopf (x 2)) ∂(freeMeasure 4 (Fin 4)) := by
  have h3 := omega_isProbabilityMeasure 3 (by norm_num)
  haveI : SigmaFinite ((omega 4).map hopf) := by rw [omega4_map_hopf]; infer_instance
  have hmap : (freeMeasure 4 (Fin 4)).map (fun x i => hopf (x i)) = freeMeasure 3 (Fin 4) := by
    unfold freeMeasure
    rw [Measure.pi_map_pi (fun _ => continuous_hopf.aemeasurable)]
    simp only [omega4_map_hopf]
  have hcF : Continuous fun y : Fin 4 → Sph 3 => zonal 3 j1 (y 0) (y 1) * zonal 3 j2 (y 0) (y 2) *
      zonal 3 j3 (y 0) (y 3) * zonal 3 j4 (y 2) (y 3) * zonal 3 j5 (y 1) (y 3) * zonal 3 j6 (y 1) (y 2) := by
    have c : ∀ (l : ℕ) (i k : Fin 4), Continuous fun y : Fin 4 → Sph 3 => zonal 3 l (y i) (y k) := fun l i k =>
      cont_zonal_comp l (continuous_apply i) (continuous_apply k)
    exact (((((c j1 0 1).mul (c j2 0 2)).mul (c j3 0 3)).mul (c j4 2 3)).mul (c j5 1 3)).mul (c j6 1 2)
  unfold tet
  rw [← hmap, integral_map (show Continuous (fun x : Fin 4 → Sph 4 => fun i => hopf (x i)) from
    continuous_pi fun i => continuous_hopf.comp (continuous_apply i)).aemeasurable
    hcF.aestronglyMeasurable]

end G2S4a
