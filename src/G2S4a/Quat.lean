/-
G2S4a.Quat (Phase 3 stage B, §2): unit quaternions as rotations. S³ ⊂ ℝ⁴ = ℍ (Mathlib's
linearIsometryEquivTuple); qRot a b : u ↦ a u b̄ on ℝ⁴ and cRot x : v ↦ x v x̄ on ℝ³ = Im ℍ are linear isometries;
(qRot a b)⁻¹ qRot c d = qRot (ā c) (b̄ d), (cRot x)⁻¹ cRot y = cRot (x̄ y); u ↦ ā u is measure preserving on S³; every unit
quaternion is conjugate, by a unit quaternion, to one in ℝ + ℝi; and the traces trZ are conjugation invariant.
-/
import G2S4a.MOGen

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion

namespace G2S4a

open G2Kernel

/-! ### ℝ⁴ = ℍ and S³ = unit quaternions -/

/-- ℍ ≃ ℝ⁴ -/
def qE : ℍ ≃ₗᵢ[ℝ] Amb 4 := Quaternion.linearIsometryEquivTuple

theorem qE_apply_zero (q : ℍ) : (qE q) 0 = q.re := rfl
theorem qE_apply_one (q : ℍ) : (qE q) 1 = q.imI := rfl
theorem qE_apply_two (q : ℍ) : (qE q) 2 = q.imJ := rfl
theorem qE_apply_three (q : ℍ) : (qE q) 3 = q.imK := rfl

theorem qE_symm_apply (u : Amb 4) : qE.symm u = ⟨u 0, u 1, u 2, u 3⟩ := rfl

/-- the unit quaternion of a point of S³ -/
def qOf (a : Sph 4) : ℍ := qE.symm (a : Amb 4)

theorem norm_qOf (a : Sph 4) : ‖qOf a‖ = 1 := by
  rw [qOf, LinearIsometryEquiv.norm_map]
  exact norm_eq_of_mem_sphere a

theorem star_mul_self_of_norm {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  simp

theorem self_mul_star_of_norm {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  simp

/-- the point of S³ of a unit quaternion -/
def sOf (q : ℍ) (hq : ‖q‖ = 1) : Sph 4 := ⟨qE q, by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hq]⟩

theorem qOf_sOf (q : ℍ) (hq : ‖q‖ = 1) : qOf (sOf q hq) = q := by
  simp [qOf, sOf]

theorem re_qOf (a : Sph 4) : (qOf a).re = (a : Amb 4) 0 := rfl

/-! ### The rotations u ↦ p u r̄ of ℍ -/

/-- u ↦ p u r̄ for unit quaternions p, r -/
def mulLR (p r : ℍ) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ :=
  { toFun := fun u => p * u * star r
    invFun := fun u => star p * u * r
    map_add' := fun u v => by simp only [mul_add, add_mul]
    map_smul' := fun c u => by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
    left_inv := fun u => by
      show star p * (p * u * star r) * r = u
      calc star p * (p * u * star r) * r = (star p * p) * u * (star r * r) := by noncomm_ring
        _ = u := by rw [star_mul_self_of_norm hp, star_mul_self_of_norm hr, one_mul, mul_one]
    right_inv := fun u => by
      show p * (star p * u * r) * star r = u
      calc p * (star p * u * r) * star r = (p * star p) * u * (r * star r) := by noncomm_ring
        _ = u := by rw [self_mul_star_of_norm hp, self_mul_star_of_norm hr, one_mul, mul_one]
    norm_map' := fun u => by
      show ‖p * u * star r‖ = ‖u‖
      rw [norm_mul, norm_mul, norm_star, hp, hr, one_mul, mul_one] }

theorem mulLR_apply (p r : ℍ) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (u : ℍ) : mulLR p r hp hr u = p * u * star r := rfl

theorem mulLR_symm_apply (p r : ℍ) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (u : ℍ) :
    (mulLR p r hp hr).symm u = star p * u * r := rfl

/-- ★ the rotation u ↦ a u b̄ of ℝ⁴ -/
def qRot (a b : Sph 4) : Amb 4 ≃ₗᵢ[ℝ] Amb 4 :=
  (qE.symm.trans (mulLR (qOf a) (qOf b) (norm_qOf a) (norm_qOf b))).trans qE

theorem qRot_apply (a b : Sph 4) (u : Amb 4) : qRot a b u = qE (qOf a * qE.symm u * star (qOf b)) := rfl

theorem qRot_symm_apply (a b : Sph 4) (u : Amb 4) :
    (qRot a b).symm u = qE (star (qOf a) * qE.symm u * qOf b) := rfl

/-- ā c as a point of S³ -/
def qDiv (a c : Sph 4) : Sph 4 :=
  sOf (star (qOf a) * qOf c) (by rw [norm_mul, norm_star, norm_qOf, norm_qOf, one_mul])

theorem qOf_qDiv (a c : Sph 4) : qOf (qDiv a c) = star (qOf a) * qOf c := qOf_sOf _ _

/-- the point 1 ∈ S³ -/
def one4 : Sph 4 := sOf 1 (by simp)

theorem qOf_one4 : qOf one4 = 1 := qOf_sOf _ _

theorem qDiv_eq_rotS (a c : Sph 4) : qDiv a c = rotS (qRot (sOf (star (qOf a)) (by rw [norm_star, norm_qOf])) one4) c := by
  apply Subtype.ext
  show qE (star (qOf a) * qOf c) = qE (qOf (sOf (star (qOf a)) _) * qE.symm (c : Amb 4) * star (qOf one4))
  rw [qOf_sOf, qOf_one4, star_one, mul_one]
  rfl

theorem mp_qDiv (a : Sph 4) : MeasurePreserving (qDiv a) (omega 4) (omega 4) := by
  have h : qDiv a = rotS (qRot (sOf (star (qOf a)) (by rw [norm_star, norm_qOf])) one4) := funext fun c => qDiv_eq_rotS a c
  rw [h]
  exact hSphereIso_holds 4 _

/-- ★ (qRot a b)⁻¹ qRot c d = qRot (ā c) (b̄ d) -/
theorem qRot_symm_qRot (a b c d : Sph 4) (u : Amb 4) :
    (qRot a b).symm (qRot c d u) = qRot (qDiv a c) (qDiv b d) u := by
  rw [qRot_symm_apply, qRot_apply, qRot_apply, qOf_qDiv, qOf_qDiv, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  rw [star_mul, star_star]
  noncomm_ring

theorem continuous_qOf : Continuous qOf := qE.symm.continuous.comp continuous_subtype_val

theorem continuous_qRot : Continuous fun p : (Sph 4 × Sph 4) × Amb 4 => qRot p.1.1 p.1.2 p.2 := by
  have h : Continuous fun p : (Sph 4 × Sph 4) × Amb 4 => qE (qOf p.1.1 * qE.symm p.2 * star (qOf p.1.2)) :=
    qE.continuous.comp (((continuous_qOf.comp (continuous_fst.comp continuous_fst)).mul
      (qE.symm.continuous.comp continuous_snd)).mul
      (continuous_star.comp (continuous_qOf.comp (continuous_snd.comp continuous_fst))))
  exact h

/-! ### Conjugation -/

/-- trZ is invariant under conjugation by an isometry -/
theorem trZ_conj (N l : ℕ) (A B : Amb N ≃ₗᵢ[ℝ] Amb N) : trZ N l ((B.trans A).trans B.symm) = trZ N l A := by
  unfold trZ
  have hmp : MeasurePreserving (rotS B) (omega N) (omega N) := hSphereIso_holds N B
  have hmeas : AEStronglyMeasurable (fun u : Sph N => zonal N l u (rotS A u)) (omega N) :=
    ((continuous_zonal N l).comp (continuous_id.prodMk (continuous_rotS A))).aestronglyMeasurable
  rw [← integral_comp_mp (omega N) (rotS B) hmp _ hmeas]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show zonal N l u (rotS ((B.trans A).trans B.symm) u) = zonal N l (rotS B u) (rotS A (rotS B u))
  have e : rotS ((B.trans A).trans B.symm) u = rotS B.symm (rotS A (rotS B u)) := rfl
  rw [e, ← zonal_rotS B l u (rotS B.symm (rotS A (rotS B u))), rotS_rotS_symm]

theorem qRot_conj (a b c d : Sph 4) :
    ((qRot c d).trans (qRot a b)).trans (qRot c d).symm =
      qRot (sOf (star (qOf c) * qOf a * qOf c) (by simp [norm_qOf]))
        (sOf (star (qOf d) * qOf b * qOf d) (by simp [norm_qOf])) := by
  ext1 u
  show (qRot c d).symm (qRot a b (qRot c d u)) = _
  rw [qRot_symm_apply, qRot_apply, qRot_apply, qRot_apply, qOf_sOf, qOf_sOf, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  congr 1
  rw [star_mul, star_mul, star_star]
  noncomm_ring

theorem conj_torus_aux (q : ℍ) (n r : ℝ) (hn2 : n ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) :
    (star (r • (⟨0, q.imI + n, q.imJ, q.imK⟩ : ℍ)) * q * (r • (⟨0, q.imI + n, q.imJ, q.imK⟩ : ℍ))).imJ = 0 ∧
    (star (r • (⟨0, q.imI + n, q.imJ, q.imK⟩ : ℍ)) * q * (r • (⟨0, q.imI + n, q.imJ, q.imK⟩ : ℍ))).imK = 0 := by
  constructor
  · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
    linear_combination (-(r ^ 2 * q.imJ)) * hn2
  · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
    linear_combination (-(r ^ 2 * q.imK)) * hn2

/-- every unit quaternion is conjugate to one in ℝ + ℝi -/
theorem exists_conj_torus (q : ℍ) : ∃ c : ℍ, ‖c‖ = 1 ∧ (star c * q * c).imJ = 0 ∧ (star c * q * c).imK = 0 := by
  by_cases h0 : q.imJ = 0 ∧ q.imK = 0
  · exact ⟨1, by simp, by simp [h0.1], by simp [h0.2]⟩
  · have hn2 : Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hpos : 0 < q.imJ ^ 2 + q.imK ^ 2 := by
      rcases not_and_or.mp h0 with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
    have hw0 : (⟨0, q.imI + Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2), q.imJ, q.imK⟩ : ℍ) ≠ 0 := by
      intro h
      have h2 := congrArg (fun z : ℍ => z.imJ) h
      have h3 := congrArg (fun z : ℍ => z.imK) h
      simp only [Quaternion.imJ_zero, Quaternion.imK_zero] at h2 h3
      have : q.imJ ^ 2 + q.imK ^ 2 = 0 := by rw [h2, h3]; ring
      linarith
    have hwn := norm_ne_zero_iff.mpr hw0
    have hA := conj_torus_aux q (Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2))
      ‖(⟨0, q.imI + Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2), q.imJ, q.imK⟩ : ℍ)‖⁻¹ hn2
    exact ⟨_, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwn], hA.1, hA.2⟩

theorem re_conj (c q : ℍ) (hc : ‖c‖ = 1) : (star c * q * c).re = q.re := by
  have h1 : (star c * q * c).re = (q * (c * star c)).re := by
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [h1, self_mul_star_of_norm hc, mul_one]

/-! ### The torus formula at N = 4 -/

/-- for a, b in ℝ + ℝi: u · (a u b̄) = a₀ b₀ + a₁ b₁ (2(u₀² + u₁²) - 1) on S³ -/
theorem dot_qRot_torus (a b : Sph 4) (ha : (qOf a).imJ = 0 ∧ (qOf a).imK = 0) (hb : (qOf b).imJ = 0 ∧ (qOf b).imK = 0)
    (u : Sph 4) : dot u (rotS (qRot a b) u) =
      (qOf a).re * (qOf b).re + (qOf a).imI * (qOf b).imI * (2 * ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) - 1) := by
  have hu : (u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2 + (u : Amb 4) 2 ^ 2 + (u : Amb 4) 3 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere u
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hdot : dot u (rotS (qRot a b) u) = ∑ i : Fin 4, (u : Amb 4) i * (qRot a b (u : Amb 4)) i := by
    show @inner ℝ (Amb 4) _ (u : Amb 4) (qRot a b (u : Amb 4)) = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    try exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hdot, Fin.sum_univ_four, qRot_apply]
  obtain ⟨ha2, ha3⟩ := ha
  obtain ⟨hb2, hb3⟩ := hb
  simp only [qE_symm_apply, qE_apply_zero, qE_apply_one, qE_apply_two, qE_apply_three]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, ha2, ha3, hb2, hb3]
  linear_combination ((qOf a).re * (qOf b).re - (qOf a).imI * (qOf b).imI) * hu

end G2S4a
