/-
G2S4a.Tet4a (Phase 3 stage C, §4): tet 4 = Π_e (l_e+1)³ Π_v C_v |Y|². Each edge factor Π_l(x_i, x_j) is
replaced by its coherent form (CR) with a pair p_e = (u_e, w_e); after Fubini the four vertex integrals are those of
VertexB (conj α(ū x w) = α(ū' x w') with u' = u j̄, w' = w j̄ at the lower end of each edge), each C_v ι(w) conj ι(u); the
w- and u-integrals separate, Y·conj Y with Y = Yint the holomorphic tetrahedron.
-/
import G2S4a.VertexB

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### w ↦ w j̄ -/

/-- the unit quaternion j -/
def jPt : Sph 4 := sOf ⟨0, 0, 1, 0⟩ (by
  have h : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ * ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num
  exact (mul_self_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (⟨0, 0, 1, 0⟩ : ℍ)]))

/-- w ↦ w j̄ -/
def rJ (w : Sph 4) : Sph 4 := rotS (qRot one4 jPt) w

theorem qOf_rJ (w : Sph 4) : qOf (rJ w) = qOf w * star (qOf jPt) := by
  rw [rJ, qOf_qRot, qOf_one4, one_mul]

theorem alphaQ_jPt : alphaQ (qOf jPt) = 0 := by
  rw [jPt, qOf_sOf]; apply Complex.ext <;> simp [alphaQ]

theorem betaQ_jPt : betaQ (qOf jPt) = 1 := by
  rw [jPt, qOf_sOf]; apply Complex.ext <;> simp [betaQ]

theorem alphaQ_j_conj (q : ℍ) : alphaQ (qOf jPt * q * star (qOf jPt)) = conj (alphaQ q) := by
  rw [alphaQ_mul, alphaQ_mul, betaQ_mul, alphaQ_star, betaQ_star, alphaQ_jPt, betaQ_jPt]
  simp only [map_zero, zero_mul, zero_sub, map_one, one_mul, mul_zero, sub_zero, map_neg, neg_neg, zero_add, mul_one]
  ring

theorem conj_alphaQ_rJ (u x w : Sph 4) :
    conj (alphaQ (star (qOf u) * qOf x * qOf w)) = alphaQ (star (qOf (rJ u)) * qOf x * qOf (rJ w)) := by
  rw [qOf_rJ, qOf_rJ, star_mul, star_star, ← alphaQ_j_conj]
  congr 1
  noncomm_ring

theorem spin_rJ (w : Sph 4) : spin (rJ w) = ![betaQ (qOf w), conj (alphaQ (qOf w))] := by
  have h1 : alphaQ (qOf (rJ w)) = betaQ (qOf w) := by
    rw [qOf_rJ, alphaQ_mul, alphaQ_star, betaQ_star, alphaQ_jPt, betaQ_jPt]
    simp
  have h2 : betaQ (qOf (rJ w)) = -alphaQ (qOf w) := by
    rw [qOf_rJ, betaQ_mul, alphaQ_star, betaQ_star, alphaQ_jPt, betaQ_jPt]
    simp
  funext i
  fin_cases i
  · simp [spin, h1]
  · simp [spin, h2]

theorem continuous_rJ : Continuous rJ := by
  have h := continuous_qRot.comp (continuous_const.prodMk continuous_id :
    Continuous fun u : Amb 4 => ((one4, jPt), u))
  exact (h.comp continuous_subtype_val).subtype_mk _

/-! ### The coherent edge factors -/

/-- the coherent integrand of one edge -/
def phiE (l : ℕ) (x y : Sph 4) (p : Sph 4 × Sph 4) : ℂ :=
  conj (alphaQ (star (qOf p.1) * qOf x * qOf p.2)) ^ l * alphaQ (star (qOf p.1) * qOf y * qOf p.2) ^ l

theorem continuous_alphaQ3 {X : Type*} [TopologicalSpace X] {f g h : X → Sph 4} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => alphaQ (star (qOf (f t)) * qOf (g t) * qOf (h t)) :=
  continuous_alphaQ_comp (((continuous_star.comp (continuous_qOf.comp hf)).mul (continuous_qOf.comp hg)).mul
    (continuous_qOf.comp hh))

theorem continuous_phiE {X : Type*} [TopologicalSpace X] (l : ℕ) {x y : X → Sph 4} {p : X → Sph 4 × Sph 4}
    (hx : Continuous x) (hy : Continuous y) (hp : Continuous p) : Continuous fun t => phiE l (x t) (y t) (p t) := by
  unfold phiE
  exact ((Complex.continuous_conj.comp (continuous_alphaQ3 (continuous_fst.comp hp) hx (continuous_snd.comp hp))).pow l).mul
    ((continuous_alphaQ3 (continuous_fst.comp hp) hy (continuous_snd.comp hp)).pow l)

/-- the holomorphic tetrahedron integrand; edges a..f = w 0..w 5 -/
def Yfun (a b c d e f : ℕ) (w : Fin 6 → Sph 4) : ℂ :=
  iotaB a b c (spin (rJ (w 0))) (spin (rJ (w 1))) (spin (rJ (w 2))) *
    iotaB a e f (spin (w 0)) (spin (rJ (w 4))) (spin (rJ (w 5))) * iotaB d b f (spin (rJ (w 3))) (spin (w 1)) (spin (w 5)) *
    iotaB d e c (spin (w 3)) (spin (w 4)) (spin (w 2))

/-- the holomorphic tetrahedron -/
def Yint (a b c d e f : ℕ) : ℂ := ∫ w, Yfun a b c d e f w ∂(Measure.pi fun _ : Fin 6 => omega 4)

theorem continuous_spin : Continuous spin := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_alphaQ
  · exact (Complex.continuous_conj.comp continuous_betaQ).neg

theorem continuous_iotaB (l1 l2 l3 : ℕ) {X : Type*} [TopologicalSpace X] {z1 z2 z3 : X → Fin 2 → ℂ}
    (h1 : Continuous z1) (h2 : Continuous z2) (h3 : Continuous z3) :
    Continuous fun t => iotaB l1 l2 l3 (z1 t) (z2 t) (z3 t) := by
  have cb : ∀ {u v : X → Fin 2 → ℂ}, Continuous u → Continuous v → Continuous fun t => brk (u t) (v t) := by
    intro u v hu hv
    unfold brk
    exact (((continuous_apply 0).comp hu).mul ((continuous_apply 1).comp hv)).sub
      (((continuous_apply 1).comp hu).mul ((continuous_apply 0).comp hv))
  unfold iotaB
  exact (((cb h1 h2).pow _).mul ((cb h2 h3).pow _)).mul ((cb h3 h1).pow _)

theorem continuous_Yfun (a b c d e f : ℕ) : Continuous (Yfun a b c d e f) := by
  have cs : ∀ i : Fin 6, Continuous fun w : Fin 6 → Sph 4 => spin (w i) :=
    fun i => continuous_spin.comp (continuous_apply i)
  have cj : ∀ i : Fin 6, Continuous fun w : Fin 6 → Sph 4 => spin (rJ (w i)) :=
    fun i => continuous_spin.comp (continuous_rJ.comp (continuous_apply i))
  unfold Yfun
  exact (((continuous_iotaB _ _ _ (cj 0) (cj 1) (cj 2)).mul (continuous_iotaB _ _ _ (cs 0) (cj 4) (cj 5))).mul
    (continuous_iotaB _ _ _ (cj 3) (cs 1) (cs 5))).mul (continuous_iotaB _ _ _ (cs 3) (cs 4) (cs 2))

end G2S4a
