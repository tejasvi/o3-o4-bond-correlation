/-
G2S1.W3Flip (W3a;: the top-bottom reflection flipL (Invariant) is an isometric
involution of L²(ω^{⊗3}) that preserves H and commutes with K^{1/2}, V, T, P_H, P and Q (Appendix A: "T commutes with the
reflection", l.2879); on the four-state basis it swaps e_110 and e_011 (coordinates: refl4).
-/
import G2S1.W3Defs

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem flipC_apply' (x : Col N) (τ : Fin 3) : flipC N x τ = x (Equiv.swap 0 2 τ) := by
  have h := flipC_apply x (Equiv.swap 0 2 τ)
  rwa [Equiv.swap_apply_self] at h

theorem flipC_flipC (x : Col N) : flipC N (flipC N x) = x := by
  funext τ; rw [flipC_apply', flipC_apply', Equiv.swap_apply_self]

theorem flipL_ae (f : Lp ℝ 2 (mu3 N)) : (flipL N f : Col N → ℝ) =ᵐ[mu3 N] (f : Col N → ℝ) ∘ flipC N :=
  compL_ae (mu3 N) (flipC N) mp_flipC f

theorem flipL_flipL (f : Lp ℝ 2 (mu3 N)) : flipL N (flipL N f) = f := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (flipL N f : Col N → ℝ) (flipC N x)) =ᵐ[mu3 N]
      fun x => (f : Col N → ℝ) (flipC N (flipC N x)) :=
    mp_flipC.quasiMeasurePreserving.ae_eq_comp (flipL_ae f)
  filter_upwards [flipL_ae (flipL N f), h1] with x a1 a2
  rw [a1, Function.comp_apply, a2, flipC_flipC]

theorem flipL_inner (f g : Lp ℝ 2 (mu3 N)) : ⟪flipL N f, flipL N g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (flipC N) mp_flipC).inner_map_map f g

theorem flipL_adj (f g : Lp ℝ 2 (mu3 N)) : ⟪flipL N f, g⟫_ℝ = ⟪f, flipL N g⟫_ℝ := by
  conv_lhs => rw [← flipL_flipL g]
  exact flipL_inner f (flipL N g)

theorem flipL_norm (f : Lp ℝ 2 (mu3 N)) : ‖flipL N f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (flipC N) mp_flipC).norm_map f

theorem kerC_flip (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Col N) :
    kerC N J ∅ (flipC N x, flipC N y) = kerC N J ∅ (x, y) := by
  rw [kerC_apply hN hJ, kerC_apply hN hJ]
  unfold kerFn
  simp only [flipC_apply']
  exact Fintype.prod_equiv (Equiv.swap 0 2) _ _ (fun τ => by simp [rowK, Equiv.swap_apply_self])

theorem vJ_flip (J : ℝ) (x : Col N) : vJ N J (flipC N x) = vJ N J x := by
  simp only [vJ, ContinuousMap.coe_mk, Xf, Yf, flipC_apply']
  have e0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left _ _
  have e1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right _ _
  rw [e0, e1, e2, dot_comm (x 2) (x 1), dot_comm (x 1) (x 0), add_comm]

theorem flipL_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (Khalf N J f) = Khalf N J (flipL N f) :=
  kop_comm_comp (mu3 N) (flipC N) mp_flipC (kerC N J ∅) (kerC_flip hN hJ) f

theorem flipL_Vop (J : ℝ) (f : Lp ℝ 2 (mu3 N)) : flipL N (Vop N J f) = Vop N J (flipL N f) :=
  mop_comm_comp (mu3 N) (flipC N) mp_flipC (vJ N J) (vJ_flip J) f

theorem flipL_Top (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (Top N J f) = Top N J (flipL N f) := by
  simp only [G2S4a.Top, ContinuousLinearMap.comp_apply]
  rw [flipL_Khalf hN hJ, flipL_Vop, flipL_Khalf hN hJ]

theorem rotC_flipC (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : rotC A (flipC N x) = flipC N (rotC A x) := by
  funext τ; simp only [rotC, flipC_apply']

theorem flipL_rotL (A : Amb N ≃ₗᵢ[ℝ] Amb N) (f : Lp ℝ 2 (mu3 N)) :
    rotL N A (flipL N f) = flipL N (rotL N A f) := by
  show compL (mu3 N) (rotC A) (mp_rotC A) (flipL N f) = flipL N (compL (mu3 N) (rotC A) (mp_rotC A) f)
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (flipL N f : Col N → ℝ) (rotC A x)) =ᵐ[mu3 N]
      fun x => (f : Col N → ℝ) (flipC N (rotC A x)) :=
    (mp_rotC A).quasiMeasurePreserving.ae_eq_comp (flipL_ae f)
  have h2 : (fun x => (compL (mu3 N) (rotC A) (mp_rotC A) f : Col N → ℝ) (flipC N x)) =ᵐ[mu3 N]
      fun x => (f : Col N → ℝ) (rotC A (flipC N x)) :=
    mp_flipC.quasiMeasurePreserving.ae_eq_comp (compL_ae (mu3 N) (rotC A) (mp_rotC A) f)
  filter_upwards [compL_ae (mu3 N) (rotC A) (mp_rotC A) (flipL N f),
    flipL_ae (compL (mu3 N) (rotC A) (mp_rotC A) f), h1, h2]
    with x a1 a2 a3 a4
  rw [a1, a2, Function.comp_apply, Function.comp_apply, a3, a4, rotC_flipC]

theorem flipL_mem (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : flipL N f ∈ Hinv N := by
  rw [mem_Hinv] at hf ⊢
  intro A
  rw [flipL_rotL, hf A]

theorem flipL_PH (f : Lp ℝ 2 (mu3 N)) : flipL N (PH N f) = PH N (flipL N f) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (flipL_mem _ (PH_mem f)) ?_
  intro w hw
  rw [← map_sub, flipL_adj]
  exact Submodule.inner_left_of_mem_orthogonal (flipL_mem w hw) (Submodule.sub_starProjection_mem_orthogonal f)

theorem continuous_flipC : Continuous (flipC N) := by
  have : (flipC N : Col N → Col N) = fun x τ => x (Equiv.swap 0 2 τ) := by funext x τ; exact flipC_apply' x τ
  rw [this]
  exact continuous_pi fun τ => continuous_apply _

/-- e_0, e_110, e_101, e_011 ↦ e_0, e_011, e_101, e_110 -/
theorem flipL_eL (hN : 2 ≤ N) (i : Fin 4) : flipL N (eL N i) = eL N (Equiv.swap 1 3 i) := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (eL N i : Col N → ℝ) (flipC N x)) =ᵐ[mu3 N] fun x => (eFn N i) (flipC N x) :=
    mp_flipC.quasiMeasurePreserving.ae_eq_comp (toL2_ae (mu3 N) (eFn N i))
  filter_upwards [flipL_ae (eL N i), h1, toL2_ae (mu3 N) (eFn N (Equiv.swap 1 3 i))] with x a1 a2 a3
  rw [a1, Function.comp_apply, a2]
  have e3 : (eL N (Equiv.swap 1 3 i) : Col N → ℝ) x = eFn N (Equiv.swap 1 3 i) x := a3
  rw [e3]
  have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left _ _
  have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have s2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right _ _
  fin_cases i <;> simp [eFn, XC, YC, ZC, Xf, Yf, Zf, flipC_apply', s0, s1, s2, dot_comm, Equiv.swap_apply_of_ne_of_ne]

theorem flipL_Pw (hN : 2 ≤ N) (f : Lp ℝ 2 (mu3 N)) : flipL N (Pw N f) = Pw N (flipL N f) := by
  rw [Pw_apply, Pw_apply, map_sum]
  simp only [map_smul, flipL_eL hN]
  have h : ∀ i, ⟪eL N i, flipL N f⟫_ℝ = ⟪eL N (Equiv.swap 1 3 i), f⟫_ℝ := fun i => by
    rw [← flipL_adj, flipL_eL hN]
  simp only [h]
  exact Fintype.sum_equiv (Equiv.swap 1 3) _ _ (fun i => by simp [Equiv.swap_apply_self])

theorem flipL_Qw (hN : 2 ≤ N) (f : Lp ℝ 2 (mu3 N)) : flipL N (Qw N f) = Qw N (flipL N f) := by
  simp only [Qw, sub_apply, map_sub, flipL_PH, flipL_Pw hN]

theorem flipL_S0op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (S0op N J f) = S0op N J (flipL N f) := by
  simp only [S0op, ContinuousLinearMap.comp_apply]
  rw [flipL_Top hN hJ, flipL_PH]

/-- in the four-state coordinates the reflection is refl4 -/
theorem coordw_flipL (hN : 2 ≤ N) (f : Lp ℝ 2 (mu3 N)) : coordw N (flipL N f) = refl4 (coordw N f) := by
  have h : ∀ i, ⟪eL N i, flipL N f⟫_ℝ = ⟪eL N (Equiv.swap 1 3 i), f⟫_ℝ := fun i => by
    rw [← flipL_adj, flipL_eL hN]
  ext i
  fin_cases i <;> simp [coordw, refl4, h, v4, Equiv.swap_apply_of_ne_of_ne]

end G2S1W
