/-
G2S4a.ModesJ: λ_1 > 0 and ⟨φ_1, b⟩ ≠ 0 ("φ_1 positive", Section 6.3), by Jentzsch's theorem for
T' = V^{1/2} K V^{1/2} = C* C, an integral operator with a positive continuous kernel, where T = C C* and
C = K^{1/2} V^{1/2}: ψ = C* φ_1 is a top eigenvector of T' on H (‖T' P_H‖ = ‖T P_H‖ by the C*-identity), hence
one-signed, and ⟨φ_1, b⟩ = ⟨ψ, V^{1/2} 1⟩.
-/
import G2S4a.ModesA

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- e^{J(X+Y)/2}, the weight of V^{1/2} -/
def vh (N : ℕ) (J : ℝ) : C(Col N, ℝ) :=
  ⟨fun x => Real.exp (J / 2 * (Xf x + Yf x)),
    Real.continuous_exp.comp (continuous_const.mul (continuous_Xf.add continuous_Yf))⟩

theorem vh_mul_vh (J : ℝ) : vh N J * vh N J = vJ N J := by
  ext x
  simp only [vh, vJ, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ← Real.exp_add]
  ring_nf

theorem vh_rot (J : ℝ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : vh N J (rotC A x) = vh N J x := by
  simp only [vh, ContinuousMap.coe_mk, Xf_rot, Yf_rot]

/-- C = K^{1/2} V^{1/2} and C* = V^{1/2} K^{1/2} -/
def Cop (N : ℕ) (J : ℝ) := Khalf N J ∘L mop (mu3 N) (vh N J)
def CopAdj (N : ℕ) (J : ℝ) := mop (mu3 N) (vh N J) ∘L Khalf N J

theorem Cop_adjoint (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Lp ℝ 2 (mu3 N)) :
    ⟪CopAdj N J x, y⟫_ℝ = ⟪x, Cop N J y⟫_ℝ := by
  simp only [Cop, CopAdj, ContinuousLinearMap.comp_apply]
  rw [sa_inner _ (mop_isSelfAdjoint _ _), sa_inner _ (Khalf_isSelfAdjoint hN hJ)]

theorem Top_eq_CC (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : Top N J x = Cop N J (CopAdj N J x) := by
  simp only [Top, Cop, CopAdj, ContinuousLinearMap.comp_apply]
  congr 1
  rw [← ContinuousLinearMap.comp_apply (mop (mu3 N) (vh N J)), mop_comp_mop, vh_mul_vh]
  rfl

/-- the kernel of T' = C* C: e^{J(X+Y)(x)/2} K(x, y) e^{J(X+Y)(y)/2} > 0 -/
def aker (N : ℕ) (J : ℝ) : C(Col N × Col N, ℝ) := kmulL (vh N J) (kmulR (κJ N J) (vh N J))

theorem aker_pos (J : ℝ) (p : Col N × Col N) : 0 < aker N J p := by
  simp only [aker, kmulL, kmulR, ContinuousMap.coe_mk, κJ, rowExp, vh]
  have h : 0 < ∏ τ : Fin 3, Real.exp (J * dot (p.1 τ) (p.2 τ)) := Finset.prod_pos fun τ _ => Real.exp_pos _
  positivity

theorem Tp_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Lp ℝ 2 (mu3 N)) :
    CopAdj N J (Cop N J x) = kop (mu3 N) (aker N J) x := by
  simp only [Cop, CopAdj, ContinuousLinearMap.comp_apply]
  rw [Khalf_Khalf_apply hN hJ]
  unfold aker Kop
  have h1 : kop (mu3 N) (κJ N J) (mop (mu3 N) (vh N J) x) = kop (mu3 N) (kmulR (κJ N J) (vh N J)) x := by
    rw [← kop_comp_mop]; rfl
  have h2 : mop (mu3 N) (vh N J) (kop (mu3 N) (kmulR (κJ N J) (vh N J)) x) =
      kop (mu3 N) (kmulL (vh N J) (kmulR (κJ N J) (vh N J))) x := by
    rw [← mop_comp_kop]; rfl
  rw [h1, h2]

theorem Cop_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : Cop N J f ∈ Hinv N :=
  Khalf_mem hN hJ _ (mop_mem_Hinv _ (vh_rot J) f hf)

theorem CopAdj_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    CopAdj N J f ∈ Hinv N := mop_mem_Hinv _ (vh_rot J) _ (Khalf_mem hN hJ f hf)

/-- an operator A preserving H whose adjoint B also preserves H commutes with P_H -/
theorem comm_PH' (A B : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hAB : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    (hA : ∀ f ∈ Hinv N, A f ∈ Hinv N) (hB : ∀ f ∈ Hinv N, B f ∈ Hinv N) (x : Lp ℝ 2 (mu3 N)) :
    PH N (A x) = A (PH N x) := by
  have h1 : PH N (A (x - PH N x)) = 0 := by
    show (Hinv N).starProjection (A (x - PH N x)) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, hAB]
    have hx : x - PH N x ∈ (Hinv N)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rw [Submodule.mem_orthogonal] at hx
    rw [real_inner_comm]
    exact hx _ (hB u hu)
  have h2 : PH N (A (PH N x)) = A (PH N x) := PH_of_mem _ (hA _ (PH_mem x))
  rw [map_sub, map_sub, h2, sub_eq_zero] at h1
  exact h1

/-- ‖C v‖² = ⟨v, C* C v⟩ and ‖C* v‖² = ⟨v, T v⟩ -/
theorem norm_Cop_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (v : Lp ℝ 2 (mu3 N)) :
    ‖Cop N J v‖ ^ 2 = ⟪v, CopAdj N J (Cop N J v)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← Cop_adjoint hN hJ, real_inner_comm]

theorem norm_CopAdj_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (v : Lp ℝ 2 (mu3 N)) :
    ‖CopAdj N J v‖ ^ 2 = ⟪v, Top N J v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, Cop_adjoint hN hJ, Top_eq_CC]

/-- for v ∈ H, ⟨v, T v⟫ ≤ ‖T P_H‖ ‖v‖² -/
theorem inner_le_norm_PH (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (v : Lp ℝ 2 (mu3 N)) (hv : v ∈ Hinv N) :
    ⟪v, A v⟫_ℝ ≤ ‖A ∘L PH N‖ * ‖v‖ ^ 2 := by
  have h : A v = (A ∘L PH N) v := by rw [ContinuousLinearMap.comp_apply, PH_of_mem v hv]
  rw [h]
  calc ⟪v, (A ∘L PH N) v⟫_ℝ ≤ ‖v‖ * ‖(A ∘L PH N) v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A ∘L PH N‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((A ∘L PH N).le_opNorm v) (norm_nonneg _)
    _ = ‖A ∘L PH N‖ * ‖v‖ ^ 2 := by ring

theorem norm_PH_le (v : Lp ℝ 2 (mu3 N)) : ‖PH N v‖ ≤ ‖v‖ := by
  have h := Submodule.norm_starProjection_apply_le (Hinv N) v
  exact h

theorem lam1_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : dLam (S0op N J) 0 = ‖Top N J ∘L PH N‖ :=
  dLam_eq_norm _ (S0op_good hN hJ) 0

/-- the norm of T' on H is λ_1, given a T'-eigenvector in H with eigenvalue λ_1 -/
theorem norm_Tp_PH (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ψ : Lp ℝ 2 (mu3 N)) (hψH : ψ ∈ Hinv N) (hψ0 : ψ ≠ 0)
    (hψ : kop (mu3 N) (aker N J) ψ = dLam (S0op N J) 0 • ψ) :
    ‖kop (mu3 N) (aker N J) ∘L PH N‖ = dLam (S0op N J) 0 := by
  set l := dLam (S0op N J) 0
  have hl0 : 0 ≤ l := dLam_nonneg _ (S0op_good hN hJ) 0
  have hl1 : l = ‖Top N J ∘L PH N‖ := lam1_eq hN hJ
  have h1 : ∀ u ∈ Hinv N, ‖CopAdj N J u‖ ^ 2 ≤ l * ‖u‖ ^ 2 := by
    intro u hu
    rw [norm_CopAdj_sq hN hJ, hl1]
    exact inner_le_norm_PH _ u hu
  have h2 : ∀ w ∈ Hinv N, ‖Cop N J w‖ ^ 2 ≤ l * ‖w‖ ^ 2 := by
    intro w hw
    have ha : ‖Cop N J w‖ ^ 2 ≤ ‖w‖ * ‖CopAdj N J (Cop N J w)‖ := by
      rw [norm_Cop_sq hN hJ]; exact real_inner_le_norm _ _
    have hb := h1 _ (Cop_mem hN hJ w hw)
    have hc0 := norm_nonneg (Cop N J w)
    have hw0 := norm_nonneg w
    have hd0 := norm_nonneg (CopAdj N J (Cop N J w))
    by_cases hc : ‖Cop N J w‖ = 0
    · rw [hc]
      have := mul_nonneg hl0 (sq_nonneg ‖w‖)
      simpa using this
    · have hcpos : 0 < ‖Cop N J w‖ := lt_of_le_of_ne hc0 (Ne.symm hc)
      have h4 : (‖Cop N J w‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 * (l * ‖Cop N J w‖ ^ 2) := by
        calc (‖Cop N J w‖ ^ 2) ^ 2 ≤ (‖w‖ * ‖CopAdj N J (Cop N J w)‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) ha 2
          _ = ‖w‖ ^ 2 * ‖CopAdj N J (Cop N J w)‖ ^ 2 := by ring
          _ ≤ ‖w‖ ^ 2 * (l * ‖Cop N J w‖ ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
      have h5 : 0 < ‖Cop N J w‖ ^ 2 := by positivity
      nlinarith
  have h3 : ∀ w ∈ Hinv N, ‖kop (mu3 N) (aker N J) w‖ ≤ l * ‖w‖ := by
    intro w hw
    rw [← Tp_eq hN hJ]
    have hb := h1 _ (Cop_mem hN hJ w hw)
    have hc := h2 w hw
    have hsq : ‖CopAdj N J (Cop N J w)‖ ^ 2 ≤ (l * ‖w‖) ^ 2 := by
      calc ‖CopAdj N J (Cop N J w)‖ ^ 2 ≤ l * ‖Cop N J w‖ ^ 2 := hb
        _ ≤ l * (l * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hc hl0
        _ = (l * ‖w‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hl0 fun v => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact (h3 _ (PH_mem v)).trans (mul_le_mul_of_nonneg_left (norm_PH_le v) hl0)
  · have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
    have h6 : ‖(kop (mu3 N) (aker N J) ∘L PH N) ψ‖ = l * ‖ψ‖ := by
      rw [ContinuousLinearMap.comp_apply, PH_of_mem ψ hψH, hψ, norm_smul, Real.norm_of_nonneg hl0]
    have h7 := (kop (mu3 N) (aker N J) ∘L PH N).le_opNorm ψ
    rw [h6] at h7
    exact le_of_mul_le_mul_right h7 hn

theorem phi1_unit (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hl : 0 < dLam (S0op N J) 0) : ‖dPhi (S0op N J) 0‖ = 1 := by
  have hg := S0op_good hN hJ
  have hpos : 0 < ‖deflOp (S0op N J) 0‖ := by rw [← dLam_eq_norm _ hg 0]; exact hl
  have h' : GoodOp (deflOp (S0op N J) 0) ∧ 0 < ‖deflOp (S0op N J) 0‖ := ⟨deflOp_good _ hg 0, hpos⟩
  have hs := Classical.choose_spec (exists_top_eigen (deflOp (S0op N J) 0) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)
  have e : topPair (deflOp (S0op N J) 0) = (‖deflOp (S0op N J) 0‖,
      Classical.choose (exists_top_eigen (deflOp (S0op N J) 0) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)) := by
    unfold topPair; exact dif_pos h'
  show ‖(topPair (deflOp (S0op N J) 0)).2‖ = 1
  rw [e]
  exact hs.1

/-- **Jentzsch: ⟨φ_1, b⟩ ≠ 0** (given λ_1 > 0) -/
theorem inner_phi1_bvec_ne (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hl : 0 < dLam (S0op N J) 0) :
    ⟪dPhi (S0op N J) 0, bvec N J⟫_ℝ ≠ 0 := by
  have hg := S0op_good hN hJ
  set φ := dPhi (S0op N J) 0
  set l := dLam (S0op N J) 0
  have hφH : φ ∈ Hinv N := dPhi_mem hN hJ 0
  have hφ1 : ‖φ‖ = 1 := phi1_unit hN hJ hl
  have hTφ : Top N J φ = l • φ := Top_dPhi hN hJ 0
  set ψ := CopAdj N J φ
  have hψH : ψ ∈ Hinv N := CopAdj_mem hN hJ φ hφH
  have hψ : kop (mu3 N) (aker N J) ψ = l • ψ := by
    rw [← Tp_eq hN hJ]
    show CopAdj N J (Cop N J (CopAdj N J φ)) = l • CopAdj N J φ
    rw [← Top_eq_CC, hTφ, map_smul]
  have hψ0 : ψ ≠ 0 := by
    intro h0
    have h := norm_CopAdj_sq hN hJ φ
    rw [show CopAdj N J φ = ψ from rfl, h0, norm_zero, hTφ, inner_smul_right, real_inner_self_eq_norm_sq,
      hφ1] at h
    norm_num at h
    exact absurd h (ne_of_lt hl)
  have hsign := jentzsch_sign (mu3 N) (aker N J) (aker_pos J) (Hinv N) abs_mem_Hinv ψ hψH hψ0
    (by rw [show (Hinv N).starProjection = PH N from rfl, norm_Tp_PH hN hJ ψ hψH hψ0 hψ]; exact hψ)
  have hμ : mu3 N ≠ 0 := by
    haveI := omega_isProbabilityMeasure N (by omega)
    haveI : IsProbabilityMeasure (mu3 N) := by unfold mu3 freeMeasure; infer_instance
    exact IsProbabilityMeasure.ne_zero _
  have hg0 : ∀ᵐ x ∂(mu3 N), 0 < (toL2 (mu3 N) (vh N J) : Col N → ℝ) x := by
    filter_upwards [toL2_ae (mu3 N) (vh N J)] with x hx
    rw [hx]; exact Real.exp_pos _
  have hne := inner_ne_zero_of_sign (mu3 N) ψ _ hμ hsign hg0
  have hb : bvec N J = Cop N J (toL2 (mu3 N) (vh N J)) := by
    rw [bvec, Vop, ← vh_mul_vh, ← mop_comp_mop]
    simp only [Cop, ContinuousLinearMap.comp_apply]
    congr 2
    unfold one
    rw [← toL2_mul, mul_one]
  rw [hb, ← Cop_adjoint hN hJ]
  exact hne

end G2S4a
