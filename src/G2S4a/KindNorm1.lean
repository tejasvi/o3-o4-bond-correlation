/-
G2S4a.KindNorm1 (post-freeze; (a)). M1: the insertion kinds T_X, T_Y, T_XY are dominated by T in the
quadratic-form sense on all of L²: ⟨f, T_w g⟩ = ⟨C* f, M_w C* g⟩ with C* = V^{1/2} K^{1/2} (ModesJ.CopAdj) and |w| ≤ 1, so
|⟨f, T_w g⟩| ≤ ‖C* f‖ ‖C* g‖ = √⟨f, T f⟩ √⟨g, T g⟩. Its H form (every kind ≤ λ1 on H), the operator-norm bound ‖K‖ ≤ ‖T‖
for every K with the M1 bound, and ‖T‖ = λ1 on all of L² (Jentzsch: the top eigenvector of T on L², carried by C* to the
positive-kernel operator T' = C* C, is one-signed, so it is not orthogonal to the one-signed eigenvector of T' on H).
-/
import G2S4a.ModesB
import G2S4a.Bridge3
import G2S4a.Trunc4

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-! ### the statements (a)) -/

/-- **M1** (all of L²): for w = X, Y, XY, |⟨f, T_w g⟩| ≤ √⟨f, T f⟩ √⟨g, T g⟩ -/
def stmt_M1 : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (J : ℝ), 0 < J → ∀ f g : Lp ℝ 2 (mu3 N),
    |⟪f, TX N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ ∧
    |⟪f, TY N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ ∧
    |⟪f, TXY N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ

/-- **M1, H form**: for f, g ∈ H every kind is bounded by λ1 -/
def stmt_M1H : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (J : ℝ), 0 < J → ∀ f g : Lp ℝ 2 (mu3 N), f ∈ Hinv N → g ∈ Hinv N →
    |⟪f, Top N J g⟫_ℝ| ≤ lam N J 1 * (‖f‖ * ‖g‖) ∧ |⟪f, TX N J g⟫_ℝ| ≤ lam N J 1 * (‖f‖ * ‖g‖) ∧
    |⟪f, TY N J g⟫_ℝ| ≤ lam N J 1 * (‖f‖ * ‖g‖) ∧ |⟪f, TXY N J g⟫_ℝ| ≤ lam N J 1 * (‖f‖ * ‖g‖)

/-- ‖T‖ = λ1 on all of L² (Jentzsch: the top eigenvector of T on L² lies in H) -/
def stmt_normTop_lam1 : Prop := ∀ (N : ℕ), 2 ≤ N → ∀ (J : ℝ), 0 < J → ‖Top N J‖ = lam N J 1

variable {N : ℕ}

/-! ### M1 -/

theorem norm_CopAdj_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    ‖CopAdj N J f‖ = Real.sqrt ⟪f, Top N J f⟫_ℝ := by
  rw [← norm_CopAdj_sq hN hJ, Real.sqrt_sq (norm_nonneg _)]

/-- ⟨f, K^{1/2} M_{V w} K^{1/2} g⟩ = ⟨C* f, M_w C* g⟩ -/
theorem inner_kind_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (w : C(Col N, ℝ)) (f g : Lp ℝ 2 (mu3 N)) :
    ⟪f, Khalf N J (mop (mu3 N) (vJ N J * w) (Khalf N J g))⟫_ℝ =
      ⟪CopAdj N J f, mop (mu3 N) w (CopAdj N J g)⟫_ℝ := by
  have e : vJ N J * w = vh N J * (w * vh N J) := by rw [← vh_mul_vh]; ring
  rw [← sa_inner _ (Khalf_isSelfAdjoint hN hJ), e, ← mop_comp_mop, ← mop_comp_mop]
  simp only [CopAdj, ContinuousLinearMap.comp_apply]
  rw [← sa_inner _ (mop_isSelfAdjoint _ (vh N J))]

/-- ★ the M1 bound for any column weight |w| ≤ 1 -/
theorem abs_inner_kind_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (w : C(Col N, ℝ)) (hw : ∀ x, |w x| ≤ 1)
    (f g : Lp ℝ 2 (mu3 N)) :
    |⟪f, Khalf N J (mop (mu3 N) (vJ N J * w) (Khalf N J g))⟫_ℝ| ≤
      Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ := by
  rw [inner_kind_eq hN hJ, ← norm_CopAdj_eq hN hJ f, ← norm_CopAdj_eq hN hJ g]
  have hw1 : ‖w‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by rw [Real.norm_eq_abs]; exact hw x
  have hm : ‖mop (mu3 N) w‖ ≤ 1 := (norm_mop_le w).trans hw1
  calc |⟪CopAdj N J f, mop (mu3 N) w (CopAdj N J g)⟫_ℝ| ≤ ‖CopAdj N J f‖ * ‖mop (mu3 N) w (CopAdj N J g)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖CopAdj N J f‖ * (‖mop (mu3 N) w‖ * ‖CopAdj N J g‖) :=
        mul_le_mul_of_nonneg_left ((mop (mu3 N) w).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖CopAdj N J f‖ * (1 * ‖CopAdj N J g‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (norm_nonneg _)
    _ = ‖CopAdj N J f‖ * ‖CopAdj N J g‖ := by ring

theorem M1_TX (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 N)) :
    |⟪f, TX N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ :=
  abs_inner_kind_le hN hJ (XC N) (fun x => abs_dot_le (x 0) (x 1)) f g

theorem M1_TY (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 N)) :
    |⟪f, TY N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ :=
  abs_inner_kind_le hN hJ (YC N) (fun x => abs_dot_le (x 1) (x 2)) f g

theorem M1_TXY (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 N)) :
    |⟪f, TXY N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ := by
  have h := abs_inner_kind_le hN hJ (XC N * YC N) (fun x => by
    rw [ContinuousMap.mul_apply, abs_mul]
    calc |dot (x 0) (x 1)| * |dot (x 1) (x 2)| ≤ 1 * 1 :=
          mul_le_mul (abs_dot_le (x 0) (x 1)) (abs_dot_le (x 1) (x 2)) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1) f g
  rw [← mul_assoc] at h
  exact h

theorem abs_inner_Top_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 N)) :
    |⟪f, Top N J g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ := by
  rw [← norm_CopAdj_eq hN hJ f, ← norm_CopAdj_eq hN hJ g, Top_eq_CC, ← Cop_adjoint hN hJ]
  exact abs_real_inner_le_norm _ _

/-- ★ M1 -/
theorem stmt_M1_holds : stmt_M1 := fun _ hN _ hJ f g => ⟨M1_TX hN hJ f g, M1_TY hN hJ f g, M1_TXY hN hJ f g⟩

/-! ### the H form -/

theorem lam1_nonneg' (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 ≤ lam N J 1 := dLam_nonneg _ (S0op_good hN hJ) 0

theorem inner_Top_le_lam (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    ⟪f, Top N J f⟫_ℝ ≤ lam N J 1 * ‖f‖ ^ 2 := by
  have hl : lam N J 1 = ‖Top N J ∘L PH N‖ := lam1_eq hN hJ
  rw [hl]
  exact inner_le_norm_PH _ f hf

theorem sqrt_inner_Top_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    Real.sqrt ⟪f, Top N J f⟫_ℝ ≤ Real.sqrt (lam N J 1) * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (lam1_nonneg' hN hJ)]
  exact Real.sqrt_le_sqrt (inner_Top_le_lam hN hJ f hf)

theorem bound_H_of_M1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N)
    (hg : g ∈ Hinv N) (x : ℝ) (hx : |x| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ) :
    |x| ≤ lam N J 1 * (‖f‖ * ‖g‖) := by
  have hl0 := lam1_nonneg' hN hJ
  refine hx.trans ?_
  calc Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ ≤
        (Real.sqrt (lam N J 1) * ‖f‖) * (Real.sqrt (lam N J 1) * ‖g‖) :=
        mul_le_mul (sqrt_inner_Top_le hN hJ f hf) (sqrt_inner_Top_le hN hJ g hg) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = (Real.sqrt (lam N J 1) * Real.sqrt (lam N J 1)) * (‖f‖ * ‖g‖) := by ring
    _ = lam N J 1 * (‖f‖ * ‖g‖) := by rw [Real.mul_self_sqrt hl0]

/-- ★ M1, H form -/
theorem stmt_M1H_holds : stmt_M1H := fun _ hN _ hJ f g hf hg =>
  ⟨bound_H_of_M1 hN hJ f g hf hg _ (abs_inner_Top_le hN hJ f g),
    bound_H_of_M1 hN hJ f g hf hg _ (M1_TX hN hJ f g), bound_H_of_M1 hN hJ f g hf hg _ (M1_TY hN hJ f g),
    bound_H_of_M1 hN hJ f g hf hg _ (M1_TXY hN hJ f g)⟩

/-! ### operator norms from M1 -/

theorem norm_CopAdj_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (h : Lp ℝ 2 (mu3 N)) :
    ‖CopAdj N J h‖ ≤ Real.sqrt ‖Top N J‖ * ‖h‖ := by
  rw [norm_CopAdj_eq hN hJ, ← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ⟪h, Top N J h⟫_ℝ ≤ ‖h‖ * ‖Top N J h‖ := real_inner_le_norm _ _
    _ ≤ ‖h‖ * (‖Top N J‖ * ‖h‖) := mul_le_mul_of_nonneg_left ((Top N J).le_opNorm h) (norm_nonneg _)
    _ = ‖Top N J‖ * ‖h‖ ^ 2 := by ring

/-- ★ any K with the M1 bound has ‖K‖ ≤ ‖T‖ -/
theorem norm_le_of_M1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (K : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (hK : ∀ f g, |⟪f, K g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ) : ‖K‖ ≤ ‖Top N J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  have hs := Real.mul_self_sqrt (norm_nonneg (Top N J))
  have h1 : ‖K g‖ ^ 2 ≤ ‖Top N J‖ * ‖g‖ * ‖K g‖ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪K g, K g⟫_ℝ ≤ |⟪K g, K g⟫_ℝ| := le_abs_self _
      _ ≤ Real.sqrt ⟪K g, Top N J (K g)⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ := hK (K g) g
      _ ≤ (Real.sqrt ‖Top N J‖ * ‖K g‖) * (Real.sqrt ‖Top N J‖ * ‖g‖) := by
          rw [← norm_CopAdj_eq hN hJ, ← norm_CopAdj_eq hN hJ]
          exact mul_le_mul (norm_CopAdj_le hN hJ _) (norm_CopAdj_le hN hJ _) (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = (Real.sqrt ‖Top N J‖ * Real.sqrt ‖Top N J‖) * ‖g‖ * ‖K g‖ := by ring
      _ = ‖Top N J‖ * ‖g‖ * ‖K g‖ := by rw [hs]
  by_cases h0 : ‖K g‖ = 0
  · rw [h0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hpos : 0 < ‖K g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 : ‖K g‖ * ‖K g‖ ≤ (‖Top N J‖ * ‖g‖) * ‖K g‖ := by
      calc ‖K g‖ * ‖K g‖ = ‖K g‖ ^ 2 := by ring
        _ ≤ ‖Top N J‖ * ‖g‖ * ‖K g‖ := h1
    exact le_of_mul_le_mul_right h2 hpos

/-! ### ‖T‖ = λ1 on all of L² -/

theorem norm_Cop_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (g : Lp ℝ 2 (mu3 N)) :
    ‖Cop N J g‖ ≤ Real.sqrt ‖Top N J‖ * ‖g‖ := by
  have h1 : ‖Cop N J g‖ ^ 2 ≤ ‖g‖ * (Real.sqrt ‖Top N J‖ * ‖Cop N J g‖) := by
    rw [norm_Cop_sq hN hJ]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_CopAdj_le hN hJ _) (norm_nonneg _))
  by_cases h0 : ‖Cop N J g‖ = 0
  · rw [h0]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · have hpos : 0 < ‖Cop N J g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 : ‖Cop N J g‖ * ‖Cop N J g‖ ≤ (Real.sqrt ‖Top N J‖ * ‖g‖) * ‖Cop N J g‖ := by
      calc ‖Cop N J g‖ * ‖Cop N J g‖ = ‖Cop N J g‖ ^ 2 := by ring
        _ ≤ ‖g‖ * (Real.sqrt ‖Top N J‖ * ‖Cop N J g‖) := h1
        _ = (Real.sqrt ‖Top N J‖ * ‖g‖) * ‖Cop N J g‖ := by ring
    exact le_of_mul_le_mul_right h2 hpos

theorem norm_Tp_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : ‖kop (mu3 N) (aker N J)‖ ≤ ‖Top N J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  rw [← Tp_eq hN hJ]
  have hs := Real.mul_self_sqrt (norm_nonneg (Top N J))
  calc ‖CopAdj N J (Cop N J g)‖ ≤ Real.sqrt ‖Top N J‖ * ‖Cop N J g‖ := norm_CopAdj_le hN hJ _
    _ ≤ Real.sqrt ‖Top N J‖ * (Real.sqrt ‖Top N J‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (norm_Cop_le hN hJ g) (Real.sqrt_nonneg _)
    _ = ‖Top N J‖ * ‖g‖ := by rw [← mul_assoc, hs]

theorem Tp_symm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 N)) :
    ⟪kop (mu3 N) (aker N J) f, g⟫_ℝ = ⟪f, kop (mu3 N) (aker N J) g⟫_ℝ := by
  rw [← Tp_eq hN hJ f, ← Tp_eq hN hJ g, Cop_adjoint hN hJ (Cop N J f) g,
    real_inner_comm (CopAdj N J (Cop N J g)) f, Cop_adjoint hN hJ (Cop N J g) f]
  exact real_inner_comm _ _

/-- ★ ‖T‖ = λ1 on all of L² -/
theorem norm_Top_eq_lam1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : ‖Top N J‖ = lam N J 1 := by
  have hl1 : lam N J 1 = dLam (S0op N J) 0 := rfl
  rw [hl1]
  have hlpos : 0 < dLam (S0op N J) 0 := lam1_pos hN hJ
  have hge : dLam (S0op N J) 0 ≤ ‖Top N J‖ := by
    rw [lam1_eq hN hJ]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact ((Top N J).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_PH_le v) (norm_nonneg _))
  have hTpos : 0 < ‖Top N J‖ := lt_of_lt_of_le hlpos hge
  obtain ⟨ψ0, hψ0n, hψ0⟩ :=
    exists_top_eigen (Top N J) (Top_isCompact J) (Top_isSelfAdjoint hN hJ) (Top_nonneg hN hJ) hTpos
  -- the top eigenvector of T' = C* C on L²
  have hψ : kop (mu3 N) (aker N J) (CopAdj N J ψ0) = ‖Top N J‖ • CopAdj N J ψ0 := by
    rw [← Tp_eq hN hJ, ← Top_eq_CC, hψ0, map_smul]
  have hψn : ‖CopAdj N J ψ0‖ ^ 2 = ‖Top N J‖ := by
    rw [norm_CopAdj_sq hN hJ, hψ0, real_inner_smul_right, real_inner_self_eq_norm_sq, hψ0n]
    ring
  have hψ0' : CopAdj N J ψ0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hψn
    linarith
  have hTp : ‖kop (mu3 N) (aker N J)‖ = ‖Top N J‖ := by
    apply le_antisymm (norm_Tp_le hN hJ)
    have h7 := (kop (mu3 N) (aker N J)).le_opNorm (CopAdj N J ψ0)
    rw [hψ, norm_smul, Real.norm_of_nonneg hTpos.le] at h7
    exact le_of_mul_le_mul_right h7 (norm_pos_iff.mpr hψ0')
  have hsign := jentzsch_sign (mu3 N) (aker N J) (aker_pos J) ⊤ (fun _ _ => Submodule.mem_top) (CopAdj N J ψ0)
    Submodule.mem_top hψ0' (by rw [Submodule.starProjection_top, ContinuousLinearMap.comp_id, hTp]; exact hψ)
  -- the eigenvector of T' on H (ModesJ)
  have hφH : dPhi (S0op N J) 0 ∈ Hinv N := dPhi_mem hN hJ 0
  have hφ1 : ‖dPhi (S0op N J) 0‖ = 1 := phi1_unit hN hJ hlpos
  have hTφ : Top N J (dPhi (S0op N J) 0) = dLam (S0op N J) 0 • dPhi (S0op N J) 0 := Top_dPhi hN hJ 0
  have hψHH : CopAdj N J (dPhi (S0op N J) 0) ∈ Hinv N := CopAdj_mem hN hJ _ hφH
  have hψHe : kop (mu3 N) (aker N J) (CopAdj N J (dPhi (S0op N J) 0)) =
      dLam (S0op N J) 0 • CopAdj N J (dPhi (S0op N J) 0) := by
    rw [← Tp_eq hN hJ, ← Top_eq_CC, hTφ, map_smul]
  have hψH0 : CopAdj N J (dPhi (S0op N J) 0) ≠ 0 := by
    intro h0
    have h := norm_CopAdj_sq hN hJ (dPhi (S0op N J) 0)
    rw [h0, norm_zero, hTφ, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ1] at h
    norm_num at h
    exact absurd h (ne_of_lt hlpos)
  have hsignH := jentzsch_sign (mu3 N) (aker N J) (aker_pos J) (Hinv N) abs_mem_Hinv _ hψHH hψH0
    (by rw [show (Hinv N).starProjection = PH N from rfl, norm_Tp_PH hN hJ _ hψHH hψH0 hψHe]; exact hψHe)
  have hμ : mu3 N ≠ 0 := by
    haveI := omega_isProbabilityMeasure N (by omega)
    haveI : IsProbabilityMeasure (mu3 N) := by unfold mu3 freeMeasure; infer_instance
    exact IsProbabilityMeasure.ne_zero _
  -- the two eigenvectors are not orthogonal
  have hne : ⟪CopAdj N J ψ0, CopAdj N J (dPhi (S0op N J) 0)⟫_ℝ ≠ 0 := by
    rcases hsignH with hp | hn
    · exact inner_ne_zero_of_sign (mu3 N) _ _ hμ hsign hp
    · have hg : ∀ᵐ x ∂(mu3 N), 0 < (-CopAdj N J (dPhi (S0op N J) 0) : Lp ℝ 2 (mu3 N)) x := by
        filter_upwards [Lp.coeFn_neg (CopAdj N J (dPhi (S0op N J) 0)), hn] with x h1 h2
        rw [h1, Pi.neg_apply]
        exact neg_pos.mpr h2
      have h := inner_ne_zero_of_sign (mu3 N) _ _ hμ hsign hg
      rwa [inner_neg_right, neg_ne_zero] at h
  have key : ‖Top N J‖ * ⟪CopAdj N J ψ0, CopAdj N J (dPhi (S0op N J) 0)⟫_ℝ =
      dLam (S0op N J) 0 * ⟪CopAdj N J ψ0, CopAdj N J (dPhi (S0op N J) 0)⟫_ℝ := by
    rw [← real_inner_smul_left, ← hψ, Tp_symm hN hJ, hψHe, real_inner_smul_right]
  exact mul_right_cancel₀ hne key

theorem stmt_normTop_lam1_holds : stmt_normTop_lam1 := fun _ hN _ hJ => norm_Top_eq_lam1 hN hJ

end G2S4a
