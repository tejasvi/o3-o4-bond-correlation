/-
G2S4a.ModesB: Lemma 6.3 (display (6)) for the eigen-data of T on H: the mode data of a pair and their identity.
-/
import G2S4a.ModesJ
import G2Kernel.Criterion

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- **λ_1 > 0** -/
theorem lam1_pos (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 < dLam (S0op N J) 0 := by
  have hg := S0op_good hN hJ
  let d3 : PairD := ⟨EType.t, 0, EType.t, 0, 1⟩
  have hv : d3.valid := by simp [PairD.valid, d3]
  have hn : d3.ncol = 2 + 1 := by simp [PairD.ncol, d3, pos, EType.isHor]
  have hZ := partition_pos (N := N) (by omega) (strip (2 + 1)) (uniform J)
  rw [partition_eq hN hJ d3 hv 2 hn] at hZ
  simp only [d3, L1, pos, EType.isHor, if_true, pow_zero, pow_one, ContinuousLinearMap.one_apply] at hZ
  rcases (dLam_nonneg _ hg 0).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [dLam_eq_norm _ hg 0] at h
    have hS : deflOp (S0op N J) 0 = 0 := norm_eq_zero.mp h.symm
    have hb : Top N J (bvec N J) = 0 := by
      have := congrArg (fun A => A (bvec N J)) hS
      simp only [deflOp, S0op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at this
      rwa [PH_of_mem _ (bvec_mem hN hJ)] at this
    rw [hb, inner_zero_right] at hZ
    exact lt_irrefl _ hZ

theorem Top_pow_dPhi (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k m : ℕ) :
    (Top N J ^ m) (dPhi (S0op N J) k) = dLam (S0op N J) k ^ m • dPhi (S0op N J) k := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_apply_succ, ih, map_smul, Top_dPhi hN hJ, smul_smul, pow_succ]

theorem Top_pow_isSelfAdjoint (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) :
    ∀ x y : Lp ℝ 2 (mu3 N), ⟪(Top N J ^ m) x, y⟫_ℝ = ⟪x, (Top N J ^ m) y⟫_ℝ := by
  induction m with
  | zero => intro x y; rfl
  | succ m ih =>
    intro x y
    have e : (Top N J ^ (m + 1)) y = (Top N J ^ m) (Top N J y) := by rw [pow_succ]; rfl
    rw [pow_apply_succ, sa_inner _ (Top_isSelfAdjoint hN hJ), ih, e]

/-- Q_5 x = P_H x - Σ_{j<4} ⟨φ_j, x⟩ φ_j -/
theorem Q5_apply (J : ℝ) (x : Lp ℝ 2 (mu3 N)) :
    Q5 N J x = PH N x - ∑ j ∈ Finset.range 4, ⟪dPhi (S0op N J) j, x⟫_ℝ • dPhi (S0op N J) j := by
  simp only [Q5, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, rank1_apply]

theorem Q5_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Lp ℝ 2 (mu3 N)) : Q5 N J x ∈ Hinv N := by
  rw [Q5_apply]
  exact (Hinv N).sub_mem (PH_mem x) ((Hinv N).sum_mem fun j _ => (Hinv N).smul_mem _ (dPhi_mem hN hJ j))

theorem dPhi_orth (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i j : ℕ) (hij : i ≠ j) :
    ⟪dPhi (S0op N J) i, dPhi (S0op N J) j⟫_ℝ = 0 := by
  have hg := S0op_good hN hJ
  rcases lt_or_gt_of_ne hij with h | h
  · rw [real_inner_comm]; exact (deflOp_kills _ hg j).2 i h
  · exact (deflOp_kills _ hg i).2 j h

theorem inner_dPhi_Q5 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) (hi : i < 4) (x : Lp ℝ 2 (mu3 N)) :
    ⟪dPhi (S0op N J) i, Q5 N J x⟫_ℝ = 0 := by
  have hg := S0op_good hN hJ
  rw [Q5_apply, inner_sub_right, inner_sum, ← sa_inner _ PH_isSelfAdjoint, PH_of_mem _ (dPhi_mem hN hJ i)]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right]
    rcases dPhi_unit_or_zero _ hg i with h0 | h1
    · rw [h0]; simp
    · rw [real_inner_self_eq_norm_sq, h1]; ring
  · intro j _ hji
    rw [inner_smul_right, dPhi_orth hN hJ i j (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-- the decomposition x = Σ_{j<4} ⟨φ_j, x⟩ φ_j + Q_5 x on H -/
theorem decomp_H (J : ℝ) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    x = ∑ j ∈ Finset.range 4, ⟪dPhi (S0op N J) j, x⟫_ℝ • dPhi (S0op N J) j + Q5 N J x := by
  rw [Q5_apply, PH_of_mem x hx]
  abel

/-- **the mode expansion**: for x, y ∈ H orthogonal to φ_1,
⟨x, T^m y⟩ = Σ_{l=2}^{4} λ_l^m ⟨φ_l, x⟩⟨φ_l, y⟩ + ⟨Q_5 x, T^m Q_5 y⟩ -/
theorem mode_expansion (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (x y : Lp ℝ 2 (mu3 N))
    (hx : x ∈ Hinv N) (hy : y ∈ Hinv N) (hx0 : ⟪dPhi (S0op N J) 0, x⟫_ℝ = 0) :
    ⟪x, (Top N J ^ m) y⟫_ℝ =
      ∑ j ∈ Finset.Icc 1 3, dLam (S0op N J) j ^ m * (⟪dPhi (S0op N J) j, x⟫_ℝ * ⟪dPhi (S0op N J) j, y⟫_ℝ) +
        ⟪Q5 N J x, (Top N J ^ m) (Q5 N J y)⟫_ℝ := by
  set φ := dPhi (S0op N J)
  set l := dLam (S0op N J)
  -- expand y
  have hTy : (Top N J ^ m) y = ∑ j ∈ Finset.range 4, (⟪φ j, y⟫_ℝ * l j ^ m) • φ j + (Top N J ^ m) (Q5 N J y) := by
    conv_lhs => rw [decomp_H J y hy]
    rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Top_pow_dPhi hN hJ, smul_smul]
  -- the Q5 part of x
  have hQx : ⟪x, (Top N J ^ m) (Q5 N J y)⟫_ℝ = ⟪Q5 N J x, (Top N J ^ m) (Q5 N J y)⟫_ℝ := by
    conv_lhs => rw [decomp_H J x hx]
    rw [inner_add_left, sum_inner]
    have : ∑ j ∈ Finset.range 4, ⟪⟪φ j, x⟫_ℝ • φ j, (Top N J ^ m) (Q5 N J y)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [inner_smul_left, ← Top_pow_isSelfAdjoint hN hJ m, Top_pow_dPhi hN hJ, inner_smul_left,
        inner_dPhi_Q5 hN hJ j (Finset.mem_range.mp hj)]
      simp
    rw [this, zero_add]
  rw [hTy, inner_add_right, hQx, inner_sum]
  congr 1
  rw [Finset.range_eq_Ico, show Finset.Icc 1 3 = Finset.Ico 1 4 from rfl,
    Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 4)]
  rw [inner_smul_right, real_inner_comm (φ 0) x, hx0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, real_inner_comm (φ j) x]
  ring

end G2S4a
