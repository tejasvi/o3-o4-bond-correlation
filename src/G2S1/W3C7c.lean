/-
G2S1.W3C7c (W3e;: operator tools of (C7). T_XY maps H to H, is symmetric and bounded by
√κ_0 e^{2J} √κ_0 on H (as T and T_X); its matrix M_XY on H_4 (MXYw) acts on coordinates as P T_XY P. The P/Q split
⟨a, A c⟩ = ⟨Pa, M Pc⟩ + O(‖Qa‖, ‖Qc‖) for a symmetric A with matrix M (pq_split), and the algebra of the (C7)
expression under such errors (C7_alg).
-/
import G2S1.W3C7b

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem norm_vJ_le (J : ℝ) (hJ : 0 ≤ J) : ‖vJ N J‖ ≤ Real.exp (2 * J) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_
  simp only [vJ, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h1 := abs_dot_le (x 0) (x 1)
  have h2 := abs_dot_le (x 1) (x 2)
  unfold Xf Yf
  nlinarith [abs_le.mp h1, abs_le.mp h2]

theorem norm_vJXY (J : ℝ) (hJ : 0 ≤ J) : ‖vJ N J * XC N * YC N‖ ≤ Real.exp (2 * J) := by
  have hX : ‖XC N‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
    rw [Real.norm_eq_abs]; exact abs_dot_le (x 0) (x 1)
  have hY : ‖YC N‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
    rw [Real.norm_eq_abs]; exact abs_dot_le (x 1) (x 2)
  calc ‖vJ N J * XC N * YC N‖ ≤ ‖vJ N J‖ * ‖XC N‖ * ‖YC N‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (2 * J) * 1 * 1 :=
        mul_le_mul (mul_le_mul (norm_vJ_le J hJ) hX (norm_nonneg _) (Real.exp_pos _).le) hY (norm_nonneg _)
          (by positivity)
    _ = Real.exp (2 * J) := by ring

theorem XYmop_mem (J : ℝ) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : mop (mu3 N) (vJ N J * XC N * YC N) f ∈ Hinv N := by
  rw [show vJ N J * XC N * YC N = vJ N J * (XC N * YC N) from mul_assoc _ _ _]
  exact mopIns_mem J (XC N * YC N) (fun A x => by simp only [ContinuousMap.mul_apply, XC_rot, YC_rot]) f hf

theorem TXY_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : TXY N J f ∈ Hinv N :=
  Khalf_mem hN hJ _ (XYmop_mem J _ (Khalf_mem hN hJ f hf))

theorem TX_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : TX N J f ∈ Hinv N :=
  Khalf_mem hN hJ _ (mopIns_mem J (XC N) (fun A x => XC_rot A x) _ (Khalf_mem hN hJ f hf))

theorem norm_TXY_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    ‖TXY N J h‖ ≤ Real.sqrt (kap0 N J) * (Real.exp (2 * J) * (Real.sqrt (kap0 N J) * ‖h‖)) := by
  have hK := Khalf_mem hN hJ h hh
  show ‖Khalf N J (mop (mu3 N) (vJ N J * XC N * YC N) (Khalf N J h))‖ ≤ _
  refine (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ (XYmop_mem J _ hK)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (norm_mop_apply_le _ _).trans (mul_le_mul (norm_vJXY J hJ.le) (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ hh)
    (norm_nonneg _) (Real.exp_pos _).le)

theorem norm_Top_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    ‖Top N J h‖ ≤ Real.sqrt (kap0 N J) * (Real.exp (2 * J) * (Real.sqrt (kap0 N J) * ‖h‖)) := by
  have hK := Khalf_mem hN hJ h hh
  show ‖Khalf N J (mop (mu3 N) (vJ N J) (Khalf N J h))‖ ≤ _
  refine (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ (Vop_mem J _ hK)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (norm_mop_apply_le _ _).trans (mul_le_mul (norm_vJ_le J hJ.le) (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ hh)
    (norm_nonneg _) (Real.exp_pos _).le)

theorem TXY_symm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Lp ℝ 2 (mu3 N)) :
    ⟪TXY N J x, y⟫_ℝ = ⟪x, TXY N J y⟫_ℝ := by
  show ⟪Khalf N J (mop (mu3 N) (vJ N J * XC N * YC N) (Khalf N J x)), y⟫_ℝ =
    ⟪x, Khalf N J (mop (mu3 N) (vJ N J * XC N * YC N) (Khalf N J y))⟫_ℝ
  rw [sa_inner _ (Khalf_isSelfAdjoint hN hJ), sa_inner _ (mop_isSelfAdjoint (mu3 N) (vJ N J * XC N * YC N)),
    sa_inner _ (Khalf_isSelfAdjoint hN hJ)]

/-- T_{XY,4}: the matrix of T_XY on H_4 in the basis e_i -/
def MXYw (N : ℕ) (J : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanLin (Matrix.of fun i j => ⟪eL N i, TXY N J (eL N j)⟫_ℝ)

theorem MXYw_apply (J : ℝ) (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    MXYw N J u i = ∑ j, ⟪eL N i, TXY N J (eL N j)⟫_ℝ * u j := rfl

theorem MXYw_coordw (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : MXYw N J (coordw N x) = coordw N (TXY N J (Pw N x)) := by
  ext i
  rw [MXYw_apply, coordw_apply, Pw_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, coordw_apply, mul_comm]

theorem inner_MXw (hN : 2 ≤ N) (J : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪MXw N J u, v⟫_ℝ = ⟪TX N J (embw N u), embw N v⟫_ℝ := by
  have h := MXw_coordw (N := N) J (embw N u)
  rw [coordw_embw hN, Pw_of_mem_H4 hN _ (embw_mem_H4 u)] at h
  rw [h, inner_coordw_left]

theorem inner_MXYw (hN : 2 ≤ N) (J : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪MXYw N J u, v⟫_ℝ = ⟪TXY N J (embw N u), embw N v⟫_ℝ := by
  have h := MXYw_coordw (N := N) J (embw N u)
  rw [coordw_embw hN, Pw_of_mem_H4 hN _ (embw_mem_H4 u)] at h
  rw [h, inner_coordw_left]

theorem MXw_isSymm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : (MXw N J).IsSymmetric := by
  intro u v
  rw [inner_MXw hN, real_inner_comm (MXw N J v) u, inner_MXw hN, TX_symm hN hJ]
  exact real_inner_comm _ _

theorem MXYw_isSymm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : (MXYw N J).IsSymmetric := by
  intro u v
  rw [inner_MXYw hN, real_inner_comm (MXYw N J v) u, inner_MXYw hN, TXY_symm hN hJ]
  exact real_inner_comm _ _

theorem MXYw_norm_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖MXYw N J v‖ ≤ Real.sqrt (kap0 N J) * (Real.exp (2 * J) * Real.sqrt (kap0 N J)) * ‖v‖ := by
  have e : MXYw N J v = coordw N (TXY N J (embw N v)) := by
    conv_lhs => rw [← coordw_embw hN v]
    rw [MXYw_coordw, Pw_of_mem_H4 hN _ (embw_mem_H4 v)]
  rw [e, norm_coordw hN]
  refine (norm_Pw_le hN _).trans ((norm_TXY_le hN hJ hJ1 hk21 hk10 _ (embw_mem hN v)).trans (le_of_eq ?_))
  rw [norm_embw hN]
  ring

/-- the P/Q split of a symmetric operator with matrix M on H_4 -/
theorem pq_split (hN : 2 ≤ N) (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hMA : ∀ x, M (coordw N x) = coordw N (A (Pw N x)))
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hAH : ∀ f, f ∈ Hinv N → A f ∈ Hinv N) (C K : ℝ)
    (hC : ∀ p, p ∈ H4 N → ‖Qw N (A p)‖ ≤ C * ‖p‖) (hK : ∀ f, f ∈ Hinv N → ‖A f‖ ≤ K * ‖f‖)
    (a c : Lp ℝ 2 (mu3 N)) (ha : a ∈ Hinv N) (hc : c ∈ Hinv N) :
    |⟪a, A c⟫_ℝ - ⟪coordw N a, M (coordw N c)⟫_ℝ| ≤
      C * (‖coordw N a‖ * ‖Qw N c‖ + ‖Qw N a‖ * ‖coordw N c‖) + K * (‖Qw N a‖ * ‖Qw N c‖) := by
  have e1 := inner_split hN a (A c) (hAH c hc)
  have e2 : coordw N (A c) = M (coordw N c) + coordw N (A (Qw N c)) := by
    rw [hMA, ← coordw_add, ← map_add, Pw_add_Qw c hc]
  have e3 : Qw N (A c) = Qw N (A (Pw N c)) + Qw N (A (Qw N c)) := by
    rw [← map_add, ← map_add, Pw_add_Qw c hc]
  rw [e1, e2, e3, inner_add_right, inner_add_right]
  have hC0 : 0 ≤ C := by
    have h := hC (eL N 0) (eL_mem_H4 0)
    rw [(eL_orthonormal' hN).1 0, mul_one] at h
    exact (norm_nonneg _).trans h
  have t1 : |⟪coordw N a, coordw N (A (Qw N c))⟫_ℝ| ≤ ‖coordw N a‖ * (C * ‖Qw N c‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_coordw hN]
    exact Pw_adj_le hN A hA C hC c
  have t2 : |⟪Qw N a, Qw N (A (Pw N c))⟫_ℝ| ≤ ‖Qw N a‖ * (C * ‖coordw N c‖) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_coordw hN]
    exact hC _ (Pw_mem_H4 c)
  have t3 : |⟪Qw N a, Qw N (A (Qw N c))⟫_ℝ| ≤ ‖Qw N a‖ * (K * ‖Qw N c‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_Qw_le hN _).trans (hK _ (Qw_mem hN c)))
      (norm_nonneg _))
  obtain ⟨t1a, t1b⟩ := abs_le.mp t1
  obtain ⟨t2a, t2b⟩ := abs_le.mp t2
  obtain ⟨t3a, t3b⟩ := abs_le.mp t3
  rw [abs_le]
  constructor <;> linarith

/-- the (C7) expression under errors of its three forms -/
theorem C7_alg {qT qX qXY bT bX bXY rT rX rXY BT BX BXY : ℝ} (hT : |qT - bT| ≤ rT) (hX : |qX - bX| ≤ rX)
    (hXY : |qXY - bXY| ≤ rXY) (hbT : |bT| ≤ BT) (hbX : |bX| ≤ BX) (hbXY : |bXY| ≤ BXY) :
    bXY * bT - bX ^ 2 - (rXY * BT + BXY * rT + rXY * rT + 2 * BX * rX + rX ^ 2) ≤ qXY * qT - qX ^ 2 := by
  have rT0 : 0 ≤ rT := (abs_nonneg _).trans hT
  have rX0 : 0 ≤ rX := (abs_nonneg _).trans hX
  have rXY0 : 0 ≤ rXY := (abs_nonneg _).trans hXY
  have BX0 : 0 ≤ BX := (abs_nonneg _).trans hbX
  have BXY0 : 0 ≤ BXY := (abs_nonneg _).trans hbXY
  have q1 : |(qXY - bXY) * bT| ≤ rXY * BT := by
    rw [abs_mul]; exact mul_le_mul hXY hbT (abs_nonneg _) rXY0
  have q2 : |bXY * (qT - bT)| ≤ BXY * rT := by
    rw [abs_mul]; exact mul_le_mul hbXY hT (abs_nonneg _) BXY0
  have q3 : |(qXY - bXY) * (qT - bT)| ≤ rXY * rT := by
    rw [abs_mul]; exact mul_le_mul hXY hT (abs_nonneg _) rXY0
  have q4 : |2 * bX * (qX - bX)| ≤ 2 * BX * rX := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hbX hX (abs_nonneg _) BX0
    linarith
  have q5 : (qX - bX) ^ 2 ≤ rX ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have key : qXY * qT - qX ^ 2 - (bXY * bT - bX ^ 2) =
      (qXY - bXY) * bT + bXY * (qT - bT) + (qXY - bXY) * (qT - bT) - 2 * bX * (qX - bX) - (qX - bX) ^ 2 := by ring
  linarith [(abs_le.mp q1).1, (abs_le.mp q2).1, (abs_le.mp q3).1, (abs_le.mp q4).2]

end G2S1W
