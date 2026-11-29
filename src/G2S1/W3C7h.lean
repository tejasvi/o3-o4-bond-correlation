/-
G2S1.W3C7h (W3e;: (C7) from the four-state value, generic in N (C7_gen). With L_0 = T^i b
= u_L(φ_1 + ε_L) and R_0 = u_R(φ_1 + ε_R), the (C7) expression is (u_L u_R)² [q_XY q_T - q_X²] (⟨L, T_Y R⟩ = ⟨L, T_X R⟩ by
the reflection); each q = ⟨coordw a, M coordw c⟩ + O(‖Q a‖) (pq_split), and the four-state part is ≥ α²γ² D4 - R (E4_pert)
with α, γ ≥ 1 - t - ‖ε‖.
-/
import G2S1.W3C7g

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- the facts of a = φ_1 + ε_L in four-state coordinates -/
theorem vec_a (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ψ0 : EuclideanSpace ℝ (Fin 4)) (hψ0 : ‖ψ0‖ = 1) (σ t E X1 : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (ht : ‖coordw N (G2S4a.phi1 N J) - σ • ψ0‖ ≤ t) (hX1 : ‖Qw N (G2S4a.phi1 N J)‖ ≤ X1)
    (ε : Lp ℝ 2 (mu3 N)) (hεH : ε ∈ Hinv N) (hE : ‖ε‖ ≤ E) :
    G2S4a.phi1 N J + ε ∈ Hinv N ∧ ‖coordw N (G2S4a.phi1 N J + ε)‖ ≤ 1 + E ∧
      ‖Qw N (G2S4a.phi1 N J + ε)‖ ≤ X1 + E ∧ |⟪ψ0, coordw N (G2S4a.phi1 N J + ε)⟫_ℝ| ≤ 1 + E ∧
      1 - t - E ≤ |⟪ψ0, coordw N (G2S4a.phi1 N J + ε)⟫_ℝ| ∧
      ‖G2Num.Eigen.perpPart ψ0 (coordw N (G2S4a.phi1 N J + ε))‖ ≤ t + E := by
  have hφ1 : ‖G2S4a.phi1 N J‖ = 1 := phi1_unit hN hJ (lam1_pos hN hJ)
  have hcφ : ‖coordw N (G2S4a.phi1 N J)‖ ≤ 1 := by rw [norm_coordw hN, ← hφ1]; exact norm_Pw_le hN _
  have hcε : ‖coordw N ε‖ ≤ E := by rw [norm_coordw hN]; exact (norm_Pw_le hN _).trans hE
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hca : ‖coordw N (G2S4a.phi1 N J + ε)‖ ≤ 1 + E := by
    rw [coordw_add]; exact (norm_add_le _ _).trans (add_le_add hcφ hcε)
  refine ⟨(Hinv N).add_mem (dPhi_mem hN hJ 0) hεH, hca, ?_, ?_, ?_, ?_⟩
  · rw [map_add]; exact (norm_add_le _ _).trans (add_le_add hX1 ((norm_Qw_le hN _).trans hE))
  · exact (abs_real_inner_le_norm _ _).trans (by rw [hψ0, one_mul]; exact hca)
  · have e : ⟪ψ0, coordw N (G2S4a.phi1 N J + ε)⟫_ℝ =
        σ + ⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ + ⟪ψ0, coordw N ε⟫_ℝ := by
      rw [coordw_add, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hψ0]; ring
    have b1 : |⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ| ≤ t :=
      (abs_real_inner_le_norm _ _).trans (by rw [hψ0, one_mul]; exact ht)
    have b2 : |⟪ψ0, coordw N ε⟫_ℝ| ≤ E := (abs_real_inner_le_norm _ _).trans (by rw [hψ0, one_mul]; exact hcε)
    rw [e]
    have b4 : |σ| - |⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ| ≤ |σ + ⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ| := by
      have := abs_sub_abs_le_abs_sub σ (-⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ)
      rw [abs_neg, sub_neg_eq_add] at this; exact this
    have b5 : |σ + ⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ| - |⟪ψ0, coordw N ε⟫_ℝ| ≤
        |σ + ⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ + ⟪ψ0, coordw N ε⟫_ℝ| := by
      have := abs_sub_abs_le_abs_sub (σ + ⟪ψ0, coordw N (G2S4a.phi1 N J) - σ • ψ0⟫_ℝ) (-⟪ψ0, coordw N ε⟫_ℝ)
      rw [abs_neg, sub_neg_eq_add] at this; exact this
    linarith
  · have e : G2Num.Eigen.perpPart ψ0 (coordw N (G2S4a.phi1 N J + ε)) =
        G2Num.Eigen.perpPart ψ0 (coordw N (G2S4a.phi1 N J) - σ • ψ0) + G2Num.Eigen.perpPart ψ0 (coordw N ε) := by
      rw [pp_sub, pp_smul, pp_self _ hψ0, smul_zero, sub_zero, ← pp_add, coordw_add]
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_pp_le _ _ hψ0).trans ht) ((norm_pp_le _ _ hψ0).trans hcε))

/-- T^i b = u (φ_1 + ε_L(t, i)) with u = ⟨φ_1, T^i b⟩ -/
theorem Lvec_eq (N : ℕ) (J : ℝ) (i : ℕ) (hu : ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ ≠ 0) :
    (Top N J ^ i) (bvec N J) =
      ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ • (G2S4a.phi1 N J + epsL N J EType.t i) := by
  show (Top N J ^ i) (bvec N J) = ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ •
    (G2S4a.phi1 N J + (⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ)⁻¹ •
      ((Top N J ^ i) (bvec N J) - ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ • G2S4a.phi1 N J))
  rw [smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul]
  abel

/-- the (C7) expression scales by (u v)² -/
theorem C7_scale (A0 A1 A2 : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (u v : ℝ) (a c : Lp ℝ 2 (mu3 N)) :
    ⟪u • a, A0 (v • c)⟫_ℝ * ⟪u • a, A1 (v • c)⟫_ℝ - ⟪u • a, A2 (v • c)⟫_ℝ ^ 2 =
      (u * v) ^ 2 * (⟪a, A0 c⟫_ℝ * ⟪a, A1 c⟫_ℝ - ⟪a, A2 c⟫_ℝ ^ 2) := by
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

set_option maxHeartbeats 1000000 in
/-- **(C7) from the four-state value**, generic in N -/
theorem C7_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw N J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (t E X1 μ' KT KX KXY kxy μb D CT CX CXY KT' KX' KXY' : ℝ)
    (ht : ‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ ≤ t) (hE : ∀ i, ‖epsL N J EType.t i‖ ≤ E)
    (hX1 : ‖Qw N (G2S4a.phi1 N J)‖ ≤ X1) (hμ' : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ μ')
    (hKT : ∀ v, ‖Mw N J v‖ ≤ KT * ‖v‖) (hKX : ∀ v, ‖MXw N J v‖ ≤ KX * ‖v‖) (hKXY : ∀ v, ‖MXYw N J v‖ ≤ KXY * ‖v‖)
    (hkxy : ‖G2Num.Eigen.perpPart (ψ 0) (MXYw N J (ψ 0))‖ ≤ kxy)
    (hμb : |hM.eigenvalues finrank_euclideanSpace_fin 0| ≤ μb)
    (hD : D ≤ hM.eigenvalues finrank_euclideanSpace_fin 0 * ⟪ψ 0, MXYw N J (ψ 0)⟫_ℝ - ⟪ψ 0, MXw N J (ψ 0)⟫_ℝ ^ 2)
    (hD0 : 0 ≤ D)
    (hCT : ∀ p, p ∈ H4 N → ‖Qw N (Top N J p)‖ ≤ CT * ‖p‖) (hCX : ∀ p, p ∈ H4 N → ‖Qw N (TX N J p)‖ ≤ CX * ‖p‖)
    (hCXY : ∀ p, p ∈ H4 N → ‖Qw N (TXY N J p)‖ ≤ CXY * ‖p‖)
    (hKT' : ∀ f, f ∈ Hinv N → ‖Top N J f‖ ≤ KT' * ‖f‖) (hKX' : ∀ f, f ∈ Hinv N → ‖TX N J f‖ ≤ KX' * ‖f‖)
    (hKXY' : ∀ f, f ∈ Hinv N → ‖TXY N J f‖ ≤ KXY' * ‖f‖)
    (hu : ∀ i, ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ ≠ 0) (htE : t + E ≤ 1)
    (hfin : ((1 + E) ^ 2 * KXY * (μ' * (t + E) ^ 2) +
        (2 * (1 + E) * kxy * (t + E) + KXY * (t + E) ^ 2) * ((1 + E) ^ 2 * μb + μ' * (t + E) ^ 2) +
        2 * (1 + E) ^ 2 * KX * (2 * (1 + E) * KX * (t + E) + KX * (t + E) ^ 2) +
        (2 * (1 + E) * KX * (t + E) + KX * (t + E) ^ 2) ^ 2) +
      ((CXY * (2 * (1 + E) * (X1 + E)) + KXY' * (X1 + E) ^ 2) * ((1 + E) ^ 2 * KT) +
        (1 + E) ^ 2 * KXY * (CT * (2 * (1 + E) * (X1 + E)) + KT' * (X1 + E) ^ 2) +
        (CXY * (2 * (1 + E) * (X1 + E)) + KXY' * (X1 + E) ^ 2) * (CT * (2 * (1 + E) * (X1 + E)) + KT' * (X1 + E) ^ 2) +
        2 * ((1 + E) ^ 2 * KX) * (CX * (2 * (1 + E) * (X1 + E)) + KX' * (X1 + E) ^ 2) +
        (CX * (2 * (1 + E) * (X1 + E)) + KX' * (X1 + E) ^ 2) ^ 2) < (1 - t - E) ^ 4 * D) :
    C7 N J := by
  intro i i'
  have hψ0 : ‖ψ 0‖ = 1 := hon.1 0
  have hLf := flipL_Tpow_b hN hJ i
  have hRf := flipL_Tpow_b hN hJ i'
  rw [inner_TY_flip hN hJ _ _ hLf hRf, Lvec_eq N J i (hu i), Lvec_eq N J i' (hu i')]
  rw [show ∀ x : ℝ, x * x = x ^ 2 from fun x => (sq x).symm, C7_scale]
  have hui := hu i
  have hui' := hu i'
  refine mul_pos (by positivity) ?_
  -- the vectors
  obtain ⟨ha, hca, hQa, hαa, hαl, hda⟩ := vec_a hN hJ (ψ 0) hψ0 σ t E X1 hσ ht hX1 _ (epsL_mem hN hJ _ i) (hE i)
  obtain ⟨hc, hcc, hQc, hγa, hγl, hdc⟩ := vec_a hN hJ (ψ 0) hψ0 σ t E X1 hσ ht hX1 _ (epsL_mem hN hJ _ i') (hE i')
  set a := G2S4a.phi1 N J + epsL N J EType.t i
  set c := G2S4a.phi1 N J + epsL N J EType.t i'
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hX10 : 0 ≤ X1 := (norm_nonneg _).trans hX1
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  -- the P/Q splits
  have sT := pq_split hN (Top N J) (Mw N J) (Mw_coordw J) (fun x y => sa_inner _ (Top_isSelfAdjoint hN hJ) x y)
    (fun f hf => Top_mem hN hJ f hf) CT KT' hCT hKT' a c ha hc
  have sX := pq_split hN (TX N J) (MXw N J) (MXw_coordw J) (TX_symm hN hJ) (fun f hf => TX_mem hN hJ f hf) CX KX' hCX
    hKX' a c ha hc
  have sXY := pq_split hN (TXY N J) (MXYw N J) (MXYw_coordw J) (TXY_symm hN hJ) (fun f hf => TXY_mem hN hJ f hf) CXY
    KXY' hCXY hKXY' a c ha hc
  have rb : ∀ C K : ℝ, 0 ≤ C → 0 ≤ K →
      C * (‖coordw N a‖ * ‖Qw N c‖ + ‖Qw N a‖ * ‖coordw N c‖) + K * (‖Qw N a‖ * ‖Qw N c‖) ≤
        C * (2 * (1 + E) * (X1 + E)) + K * (X1 + E) ^ 2 := fun C K hC hK => by
    have q1 := mul_le_mul hca hQc (norm_nonneg _) (by linarith)
    have q2 := mul_le_mul hQa hcc (norm_nonneg _) (by linarith)
    have q3 := mul_le_mul hQa hQc (norm_nonneg _) (by linarith)
    have := mul_le_mul_of_nonneg_left (add_le_add q1 q2) hC
    have := mul_le_mul_of_nonneg_left q3 hK
    linarith
  have hCT0 : 0 ≤ CT := by
    have h0 := hCT (eL N 0) (eL_mem_H4 0)
    rw [(eL_orthonormal' hN).1 0, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hCX0 : 0 ≤ CX := by
    have h0 := hCX (eL N 0) (eL_mem_H4 0)
    rw [(eL_orthonormal' hN).1 0, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hCXY0 : 0 ≤ CXY := by
    have h0 := hCXY (eL N 0) (eL_mem_H4 0)
    rw [(eL_orthonormal' hN).1 0, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hK0 : ∀ (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (K : ℝ), (∀ f, f ∈ Hinv N → ‖A f‖ ≤ K * ‖f‖) → 0 ≤ K :=
    fun A K h => by
      have h0 := h (eL N 0) (eL_mem_Hinv hN 0)
      rw [(eL_orthonormal' hN).1 0, mul_one] at h0
      exact (norm_nonneg _).trans h0
  have sT' := sT.trans (rb CT KT' hCT0 (hK0 _ _ hKT'))
  have sX' := sX.trans (rb CX KX' hCX0 (hK0 _ _ hKX'))
  have sXY' := sXY.trans (rb CXY KXY' hCXY0 (hK0 _ _ hKXY'))
  -- the four-state forms
  have hbnd : ∀ (M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (K : ℝ), (∀ v, ‖M v‖ ≤ K * ‖v‖) →
      |⟪coordw N a, M (coordw N c)⟫_ℝ| ≤ (1 + E) ^ 2 * K := fun M K h => by
    have hK : 0 ≤ K := by
      have := h (ψ 0); rw [hψ0, mul_one] at this; exact (norm_nonneg _).trans this
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := mul_le_mul hca ((h _).trans (mul_le_mul_of_nonneg_left hcc hK)) (norm_nonneg _) (by linarith)
    linarith
  have key1 := C7_alg sT' sX' sXY' (hbnd _ _ hKT) (hbnd _ _ hKX) (hbnd _ _ hKXY)
  -- E4_pert
  have hkx : ‖G2Num.Eigen.perpPart (ψ 0) (MXw N J (ψ 0))‖ ≤ KX :=
    (norm_pp_le _ _ hψ0).trans ((hKX _).trans (by rw [hψ0, mul_one]))
  have hxb : |⟪ψ 0, MXw N J (ψ 0)⟫_ℝ| ≤ KX :=
    (abs_real_inner_le_norm _ _).trans (by rw [hψ0, one_mul]; exact (hKX _).trans (by rw [hψ0, mul_one]))
  have hwb : |⟪ψ 0, MXYw N J (ψ 0)⟫_ℝ| ≤ KXY :=
    (abs_real_inner_le_norm _ _).trans (by rw [hψ0, one_mul]; exact (hKXY _).trans (by rw [hψ0, mul_one]))
  have key2 := E4_pert (Mw N J) (MXw N J) (MXYw N J) hM (MXw_isSymm hN hJ) (MXYw_isSymm hN hJ) (ψ 0) hψ0 _ (heig 0)
    μ' KX KX kxy KXY (1 + E) (t + E) μb KX KXY
    (fun w => pp_M_le (Mw N J) hM ψ hon _ heig μ' hμ' w) hkx hKX hkxy hKXY hμb hxb hwb
    (coordw N a) (coordw N c) hαa hγa hda hdc
  -- the main term
  have h1tE : 0 ≤ 1 - t - E := by linarith
  have hα2 := pow_le_pow_left₀ h1tE hαl 2
  have hγ2 := pow_le_pow_left₀ h1tE hγl 2
  rw [sq_abs] at hα2 hγ2
  have hαγ : (1 - t - E) ^ 4 ≤ ⟪ψ 0, coordw N a⟫_ℝ ^ 2 * ⟪ψ 0, coordw N c⟫_ℝ ^ 2 := by
    have := mul_le_mul hα2 hγ2 (by positivity) (by positivity)
    linarith
  have hmain : (1 - t - E) ^ 4 * D ≤ ⟪ψ 0, coordw N a⟫_ℝ ^ 2 * ⟪ψ 0, coordw N c⟫_ℝ ^ 2 *
      (hM.eigenvalues finrank_euclideanSpace_fin 0 * ⟪ψ 0, MXYw N J (ψ 0)⟫_ℝ - ⟪ψ 0, MXw N J (ψ 0)⟫_ℝ ^ 2) :=
    mul_le_mul hαγ hD hD0 (by positivity)
  linarith

end G2S1W
