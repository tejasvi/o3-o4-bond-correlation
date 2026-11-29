/-
G2S4a.SchurH (Phase 2c applied): the cutoff projection P_L is an orthogonal projection that commutes with P_H, so for
S0 = T P_H (whose deflation eigenvalues are λ_k = `lam N J (k+1)`) and its compression μ_k = λ_k(P_L S0 P_L):
μ_k ≤ λ_k ≤ μ_k + cQ²/(μ_k - τ_∞) with certint6's op constants τ_∞ = e^{2J} k_{L+1} k_0², cQ = e^{2J} √(k_0³ k_{L+1} k_0²)
(proof of Theorem 6.6, tex l.1865-1866: "The labels above the cutoff enter through a Schur complement").
-/
import G2S4a.MinMax
import G2S4a.Recoupling

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem PL_isSelfAdjoint (L : ℕ) : IsSelfAdjoint (PL N L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, PL, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun s _ => sa_inner _ (PiS_isSelfAdjoint s) x y

theorem PL_idem (hN : 2 ≤ N) (L : ℕ) : PL N L ∘L PL N L = PL N L := by
  ext1 x
  have h : ∀ s ∈ box L, PiS N s (PL N L x) = PiS N s x := by
    intro s hs
    simp only [PL, ContinuousLinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single s]
    · exact PiS_idem hN s x
    · intro s' _ hs'
      rw [← ContinuousLinearMap.comp_apply, PiS_comp hN, if_neg (Ne.symm hs')]
      simp
    · intro h'; exact absurd hs h'
  have e : PL N L (PL N L x) = ∑ s ∈ box L, PiS N s (PL N L x) := by
    simp only [PL, ContinuousLinearMap.sum_apply]
  rw [ContinuousLinearMap.comp_apply, e, Finset.sum_congr rfl h]
  simp only [PL, ContinuousLinearMap.sum_apply]

theorem zonalSC_rot (s : Fin 3 → ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x y : Col N) :
    zonalSC N s (rotC A x, rotC A y) = zonalSC N s (x, y) := by
  simp only [zonalSC, ContinuousMap.coe_mk, rotC, zonal_rotS]

theorem PiS_mem (s : Fin 3 → ℕ) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : PiS N s f ∈ Hinv N :=
  kop_mem_Hinv _ (fun A x y => zonalSC_rot s A x y) f hf

theorem PL_mem (L : ℕ) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : PL N L f ∈ Hinv N := by
  simp only [PL, ContinuousLinearMap.sum_apply]
  exact Submodule.sum_mem _ fun s _ => PiS_mem s f hf

theorem PL_comm_PH (L : ℕ) (x : Lp ℝ 2 (mu3 N)) : PH N (PL N L x) = PL N L (PH N x) :=
  comm_PH _ (PL_isSelfAdjoint L) (fun f hf => PL_mem L f hf) x

theorem PH_QL (L : ℕ) (x : Lp ℝ 2 (mu3 N)) : PH N (QL N L x) = QL N L (PH N x) := by
  simp only [QL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, PL_comm_PH L x]

theorem opNorm_PH_le : ‖PH N‖ ≤ 1 := Submodule.starProjection_norm_le _

theorem norm_QL_S0_PL_le (J : ℝ) (L : ℕ) : ‖QL N L ∘L S0op N J ∘L PL N L‖ ≤ ‖QL N L ∘L Top N J ∘L PL N L‖ := by
  have e : QL N L ∘L S0op N J ∘L PL N L = (QL N L ∘L Top N J ∘L PL N L) ∘L PH N := by
    ext1 x
    simp only [S0op, ContinuousLinearMap.comp_apply]
    rw [PL_comm_PH L x]
  rw [e]
  calc ‖(QL N L ∘L Top N J ∘L PL N L) ∘L PH N‖ ≤ ‖QL N L ∘L Top N J ∘L PL N L‖ * ‖PH N‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖QL N L ∘L Top N J ∘L PL N L‖ * 1 := mul_le_mul_of_nonneg_left opNorm_PH_le (norm_nonneg _)
    _ = ‖QL N L ∘L Top N J ∘L PL N L‖ := mul_one _

theorem norm_QL_S0_QL_le (J : ℝ) (L : ℕ) : ‖QL N L ∘L S0op N J ∘L QL N L‖ ≤ ‖QL N L ∘L Top N J ∘L QL N L‖ := by
  have e : QL N L ∘L S0op N J ∘L QL N L = (QL N L ∘L Top N J ∘L QL N L) ∘L PH N := by
    ext1 x
    simp only [S0op, ContinuousLinearMap.comp_apply]
    rw [PH_QL L x]
  rw [e]
  calc ‖(QL N L ∘L Top N J ∘L QL N L) ∘L PH N‖ ≤ ‖QL N L ∘L Top N J ∘L QL N L‖ * ‖PH N‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖QL N L ∘L Top N J ∘L QL N L‖ * 1 := mul_le_mul_of_nonneg_left opNorm_PH_le (norm_nonneg _)
    _ = ‖QL N L ∘L Top N J ∘L QL N L‖ := mul_one _

/-- ★ μ_k ≤ λ_k: the compression to the labels ≤ L interlaces -/
theorem dLam_PL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L k : ℕ) :
    dLam (PL N L ∘L S0op N J ∘L PL N L) k ≤ dLam (S0op N J) k :=
  dLam_compress_le (PL N L) (PL_isSelfAdjoint L) (PL_idem hN L) (S0op N J) (S0op_good hN hJ) k

/-- ★ the op-mode Schur complement bound: λ_k ≤ μ_k + cQ²/(μ_k - τ_∞) -/
theorem dLam_le_schur_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L k : ℕ)
    (hμ : Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2) < dLam (PL N L ∘L S0op N J ∘L PL N L) k) :
    dLam (S0op N J) k ≤ dLam (PL N L ∘L S0op N J ∘L PL N L) k +
      (Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * (kConc N (L + 1) J * kConc N 0 J ^ 2))) ^ 2 /
        (dLam (PL N L ∘L S0op N J ∘L PL N L) k - Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2)) :=
  dLam_le_schur (PL N L) (PL_isSelfAdjoint L) (PL_idem hN L) (S0op N J) (S0op_good hN hJ) k _ _
    ((norm_QL_S0_PL_le J L).trans (norm_QL_Top_PL_le_op hN hJ L))
    ((norm_QL_S0_QL_le J L).trans (norm_QL_Top_QL_le_op hN hJ L)) hμ

end G2S4a
