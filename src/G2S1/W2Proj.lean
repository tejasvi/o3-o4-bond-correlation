/-
G2S1.W2Proj (W2a of the Theorem 6.5 assembly;: H_4 = span(e_0, e_110, e_101, e_011),
the projections P and Q = P_H - P, the blocks T_4 = PTP, T_∞ = QTQ, C = QTP, the coordinates in the basis e_i, and the
matrix M of T on H_4 (Appendix A, tex l.2760-2810).
-/
import G2S1.W1Parity
import G2Num.Eigen2

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Definitions -/

/-- H_4 = span(e_0, e_110, e_101, e_011) -/
def H4 (N : ℕ) : Submodule ℝ (Lp ℝ 2 (mu3 N)) := Submodule.span ℝ (Set.range (eL N))

/-- P, the orthogonal projection onto H_4 (the e_s are orthonormal) -/
def Pw (N : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := ∑ i : Fin 4, rank1 (eL N i)

/-- Q = P_H - P -/
def Qw (N : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := PH N - Pw N

/-- T_4 = PTP -/
def T4op (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := Pw N ∘L Top N J ∘L Pw N

/-- T_∞ = QTQ -/
def Tinf (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := Qw N ∘L Top N J ∘L Qw N

/-- C = QTP -/
def Cw (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := Qw N ∘L Top N J ∘L Pw N

/-- the coordinates in the basis e_i -/
def coordw (N : ℕ) (x : Lp ℝ 2 (mu3 N)) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => ⟪eL N i, x⟫_ℝ)

/-- the matrix of T on H_4: entries ⟨e_i, T e_j⟩ -/
def Mw (N : ℕ) (J : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanLin (Matrix.of fun i j => ⟪eL N i, Top N J (eL N j)⟫_ℝ)

/-- auxiliary: the embedding ℝ⁴ → H_4, u ↦ Σ u_i e_i -/
def embw (N : ℕ) (u : EuclideanSpace ℝ (Fin 4)) : Lp ℝ 2 (mu3 N) := ∑ i, u i • eL N i

/-! ### The basis e_i -/

theorem eL_orthonormal' (hN : 2 ≤ N) : Orthonormal ℝ (eL N) :=
  orthonormal_iff_ite.mpr (eL_orthonormal hN)

theorem Zf_rot (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : Zf (rotC A x) = Zf x := by
  unfold Zf rotC; rw [dot_rotS]

theorem eFn_rot (i : Fin 4) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : eFn N i (rotC A x) = eFn N i x := by
  rw [eFn_apply, eFn_apply, Xf_rot, Yf_rot, Zf_rot]

theorem toL2_mem_Hinv (g : C(Col N, ℝ)) (hg : ∀ A x, g (rotC A x) = g x) : toL2 (mu3 N) g ∈ Hinv N := by
  have h : toL2 (mu3 N) g = mop (mu3 N) g (one N) := by
    unfold one
    rw [← toL2_mul, mul_one]
  rw [h]
  exact mop_mem_Hinv g hg (one N) one_mem_Hinv

theorem eL_mem_Hinv (hN : 2 ≤ N) (i : Fin 4) : eL N i ∈ Hinv N :=
  toL2_mem_Hinv (eFn N i) (fun A x => eFn_rot i A x)

theorem eL_mem_H4 (i : Fin 4) : eL N i ∈ H4 N := Submodule.subset_span ⟨i, rfl⟩

/-! ### P -/

theorem Pw_apply (x : Lp ℝ 2 (mu3 N)) : Pw N x = ∑ i, ⟪eL N i, x⟫_ℝ • eL N i := by
  simp only [Pw, ContinuousLinearMap.sum_apply, rank1_apply]

theorem inner_eL_Pw (hN : 2 ≤ N) (i : Fin 4) (x : Lp ℝ 2 (mu3 N)) : ⟪eL N i, Pw N x⟫_ℝ = ⟪eL N i, x⟫_ℝ := by
  rw [Pw_apply]
  exact (eL_orthonormal' hN).inner_right_fintype (fun j => ⟪eL N j, x⟫_ℝ) i

theorem Pw_mem (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Pw N x ∈ Hinv N := by
  rw [Pw_apply]
  exact (Hinv N).sum_mem fun i _ => (Hinv N).smul_mem _ (eL_mem_Hinv hN i)

theorem Pw_mem_H4 (x : Lp ℝ 2 (mu3 N)) : Pw N x ∈ H4 N := by
  rw [Pw_apply]
  exact (H4 N).sum_mem fun i _ => (H4 N).smul_mem _ (eL_mem_H4 i)

theorem Pw_of_mem_H4 (hN : 2 ≤ N) (p : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) : Pw N p = p := by
  induction hp using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [Pw_apply]
    simp [eL_orthonormal hN, ite_smul]
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | smul a y _ hy => rw [map_smul, hy]

theorem Pw_Pw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Pw N (Pw N x) = Pw N x :=
  Pw_of_mem_H4 hN _ (Pw_mem_H4 x)

theorem PH_Pw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : PH N (Pw N x) = Pw N x :=
  PH_of_mem _ (Pw_mem hN x)

theorem Pw_symm (z w : Lp ℝ 2 (mu3 N)) : ⟪Pw N z, w⟫_ℝ = ⟪z, Pw N w⟫_ℝ := by
  rw [Pw_apply, Pw_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm z (eL N i)]
  ring

theorem inner_Pw_of_mem (hN : 2 ≤ N) (z w : Lp ℝ 2 (mu3 N)) (hw : w ∈ H4 N) : ⟪Pw N z, w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [Pw_symm, Pw_of_mem_H4 hN w hw]

theorem inner_eL_PH (hN : 2 ≤ N) (i : Fin 4) (x : Lp ℝ 2 (mu3 N)) : ⟪eL N i, PH N x⟫_ℝ = ⟪eL N i, x⟫_ℝ := by
  rw [← sa_inner _ PH_isSelfAdjoint, PH_of_mem _ (eL_mem_Hinv hN i)]

/-! ### Q -/

theorem Qw_apply (x : Lp ℝ 2 (mu3 N)) : Qw N x = PH N x - Pw N x := by
  simp only [Qw, ContinuousLinearMap.sub_apply]

theorem Qw_orth (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) (i : Fin 4) : ⟪eL N i, Qw N x⟫_ℝ = 0 := by
  rw [Qw_apply, inner_sub_right, inner_eL_PH hN, inner_eL_Pw hN, sub_self]

theorem Qw_mem (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Qw N x ∈ Hinv N := by
  rw [Qw_apply]
  exact (Hinv N).sub_mem (PH_mem x) (Pw_mem hN x)

theorem Pw_add_Qw (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) : Pw N x + Qw N x = x := by
  rw [Qw_apply, PH_of_mem x hx]
  abel

theorem Pw_Qw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Pw N (Qw N x) = 0 := by
  rw [Pw_apply]
  simp only [Qw_orth hN, zero_smul, Finset.sum_const_zero]

theorem Qw_Pw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Qw N (Pw N x) = 0 := by
  rw [Qw_apply, PH_Pw hN, Pw_Pw hN, sub_self]

theorem Qw_Qw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : Qw N (Qw N x) = Qw N x := by
  rw [Qw_apply (Qw N x), PH_of_mem _ (Qw_mem hN x), Pw_Qw hN, sub_zero]

/-- ⟨p, q⟩ = 0 for p ∈ H_4 and q ⊥ e_i -/
theorem inner_H4_orth (hN : 2 ≤ N) (p q : Lp ℝ 2 (mu3 N)) (hp : p ∈ H4 N) (hq : ∀ i, ⟪eL N i, q⟫_ℝ = 0) :
    ⟪p, q⟫_ℝ = 0 := by
  rw [← Pw_of_mem_H4 hN p hp, Pw_symm, Pw_apply]
  simp only [hq, zero_smul, Finset.sum_const_zero, inner_zero_right]

/-! ### Coordinates and the matrix M -/

theorem coordw_apply (x : Lp ℝ 2 (mu3 N)) (i : Fin 4) : coordw N x i = ⟪eL N i, x⟫_ℝ := rfl

theorem coordw_Pw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : coordw N (Pw N x) = coordw N x := by
  ext i
  simp only [coordw_apply, inner_eL_Pw hN]

theorem coordw_sub (x y : Lp ℝ 2 (mu3 N)) : coordw N (x - y) = coordw N x - coordw N y := by
  ext i
  simp only [coordw_apply, PiLp.sub_apply, inner_sub_right]

theorem coordw_smul (r : ℝ) (x : Lp ℝ 2 (mu3 N)) : coordw N (r • x) = r • coordw N x := by
  ext i
  simp only [coordw_apply, PiLp.smul_apply, real_inner_smul_right, smul_eq_mul]

theorem coordw_embw (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin 4)) : coordw N (embw N u) = u := by
  ext i
  rw [coordw_apply, embw]
  exact (eL_orthonormal' hN).inner_right_fintype (fun j => u j) i

theorem embw_mem_H4 (u : EuclideanSpace ℝ (Fin 4)) : embw N u ∈ H4 N :=
  (H4 N).sum_mem fun i _ => (H4 N).smul_mem _ (eL_mem_H4 i)

theorem embw_mem (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin 4)) : embw N u ∈ Hinv N :=
  (Hinv N).sum_mem fun i _ => (Hinv N).smul_mem _ (eL_mem_Hinv hN i)

theorem norm_sq_sum_eL (hN : 2 ≤ N) (a : Fin 4 → ℝ) : ‖∑ i, a i • eL N i‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, (eL_orthonormal' hN).inner_sum a a Finset.univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conj_trivial]
  ring

theorem norm_Pw_sq (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : ‖Pw N x‖ ^ 2 = ∑ i, ⟪eL N i, x⟫_ℝ ^ 2 := by
  rw [Pw_apply]
  exact norm_sq_sum_eL hN (fun i => ⟪eL N i, x⟫_ℝ)

theorem norm_coordw (hN : 2 ≤ N) (x : Lp ℝ 2 (mu3 N)) : ‖coordw N x‖ = ‖Pw N x‖ := by
  have h1 : ‖coordw N x‖ ^ 2 = ∑ i, ⟪eL N i, x⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans (norm_Pw_sq hN x).symm)

theorem norm_embw (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin 4)) : ‖embw N u‖ = ‖u‖ := by
  have h1 : ‖embw N u‖ ^ 2 = ∑ i, u i ^ 2 := norm_sq_sum_eL hN (fun i => u i)
  have h2 := EuclideanSpace.real_norm_sq_eq u
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)

theorem Mw_apply (J : ℝ) (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    Mw N J u i = ∑ j, ⟪eL N i, Top N J (eL N j)⟫_ℝ * u j := rfl

/-- M acts on coordinates as T_4: M (coord x) = coord (T P x) -/
theorem Mw_coordw (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : Mw N J (coordw N x) = coordw N (Top N J (Pw N x)) := by
  ext i
  rw [Mw_apply, coordw_apply, Pw_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, coordw_apply, mul_comm]

/-- ⟨coord z, v⟩ = ⟨z, Σ v_i e_i⟩ -/
theorem inner_coordw_left (z : Lp ℝ 2 (mu3 N)) (v : EuclideanSpace ℝ (Fin 4)) :
    ⟪coordw N z, v⟫_ℝ = ⟪z, embw N v⟫_ℝ := by
  rw [PiLp.inner_apply, embw, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, coordw_apply, RCLike.inner_apply, conj_trivial, real_inner_comm z (eL N i)]

/-- ⟨M u, v⟩ = ⟨T Σ u_i e_i, Σ v_i e_i⟩ -/
theorem inner_Mw (hN : 2 ≤ N) (J : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪Mw N J u, v⟫_ℝ = ⟪Top N J (embw N u), embw N v⟫_ℝ := by
  have h := Mw_coordw (N := N) J (embw N u)
  rw [coordw_embw hN, Pw_of_mem_H4 hN _ (embw_mem_H4 u)] at h
  rw [h, inner_coordw_left]

theorem Mw_isSymmetric (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : (Mw N J).IsSymmetric := by
  intro u v
  rw [inner_Mw hN, real_inner_comm (Mw N J v) u, inner_Mw hN, sa_inner _ (Top_isSelfAdjoint hN hJ)]
  exact real_inner_comm _ _

end G2S1W
