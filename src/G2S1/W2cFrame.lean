/-
G2S1.W2cFrame (W2c of the Theorem 6.5 assembly;: the frame e_0, e_+, e_101, e_- of H_4 in
the coordinates of the basis (e_0, e_110, e_101, e_011), the matrix of T_4 in this frame, E_3 ⊕ (μ_3) (W1's T4_parity,
tex l.2738-2751), the eigen-criterion in frame coordinates, and the sorted eigenvalues of an explicit orthonormal eigenbasis
(min-max, G2Num.Eigen).
-/
import G2S1.W2cAlg

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### Coordinates -/

theorem v4_0 (x0 x1 x2 x3 : ℝ) : v4 x0 x1 x2 x3 0 = x0 := rfl
theorem v4_1 (x0 x1 x2 x3 : ℝ) : v4 x0 x1 x2 x3 1 = x1 := rfl
theorem v4_2 (x0 x1 x2 x3 : ℝ) : v4 x0 x1 x2 x3 2 = x2 := rfl
theorem v4_3 (x0 x1 x2 x3 : ℝ) : v4 x0 x1 x2 x3 3 = x3 := rfl

theorem v4_eta (v : EuclideanSpace ℝ (Fin 4)) : v = v4 (v 0) (v 1) (v 2) (v 3) := by
  ext i; fin_cases i <;> rfl

theorem inner_v4 (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) :
    ⟪v4 x0 x1 x2 x3, v4 y0 y1 y2 y3⟫_ℝ = x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four, v4_0, v4_1, v4_2, v4_3, v4_0, v4_1, v4_2, v4_3]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem v4_add (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) :
    v4 x0 x1 x2 x3 + v4 y0 y1 y2 y3 = v4 (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) := by
  ext i; fin_cases i <;> rfl

theorem v4_smul (c x0 x1 x2 x3 : ℝ) : c • v4 x0 x1 x2 x3 = v4 (c * x0) (c * x1) (c * x2) (c * x3) := by
  ext i; fin_cases i <;> rfl

theorem sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
theorem inv_sqrt2_sq : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, sqrt2_sq]

/-- an orthonormal family of four vectors spans ℝ⁴: v = Σ ⟨ψ_i, v⟩ ψ_i -/
theorem ortho_expand (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hψ : Orthonormal ℝ ψ) (v : EuclideanSpace ℝ (Fin 4)) :
    v = ∑ i, ⟪ψ i, v⟫_ℝ • ψ i := by
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ψ) :=
    (hψ.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have h := (OrthonormalBasis.mk hψ hsp).sum_repr' v
  simp only [OrthonormalBasis.coe_mk] at h
  exact h.symm

/-! ### The frame -/

def fr0 : EuclideanSpace ℝ (Fin 4) := v4 1 0 0 0
def fr1 : EuclideanSpace ℝ (Fin 4) := v4 0 (1 / Real.sqrt 2) 0 (1 / Real.sqrt 2)
def fr2 : EuclideanSpace ℝ (Fin 4) := v4 0 0 1 0
def fr3 : EuclideanSpace ℝ (Fin 4) := v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2))
/-- e_0, e_+, e_101, e_- in coordinates -/
def fr : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![fr0, fr1, fr2, fr3]

theorem fr_0 : fr 0 = fr0 := rfl
theorem fr_1 : fr 1 = fr1 := rfl
theorem fr_2 : fr 2 = fr2 := rfl
theorem fr_3 : fr 3 = fr3 := rfl

theorem fr_orthonormal : Orthonormal ℝ fr := by
  rw [orthonormal_iff_ite]
  have h2 := inv_sqrt2_sq
  have h2' : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, sqrt2_sq]; norm_num
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fr_0, fr_1, fr_2, fr_3, fr0, fr1, fr2, fr3, inner_v4] <;>
    norm_num <;> linarith [h2']

/-- frame coordinates: Σ x_j f_j = (x_0, (x_+ + x_-)/√2, x_1, (x_+ - x_-)/√2) -/
theorem frv_eq (x : Fin 4 → ℝ) :
    ∑ j, x j • fr j = v4 (x 0) ((x 1 + x 3) / Real.sqrt 2) (x 2) ((x 1 - x 3) / Real.sqrt 2) := by
  rw [Fin.sum_univ_four, fr_0, fr_1, fr_2, fr_3, fr0, fr1, fr2, fr3]
  simp only [v4_smul, v4_add]
  congr 1 <;> ring

theorem inner_fr_frv (i : Fin 4) (x : Fin 4 → ℝ) : ⟪fr i, ∑ j, x j • fr j⟫_ℝ = x i :=
  fr_orthonormal.inner_right_fintype x i

theorem inner_frv (x y : Fin 4 → ℝ) : ⟪∑ j, x j • fr j, ∑ j, y j • fr j⟫_ℝ = ∑ j, x j * y j := by
  rw [fr_orthonormal.inner_sum x y Finset.univ]
  simp only [conj_trivial]

theorem embw_v4 (x0 x1 x2 x3 : ℝ) :
    embw N (v4 x0 x1 x2 x3) = x0 • eL N 0 + x1 • eL N 1 + x2 • eL N 2 + x3 • eL N 3 := by
  rw [embw, Fin.sum_univ_four]
  rfl

theorem embw_fr0 : embw N (fr 0) = eL N 0 := by
  rw [fr_0, fr0, embw_v4, one_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]

theorem embw_fr1 : embw N (fr 1) = ePlus N := by
  rw [fr_1, fr1, embw_v4, zero_smul, zero_smul, zero_add, add_zero, ePlus, smul_add]

theorem embw_fr2 : embw N (fr 2) = eL N 2 := by
  rw [fr_2, fr2, embw_v4, one_smul, zero_smul, zero_smul, zero_smul, zero_add, zero_add, add_zero]

theorem embw_fr3 : embw N (fr 3) = eMinus N := by
  rw [fr_3, fr3, embw_v4, zero_smul, zero_smul, zero_add, add_zero, eMinus, smul_sub, neg_smul, sub_eq_add_neg]

/-! ### The matrix of T_4 in the frame -/

/-- E_3 ⊕ (μ_3) -/
def Ef (N : ℕ) (J : ℝ) (i j : Fin 4) : ℝ :=
  ![![dE N J, aE N J, bE N J, 0], ![aE N J, kapE N J * hPE N J, kapE N J * omE N J, 0],
    ![bE N J, kapE N J * omE N J, kapE N J * h1E N J, 0], ![0, 0, 0, kapE N J * hME N J]] i j

theorem Mw_fr_entry (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i j : Fin 4) : ⟪fr i, Mw N J (fr j)⟫_ℝ = Ef N J i j := by
  have hT : ∀ x y : Lp ℝ 2 (mu3 N), ⟪x, Top N J y⟫_ℝ = ⟪y, Top N J x⟫_ℝ := fun x y => by
    rw [← sa_inner _ (Top_isSelfAdjoint hN hJ), real_inner_comm]
  have e : ⟪fr i, Mw N J (fr j)⟫_ℝ = ⟪embw N (fr i), Top N J (embw N (fr j))⟫_ℝ := by
    rw [real_inner_comm, inner_Mw hN, real_inner_comm]
  rw [e]
  obtain ⟨t00, t0p, t01, tpp, tp1, t11, tmm, tm0, tmp, tm1⟩ := T4_parity hN hJ
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, embw_fr0, embw_fr1, embw_fr2, embw_fr3, Ef,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals first
    | exact t00 | exact t0p | exact t01 | exact tpp | exact tp1 | exact t11 | exact tmm
    | (rw [hT]; exact tm0) | (rw [hT]; exact tmp) | (rw [hT]; exact tm1)
    | exact tm0 | exact tmp | exact tm1
    | (rw [hT]; exact t0p) | (rw [hT]; exact t01) | (rw [hT]; exact tp1)

/-- the eigen-criterion in frame coordinates -/
theorem Mw_eig_frame (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Fin 4 → ℝ) (μ : ℝ)
    (h : ∀ i, ∑ j, Ef N J i j * x j = μ * x i) : Mw N J (∑ j, x j • fr j) = μ • ∑ j, x j • fr j := by
  rw [ortho_expand fr fr_orthonormal (Mw N J (∑ j, x j • fr j)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  simp only [map_smul, real_inner_smul_right, Mw_fr_entry hN hJ, smul_smul]
  congr 1
  rw [← h i]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-! ### Sorted eigenvalues of an explicit orthonormal eigenbasis -/

/-- min-max: the sorted eigenvalues of M are the eigenvalues of an orthonormal eigenbasis listed in decreasing order -/
theorem eigenvalues_of_basis {M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} (hM : M.IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hψ : Orthonormal ℝ ψ) (μ : Fin 4 → ℝ) (hμ : Antitone μ)
    (heig : ∀ k, M (ψ k) = μ k • ψ k) (k : Fin 4) : hM.eigenvalues finrank_euclideanSpace_fin k = μ k := by
  have hq : ∀ c : Fin 4 → ℝ, inner ℝ (M (∑ j, c j • ψ j)) (∑ j, c j • ψ j) = ∑ j, μ j * c j ^ 2 := by
    intro c
    rw [map_sum]
    simp only [map_smul, heig, smul_smul]
    rw [hψ.inner_sum (fun j => c j * μ j) c Finset.univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conj_trivial]; ring
  have hn : ∀ c : Fin 4 → ℝ, ‖∑ j, c j • ψ j‖ ^ 2 = ∑ j, c j ^ 2 := by
    intro c
    rw [← real_inner_self_eq_norm_sq, hψ.inner_sum c c Finset.univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conj_trivial]; ring
  apply le_antisymm
  · apply G2Num.Eigen.eigenvalue_le_of_orth hM finrank_euclideanSpace_fin k.val k.isLt
      (Submodule.span ℝ (Set.range fun j : Fin k.val => ψ ⟨j.val, by omega⟩))
      (le_trans (finrank_range_le_card _) (by simp))
    intro x hx
    obtain ⟨c, rfl⟩ : ∃ c : Fin 4 → ℝ, x = ∑ j, c j • ψ j := ⟨_, ortho_expand ψ hψ x⟩
    have hc : ∀ j : Fin 4, j.val < k.val → c j = 0 := by
      intro j hj
      have hmem : ψ j ∈ Submodule.span ℝ (Set.range fun i : Fin k.val => ψ ⟨i.val, by omega⟩) :=
        Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      have := Submodule.inner_right_of_mem_orthogonal hmem hx
      rwa [hψ.inner_right_fintype c j] at this
    rw [hq, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j.val < k.val
    · rw [hc j hj]; simp
    · exact mul_le_mul_of_nonneg_right (hμ (Fin.mk_le_mk.mpr (by omega) : k ≤ j)) (sq_nonneg _)
  · apply G2Num.Eigen.le_eigenvalue_of_mem hM finrank_euclideanSpace_fin k.val k.isLt
      (Submodule.span ℝ (Set.range fun j : Fin (k.val + 1) => ψ ⟨j.val, by omega⟩))
    · have hli : LinearIndependent ℝ (fun j : Fin (k.val + 1) => ψ ⟨j.val, by omega⟩) :=
        (hψ.linearIndependent).comp (fun j : Fin (k.val + 1) => (⟨j.val, by omega⟩ : Fin 4))
          (fun a b h => by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
      rw [finrank_span_eq_card hli]
      simp
    · intro x hx
      have hc : ∀ j : Fin 4, k.val < j.val → ⟪ψ j, x⟫_ℝ = 0 := by
        intro j hj
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact hψ.2 (fun h => by rw [Fin.ext_iff] at h; simp only at h; omega)
        | zero => simp
        | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
        | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
      obtain ⟨c, rfl⟩ : ∃ c : Fin 4 → ℝ, x = ∑ j, c j • ψ j := ⟨_, ortho_expand ψ hψ x⟩
      have hc' : ∀ j : Fin 4, k.val < j.val → c j = 0 := fun j hj => by
        have := hc j hj; rwa [hψ.inner_right_fintype c j] at this
      rw [hq, hn, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : k.val < j.val
      · rw [hc' j hj]; simp
      · exact mul_le_mul_of_nonneg_right (hμ (Fin.mk_le_mk.mpr (by omega) : j ≤ k)) (sq_nonneg _)

end G2S1W
