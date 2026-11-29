/-
G2S1.W2Spec (W2a of the Theorem 6.5 assembly;: Lemma A.1 (spectral location, tex
l.2793-2810) for deflation eigen-data λ_k, φ_k of T on H. (i) λ_5 ≤ τ; (ii) μ_k ≤ λ_k, and λ_k ≤ μ + c²/(μ - τ)
when T is at most μ on H_4 ∩ Wᗮ with dim W ≤ k - 1; (iii) the split eigen-equation, the bounds on χ_k and on (T_4 - λ_k)ψ̂_k,
and the component of ψ̂_k orthogonal to the eigenvector ψ_j of M (dk_component).
Min-max for the deflation eigen-data is a dimension count: φ_1, ..., φ_k are orthonormal when λ_k > 0, and a linear map
from ℝ^k to a space of smaller dimension kills a nonzero vector. No inertia theorem (Haynsworth) is used.
-/
import G2S1.W2Proj

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### The deflation eigen-data (0-based: λ_{k+1} = dLam (S0op N J) k, φ_{k+1} = dPhi (S0op N J) k) -/

/-- φ_{k+1} is a unit vector when λ_{k+1} > 0 -/
theorem dPhi_unit_of_pos (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (hl : 0 < dLam (S0op N J) k) :
    ‖dPhi (S0op N J) k‖ = 1 := by
  have hg := S0op_good hN hJ
  have hpos : 0 < ‖deflOp (S0op N J) k‖ := by rw [← dLam_eq_norm _ hg k]; exact hl
  have h' : GoodOp (deflOp (S0op N J) k) ∧ 0 < ‖deflOp (S0op N J) k‖ := ⟨deflOp_good _ hg k, hpos⟩
  have hs := Classical.choose_spec (exists_top_eigen (deflOp (S0op N J) k) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)
  have e : topPair (deflOp (S0op N J) k) = (‖deflOp (S0op N J) k‖,
      Classical.choose (exists_top_eigen (deflOp (S0op N J) k) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)) := by
    unfold topPair; exact dif_pos h'
  show ‖(topPair (deflOp (S0op N J) k)).2‖ = 1
  rw [e]
  exact hs.1

/-- Rayleigh bound on H ∩ {φ_1, ..., φ_k}ᗮ: ⟨T y, y⟩ ≤ λ_{k+1} ‖y‖² -/
theorem rayleigh_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (y : Lp ℝ 2 (mu3 N)) (hyH : y ∈ Hinv N)
    (hy : ∀ j < k, ⟪dPhi (S0op N J) j, y⟫_ℝ = 0) : ⟪Top N J y, y⟫_ℝ ≤ dLam (S0op N J) k * ‖y‖ ^ 2 := by
  have h1 := norm_Top_pow_le hN hJ k y hyH hy 1
  rw [pow_one, pow_one] at h1
  calc ⟪Top N J y, y⟫_ℝ ≤ ‖Top N J y‖ * ‖y‖ := real_inner_le_norm _ _
    _ ≤ dLam (S0op N J) k * ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = dLam (S0op N J) k * ‖y‖ ^ 2 := by ring

/-- the deflation eigenvalues decrease -/
theorem dLam_anti (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) {k k' : ℕ} (hkk : k ≤ k') :
    dLam (S0op N J) k' ≤ dLam (S0op N J) k := by
  have hg := S0op_good hN hJ
  rcases (dLam_nonneg _ hg k').eq_or_lt with h0 | hpos
  · rw [← h0]; exact dLam_nonneg _ hg k
  · have hu := dPhi_unit_of_pos hN hJ k' hpos
    have h1 := norm_Top_pow_le hN hJ k (dPhi (S0op N J) k') (dPhi_mem hN hJ k')
      (fun j hj => dPhi_orth hN hJ j k' (by omega)) 1
    rw [pow_one, pow_one, Top_dPhi hN hJ k', norm_smul, hu, Real.norm_of_nonneg hpos.le] at h1
    linarith

/-- φ_1, ..., φ_{m+1} are orthonormal when λ_{m+1} > 0 -/
theorem dPhi_orthonormal (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (hm : 0 < dLam (S0op N J) m) :
    Orthonormal ℝ (fun j : Fin (m + 1) => dPhi (S0op N J) (j : ℕ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, real_inner_self_eq_norm_sq,
      dPhi_unit_of_pos hN hJ i (lt_of_lt_of_le hm (dLam_anti hN hJ (Nat.le_of_lt_succ i.isLt))), one_pow]
  · rw [if_neg hij]
    exact dPhi_orth hN hJ i j (fun h => hij (Fin.ext h))

/-- auxiliary: c ↦ Σ_{j<n} c_j φ_{j+1} -/
def PhiL (N : ℕ) (J : ℝ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Lp ℝ 2 (mu3 N) where
  toFun c := ∑ j, c j • dPhi (S0op N J) (j : ℕ)
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- auxiliary: x ↦ (⟨e_i, x⟩)_i -/
def coordL (N : ℕ) : Lp ℝ 2 (mu3 N) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := fun x i => ⟪eL N i, x⟫_ℝ
  map_add' x y := by funext i; exact inner_add_right _ _ _
  map_smul' r x := by funext i; exact real_inner_smul_right _ _ _

theorem PhiL_apply (J : ℝ) (n : ℕ) (c : Fin n → ℝ) : PhiL N J n c = ∑ j, c j • dPhi (S0op N J) (j : ℕ) := rfl

theorem PhiL_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (n : ℕ) (c : Fin n → ℝ) : PhiL N J n c ∈ Hinv N := by
  rw [PhiL_apply]
  exact (Hinv N).sum_mem fun j _ => (Hinv N).smul_mem _ (dPhi_mem hN hJ j)

theorem norm_PhiL_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (hm : 0 < dLam (S0op N J) m)
    (c : Fin (m + 1) → ℝ) : ‖PhiL N J (m + 1) c‖ ^ 2 = ∑ j, c j ^ 2 := by
  rw [PhiL_apply, ← real_inner_self_eq_norm_sq, (dPhi_orthonormal hN hJ m hm).inner_sum c c Finset.univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conj_trivial]
  ring

theorem norm_PhiL_pos (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (hm : 0 < dLam (S0op N J) m)
    (c : Fin (m + 1) → ℝ) (hc : c ≠ 0) : 0 < ‖PhiL N J (m + 1) c‖ ^ 2 := by
  rw [norm_PhiL_sq hN hJ m hm c]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  have hj' : c j ≠ 0 := hj
  have h1 : 0 < c j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj'))
  exact lt_of_lt_of_le h1
    (Finset.single_le_sum (f := fun i => c i ^ 2) (fun i _ => sq_nonneg (c i)) (Finset.mem_univ j))

/-- on span(φ_1, ..., φ_{m+1}): ⟨T y, y⟩ ≥ λ_{m+1} ‖y‖² -/
theorem inner_T_PhiL (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (hm : 0 < dLam (S0op N J) m)
    (c : Fin (m + 1) → ℝ) :
    dLam (S0op N J) m * ‖PhiL N J (m + 1) c‖ ^ 2 ≤ ⟪Top N J (PhiL N J (m + 1) c), PhiL N J (m + 1) c⟫_ℝ := by
  have hT : Top N J (PhiL N J (m + 1) c) =
      ∑ j : Fin (m + 1), (c j * dLam (S0op N J) j) • dPhi (S0op N J) (j : ℕ) := by
    rw [PhiL_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Top_dPhi hN hJ, smul_smul]
  rw [hT, norm_PhiL_sq hN hJ m hm, PhiL_apply, (dPhi_orthonormal hN hJ m hm).inner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [conj_trivial]
  have h1 : dLam (S0op N J) m ≤ dLam (S0op N J) j := dLam_anti hN hJ (Nat.le_of_lt_succ j.isLt)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (c j))]

/-- a linear map from ℝ^n to a space of smaller dimension kills a nonzero vector -/
theorem exists_ker_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (n : ℕ)
    (L : (Fin n → ℝ) →ₗ[ℝ] V) (h : Module.finrank ℝ V < n) : ∃ c : Fin n → ℝ, c ≠ 0 ∧ L c = 0 := by
  have hlt : Module.finrank ℝ V < Module.finrank ℝ (Fin n → ℝ) := by rw [Module.finrank_fin_fun]; exact h
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  exact ⟨c, hc0, LinearMap.mem_ker.mp hc⟩

/-- ⟨T(p + q), p + q⟩ = ⟨Tp, p⟩ + 2⟨Tp, q⟩ + ⟨Tq, q⟩ -/
theorem inner_T_add (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (p q : Lp ℝ 2 (mu3 N)) :
    ⟪Top N J (p + q), p + q⟫_ℝ = ⟪Top N J p, p⟫_ℝ + 2 * ⟪Top N J p, q⟫_ℝ + ⟪Top N J q, q⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, sa_inner _ (Top_isSelfAdjoint hN hJ) q p,
    real_inner_comm (Top N J p) q]
  ring

/-- 2 c a b ≤ g a² + (μ - τ) b² when g (μ - τ) = c² and μ > τ -/
theorem two_mul_le_aux {μ τ c g : ℝ} (hμτ : 0 < μ - τ) (hg : g * (μ - τ) = c ^ 2) (a b : ℝ) :
    2 * c * a * b ≤ g * a ^ 2 + (μ - τ) * b ^ 2 := by
  have h2 : (μ - τ) * (g * a ^ 2 + (μ - τ) * b ^ 2 - 2 * c * a * b) = (c * a - (μ - τ) * b) ^ 2 := by
    have e : (μ - τ) * (g * a ^ 2 + (μ - τ) * b ^ 2 - 2 * c * a * b)
        = (g * (μ - τ)) * a ^ 2 + (μ - τ) ^ 2 * b ^ 2 - 2 * c * (μ - τ) * a * b := by ring
    rw [e, hg]; ring
  have h3 : 0 ≤ g * a ^ 2 + (μ - τ) * b ^ 2 - 2 * c * a * b :=
    le_of_mul_le_mul_left (by rw [mul_zero, h2]; exact sq_nonneg _) hμτ
  linarith

/-! ### Lemma A.1 -/

/-- **Lemma A.1 (i)**: λ_5 ≤ τ_∞ -/
theorem lam5_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2) : lam N J 5 ≤ τ := by
  show dLam (S0op N J) 4 ≤ τ
  rcases le_or_gt (dLam (S0op N J) 4) 0 with h0 | hpos
  · linarith
  · obtain ⟨a, ha0, ha⟩ := exists_ker_ne_zero (4 + 1) (coordL N ∘ₗ PhiL N J (4 + 1))
      (by rw [Module.finrank_fin_fun]; norm_num)
    have hye : ∀ i, ⟪eL N i, PhiL N J (4 + 1) a⟫_ℝ = 0 := fun i => congrFun ha i
    exact le_of_mul_le_mul_right ((inner_T_PhiL hN hJ 4 hpos a).trans (hτ _ (PhiL_mem hN hJ _ a) hye))
      (norm_PhiL_pos hN hJ 4 hpos a ha0)

/-- **Lemma A.1 (ii)**, first part: λ_k ≥ μ_k for k ≤ 4 (min-max for the compression T_4) -/
theorem mu_le_lam (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric) (k : ℕ) (hk : k < 4) :
    hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ lam N J (k + 1) := by
  have e : lam N J (k + 1) = dLam (S0op N J) k := by unfold lam; rw [Nat.add_sub_cancel]
  rw [e]
  apply G2Num.Eigen.eigenvalue_le_of_orth hM finrank_euclideanSpace_fin k hk
    (Submodule.span ℝ (Set.range fun j : Fin k => coordw N (dPhi (S0op N J) (j : ℕ))))
    (le_trans (finrank_range_le_card _) (by simp))
  intro x hx
  have horth : ∀ j < k, ⟪dPhi (S0op N J) j, embw N x⟫_ℝ = 0 := by
    intro j hj
    have hmem : coordw N (dPhi (S0op N J) j) ∈
        Submodule.span ℝ (Set.range fun j : Fin k => coordw N (dPhi (S0op N J) (j : ℕ))) :=
      Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hx
    rw [inner_coordw_left] at h0
    exact h0
  have h1 := rayleigh_le hN hJ k (embw N x) (embw_mem hN x) horth
  rw [inner_Mw hN, ← norm_embw hN x]
  exact h1

/-- **Lemma A.1 (ii)**, second part: λ_k ≤ μ + c²/(μ - τ) when T is at most μ on H_4 ∩ Wᗮ, dim W ≤ k - 1 -/
theorem lam_le_schur (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (hk : 1 ≤ k) (W : Submodule ℝ (Lp ℝ 2 (mu3 N)))
    (hWH : W ≤ H4 N) (hWk : Module.finrank ℝ W ≤ k - 1) (τ μ c : ℝ) (hτ0 : 0 ≤ τ) (hμ : τ < μ)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖)
    (hP : ∀ p ∈ H4 N, p ∈ Wᗮ → ⟪Top N J p, p⟫_ℝ ≤ μ * ‖p‖ ^ 2) :
    lam N J k ≤ μ + c ^ 2 / (μ - τ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : lam N J (m + 1) = dLam (S0op N J) m := by unfold lam; rw [Nat.add_sub_cancel]
  rw [e]
  have hμτ : 0 < μ - τ := sub_pos.mpr hμ
  obtain ⟨g, hg⟩ : ∃ g, g = c ^ 2 / (μ - τ) := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : 0 ≤ g := by rw [hg]; exact div_nonneg (sq_nonneg c) hμτ.le
  have hgm : g * (μ - τ) = c ^ 2 := by rw [hg]; exact div_mul_cancel₀ _ hμτ.ne'
  rcases le_or_gt (dLam (S0op N J) m) (μ + g) with hle | hgt
  · exact hle
  exfalso
  have hpos : 0 < dLam (S0op N J) m := by linarith
  have : FiniteDimensional ℝ (H4 N) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hWH
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨a, ha0, ha⟩ := exists_ker_ne_zero (m + 1)
    (LinearMap.codRestrict W (W.starProjection.toLinearMap ∘ₗ (Pw N).toLinearMap ∘ₗ PhiL N J (m + 1))
      (by
        intro a
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        exact Submodule.starProjection_apply_mem W _))
    (by omega)
  have h1 := congrArg Subtype.val ha
  simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ZeroMemClass.coe_zero] at h1
  have hPW : Pw N (PhiL N J (m + 1) a) ∈ Wᗮ := (Submodule.starProjection_apply_eq_zero_iff W).mp h1
  have hyH := PhiL_mem hN hJ (m + 1) a
  have hlow := inner_T_PhiL hN hJ m hpos a
  have hypos := norm_PhiL_pos hN hJ m hpos a ha0
  generalize PhiL N J (m + 1) a = y at hPW hyH hlow hypos
  have hexp := inner_T_add hN hJ (Pw N y) (Qw N y)
  rw [Pw_add_Qw y hyH] at hexp
  have hnrm := norm_add_sq_real (Pw N y) (Qw N y)
  rw [Pw_add_Qw y hyH, inner_H4_orth hN _ _ (Pw_mem_H4 y) (Qw_orth hN y), mul_zero, add_zero] at hnrm
  have hpp := hP (Pw N y) (Pw_mem_H4 y) hPW
  have hpq := le_trans (le_abs_self _) (hC (Pw N y) (Pw_mem_H4 y) (Qw N y) (Qw_mem hN y) (Qw_orth hN y))
  have hqq := hτ (Qw N y) (Qw_mem hN y) (Qw_orth hN y)
  have hkey := two_mul_le_aux hμτ hgm ‖Pw N y‖ ‖Qw N y‖
  rw [hnrm] at hlow hypos
  nlinarith [mul_lt_mul_of_pos_right hgt hypos, mul_nonneg hg0 (sq_nonneg ‖Qw N y‖)]

/-- **Lemma A.1 (iii)**: the eigen-equation split into H_4 and its complement in H:
(λ_k - T_∞)χ_k = Cψ̂_k and T_4ψ̂_k + PTQ χ_k = λ_kψ̂_k -/
theorem eig_split (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) :
    Cw N J (Pw N (phi N J k)) + Tinf N J (Qw N (phi N J k)) = lam N J k • Qw N (phi N J k) ∧
    T4op N J (Pw N (phi N J k)) + (Pw N ∘L Top N J ∘L Qw N) (Qw N (phi N J k)) = lam N J k • Pw N (phi N J k) := by
  have hmem : phi N J k ∈ Hinv N := dPhi_mem hN hJ (k - 1)
  have hev : Top N J (phi N J k) = lam N J k • phi N J k := Top_dPhi hN hJ (k - 1)
  have hsum : Top N J (Pw N (phi N J k)) + Top N J (Qw N (phi N J k)) = lam N J k • phi N J k := by
    rw [← map_add, Pw_add_Qw _ hmem, hev]
  constructor
  · simp only [Cw, Tinf, ContinuousLinearMap.comp_apply, Pw_Pw hN, Qw_Qw hN]
    rw [← map_add, hsum, map_smul]
  · simp only [T4op, ContinuousLinearMap.comp_apply, Pw_Pw hN, Qw_Qw hN]
    rw [← map_add, hsum, map_smul]

/-- **Lemma A.1 (iii)**: (λ_k - τ)‖χ_k‖ ≤ c‖ψ̂_k‖ -/
theorem chi_bound (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (τ c : ℝ) (hc : 0 ≤ c)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖)
    (hlam : τ < lam N J k) :
    (lam N J k - τ) * ‖Qw N (phi N J k)‖ ≤ c * ‖Pw N (phi N J k)‖ := by
  have hmem : phi N J k ∈ Hinv N := dPhi_mem hN hJ (k - 1)
  have hev : Top N J (phi N J k) = lam N J k • phi N J k := Top_dPhi hN hJ (k - 1)
  have hqH := Qw_mem hN (phi N J k)
  have hqe := Qw_orth hN (phi N J k)
  have h3 := hτ _ hqH hqe
  have h5 := le_trans (le_abs_self _) (hC _ (Pw_mem_H4 (phi N J k)) _ hqH hqe)
  generalize phi N J k = φ at hmem hev hqH hqe h3 h5 ⊢
  generalize lam N J k = l at hev hlam ⊢
  have hpq : Pw N φ + Qw N φ = φ := Pw_add_Qw φ hmem
  have hpq0 : ⟪Pw N φ, Qw N φ⟫_ℝ = 0 := inner_H4_orth hN _ _ (Pw_mem_H4 φ) (Qw_orth hN φ)
  -- ⟨T φ, χ⟩ = l‖χ‖² and ⟨T φ, χ⟩ = ⟨T ψ̂, χ⟩ + ⟨T χ, χ⟩
  have h1 : ⟪Top N J φ, Qw N φ⟫_ℝ = l * ‖Qw N φ‖ ^ 2 := by
    have e := congrArg (fun z => ⟪z, Qw N φ⟫_ℝ) hpq
    rw [hev, real_inner_smul_left, ← e, inner_add_left, hpq0, zero_add, real_inner_self_eq_norm_sq]
  have h2 : ⟪Top N J φ, Qw N φ⟫_ℝ = ⟪Top N J (Pw N φ), Qw N φ⟫_ℝ + ⟪Top N J (Qw N φ), Qw N φ⟫_ℝ := by
    have e := congrArg (fun z => ⟪Top N J z, Qw N φ⟫_ℝ) hpq
    rw [← e, map_add, inner_add_left]
  have h6 : (l - τ) * ‖Qw N φ‖ * ‖Qw N φ‖ ≤ c * ‖Pw N φ‖ * ‖Qw N φ‖ := by nlinarith
  rcases (norm_nonneg (Qw N φ)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hc (norm_nonneg _)
  · exact le_of_mul_le_mul_right h6 hpos

/-- **Lemma A.1 (iii)**: (λ_k - τ)‖(T_4 - λ_k)ψ̂_k‖ ≤ c²‖ψ̂_k‖ -/
theorem resid_bound (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (τ c : ℝ) (hc : 0 ≤ c)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖)
    (hlam : τ < lam N J k) :
    (lam N J k - τ) * ‖T4op N J (Pw N (phi N J k)) - lam N J k • Pw N (phi N J k)‖ ≤ c ^ 2 * ‖Pw N (phi N J k)‖ := by
  have hchi := chi_bound hN hJ k τ c hc hτ hC hlam
  have hsplit := (eig_split hN hJ k).2
  have hqQ : (Pw N ∘L Top N J ∘L Qw N) (Qw N (phi N J k)) = Pw N (Top N J (Qw N (phi N J k))) := by
    simp only [ContinuousLinearMap.comp_apply, Qw_Qw hN]
  rw [hqQ] at hsplit
  have hr : T4op N J (Pw N (phi N J k)) - lam N J k • Pw N (phi N J k) = -(Pw N (Top N J (Qw N (phi N J k)))) := by
    rw [← hsplit]; abel
  rw [hr, norm_neg]
  have hqH := Qw_mem hN (phi N J k)
  have hqe := Qw_orth hN (phi N J k)
  -- ‖P T χ‖² = ⟨T (P T χ), χ⟩ ≤ c ‖P T χ‖ ‖χ‖
  have h1 : ‖Pw N (Top N J (Qw N (phi N J k)))‖ ^ 2 =
      ⟪Top N J (Pw N (Top N J (Qw N (phi N J k)))), Qw N (phi N J k)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_Pw_of_mem hN _ _ (Pw_mem_H4 _),
      real_inner_comm (Pw N (Top N J (Qw N (phi N J k)))) (Top N J (Qw N (phi N J k))),
      ← sa_inner _ (Top_isSelfAdjoint hN hJ)]
  have h2 := le_trans (le_abs_self _) (hC _ (Pw_mem_H4 (Top N J (Qw N (phi N J k)))) _ hqH hqe)
  have h3 : ‖Pw N (Top N J (Qw N (phi N J k)))‖ ≤ c * ‖Qw N (phi N J k)‖ := by
    rcases (norm_nonneg (Pw N (Top N J (Qw N (phi N J k))))).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hc (norm_nonneg _)
    · have h4 : ‖Pw N (Top N J (Qw N (phi N J k)))‖ * ‖Pw N (Top N J (Qw N (phi N J k)))‖ ≤
          c * ‖Qw N (phi N J k)‖ * ‖Pw N (Top N J (Qw N (phi N J k)))‖ := by nlinarith
      exact le_of_mul_le_mul_right h4 hpos
  have hl : 0 < lam N J k - τ := sub_pos.mpr hlam
  calc (lam N J k - τ) * ‖Pw N (Top N J (Qw N (phi N J k)))‖
      ≤ (lam N J k - τ) * (c * ‖Qw N (phi N J k)‖) := mul_le_mul_of_nonneg_left h3 hl.le
    _ = c * ((lam N J k - τ) * ‖Qw N (phi N J k)‖) := by ring
    _ ≤ c * (c * ‖Pw N (phi N J k)‖) := mul_le_mul_of_nonneg_left hchi hc
    _ = c ^ 2 * ‖Pw N (phi N J k)‖ := by ring

/-- **Lemma A.1 (iii)**: the component of ψ̂_k orthogonal to ψ_j, in the coordinates (dk_component, F = λ_k·id) -/
theorem comp_bound (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric) (k : ℕ) (τ c : ℝ) (hc : 0 ≤ c)
    (hτ : ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → ⟪Top N J q, q⟫_ℝ ≤ τ * ‖q‖ ^ 2)
    (hC : ∀ p ∈ H4 N, ∀ q ∈ Hinv N, (∀ i, ⟪eL N i, q⟫_ℝ = 0) → |⟪Top N J p, q⟫_ℝ| ≤ c * ‖p‖ * ‖q‖)
    (hlam : τ < lam N J k) (j : Fin 4) (δ : ℝ)
    (hδ : ∀ i : Fin 4, i ≠ j →
      δ ≤ |hM.eigenvalues finrank_euclideanSpace_fin i - hM.eigenvalues finrank_euclideanSpace_fin j|)
    (hgap : |lam N J k - hM.eigenvalues finrank_euclideanSpace_fin j| ≤ δ) :
    (δ - |lam N J k - hM.eigenvalues finrank_euclideanSpace_fin j|) * ‖G2Num.Eigen.perpPart
        ((hM.eigenvectorBasis finrank_euclideanSpace_fin) j) (coordw N (Pw N (phi N J k)))‖
      ≤ c ^ 2 / (lam N J k - τ) * ‖coordw N (Pw N (phi N J k))‖ := by
  have hres := resid_bound hN hJ k τ c hc hτ hC hlam
  have hl : 0 < lam N J k - τ := sub_pos.mpr hlam
  apply G2Num.Eigen.dk_component hM finrank_euclideanSpace_fin j δ (c ^ 2 / (lam N J k - τ)) (lam N J k) hδ hgap
    (lam N J k • LinearMap.id) (coordw N (Pw N (phi N J k))) (by simp)
  rw [LinearMap.smul_apply, LinearMap.id_apply, Mw_coordw, Pw_Pw hN, ← coordw_smul, ← coordw_sub,
    norm_coordw hN, norm_coordw hN, Pw_Pw hN]
  have e : Pw N (lam N J k • Pw N (phi N J k) - Top N J (Pw N (phi N J k))) =
      -(T4op N J (Pw N (phi N J k)) - lam N J k • Pw N (phi N J k)) := by
    rw [map_sub, map_smul, Pw_Pw hN]
    simp only [T4op, ContinuousLinearMap.comp_apply, Pw_Pw hN]
    abel
  rw [e, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

end G2S1W
