/-
G2S4a.Spec: the eigen-data of a compact self-adjoint operator S ≥ 0 on a real Hilbert space, as the paper's Section 6.3
uses them ("Let λ_1 > λ_2 ≥ λ_3 ≥ ... ≥ 0 be the eigenvalues of T on H and φ_l unit eigenvectors").
- `exists_top_eigen`: if ‖S‖ > 0, then ‖S‖ is an eigenvalue with a unit eigenvector (Mathlib: ±‖S‖ meets the spectrum,
  nonzero spectrum = eigenvalues for compact operators; -‖S‖ is excluded by S ≥ 0).
- `topPair`, `rank1`, `deflOp`: deflation S_{k+1} = S_k - λ_{k+1} |φ_{k+1}⟩⟨φ_{k+1}| with (λ_{k+1}, φ_{k+1}) the top
  eigen-pair of S_k (or (0, 0) if S_k = 0). Each S_k is again compact, self-adjoint and ≥ 0; the φ_k are orthonormal or 0.
-/
import G2S4a.KOpCompact

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- ‖S‖ or -‖S‖ lies in the spectrum of a self-adjoint S (the core of Mathlib's `spectralRadius_eq_nnnorm`) -/
theorem norm_mem_spectrum_or [Nontrivial E] (S : E →L[ℝ] E) (hs : IsSelfAdjoint S) :
    ‖S‖ ∈ spectrum ℝ S ∨ -‖S‖ ∈ spectrum ℝ S := by
  have key : algebraMap ℝ ℝ ‖S‖ ∈ spectrum ℝ S ∨ algebraMap ℝ ℝ (-‖S‖) ∈ spectrum ℝ S := by
    simp_rw [spectrum, Set.mem_compl_iff, map_neg]
    by_contra! h
    obtain ⟨c, hc0, hc⟩ := S.abs_rayleighQuotient_le_of_norm_mem_resolventSet h.1 h.2
    have h3 := S.norm_eq_iSup_rayleighQuotient hs.isSymmetric
    have h4 : (⨆ x, |S.rayleighQuotient x|) ≤ ‖S‖ - c := ciSup_le hc
    linarith
  simpa using key

theorem nontrivial_of_norm_pos (S : E →L[ℝ] E) (h0 : 0 < ‖S‖) : Nontrivial E := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have : S = 0 := by
    ext x
    exact Subsingleton.elim _ _
  rw [this, norm_zero] at h0
  exact lt_irrefl _ h0

/-- **the top eigen-pair**: a compact self-adjoint S ≥ 0 with ‖S‖ > 0 has a unit eigenvector with eigenvalue ‖S‖ -/
theorem exists_top_eigen (S : E →L[ℝ] E) (hc : IsCompactOperator S) (hs : IsSelfAdjoint S)
    (hp : ∀ x, 0 ≤ ⟪x, S x⟫_ℝ) (h0 : 0 < ‖S‖) : ∃ φ : E, ‖φ‖ = 1 ∧ S φ = ‖S‖ • φ := by
  haveI := nontrivial_of_norm_pos S h0
  rcases norm_mem_spectrum_or S hs with h | h
  · have hev := (hc.hasEigenvalue_iff_mem_spectrum h0.ne').mpr h
    obtain ⟨x, hx⟩ := hev.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hSx : S x = ‖S‖ • x := hx.apply_eq_smul
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [map_smul, hSx, smul_comm]
  · exfalso
    have hne : -‖S‖ ≠ 0 := by linarith
    have hev := (hc.hasEigenvalue_iff_mem_spectrum hne).mpr h
    have h2 : (0 : ℝ) ≤ -‖S‖ := eigenvalue_nonneg_of_nonneg (𝕜 := ℝ) hev (fun x => by simpa using hp x)
    linarith

/-- the rank-one operator x ↦ ⟪φ, x⟫ φ -/
def rank1 (φ : E) : E →L[ℝ] E := (innerSL ℝ φ).smulRight φ

theorem rank1_apply (φ x : E) : rank1 φ x = ⟪φ, x⟫_ℝ • φ := rfl

theorem rank1_isSelfAdjoint (φ : E) : IsSelfAdjoint (rank1 φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rank1_apply, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm φ x]
  ring

theorem rank1_isCompact (φ : E) : IsCompactOperator (rank1 φ) := by
  have h1 : IsCompactOperator (innerSL ℝ φ) := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ φ)
  have h2 : Continuous fun c : ℝ => c • φ := continuous_id.smul continuous_const
  exact h1.continuous_comp h2

/-- the hypotheses under which the deflation runs -/
def GoodOp (S : E →L[ℝ] E) : Prop := IsCompactOperator S ∧ IsSelfAdjoint S ∧ ∀ x, 0 ≤ ⟪x, S x⟫_ℝ

open Classical in
/-- the top eigen-pair (‖S‖, unit eigenvector) of a good S with ‖S‖ > 0; (0, 0) otherwise -/
def topPair (S : E →L[ℝ] E) : ℝ × E :=
  if h : GoodOp S ∧ 0 < ‖S‖ then
    (‖S‖, Classical.choose (exists_top_eigen S h.1.1 h.1.2.1 h.1.2.2 h.2))
  else (0, 0)

theorem topPair_spec (S : E →L[ℝ] E) (hS : GoodOp S) :
    0 ≤ (topPair S).1 ∧ (topPair S).1 = ‖S‖ ∧ S (topPair S).2 = (topPair S).1 • (topPair S).2 ∧
      ((topPair S).2 = 0 ∨ ‖(topPair S).2‖ = 1) ∧ ((topPair S).1 = 0 → (topPair S).2 = 0) := by
  by_cases h : 0 < ‖S‖
  · have h' : GoodOp S ∧ 0 < ‖S‖ := ⟨hS, h⟩
    have hs := Classical.choose_spec (exists_top_eigen S hS.1 hS.2.1 hS.2.2 h)
    have e : topPair S = (‖S‖, Classical.choose (exists_top_eigen S hS.1 hS.2.1 hS.2.2 h)) := by
      unfold topPair
      exact dif_pos h'
    rw [e]
    exact ⟨norm_nonneg _, rfl, hs.2, Or.inr hs.1, fun h0 => absurd h0 h.ne'⟩
  · have hS0 : ‖S‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    have h' : ¬ (GoodOp S ∧ 0 < ‖S‖) := fun hh => h hh.2
    have e : topPair S = (0, 0) := by
      unfold topPair
      exact dif_neg h'
    rw [e]
    exact ⟨le_refl 0, hS0.symm, by simp, Or.inl rfl, fun _ => rfl⟩

/-- one deflation step -/
def deflStep (S : E →L[ℝ] E) : E →L[ℝ] E := S - (topPair S).1 • rank1 (topPair S).2

/-- the deflation sequence S_0 = S, S_{k+1} = deflStep S_k -/
def deflOp (S : E →L[ℝ] E) : ℕ → (E →L[ℝ] E)
  | 0 => S
  | k + 1 => deflStep (deflOp S k)

/-- subtracting the top eigen-pair keeps an operator good -/
theorem good_sub_rank1 (S : E →L[ℝ] E) (hS : GoodOp S) (l : ℝ) (φ : E) (hev : S φ = l • φ)
    (hunit : φ = 0 ∨ ‖φ‖ = 1) : GoodOp (S - l • rank1 φ) := by
  refine ⟨?_, hS.2.1.sub (IsSelfAdjoint.smul (show IsSelfAdjoint l from star_trivial l) (rank1_isSelfAdjoint φ)), ?_⟩
  · rw [ContinuousLinearMap.coe_sub', ContinuousLinearMap.coe_smul']
    exact hS.1.sub ((rank1_isCompact φ).smul l)
  · intro x
    rcases hunit with h0 | h1
    · subst h0
      have e : (S - l • rank1 (0 : E)) x = S x := by
        simp [rank1_apply]
      rw [e]
      exact hS.2.2 x
    · have hφφ : ⟪φ, φ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
      have hsym : ∀ u v : E, ⟪u, S v⟫_ℝ = ⟪S u, v⟫_ℝ := fun u v => (hS.2.1.isSymmetric u v).symm
      obtain ⟨c, y, hy0, rfl⟩ : ∃ (c : ℝ) (y : E), ⟪φ, y⟫_ℝ = 0 ∧ x = c • φ + y := by
        refine ⟨⟪φ, x⟫_ℝ, x - ⟪φ, x⟫_ℝ • φ, ?_, by simp⟩
        rw [inner_sub_right, inner_smul_right, hφφ]
        ring
      have hSy : ⟪φ, S y⟫_ℝ = 0 := by
        rw [hsym, hev, inner_smul_left, conj_trivial, hy0, mul_zero]
      have hyφ : ⟪y, φ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy0
      have hSyφ : ⟪S y, φ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hSy
      have e1 : ⟪c • φ + y, (S - l • rank1 φ) (c • φ + y)⟫_ℝ = ⟪y, S y⟫_ℝ := by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, rank1_apply, map_add,
          map_smul, hev, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_sub_right,
          conj_trivial, hφφ, hy0, hyφ, hSy, hSyφ]
        ring
      rw [e1]
      exact hS.2.2 y

theorem deflStep_good (S : E →L[ℝ] E) (hS : GoodOp S) : GoodOp (deflStep S) :=
  good_sub_rank1 S hS _ _ (topPair_spec S hS).2.2.1 (topPair_spec S hS).2.2.2.1

theorem deflOp_good (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : GoodOp (deflOp S k) := by
  induction k with
  | zero => exact hS
  | succ k ih => exact deflStep_good _ ih

/-- the k-th deflation eigenvalue λ_{k+1} and eigenvector φ_{k+1} (0-indexed: `dLam S k`, `dPhi S k`) -/
def dLam (S : E →L[ℝ] E) (k : ℕ) : ℝ := (topPair (deflOp S k)).1
def dPhi (S : E →L[ℝ] E) (k : ℕ) : E := (topPair (deflOp S k)).2

theorem deflOp_succ (S : E →L[ℝ] E) (k : ℕ) :
    deflOp S (k + 1) = deflOp S k - dLam S k • rank1 (dPhi S k) := rfl

theorem deflOp_eq_sub (S : E →L[ℝ] E) (k : ℕ) :
    deflOp S k = S - ∑ j ∈ Finset.range k, dLam S j • rank1 (dPhi S j) := by
  induction k with
  | zero => simp [deflOp]
  | succ k ih => rw [deflOp_succ, ih, Finset.sum_range_succ, sub_sub]

theorem dLam_nonneg (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : 0 ≤ dLam S k :=
  (topPair_spec _ (deflOp_good S hS k)).1

theorem dLam_eq_norm (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : dLam S k = ‖deflOp S k‖ :=
  (topPair_spec _ (deflOp_good S hS k)).2.1

theorem deflOp_dPhi (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) :
    deflOp S k (dPhi S k) = dLam S k • dPhi S k :=
  (topPair_spec _ (deflOp_good S hS k)).2.2.1

theorem dPhi_unit_or_zero (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : dPhi S k = 0 ∨ ‖dPhi S k‖ = 1 :=
  (topPair_spec _ (deflOp_good S hS k)).2.2.2.1

theorem dPhi_zero_of (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (h : dLam S k = 0) : dPhi S k = 0 :=
  (topPair_spec _ (deflOp_good S hS k)).2.2.2.2 h

theorem inner_dPhi_self (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (hne : dPhi S k ≠ 0) :
    ⟪dPhi S k, dPhi S k⟫_ℝ = 1 := by
  rcases dPhi_unit_or_zero S hS k with h | h
  · exact absurd h hne
  · rw [real_inner_self_eq_norm_sq, h]
    norm_num

/-- the deflated operator kills the earlier eigenvectors, and the eigenvectors are orthogonal -/
theorem deflOp_kills (S : E →L[ℝ] E) (hS : GoodOp S) :
    ∀ k, (∀ j < k, deflOp S k (dPhi S j) = 0) ∧ (∀ j < k, ⟪dPhi S k, dPhi S j⟫_ℝ = 0) := by
  intro k
  induction k with
  | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    have hgood := deflOp_good S hS k
    have hgood1 := deflOp_good S hS (k + 1)
    -- step 1: deflOp (k+1) kills φ_j for j ≤ k
    have hkill : ∀ j < k + 1, deflOp S (k + 1) (dPhi S j) = 0 := by
      intro j hj
      rw [deflOp_succ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, rank1_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
      · rw [ih.1 j hjk, ih.2 j hjk, zero_smul, smul_zero, sub_zero]
      · subst hjk
        rw [deflOp_dPhi S hS j]
        by_cases h0 : dPhi S j = 0
        · rw [h0]; simp
        · rw [inner_dPhi_self S hS j h0, one_smul, sub_self]
    refine ⟨hkill, ?_⟩
    -- step 2: φ_{k+1} ⊥ φ_j, since φ_{k+1} = S_{k+1} φ_{k+1} / λ_{k+1} and S_{k+1} φ_j = 0
    intro j hj
    by_cases hl : dLam S (k + 1) = 0
    · rw [dPhi_zero_of S hS (k + 1) hl, inner_zero_left]
    · have hev := deflOp_dPhi S hS (k + 1)
      have hsym : ⟪deflOp S (k + 1) (dPhi S (k + 1)), dPhi S j⟫_ℝ =
          ⟪dPhi S (k + 1), deflOp S (k + 1) (dPhi S j)⟫_ℝ := hgood1.2.1.isSymmetric _ _
      rw [hkill j hj, inner_zero_right, hev, inner_smul_left, conj_trivial] at hsym
      rcases mul_eq_zero.mp hsym with h | h
      · exact absurd h hl
      · exact h

end G2S4a
