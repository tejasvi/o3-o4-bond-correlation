/-
G2S4a.MinMax (Phase 2c): Courant–Fischer for the deflation eigenvalues λ_k = `dLam S k` of a compact positive self-adjoint
operator S on a real Hilbert space (`GoodOp S`), Weyl's inequality, interlacing for compressions P S P, and the Schur
complement bound (proof of Theorem 6.6, tex l.1863-1868: "The labels above the cutoff enter through a Schur complement";
INTERFACE v1 section 6, Phase 2c). With these, eigenvalue enclosures of the finite block transfer to `lam`.
- upper half: if ⟪x, S x⟫ ≤ c ‖x‖² on the orthogonal complement of k vectors, then λ_k ≤ c (0-indexed: λ_k = λ_{k+1});
- lower half: if ⟪x, S x⟫ ≥ c ‖x‖² on a (k+1)-dimensional subspace, then c ≤ λ_k;
- Weyl: |λ_k(S) - λ_k(S')| ≤ ε when |⟪x, (S - S') x⟫| ≤ ε ‖x‖²;
- P S P: λ_k(P S P) ≤ λ_k(S) ≤ λ_k(P S P) + c²/(λ_k(P S P) - τ) with c ≥ ‖Q S P‖, τ ≥ ‖Q S Q‖, Q = 1 - P.
-/
import G2S4a.Spec

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The deflation data -/

theorem topPair_unit (S : E →L[ℝ] E) (hS : GoodOp S) (h : 0 < ‖S‖) : ‖(topPair S).2‖ = 1 := by
  have h' : GoodOp S ∧ 0 < ‖S‖ := ⟨hS, h⟩
  have hs := Classical.choose_spec (exists_top_eigen S hS.1 hS.2.1 hS.2.2 h)
  have e : topPair S = (‖S‖, Classical.choose (exists_top_eigen S hS.1 hS.2.1 hS.2.2 h)) := by
    unfold topPair
    exact dif_pos h'
  rw [e]
  exact hs.1

theorem dPhi_unit_of_pos (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (h : 0 < dLam S k) : ‖dPhi S k‖ = 1 := by
  have hn : 0 < ‖deflOp S k‖ := by rw [← dLam_eq_norm S hS k]; exact h
  exact topPair_unit _ (deflOp_good S hS k) hn

theorem inner_dPhi_ne (S : E →L[ℝ] E) (hS : GoodOp S) {i j : ℕ} (hij : i ≠ j) : ⟪dPhi S i, dPhi S j⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [real_inner_comm]; exact (deflOp_kills S hS j).2 i h
  · exact (deflOp_kills S hS i).2 j h

/-- φ_k is an eigenvector of S itself -/
theorem apply_dPhi (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : S (dPhi S k) = dLam S k • dPhi S k := by
  have h := deflOp_dPhi S hS k
  rw [deflOp_eq_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply] at h
  have hz : ∑ j ∈ Finset.range k, (dLam S j • rank1 (dPhi S j)) (dPhi S k) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ContinuousLinearMap.smul_apply, rank1_apply,
      inner_dPhi_ne S hS (Nat.ne_of_lt (Finset.mem_range.mp hj)), zero_smul, smul_zero]
  rw [hz, sub_zero] at h
  exact h

/-- ⟪x, S x⟫ ≤ λ_k ‖x‖² for x ⊥ φ_0, ..., φ_{k-1} -/
theorem inner_le_of_orth (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (x : E) (hx : ∀ j < k, ⟪dPhi S j, x⟫_ℝ = 0) :
    ⟪x, S x⟫_ℝ ≤ dLam S k * ‖x‖ ^ 2 := by
  have e : ⟪x, S x⟫_ℝ = ⟪x, deflOp S k x⟫_ℝ := by
    rw [deflOp_eq_sub, ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.sum_apply, inner_sum]
    have hz : ∑ j ∈ Finset.range k, ⟪x, (dLam S j • rank1 (dPhi S j)) x⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ContinuousLinearMap.smul_apply, rank1_apply, hx j (Finset.mem_range.mp hj), zero_smul, smul_zero,
        inner_zero_right]
    rw [hz, sub_zero]
  rw [e]
  calc ⟪x, deflOp S k x⟫_ℝ ≤ ‖x‖ * ‖deflOp S k x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖deflOp S k‖ * ‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = dLam S k * ‖x‖ ^ 2 := by rw [dLam_eq_norm S hS k]; ring

theorem dLam_succ_le (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : dLam S (k + 1) ≤ dLam S k := by
  rcases eq_or_lt_of_le (dLam_nonneg S hS (k + 1)) with h0 | hpos
  · rw [← h0]; exact dLam_nonneg S hS k
  · have hu := dPhi_unit_of_pos S hS (k + 1) hpos
    have h1 := inner_le_of_orth S hS k (dPhi S (k + 1)) fun j hj => inner_dPhi_ne S hS (by omega)
    rw [apply_dPhi S hS (k + 1), inner_smul_right, real_inner_self_eq_norm_sq, hu] at h1
    simpa using h1

theorem dLam_antitone (S : E →L[ℝ] E) (hS : GoodOp S) : Antitone (dLam S) :=
  antitone_nat_of_succ_le (dLam_succ_le S hS)

theorem norm_sq_sum_dPhi (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (c : Fin (k + 1) → ℝ) :
    ‖∑ j, c j • dPhi S (j : ℕ)‖ ^ 2 = ∑ j, c j * c j * ‖dPhi S (j : ℕ)‖ ^ 2 := by
  have horth : ∀ i j : Fin (k + 1), i ≠ j → ⟪dPhi S (i : ℕ), dPhi S (j : ℕ)⟫_ℝ = 0 :=
    fun i j hij => inner_dPhi_ne S hS (fun h => hij (Fin.ext h))
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]; ring
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, horth i j (Ne.symm hji)]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

/-- ⟪x, S x⟫ ≥ λ_k ‖x‖² on span{φ_0, ..., φ_k} -/
theorem inner_ge_of_span (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (c : Fin (k + 1) → ℝ) :
    dLam S k * ‖∑ j, c j • dPhi S (j : ℕ)‖ ^ 2 ≤
      ⟪∑ j, c j • dPhi S (j : ℕ), S (∑ j, c j • dPhi S (j : ℕ))⟫_ℝ := by
  have horth : ∀ i j : Fin (k + 1), i ≠ j → ⟪dPhi S (i : ℕ), dPhi S (j : ℕ)⟫_ℝ = 0 :=
    fun i j hij => inner_dPhi_ne S hS (fun h => hij (Fin.ext h))
  have hS' : S (∑ j, c j • dPhi S (j : ℕ)) = ∑ j, (c j * dLam S j) • dPhi S (j : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, apply_dPhi S hS, smul_smul]
  have hq : ⟪∑ j, c j • dPhi S (j : ℕ), ∑ j, (c j * dLam S j) • dPhi S (j : ℕ)⟫_ℝ =
      ∑ j, c j * (c j * dLam S j) * ‖dPhi S (j : ℕ)‖ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]; ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, horth i j (Ne.symm hji)]
      simp
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hS', hq, norm_sq_sum_dPhi S hS k c, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hl : dLam S k ≤ dLam S j := dLam_antitone S hS (Nat.lt_succ_iff.mp j.isLt)
  have hc : 0 ≤ c j * c j * ‖dPhi S (j : ℕ)‖ ^ 2 := mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  nlinarith [hl, hc]

/-! ### Courant–Fischer -/

/-- a linear map from (k+1)-tuples to k-tuples has a nonzero kernel element -/
theorem exists_ker_ne_zero (k : ℕ) (f : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    ∃ a : Fin (k + 1) → ℝ, f a = 0 ∧ a ≠ 0 := by
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hbot, finrank_bot] at h1
    have h2 := Submodule.finrank_le (LinearMap.range f)
    simp only [Module.finrank_fin_fun, add_zero] at h1 h2
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨a, LinearMap.mem_ker.mp ha, ha0⟩

/-- ★ upper half of min-max: if ⟪x, S x⟫ ≤ c ‖x‖² for every x ⊥ w_0, ..., w_{k-1}, then λ_k ≤ c -/
theorem dLam_le_of_orth (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (w : Fin k → E) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, (∀ i, ⟪w i, x⟫_ℝ = 0) → ⟪x, S x⟫_ℝ ≤ c * ‖x‖ ^ 2) : dLam S k ≤ c := by
  by_cases hz : ∃ j ≤ k, dLam S j = 0
  · obtain ⟨j, hj, h0⟩ := hz
    calc dLam S k ≤ dLam S j := dLam_antitone S hS hj
      _ = 0 := h0
      _ ≤ c := hc
  · push Not at hz
    have hpos : ∀ j ≤ k, 0 < dLam S j := fun j hj => lt_of_le_of_ne (dLam_nonneg S hS j) (Ne.symm (hz j hj))
    let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      (LinearMap.pi fun i => (innerSL ℝ (w i)).toLinearMap) ∘ₗ
        Fintype.linearCombination ℝ (fun j : Fin (k + 1) => dPhi S (j : ℕ))
    obtain ⟨a, ha, ha0⟩ := exists_ker_ne_zero k f
    have hxw : ∀ i, ⟪w i, ∑ j, a j • dPhi S (j : ℕ)⟫_ℝ = 0 := by
      intro i
      have := congrFun ha i
      simpa [f, Fintype.linearCombination_apply, inner_sum, inner_smul_right] using this
    have hxn : ‖∑ j, a j • dPhi S (j : ℕ)‖ ^ 2 = ∑ j, a j * a j := by
      rw [norm_sq_sum_dPhi S hS k a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dPhi_unit_of_pos S hS j (hpos j (Nat.lt_succ_iff.mp j.isLt))]
      ring
    have hxpos : 0 < ‖∑ j, a j • dPhi S (j : ℕ)‖ ^ 2 := by
      rw [hxn]
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra hc'
        push Not at hc'
        exact ha0 (funext hc')
      exact lt_of_lt_of_le (mul_self_pos.mpr hj)
        (Finset.single_le_sum (fun i _ => mul_self_nonneg (a i)) (Finset.mem_univ j))
    have h1 := inner_ge_of_span S hS k a
    have h2 := h _ hxw
    exact le_of_mul_le_mul_right (h1.trans h2) hxpos

/-- ★ lower half of min-max: if ⟪x, S x⟫ ≥ c ‖x‖² on the span of k+1 independent vectors, then c ≤ λ_k -/
theorem le_dLam_of_span (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (v : Fin (k + 1) → E) (hv : LinearIndependent ℝ v)
    (c : ℝ) (h : ∀ a : Fin (k + 1) → ℝ, c * ‖∑ i, a i • v i‖ ^ 2 ≤ ⟪∑ i, a i • v i, S (∑ i, a i • v i)⟫_ℝ) :
    c ≤ dLam S k := by
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    (LinearMap.pi fun j : Fin k => (innerSL ℝ (dPhi S (j : ℕ))).toLinearMap) ∘ₗ Fintype.linearCombination ℝ v
  obtain ⟨a, ha, ha0⟩ := exists_ker_ne_zero k f
  have hxφ : ∀ j < k, ⟪dPhi S j, ∑ i, a i • v i⟫_ℝ = 0 := by
    intro j hj
    have := congrFun ha ⟨j, hj⟩
    simpa [f, Fintype.linearCombination_apply, inner_sum, inner_smul_right] using this
  have hx0 : ∑ i, a i • v i ≠ 0 := by
    intro h0
    exact ha0 (funext fun i => Fintype.linearIndependent_iff.mp hv a h0 i)
  have hxpos : 0 < ‖∑ i, a i • v i‖ ^ 2 := by positivity
  have h1 := h a
  have h2 := inner_le_of_orth S hS k _ hxφ
  exact le_of_mul_le_mul_right (h1.trans h2) hxpos

/-! ### Weyl -/

/-- Weyl, one half -/
theorem dLam_le_add (S S' : E →L[ℝ] E) (hS : GoodOp S) (hS' : GoodOp S') (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, ⟪x, S' x⟫_ℝ - ⟪x, S x⟫_ℝ ≤ ε * ‖x‖ ^ 2) (k : ℕ) : dLam S' k ≤ dLam S k + ε := by
  refine dLam_le_of_orth S' hS' k (fun i => dPhi S (i : ℕ)) _ (add_nonneg (dLam_nonneg S hS k) hε) fun x hx => ?_
  have h1 := inner_le_of_orth S hS k x fun j hj => hx ⟨j, hj⟩
  have h2 := h x
  nlinarith [h1, h2]

/-- ★ Weyl: |λ_k(S) - λ_k(S')| ≤ ε when |⟪x, S x⟫ - ⟪x, S' x⟫| ≤ ε ‖x‖² -/
theorem dLam_weyl (S S' : E →L[ℝ] E) (hS : GoodOp S) (hS' : GoodOp S') (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, |⟪x, S x⟫_ℝ - ⟪x, S' x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) (k : ℕ) : |dLam S k - dLam S' k| ≤ ε := by
  have h1 := dLam_le_add S S' hS hS' ε hε (fun x => by
    have := h x; rw [abs_sub_comm] at this; exact le_trans (le_abs_self _) this) k
  have h2 := dLam_le_add S' S hS' hS ε hε (fun x => le_trans (le_abs_self _) (h x)) k
  rw [abs_le]
  constructor <;> linarith

/-- Weyl in operator norm -/
theorem dLam_weyl_norm (S S' : E →L[ℝ] E) (hS : GoodOp S) (hS' : GoodOp S') (k : ℕ) :
    |dLam S k - dLam S' k| ≤ ‖S - S'‖ := by
  refine dLam_weyl S S' hS hS' _ (norm_nonneg _) (fun x => ?_) k
  have e : ⟪x, S x⟫_ℝ - ⟪x, S' x⟫_ℝ = ⟪x, (S - S') x⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right]
  rw [e]
  calc |⟪x, (S - S') x⟫_ℝ| ≤ ‖x‖ * ‖(S - S') x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖S - S'‖ * ‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖S - S'‖ * ‖x‖ ^ 2 := by ring

/-! ### Compressions and the Schur complement bound -/

theorem inner_map_sa (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x y : E) : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ :=
  hA.isSymmetric x y

theorem proj_idem (P : E →L[ℝ] E) (hPP : P ∘L P = P) (x : E) : P (P x) = P x := by
  rw [← ContinuousLinearMap.comp_apply, hPP]

theorem inner_one_sub (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (a b : E) :
    ⟪((1 : E →L[ℝ] E) - P) a, b⟫_ℝ = ⟪a, ((1 : E →L[ℝ] E) - P) b⟫_ℝ := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left, inner_sub_right,
    inner_map_sa P hPsa]

/-- P S P is good for an orthogonal projection P -/
theorem good_compress (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (S : E →L[ℝ] E) (hS : GoodOp S) :
    GoodOp (P ∘L S ∘L P) := by
  refine ⟨(hS.1.comp_clm P).clm_comp P, ?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    calc ⟪P (S (P x)), y⟫_ℝ = ⟪S (P x), P y⟫_ℝ := inner_map_sa P hPsa _ _
      _ = ⟪P x, S (P y)⟫_ℝ := inner_map_sa S hS.2.1 _ _
      _ = ⟪x, P (S (P y))⟫_ℝ := inner_map_sa P hPsa _ _
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← inner_map_sa P hPsa]
    exact hS.2.2 (P x)

theorem inner_compress_of_fixed (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (S : E →L[ℝ] E) (x : E) (hPx : P x = x) :
    ⟪x, (P ∘L S ∘L P) x⟫_ℝ = ⟪x, S x⟫_ℝ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPx, ← inner_map_sa P hPsa, hPx]

/-- the eigenvectors of P S P lie in the range of P -/
theorem proj_dPhi_compress (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) (j : ℕ) : P (dPhi (P ∘L S ∘L P) j) = dPhi (P ∘L S ∘L P) j := by
  have hS' := good_compress P hPsa S hS
  rcases eq_or_lt_of_le (dLam_nonneg _ hS' j) with h0 | hpos
  · rw [dPhi_zero_of _ hS' j h0.symm, map_zero]
  · have hev := apply_dPhi _ hS' j
    have h1 : P ((P ∘L S ∘L P) (dPhi (P ∘L S ∘L P) j)) = (P ∘L S ∘L P) (dPhi (P ∘L S ∘L P) j) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [proj_idem P hPP]
    rw [hev, map_smul] at h1
    exact smul_right_injective E hpos.ne' h1

/-- ★ interlacing: λ_k(P S P) ≤ λ_k(S) -/
theorem dLam_compress_le (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) (k : ℕ) : dLam (P ∘L S ∘L P) k ≤ dLam S k := by
  have hS' := good_compress P hPsa S hS
  by_cases hz : ∃ j ≤ k, dLam (P ∘L S ∘L P) j = 0
  · obtain ⟨j, hj, h0⟩ := hz
    calc dLam (P ∘L S ∘L P) k ≤ dLam (P ∘L S ∘L P) j := dLam_antitone _ hS' hj
      _ = 0 := h0
      _ ≤ dLam S k := dLam_nonneg S hS k
  · push Not at hz
    have hpos : ∀ j ≤ k, 0 < dLam (P ∘L S ∘L P) j :=
      fun j hj => lt_of_le_of_ne (dLam_nonneg _ hS' j) (Ne.symm (hz j hj))
    have hon : Orthonormal ℝ (fun j : Fin (k + 1) => dPhi (P ∘L S ∘L P) (j : ℕ)) :=
      ⟨fun j => dPhi_unit_of_pos _ hS' j (hpos j (Nat.lt_succ_iff.mp j.isLt)),
        fun i j hij => inner_dPhi_ne _ hS' (fun h => hij (Fin.ext h))⟩
    refine le_dLam_of_span S hS k _ hon.linearIndependent _ fun a => ?_
    have hPx : P (∑ i, a i • dPhi (P ∘L S ∘L P) (i : ℕ)) = ∑ i, a i • dPhi (P ∘L S ∘L P) (i : ℕ) := by
      simp only [map_sum, map_smul, proj_dPhi_compress P hPsa hPP S hS]
    rw [← inner_compress_of_fixed P hPsa S _ hPx]
    exact inner_ge_of_span _ hS' k a

/-- ★ the Schur complement bound: λ_k(S) ≤ μ + c²/(μ - τ), μ = λ_k(P S P), c ≥ ‖Q S P‖, τ ≥ ‖Q S Q‖ < μ -/
theorem dLam_le_schur (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) (k : ℕ) (c τ : ℝ) (hc : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤ c)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hμ : τ < dLam (P ∘L S ∘L P) k) :
    dLam S k ≤ dLam (P ∘L S ∘L P) k + c ^ 2 / (dLam (P ∘L S ∘L P) k - τ) := by
  have hS' := good_compress P hPsa S hS
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hd : 0 < dLam (P ∘L S ∘L P) k - τ := by linarith
  have hd' : dLam (P ∘L S ∘L P) k - τ ≠ 0 := hd.ne'
  have hμ0 : 0 ≤ dLam (P ∘L S ∘L P) k := dLam_nonneg _ hS' k
  refine dLam_le_of_orth S hS k (fun i => dPhi (P ∘L S ∘L P) (i : ℕ)) _ (by positivity) fun x hx => ?_
  -- the block P x
  have hPxψ : ∀ j < k, ⟪dPhi (P ∘L S ∘L P) j, P x⟫_ℝ = 0 := by
    intro j hj
    rw [← inner_map_sa P hPsa, proj_dPhi_compress P hPsa hPP S hS]
    exact hx ⟨j, hj⟩
  have hA : ⟪P x, S (P x)⟫_ℝ ≤ dLam (P ∘L S ∘L P) k * ‖P x‖ ^ 2 := by
    have h := inner_le_of_orth _ hS' k (P x) hPxψ
    rwa [inner_compress_of_fixed P hPsa S (P x) (proj_idem P hPP x)] at h
  -- the block y = x - P x
  obtain ⟨y, hy⟩ : ∃ y, y = x - P x := ⟨_, rfl⟩
  have hPy : P y = 0 := by rw [hy, map_sub, proj_idem P hPP, sub_self]
  have hxy : x = P x + y := by rw [hy]; abel
  have hQy : ((1 : E →L[ℝ] E) - P) y = y := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPy, sub_zero]
  have horth : ⟪P x, y⟫_ℝ = 0 := by rw [inner_map_sa P hPsa, hPy, inner_zero_right]
  have hpy : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖y‖ ^ 2 := by
    have h := norm_add_sq_real (P x) y
    rw [horth, mul_zero, add_zero, ← hxy] at h
    exact h
  have hsplit : ⟪x, S x⟫_ℝ = ⟪P x, S (P x)⟫_ℝ + 2 * ⟪y, S (P x)⟫_ℝ + ⟪y, S y⟫_ℝ := by
    have e1 : ⟪P x, S y⟫_ℝ = ⟪y, S (P x)⟫_ℝ := by
      calc ⟪P x, S y⟫_ℝ = ⟪S (P x), y⟫_ℝ := (inner_map_sa S hS.2.1 (P x) y).symm
        _ = ⟪y, S (P x)⟫_ℝ := real_inner_comm _ _
    conv_lhs => rw [hxy]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, e1]
    ring
  have hB : |⟪y, S (P x)⟫_ℝ| ≤ c * ‖P x‖ * ‖y‖ := by
    have e2 : ⟪y, S (P x)⟫_ℝ = ⟪y, (((1 : E →L[ℝ] E) - P) ∘L S ∘L P) (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, proj_idem P hPP, ← inner_one_sub P hPsa, hQy]
    rw [e2]
    calc |⟪y, (((1 : E →L[ℝ] E) - P) ∘L S ∘L P) (P x)⟫_ℝ| ≤ ‖y‖ * ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L P) (P x)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * (c * ‖P x‖) :=
          mul_le_mul_of_nonneg_left ((((1 : E →L[ℝ] E) - P) ∘L S ∘L P).le_of_opNorm_le hc (P x)) (norm_nonneg _)
      _ = c * ‖P x‖ * ‖y‖ := by ring
  have hC : ⟪y, S y⟫_ℝ ≤ τ * ‖y‖ ^ 2 := by
    have e3 : ⟪y, S y⟫_ℝ = ⟪y, (((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)) y⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQy, ← inner_one_sub P hPsa, hQy]
    rw [e3]
    calc ⟪y, (((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)) y⟫_ℝ ≤
          ‖y‖ * ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)) y‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (τ * ‖y‖) :=
          mul_le_mul_of_nonneg_left
            ((((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)).le_of_opNorm_le hτ y) (norm_nonneg _)
      _ = τ * ‖y‖ ^ 2 := by ring
  have key : (dLam (P ∘L S ∘L P) k + c ^ 2 / (dLam (P ∘L S ∘L P) k - τ)) * (‖P x‖ ^ 2 + ‖y‖ ^ 2) -
      (dLam (P ∘L S ∘L P) k * ‖P x‖ ^ 2 + 2 * (c * ‖P x‖ * ‖y‖) + τ * ‖y‖ ^ 2) =
      ((c * ‖P x‖ - (dLam (P ∘L S ∘L P) k - τ) * ‖y‖) ^ 2 + c ^ 2 * ‖y‖ ^ 2) / (dLam (P ∘L S ∘L P) k - τ) := by
    field_simp
    ring
  have hkey : 0 ≤ ((c * ‖P x‖ - (dLam (P ∘L S ∘L P) k - τ) * ‖y‖) ^ 2 + c ^ 2 * ‖y‖ ^ 2) /
      (dLam (P ∘L S ∘L P) k - τ) := div_nonneg (by positivity) hd.le
  have hcross : 2 * ⟪y, S (P x)⟫_ℝ ≤ 2 * (c * ‖P x‖ * ‖y‖) := by
    linarith [le_abs_self ⟪y, S (P x)⟫_ℝ, hB]
  rw [hsplit, hpy]
  linarith [hA, hC, hcross, key, hkey]

end G2S4a
