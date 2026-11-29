/-
G2S4a.GenLA4 (post-freeze; GenLA, the S5 items of. For a good operator S and an orthogonal
projection P (Q = 1 - P): the scale dLam (s • S) = s dLam S, dLam S 0 = ‖S‖, the off-diagonal bound
‖Q S P‖ ≤ √(‖P S P‖ ‖Q S Q‖), the 2 x 2 bound for λ_k(S) from λ_k(P S P), ‖Q S P‖ ≤ c, ‖Q S Q‖ ≤ τ (no condition
τ < μ), and the monotone Schur bound at any m ≥ λ_k(P S P) with m > τ; and the scale of Mathlib's eigenvalues.
-/
import G2S4a.GenLA1

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

/-- the 2 x 2 quadratic-form inequality -/
theorem two_by_two_ineq (μ τ c p q : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    μ * p ^ 2 + 2 * (c * p * q) + τ * q ^ 2 ≤
      ((μ + τ) / 2 + Real.sqrt (((μ - τ) / 2) ^ 2 + c ^ 2)) * (p ^ 2 + q ^ 2) := by
  have hs0 : 0 ≤ Real.sqrt (((μ - τ) / 2) ^ 2 + c ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (((μ - τ) / 2) ^ 2 + c ^ 2) ^ 2 = ((μ - τ) / 2) ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (((μ - τ) / 2) ^ 2 + c ^ 2) = s at hs0 hs2 ⊢
  generalize hd : (μ - τ) / 2 = d at hs2
  have hds : d ≤ s := by nlinarith [sq_nonneg c]
  have hds' : -d ≤ s := by nlinarith [sq_nonneg c]
  have hsd : (s + d) * (s - d) = c ^ 2 := by linear_combination hs2
  have key : 2 * (c * p * q) ≤ (s - d) * p ^ 2 + (s + d) * q ^ 2 := by
    rcases eq_or_lt_of_le (show 0 ≤ s + d by linarith) with h0 | hpos
    · have hc0 : c ^ 2 = 0 := by rw [← hsd, ← h0, zero_mul]
      have hc1 : c = 0 := (pow_eq_zero_iff two_ne_zero).mp hc0
      rw [hc1]
      nlinarith [sq_nonneg p, sq_nonneg q]
    · have h2 : (s + d) * ((s - d) * p ^ 2 + (s + d) * q ^ 2 - 2 * (c * p * q)) = (c * p - (s + d) * q) ^ 2 := by
        linear_combination p ^ 2 * hsd
      have h3 : 0 ≤ (s - d) * p ^ 2 + (s + d) * q ^ 2 - 2 * (c * p * q) := by
        by_contra hneg
        push Not at hneg
        have h4 := mul_neg_of_pos_of_neg hpos hneg
        rw [h2] at h4
        linarith [sq_nonneg (c * p - (s + d) * q)]
      linarith
  have e : ((μ + τ) / 2 + s) * (p ^ 2 + q ^ 2) - (μ * p ^ 2 + 2 * (c * p * q) + τ * q ^ 2) =
      (s - d) * p ^ 2 + (s + d) * q ^ 2 - 2 * (c * p * q) := by
    linear_combination (q ^ 2 - p ^ 2) * hd
  linarith

section Op

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem good_smul (S : E →L[ℝ] E) (hS : GoodOp S) {s : ℝ} (hs : 0 ≤ s) : GoodOp (s • S) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · first
      | exact hS.1.smul s
      | simpa using hS.1.smul s
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, inner_map_sa S hS.2.1 x y]
  · rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]
    exact mul_nonneg hs (hS.2.2 x)

/-- ★ the scale -/
theorem dLam_smul (S : E →L[ℝ] E) (hS : GoodOp S) {s : ℝ} (hs : 0 < s) (k : ℕ) : dLam (s • S) k = s * dLam S k := by
  have hsS := good_smul S hS hs.le
  apply le_antisymm
  · refine dLam_le_of_orth _ hsS k (fun i : Fin k => dPhi S (i : ℕ)) _ (mul_nonneg hs.le (dLam_nonneg S hS k))
      fun x hx => ?_
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]
    have h1 := inner_le_of_orth S hS k x fun j hj => hx ⟨j, hj⟩
    nlinarith
  · rcases eq_or_lt_of_le (dLam_nonneg S hS k) with h0 | hpos
    · rw [← h0, mul_zero]
      exact dLam_nonneg _ hsS k
    · have hposj : ∀ j : Fin (k + 1), 0 < dLam S (j : ℕ) := fun j =>
        lt_of_lt_of_le hpos (dLam_antitone S hS (Nat.lt_succ_iff.mp j.isLt))
      have hon : Orthonormal ℝ (fun j : Fin (k + 1) => dPhi S (j : ℕ)) :=
        ⟨fun j => dPhi_unit_of_pos S hS j (hposj j), fun i j hij => inner_dPhi_ne S hS (fun h => hij (Fin.ext h))⟩
      refine le_dLam_of_span _ hsS k _ hon.linearIndependent _ fun a => ?_
      rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]
      have h1 := inner_ge_of_span S hS k a
      nlinarith

theorem dLam_zero_eq_norm (S : E →L[ℝ] E) (hS : GoodOp S) : dLam S 0 = ‖S‖ := by
  rw [dLam_eq_norm S hS 0]
  rfl

/-- Cauchy-Schwarz for the positive form ⟪u, S v⟫ -/
theorem inner_apply_sq_le (S : E →L[ℝ] E) (hS : GoodOp S) (u v : E) :
    ⟪u, S v⟫_ℝ ^ 2 ≤ ⟪u, S u⟫_ℝ * ⟪v, S v⟫_ℝ := by
  have hsym : ⟪v, S u⟫_ℝ = ⟪u, S v⟫_ℝ := by
    rw [← inner_map_sa S hS.2.1 v u, real_inner_comm]
  have h := discrim_le_zero (K := ℝ) (a := ⟪v, S v⟫_ℝ) (b := 2 * ⟪u, S v⟫_ℝ) (c := ⟪u, S u⟫_ℝ) fun t => by
    have h0 := hS.2.2 (u + t • v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hsym] at h0
    nlinarith [h0]
  rw [discrim] at h
  nlinarith [h]

/-- ★ the off-diagonal block of a positive operator -/
theorem norm_compl_comp_le_sqrt (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) :
    ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤
      Real.sqrt (‖P ∘L S ∘L P‖ * ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set z := (((1 : E →L[ℝ] E) - P) ∘L S ∘L P) x with hz
  have hQz : ((1 : E →L[ℝ] E) - P) z = z := by
    rw [hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, proj_idem P hPP, sub_self, sub_zero]
  have hzz : ‖z‖ ^ 2 = ⟪z, S (P x)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪z, z⟫_ℝ = ⟪z, ((1 : E →L[ℝ] E) - P) (S (P x))⟫_ℝ := by rw [hz]; rfl
      _ = ⟪((1 : E →L[ℝ] E) - P) z, S (P x)⟫_ℝ := (inner_one_sub P hPsa z (S (P x))).symm
      _ = ⟪z, S (P x)⟫_ℝ := by rw [hQz]
  have hA : ⟪P x, S (P x)⟫_ℝ ≤ ‖P ∘L S ∘L P‖ * ‖x‖ ^ 2 := by
    have e : ⟪P x, S (P x)⟫_ℝ = ⟪x, (P ∘L S ∘L P) x⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← inner_map_sa P hPsa]
    rw [e]
    calc ⟪x, (P ∘L S ∘L P) x⟫_ℝ ≤ ‖x‖ * ‖(P ∘L S ∘L P) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖P ∘L S ∘L P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖P ∘L S ∘L P‖ * ‖x‖ ^ 2 := by ring
  have hC : ⟪z, S z⟫_ℝ ≤ ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ * ‖z‖ ^ 2 := by
    have e : ⟪z, S z⟫_ℝ = ⟪z, (((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)) z⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQz, ← inner_one_sub P hPsa, hQz]
    rw [e]
    calc ⟪z, (((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)) z⟫_ℝ ≤
          ‖z‖ * ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)) z‖ := real_inner_le_norm _ _
      _ ≤ ‖z‖ * (‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ * ‖z‖ ^ 2 := by ring
  have hcs := inner_apply_sq_le S hS z (P x)
  rw [← hzz] at hcs
  have hA0 : 0 ≤ ⟪P x, S (P x)⟫_ℝ := hS.2.2 (P x)
  have hC0 : 0 ≤ ⟪z, S z⟫_ℝ := hS.2.2 z
  have h4 : (‖z‖ ^ 2) ^ 2 ≤ (‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ * ‖z‖ ^ 2) *
      (‖P ∘L S ∘L P‖ * ‖x‖ ^ 2) :=
    hcs.trans (mul_le_mul hC hA hA0 (hC0.trans hC))
  have h5 : ‖z‖ ^ 2 ≤ ‖P ∘L S ∘L P‖ * ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ * ‖x‖ ^ 2 := by
    rcases eq_or_lt_of_le (sq_nonneg ‖z‖) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
    · have h6 : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 * (‖P ∘L S ∘L P‖ *
          ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ * ‖x‖ ^ 2) := by
        nlinarith [h4]
      exact le_of_mul_le_mul_left h6 hpos
  have h7 : ‖z‖ ≤ Real.sqrt (‖P ∘L S ∘L P‖ * ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖) * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Real.le_sqrt_of_sq_le (by linarith [h5])
  exact h7

/-- the quadratic form of S split along P, on the orthogonal complement of the first k eigenvectors of P S P -/
theorem quad_split_le (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) (k : ℕ) (c τ : ℝ) (hc : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤ c)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (x : E)
    (hx : ∀ i : Fin k, ⟪dPhi (P ∘L S ∘L P) (i : ℕ), x⟫_ℝ = 0) :
    ⟪x, S x⟫_ℝ ≤ dLam (P ∘L S ∘L P) k * ‖P x‖ ^ 2 + 2 * (c * ‖P x‖ * ‖x - P x‖) + τ * ‖x - P x‖ ^ 2 ∧
      ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have hS' := good_compress P hPsa S hS
  have hPxψ : ∀ j < k, ⟪dPhi (P ∘L S ∘L P) j, P x⟫_ℝ = 0 := by
    intro j hj
    rw [← inner_map_sa P hPsa, proj_dPhi_compress P hPsa hPP S hS]
    exact hx ⟨j, hj⟩
  have hA : ⟪P x, S (P x)⟫_ℝ ≤ dLam (P ∘L S ∘L P) k * ‖P x‖ ^ 2 := by
    have h := inner_le_of_orth _ hS' k (P x) hPxψ
    rwa [inner_compress_of_fixed P hPsa S (P x) (proj_idem P hPP x)] at h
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
  have hcross : 2 * ⟪y, S (P x)⟫_ℝ ≤ 2 * (c * ‖P x‖ * ‖y‖) := by
    linarith [le_abs_self ⟪y, S (P x)⟫_ℝ, hB]
  rw [← hy]
  exact ⟨by rw [hsplit]; linarith [hA, hC, hcross], hpy⟩

/-- ★ the 2 x 2 bound (no condition τ < μ) -/
theorem dLam_le_two_by_two (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) (k : ℕ) (c τ : ℝ) (hc : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤ c)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) :
    dLam S k ≤ (dLam (P ∘L S ∘L P) k + τ) / 2 + Real.sqrt (((dLam (P ∘L S ∘L P) k - τ) / 2) ^ 2 + c ^ 2) := by
  have hS' := good_compress P hPsa S hS
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hμ0 := dLam_nonneg _ hS' k
  have hsq : (dLam (P ∘L S ∘L P) k - τ) / 2 ≤ Real.sqrt (((dLam (P ∘L S ∘L P) k - τ) / 2) ^ 2 + c ^ 2) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c]))
  have hΛ0 : 0 ≤ (dLam (P ∘L S ∘L P) k + τ) / 2 + Real.sqrt (((dLam (P ∘L S ∘L P) k - τ) / 2) ^ 2 + c ^ 2) := by
    linarith
  refine dLam_le_of_orth S hS k (fun i : Fin k => dPhi (P ∘L S ∘L P) (i : ℕ)) _ hΛ0 fun x hx => ?_
  obtain ⟨h1, h2⟩ := quad_split_le P hPsa hPP S hS k c τ hc hτ x hx
  have h3 := two_by_two_ineq (dLam (P ∘L S ∘L P) k) τ c ‖P x‖ ‖x - P x‖ hc0 (norm_nonneg _) (norm_nonneg _)
  rw [h2]
  linarith

/-- ★ the monotone Schur bound: any m ≥ λ_k(P S P) with m > τ -/
theorem dLam_le_schur_of_le (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (S : E →L[ℝ] E)
    (hS : GoodOp S) (k : ℕ) (c τ m : ℝ) (hc : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤ c)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hm : dLam (P ∘L S ∘L P) k ≤ m)
    (hmτ : τ < m) : dLam S k ≤ m + c ^ 2 / (m - τ) := by
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hd : 0 < m - τ := by linarith
  have hb0 : 0 ≤ m + c ^ 2 / (m - τ) := by
    have : 0 ≤ c ^ 2 / (m - τ) := div_nonneg (sq_nonneg _) hd.le
    linarith
  refine dLam_le_of_orth S hS k (fun i : Fin k => dPhi (P ∘L S ∘L P) (i : ℕ)) _ hb0 fun x hx => ?_
  obtain ⟨h1, h2⟩ := quad_split_le P hPsa hPP S hS k c τ hc hτ x hx
  have hA : dLam (P ∘L S ∘L P) k * ‖P x‖ ^ 2 ≤ m * ‖P x‖ ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have key : (m + c ^ 2 / (m - τ)) * (‖P x‖ ^ 2 + ‖x - P x‖ ^ 2) -
      (m * ‖P x‖ ^ 2 + 2 * (c * ‖P x‖ * ‖x - P x‖) + τ * ‖x - P x‖ ^ 2) =
      ((c * ‖P x‖ - (m - τ) * ‖x - P x‖) ^ 2 + c ^ 2 * ‖x - P x‖ ^ 2) / (m - τ) := by
    field_simp
    ring
  have hkey : 0 ≤ ((c * ‖P x‖ - (m - τ) * ‖x - P x‖) ^ 2 + c ^ 2 * ‖x - P x‖ ^ 2) / (m - τ) :=
    div_nonneg (by positivity) hd.le
  rw [h2]
  linarith

end Op

section Fin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

/-- the scale of Mathlib's eigenvalues -/
theorem eigenvalues_smul {s : ℝ} (hs : 0 < s) (hsT : (s • T).IsSymmetric) (k : Fin n) :
    hsT.eigenvalues hn k = s * hT.eigenvalues hn k := by
  have h1 : ‖LinearMap.toContinuousLinearMap T‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ := le_refl _
  have hsh := shift_nonneg h1
  have hsh2 : ∀ x, 0 ≤ ⟪x, (s • T) x⟫_ℝ + (s * ‖LinearMap.toContinuousLinearMap T‖) * ‖x‖ ^ 2 := by
    intro x
    rw [LinearMap.smul_apply, real_inner_smul_right]
    have := hsh x
    nlinarith
  rw [eigenvalues_eq_dLam_shift hn hsT _ hsh2 k, eigenvalues_eq_dLam_shift hn hT _ hsh k]
  have e : LinearMap.toContinuousLinearMap (s • T) + (s * ‖LinearMap.toContinuousLinearMap T‖) • (1 : E →L[ℝ] E) =
      s • (LinearMap.toContinuousLinearMap T + ‖LinearMap.toContinuousLinearMap T‖ • (1 : E →L[ℝ] E)) := by
    rw [map_smul, smul_add, smul_smul]
  rw [e, dLam_smul _ (good_shift hT _ hsh) hs]
  ring

end Fin

end G2S4a
