/-
G2S1.W3F0a (W3d;: the generic part of F(0) ≥ cF0·J⁴ (§A.6). With p = perpPart ψ_1 (the
projection 1 - ψ_1ψ_1ᵀ): F(0) = Σ_{l=2,3,4} â_lb̂_l ≥ ⟨p Pũ, p Pṽ⟩ - (ε/4)‖Pũ + Pṽ‖² - cross terms (F0_main, where ε is the
mode-parity constant of Q5_parity), and the vector comparisons of p Pũ with the deep horizontal model (pp_hor), the vertical
model uaE (pp_ver, with ‖p M v‖ ≤ max_{k≠1}|μ_k| ‖v‖) and the end model cvec ρ D ψ_1 b_end (pp_end), and ‖T_{X,4}‖ = O(J)
(MXw_norm_split).
-/
import G2S1.W3E5i
import Mathlib.Tactic.Module

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### The projection p = 1 - ψψᵀ -/

theorem pp_add (b x y : EuclideanSpace ℝ (Fin 4)) :
    G2Num.Eigen.perpPart b (x + y) = G2Num.Eigen.perpPart b x + G2Num.Eigen.perpPart b y := by
  unfold G2Num.Eigen.perpPart; rw [inner_add_right, add_smul]; abel

theorem pp_sub (b x y : EuclideanSpace ℝ (Fin 4)) :
    G2Num.Eigen.perpPart b (x - y) = G2Num.Eigen.perpPart b x - G2Num.Eigen.perpPart b y := by
  unfold G2Num.Eigen.perpPart; rw [inner_sub_right, sub_smul]; abel

theorem pp_smul (b x : EuclideanSpace ℝ (Fin 4)) (c : ℝ) :
    G2Num.Eigen.perpPart b (c • x) = c • G2Num.Eigen.perpPart b x := by
  unfold G2Num.Eigen.perpPart; rw [real_inner_smul_right, smul_sub, smul_smul]

theorem pp_self (b : EuclideanSpace ℝ (Fin 4)) (hb : ‖b‖ = 1) : G2Num.Eigen.perpPart b b = 0 := by
  unfold G2Num.Eigen.perpPart; rw [real_inner_self_eq_norm_sq, hb]; simp

theorem norm_pp_le (b x : EuclideanSpace ℝ (Fin 4)) (hb : ‖b‖ = 1) : ‖G2Num.Eigen.perpPart b x‖ ≤ ‖x‖ := by
  have h := coef_sq b x hb
  have h2 : ‖G2Num.Eigen.perpPart b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ⟪b, x⟫_ℝ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem inner_pp (b x y : EuclideanSpace ℝ (Fin 4)) (hb : ‖b‖ = 1) :
    ⟪x, y⟫_ℝ = ⟪b, x⟫_ℝ * ⟪b, y⟫_ℝ + ⟪G2Num.Eigen.perpPart b x, G2Num.Eigen.perpPart b y⟫_ℝ := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  unfold G2Num.Eigen.perpPart
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [hbb, real_inner_comm b x]
  ring

/-! ### F(0) against the four-state value -/

set_option maxHeartbeats 400000 in
/-- **F(0) ≥ ⟨Pũ, Pṽ⟩ - ⟨Pφ_1, Pũ⟩⟨Pφ_1, Pṽ⟩ - (ε/4)‖Pũ + Pṽ‖² - cross terms**, ε from Σ_j ⟨φ_j, x⟩² ≥ (1 - ε)‖x‖² on H_4 -/
theorem F0_main (hN : 2 ≤ N) (φ : Fin 4 → Lp ℝ 2 (mu3 N)) (hon : Orthonormal ℝ φ) (hφH : ∀ j, φ j ∈ Hinv N)
    (ε : ℝ) (hε : ∀ x, x ∈ H4 N → (1 - ε) * ‖x‖ ^ 2 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2)
    (u v : Lp ℝ 2 (mu3 N)) (hu : u ∈ Hinv N) (hv : v ∈ Hinv N) (X : ℝ)
    (hX : ∀ j : Fin 4, j ≠ 0 → ‖Qw N (φ j)‖ ≤ X) :
    ⟪coordw N u, coordw N v⟫_ℝ - ⟪coordw N (φ 0), coordw N u⟫_ℝ * ⟪coordw N (φ 0), coordw N v⟫_ℝ -
        ε / 4 * ‖coordw N u + coordw N v‖ ^ 2 -
        Real.sqrt 3 * X * (‖coordw N u‖ * ‖Qw N v‖ + ‖Qw N u‖ * ‖coordw N v‖) -
        3 * X ^ 2 * (‖Qw N u‖ * ‖Qw N v‖) ≤
      ⟪φ 1, u⟫_ℝ * ⟪φ 1, v⟫_ℝ + ⟪φ 2, u⟫_ℝ * ⟪φ 2, v⟫_ℝ + ⟪φ 3, u⟫_ℝ * ⟪φ 3, v⟫_ℝ := by
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 1 (by decide))
  -- the quadratic form of the coordinates of the four modes
  have hq : ∀ w : EuclideanSpace ℝ (Fin 4), (1 - ε) * ‖w‖ ^ 2 ≤ ∑ j, ⟪coordw N (φ j), w⟫_ℝ ^ 2 ∧
      ∑ j, ⟪coordw N (φ j), w⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w
    have e : ∀ j, ⟪coordw N (φ j), w⟫_ℝ = ⟪φ j, embw N w⟫_ℝ := fun j => inner_coordw_left _ _
    simp only [e]
    refine ⟨?_, ?_⟩
    · have := hε (embw N w) (embw_mem_H4 w); rwa [norm_embw hN] at this
    · have h := hon.sum_inner_products_le (embw N w) (s := Finset.univ)
      rw [norm_embw hN] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h
  set cu := coordw N u with hcu
  set cv := coordw N v with hcv
  set a : Fin 4 → ℝ := fun j => ⟪coordw N (φ j), cu⟫_ℝ with ha
  set b : Fin 4 → ℝ := fun j => ⟪coordw N (φ j), cv⟫_ℝ with hb
  set A : Fin 4 → ℝ := fun j => ⟪Qw N (φ j), Qw N u⟫_ℝ with hA
  set B : Fin 4 → ℝ := fun j => ⟪Qw N (φ j), Qw N v⟫_ℝ with hB
  have hsplit : ∀ j, ⟪φ j, u⟫_ℝ = a j + A j ∧ ⟪φ j, v⟫_ℝ = b j + B j := fun j =>
    ⟨inner_split hN (φ j) u hu, inner_split hN (φ j) v hv⟩
  -- polarization
  have hqs := (hq (cu + cv)).1
  have hqd := (hq (cu - cv)).2
  simp only [Fin.sum_univ_four, inner_add_right, inner_sub_right] at hqs hqd
  have hs : ‖cu + cv‖ ^ 2 = ‖cu‖ ^ 2 + 2 * ⟪cu, cv⟫_ℝ + ‖cv‖ ^ 2 := norm_add_sq_real cu cv
  have hd : ‖cu - cv‖ ^ 2 = ‖cu‖ ^ 2 - 2 * ⟪cu, cv⟫_ℝ + ‖cv‖ ^ 2 := norm_sub_sq_real cu cv
  have e4 : ∀ x y : ℝ, (x + y) ^ 2 - (x - y) ^ 2 = 4 * (x * y) := fun x y => by ring
  have hmain : ⟪cu, cv⟫_ℝ - ε / 4 * ‖cu + cv‖ ^ 2 ≤ a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
    have := e4 (a 0) (b 0); have := e4 (a 1) (b 1); have := e4 (a 2) (b 2); have := e4 (a 3) (b 3)
    nlinarith
  -- the cross terms
  have hBj : ∀ j : Fin 4, j ≠ 0 → |B j| ≤ X * ‖Qw N v‖ := fun j hj =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hX j hj) (norm_nonneg _))
  have hAj : ∀ j : Fin 4, j ≠ 0 → |A j| ≤ X * ‖Qw N u‖ := fun j hj =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hX j hj) (norm_nonneg _))
  have hsum3 : ∀ w : EuclideanSpace ℝ (Fin 4),
      |⟪coordw N (φ 1), w⟫_ℝ| + |⟪coordw N (φ 2), w⟫_ℝ| + |⟪coordw N (φ 3), w⟫_ℝ| ≤ Real.sqrt 3 * ‖w‖ := by
    intro w
    have h := (hq w).2
    simp only [Fin.sum_univ_four] at h
    set x1 := ⟪coordw N (φ 1), w⟫_ℝ
    set x2 := ⟪coordw N (φ 2), w⟫_ℝ
    set x3 := ⟪coordw N (φ 3), w⟫_ℝ
    have h0 := sq_nonneg ⟪coordw N (φ 0), w⟫_ℝ
    have hsq : (|x1| + |x2| + |x3|) ^ 2 ≤ (Real.sqrt 3 * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_abs x1, sq_abs x2, sq_abs x3, sq_nonneg (|x1| - |x2|), sq_nonneg (|x2| - |x3|),
        sq_nonneg (|x1| - |x3|)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hcr1 : -(Real.sqrt 3 * X * (‖cu‖ * ‖Qw N v‖)) ≤ a 1 * B 1 + a 2 * B 2 + a 3 * B 3 := by
    have h := hsum3 cu
    have t : ∀ j : Fin 4, j ≠ 0 → -(|a j| * (X * ‖Qw N v‖)) ≤ a j * B j := fun j hj => by
      have := abs_mul (a j) (B j)
      have := mul_le_mul_of_nonneg_left (hBj j hj) (abs_nonneg (a j))
      have := neg_abs_le (a j * B j)
      linarith
    have := t 1 (by decide); have := t 2 (by decide); have := t 3 (by decide)
    have hp := mul_le_mul_of_nonneg_right h (mul_nonneg hX0 (norm_nonneg (Qw N v)))
    nlinarith
  have hcr2 : -(Real.sqrt 3 * X * (‖Qw N u‖ * ‖cv‖)) ≤ A 1 * b 1 + A 2 * b 2 + A 3 * b 3 := by
    have h := hsum3 cv
    have t : ∀ j : Fin 4, j ≠ 0 → -(|b j| * (X * ‖Qw N u‖)) ≤ A j * b j := fun j hj => by
      have := abs_mul (A j) (b j)
      have := mul_le_mul_of_nonneg_left (hAj j hj) (abs_nonneg (b j))
      have := neg_abs_le (A j * b j)
      linarith
    have := t 1 (by decide); have := t 2 (by decide); have := t 3 (by decide)
    have hp := mul_le_mul_of_nonneg_right h (mul_nonneg hX0 (norm_nonneg (Qw N u)))
    nlinarith
  have hqq : -(3 * X ^ 2 * (‖Qw N u‖ * ‖Qw N v‖)) ≤ A 1 * B 1 + A 2 * B 2 + A 3 * B 3 := by
    have t : ∀ j : Fin 4, j ≠ 0 → -(X ^ 2 * (‖Qw N u‖ * ‖Qw N v‖)) ≤ A j * B j := fun j hj => by
      have := abs_mul (A j) (B j)
      have := mul_le_mul (hAj j hj) (hBj j hj) (abs_nonneg _) (mul_nonneg hX0 (norm_nonneg _))
      have := neg_abs_le (A j * B j)
      nlinarith
    have := t 1 (by decide); have := t 2 (by decide); have := t 3 (by decide)
    linarith
  rw [(hsplit 1).1, (hsplit 1).2, (hsplit 2).1, (hsplit 2).2, (hsplit 3).1, (hsplit 3).2]
  have e : (a 1 + A 1) * (b 1 + B 1) + (a 2 + A 2) * (b 2 + B 2) + (a 3 + A 3) * (b 3 + B 3) =
      (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) + (a 1 * B 1 + a 2 * B 2 + a 3 * B 3) +
        (A 1 * b 1 + A 2 * b 2 + A 3 * b 3) + (A 1 * B 1 + A 2 * B 2 + A 3 * B 3) := by ring
  rw [e]
  have : a 0 * b 0 = ⟪coordw N (φ 0), cu⟫_ℝ * ⟪coordw N (φ 0), cv⟫_ℝ := rfl
  linarith

/-! ### The vector comparisons with the model vectors -/

/-- the deep horizontal model: ‖p(ρ D g + (r - c) g - σ cvec ρ D ψ ψ)‖ ≤ (|r - c| + |ρ|)‖g - σψ‖ -/
theorem pp_hor (ψ0 g : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ0‖ = 1) (τ : Fin 3) (r c ρ σ : ℝ) :
    ‖G2Num.Eigen.perpPart ψ0 ((r - c) • g + ρ • Drow τ g - σ • cvec ρ (Drow τ) ψ0 ψ0)‖ ≤
      (|r - c| + |ρ|) * ‖g - σ • ψ0‖ := by
  have hbb : ⟪ψ0, ψ0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ]; norm_num
  have e : (r - c) • g + ρ • Drow τ g - σ • cvec ρ (Drow τ) ψ0 ψ0 =
      ((r - c) • (g - σ • ψ0) + ρ • Drow τ (g - σ • ψ0)) +
        (σ * (r - c) + σ * ρ * ⟪ψ0, Drow τ ψ0⟫_ℝ) • ψ0 := by
    rw [cvec, hbb, Drow_sub, Drow_smul]
    simp only [div_one]
    module
  rw [e, pp_add, pp_smul, pp_self ψ0 hψ, smul_zero, add_zero]
  refine (norm_pp_le _ _ hψ).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := norm_Drow_le τ (g - σ • ψ0)
  nlinarith [abs_nonneg ρ, abs_nonneg (r - c), norm_nonneg (g - σ • ψ0)]

/-- ‖p M w‖ ≤ max_{k ≠ 1} |μ_k| ‖w‖ for a symmetric M with eigenbasis ψ -/
theorem pp_M_le (M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hM : M.IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ) (μ : Fin 4 → ℝ) (heig : ∀ k, M (ψ k) = μ k • ψ k)
    (μ' : ℝ) (hμ' : ∀ k : Fin 4, k ≠ 0 → |μ k| ≤ μ') (w : EuclideanSpace ℝ (Fin 4)) :
    ‖G2Num.Eigen.perpPart (ψ 0) (M w)‖ ≤ μ' * ‖w‖ := by
  have hμ0 : 0 ≤ μ' := (abs_nonneg _).trans (hμ' 1 (by decide))
  have hw := ortho_expand ψ hon w
  have hn : ∀ c : Fin 4 → ℝ, ‖∑ k, c k • ψ k‖ ^ 2 = ∑ k, c k ^ 2 := fun c => by
    rw [← real_inner_self_eq_norm_sq, hon.inner_sum c c Finset.univ]; simp only [conj_trivial, sq]
  have hMw : M w = ∑ k, (μ k * ⟪ψ k, w⟫_ℝ) • ψ k := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, heig, smul_smul, mul_comm]
  have h1 : ‖M w‖ ^ 2 = ∑ k, (μ k * ⟪ψ k, w⟫_ℝ) ^ 2 := by rw [hMw, hn]
  have h2 : ‖w‖ ^ 2 = ∑ k, ⟪ψ k, w⟫_ℝ ^ 2 := by
    conv_lhs => rw [hw]
    rw [hn]
  have h3 : ⟪ψ 0, M w⟫_ℝ = μ 0 * ⟪ψ 0, w⟫_ℝ := by rw [← hM (ψ 0) w, heig, real_inner_smul_left]
  have h4 := coef_sq (ψ 0) (M w) (hon.1 0)
  rw [Fin.sum_univ_four] at h1 h2
  have hk : ∀ k : Fin 4, k ≠ 0 → (μ k * ⟪ψ k, w⟫_ℝ) ^ 2 ≤ μ' ^ 2 * ⟪ψ k, w⟫_ℝ ^ 2 := fun k hk => by
    rw [mul_pow]
    have : μ k ^ 2 ≤ μ' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ' k hk) 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have := hk 1 (by decide); have := hk 2 (by decide); have := hk 3 (by decide)
  have h0 := sq_nonneg ⟪ψ 0, w⟫_ℝ
  have hsq : ‖G2Num.Eigen.perpPart (ψ 0) (M w)‖ ^ 2 ≤ (μ' * ‖w‖) ^ 2 := by
    rw [mul_pow, h3] at *
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **the vertical model**: p of λ⁻¹(M_X g + X_Q - c(M g + T_Q)) - σ uaE against ‖g - σψ_1‖ and the couplings -/
theorem pp_ver (MX M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hM : M.IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ) (μ : Fin 4 → ℝ) (heig : ∀ k, M (ψ k) = μ k • ψ k)
    (g XQ TQ : EuclideanSpace ℝ (Fin 4)) (c lam σ KX μ' : ℝ) (hKX : ∀ v, ‖MX v‖ ≤ KX * ‖v‖)
    (hμ' : ∀ k : Fin 4, k ≠ 0 → |μ k| ≤ μ') (hσ : σ = 1 ∨ σ = -1) :
    ‖G2Num.Eigen.perpPart (ψ 0) (lam⁻¹ • (MX g + XQ - c • (M g + TQ)) -
        σ • ((1 / μ 0) • (MX (ψ 0) - (⟪ψ 0, MX (ψ 0)⟫_ℝ / μ 0) • M (ψ 0))))‖ ≤
      |lam⁻¹| * (KX * ‖g - σ • ψ 0‖) + |lam⁻¹ - (μ 0)⁻¹| * KX + |lam⁻¹| * ‖XQ‖ +
        |c| * |lam⁻¹| * (μ' * ‖g - σ • ψ 0‖) + |c| * |lam⁻¹| * ‖TQ‖ := by
  have hψ0 : ‖ψ 0‖ = 1 := hon.1 0
  have hpM : G2Num.Eigen.perpPart (ψ 0) (M (ψ 0)) = 0 := by rw [heig, pp_smul, pp_self _ hψ0, smul_zero]
  have key : G2Num.Eigen.perpPart (ψ 0) (lam⁻¹ • (MX g + XQ - c • (M g + TQ)) -
        σ • ((1 / μ 0) • (MX (ψ 0) - (⟪ψ 0, MX (ψ 0)⟫_ℝ / μ 0) • M (ψ 0)))) =
      lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) (MX (g - σ • ψ 0)) +
        (σ * (lam⁻¹ - (μ 0)⁻¹)) • G2Num.Eigen.perpPart (ψ 0) (MX (ψ 0)) +
        lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) XQ - (c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) (M (g - σ • ψ 0)) -
        (c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) TQ := by
    simp only [pp_sub, pp_add, pp_smul, map_sub, map_smul]
    rw [hpM]
    simp only [smul_zero, sub_zero, one_div]
    module
  rw [key]
  have hp : ∀ x, ‖G2Num.Eigen.perpPart (ψ 0) x‖ ≤ ‖x‖ := fun x => norm_pp_le _ _ hψ0
  have t1 : ‖lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) (MX (g - σ • ψ 0))‖ ≤ |lam⁻¹| * (KX * ‖g - σ • ψ 0‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hp _).trans (hKX _)) (abs_nonneg _)
  have t2 : ‖(σ * (lam⁻¹ - (μ 0)⁻¹)) • G2Num.Eigen.perpPart (ψ 0) (MX (ψ 0))‖ ≤ |σ| * (|lam⁻¹ - (μ 0)⁻¹| * KX) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hp _).trans ?_) (abs_nonneg _)) (abs_nonneg _)
    have := hKX (ψ 0); rwa [hψ0, mul_one] at this
  have t3 : ‖lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) XQ‖ ≤ |lam⁻¹| * ‖XQ‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)
  have t4 : ‖(c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) (M (g - σ • ψ 0))‖ ≤ |c| * |lam⁻¹| * (μ' * ‖g - σ • ψ 0‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (pp_M_le M hM ψ hon μ heig μ' hμ' _) (by positivity)
  have t5 : ‖(c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) TQ‖ ≤ |c| * |lam⁻¹| * ‖TQ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hp _) (by positivity)
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [hσa, one_mul] at t2
  have n1 := norm_sub_le (lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) (MX (g - σ • ψ 0)) +
    (σ * (lam⁻¹ - (μ 0)⁻¹)) • G2Num.Eigen.perpPart (ψ 0) (MX (ψ 0)) + lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) XQ -
    (c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) (M (g - σ • ψ 0))) ((c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) TQ)
  have n2 := norm_sub_le (lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) (MX (g - σ • ψ 0)) +
    (σ * (lam⁻¹ - (μ 0)⁻¹)) • G2Num.Eigen.perpPart (ψ 0) (MX (ψ 0)) + lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) XQ)
    ((c * lam⁻¹) • G2Num.Eigen.perpPart (ψ 0) (M (g - σ • ψ 0)))
  have n3 := norm_add_le (lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) (MX (g - σ • ψ 0)) +
    (σ * (lam⁻¹ - (μ 0)⁻¹)) • G2Num.Eigen.perpPart (ψ 0) (MX (ψ 0))) (lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) XQ)
  have n4 := norm_add_le (lam⁻¹ • G2Num.Eigen.perpPart (ψ 0) (MX (g - σ • ψ 0)))
    ((σ * (lam⁻¹ - (μ 0)⁻¹)) • G2Num.Eigen.perpPart (ψ 0) (MX (ψ 0)))
  linarith

theorem vec_end (A B Am : EuclideanSpace ℝ (Fin 4)) (θ κ κm σ β : ℝ) (hAm : Am = A - κm • B) :
    θ • (A - κ • B) - σ • ((1 / β) • Am) = (θ - σ * β⁻¹) • Am + (θ * (κm - κ)) • B := by
  have e1 : A - κ • B = Am + (κm - κ) • B := by rw [hAm, sub_smul]; abel
  rw [e1, smul_add, one_div, smul_smul, smul_smul, sub_smul]
  abel

/-- **the end model**: with Pũ = θ(A - κB), A = ρD b̄, B = b̄, the end vector b̄, ⟨φ_1, ũ⟩ = 0 and u = ⟨φ_1, b⟩ -/
theorem pp_end (ψ0 A B cφ : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ0‖ = 1) (θ κ σ η ζ t R X1Qb X1Q : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hB : ‖B‖ ≤ 2) (hβ : 1 / 2 ≤ ⟪ψ0, B⟫_ℝ) (hA : ‖A‖ ≤ R) (ht : ‖cφ - σ • ψ0‖ ≤ t)
    (ht1 : t ≤ 1 / 100) (hθ : θ⁻¹ = ⟪cφ, B⟫_ℝ + η) (hη : |η| ≤ X1Qb) (hX1Qb : X1Qb ≤ 1 / 100)
    (horth : θ * ⟪cφ, A - κ • B⟫_ℝ = ζ) (hζ : |ζ| ≤ X1Q) :
    ‖G2Num.Eigen.perpPart ψ0 (θ • (A - κ • B) -
        σ • ((1 / ⟪ψ0, B⟫_ℝ) • (A - (⟪ψ0, A⟫_ℝ / ⟪ψ0, B⟫_ℝ) • B)))‖ ≤ 100 * (t + X1Qb) * R + 5 * X1Q := by
  set β := ⟪ψ0, B⟫_ℝ with hβd
  have hβ0 : 0 < β := by linarith
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hA
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hX1Q0 : 0 ≤ X1Q := (abs_nonneg _).trans hζ
  set κm := ⟪ψ0, A⟫_ℝ / β with hκm
  set Am := A - κm • B with hAm
  have hψAm : ⟪ψ0, Am⟫_ℝ = 0 := by
    rw [hAm, inner_sub_right, real_inner_smul_right, ← hβd, hκm, div_mul_cancel₀ _ hβ0.ne', sub_self]
  have hκm_le : |κm| ≤ 2 * R := by
    rw [hκm, abs_div, abs_of_pos hβ0, div_le_iff₀ hβ0]
    have : |⟪ψ0, A⟫_ℝ| ≤ R := (abs_real_inner_le_norm ψ0 A).trans (by rw [hψ, one_mul]; exact hA)
    nlinarith
  have hAm_le : ‖Am‖ ≤ 5 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul hκm_le hB (norm_nonneg _) (by linarith), norm_nonneg B]
  -- ⟨φ_1, B⟩ and θ
  have hγ : |⟪cφ, B⟫_ℝ - σ * β| ≤ 2 * t := by
    have e : ⟪cφ, B⟫_ℝ - σ * β = ⟪cφ - σ • ψ0, B⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]
    rw [e]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (cφ - σ • ψ0), norm_nonneg B])
  have hγl : 48 / 100 ≤ |⟪cφ, B⟫_ℝ| := by
    have h1 : |σ * β| = β := by rw [abs_mul, hσa, one_mul, abs_of_pos hβ0]
    have h2 := abs_sub_abs_le_abs_sub (σ * β) ⟪cφ, B⟫_ℝ
    rw [abs_sub_comm (σ * β)] at h2
    linarith
  have hθinv : 47 / 100 ≤ |θ⁻¹| := by
    rw [hθ]
    have := abs_sub_abs_le_abs_sub ⟪cφ, B⟫_ℝ (-η)
    rw [sub_neg_eq_add] at this
    rw [abs_neg] at this
    linarith
  have hθ0 : θ ≠ 0 := by
    intro h; rw [h, inv_zero, abs_zero] at hθinv; norm_num at hθinv
  have hθa : |θ| ≤ 22 / 10 := by
    have h := hθinv
    rw [abs_inv] at h
    have hpos : 0 < |θ| := abs_pos.mpr hθ0
    rw [le_inv_comm₀ (by norm_num) hpos] at h
    norm_num at h
    linarith
  -- θ - σ/β
  have hdθ : |θ - σ * β⁻¹| ≤ 22 / 10 * 2 * (2 * t + X1Qb) := by
    have e : θ - σ * β⁻¹ = θ * (σ * β⁻¹) * (σ * β - θ⁻¹) := by
      have h1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ0
      have h2 : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ0.ne'
      calc θ - σ * β⁻¹ = (σ * σ) * θ * (β⁻¹ * β) - σ * β⁻¹ * (θ * θ⁻¹) := by rw [hσ2, h1, h2]; ring
        _ = θ * (σ * β⁻¹) * (σ * β - θ⁻¹) := by ring
    rw [e, abs_mul, abs_mul, abs_mul, hσa, one_mul, abs_inv, abs_of_pos hβ0]
    have h1 : |σ * β - θ⁻¹| ≤ 2 * t + X1Qb := by
      rw [hθ, show σ * β - (⟪cφ, B⟫_ℝ + η) = (σ * β - ⟪cφ, B⟫_ℝ) - η by ring]
      exact (abs_sub _ _).trans (by rw [abs_sub_comm]; linarith)
    have h2 : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
    have h3 : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ0.le
    exact mul_le_mul (mul_le_mul hθa h2 h3 (by norm_num)) h1 (abs_nonneg _) (by norm_num)
  -- κ - κm
  have hdκ : |θ| * |κm - κ| ≤ (X1Q + 5 * R * t * (22 / 10)) / (48 / 100) := by
    have e : θ * ⟪cφ, A - κ • B⟫_ℝ = θ * ⟪cφ - σ • ψ0, Am⟫_ℝ + θ * (κm - κ) * ⟪cφ, B⟫_ℝ := by
      have : A - κ • B = Am + (κm - κ) • B := by rw [hAm, sub_smul]; abel
      rw [this, inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hψAm]; ring
    rw [e] at horth
    have h1 : |θ * ⟪cφ - σ • ψ0, Am⟫_ℝ| ≤ 22 / 10 * (t * (5 * R)) := by
      rw [abs_mul]
      exact mul_le_mul hθa ((abs_real_inner_le_norm _ _).trans (mul_le_mul ht hAm_le (norm_nonneg _) ht0))
        (abs_nonneg _) (by norm_num)
    have h2 : |θ * (κm - κ) * ⟪cφ, B⟫_ℝ| ≤ X1Q + 22 / 10 * (t * (5 * R)) := by
      have : θ * (κm - κ) * ⟪cφ, B⟫_ℝ = ζ - θ * ⟪cφ - σ • ψ0, Am⟫_ℝ := by linarith
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_mul] at h2
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hγl (mul_nonneg (abs_nonneg θ) (abs_nonneg (κm - κ)))
    nlinarith
  -- the vector
  rw [vec_end A B Am θ κ κm σ β hAm]
  refine (norm_pp_le _ _ hψ).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hX1Qb0 : 0 ≤ X1Qb := (abs_nonneg _).trans hη
  have h1 := mul_le_mul hdθ hAm_le (norm_nonneg _) (mul_nonneg (by norm_num) (by linarith))
  have h2 := mul_le_mul hdκ hB (norm_nonneg _) (div_nonneg (by nlinarith) (by norm_num))
  nlinarith

/-- ‖T_{X,4} v‖ ≤ (‖T_{X,4} e_0‖ + κ_0^{1/2} e^{2J} κ_1^{1/2}) ‖v‖: the level-1 part goes through K^{1/2} = κ_1^{1/2} -/
theorem MXw_norm_split (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (A : ℝ) (hA : ‖MXw N J (v4 1 0 0 0)‖ ≤ A) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖MXw N J v‖ ≤ (A + Real.sqrt (kap0 N J) * Real.exp (2 * J) * Real.sqrt (kap1 N J)) * ‖v‖ := by
  set w := v4 0 (v 1) (v 2) (v 3) with hw
  have hv : v = v 0 • v4 1 0 0 0 + w := by
    rw [hw, v4_smul, v4_add]; conv_lhs => rw [v4_eta v]
    congr 1 <;> ring
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hv0 : |v 0| ≤ ‖v‖ := abs_comp_le v 0
  have hwv : ‖w‖ ≤ ‖v‖ := by rw [hw]; exact v4_rest_le v
  have hMw : ‖MXw N J w‖ ≤ Real.sqrt (kap0 N J) * Real.exp (2 * J) * Real.sqrt (kap1 N J) * ‖w‖ := by
    have hw0 : ⟪eL N 0, embw N w⟫_ℝ = 0 := by
      rw [← coordw_apply, coordw_embw hN, hw]; rfl
    have hK := Khalf_level1 hN hJ (embw N w) (embw_mem_H4 w) hw0
    have e : MXw N J w = coordw N (TX N J (embw N w)) := by
      conv_lhs => rw [← coordw_embw hN w]
      rw [MXw_coordw, Pw_of_mem_H4 hN _ (embw_mem_H4 w)]
    rw [e, norm_coordw hN]
    refine (norm_Pw_le hN _).trans ?_
    show ‖Khalf N J (XVop N J (Khalf N J (embw N w)))‖ ≤ _
    rw [hK, map_smul]
    have hXm : XVop N J (embw N w) ∈ Hinv N := mopIns_mem J (XC N) (fun A x => XC_rot A x) _ (embw_mem hN w)
    have hv' : ‖vJ N J * XC N‖ ≤ Real.exp (2 * J) := by
      have h0 := norm_vJXc hN hJ.le 0
      rwa [zero_smul, sub_zero, abs_zero, add_zero, mul_one] at h0
    have hX : ‖XVop N J (embw N w)‖ ≤ Real.exp (2 * J) * ‖w‖ := by
      show ‖mop (mu3 N) (vJ N J * XC N) (embw N w)‖ ≤ _
      rw [← norm_embw hN w]
      exact (norm_mop_apply_le _ _).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))
    refine (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ ((Hinv N).smul_mem _ hXm)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg (kap1 N J))
    have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (kap0 N J))
    nlinarith [Real.sqrt_nonneg (kap0 N J), Real.sqrt_nonneg (kap1 N J), norm_nonneg w]
  conv_lhs => rw [hv, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := mul_le_mul hv0 hA (norm_nonneg _) (norm_nonneg _)
  have hc0 : 0 ≤ Real.sqrt (kap0 N J) * Real.exp (2 * J) * Real.sqrt (kap1 N J) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hwv hc0
  nlinarith

end G2S1W
