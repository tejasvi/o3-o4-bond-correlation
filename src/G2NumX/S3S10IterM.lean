/-
G2Num.S3S10Iter (S10a, stage 10 part 2; core 5c, model 4): IterFacts (stages 8 and 10).
For i ≤ II + 1 the truncation bound (S3S8Bound.trel_bound) gives ‖M_i T^i b - x_i‖ ≤ trel u_i ≤ trel ‖x_i‖ ≤ dy ‖x_i‖ (dy ≥ trel
since κ0 ≤ 1 ≤ 1 + yv0). For i ≥ II + 2: with φ = ±φ_1 the top eigenvector of T on H, b = β φ + w (w ⊥ φ), T^k w ⊥ φ and
‖T^k w‖ ≤ λ_2^k ‖w‖ (ModesA/ModesB); μ = M λ_1^{I+1}/λ_1^i aligns the φ-parts of μ T^i b and X = M T^{I+1} b, so
‖μ T^i b - X‖ ≤ ‖X‖ (r^i + r^{I+1}) ‖w‖/β with r = λ_2/λ_1 ≤ r21; ‖w‖/β = ‖eT(φ, b)‖ ≤ eps0 + dy by the class (0,0) data at φ
and φS and the normalized deviation of X_0 from x_0 (UNIF_NOTES 9.15: ⟨φ, x⟩ ≥ κ0 u, ‖y‖ ≤ yv0, ‖Y - y‖ ≤ trel(1 + yv0)/(κ0 - trel));
the core's ed = 2(1 + e)(r^{I+1} + r^{I+2}) e/dene ≥ 2 (r^{I+1} + r^{I+2}) e covers (1 + trel)(r^i + r^{I+1}) e.
-/
import G2NumX.S3S10SignM
import G2S4a.ModesB
import G2S4a.MinMax

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### eT -/

theorem s3_eT_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) {c : ℝ} (hc : c ≠ 0) :
    eT φ (c • x) = eT φ x := by
  unfold eT
  rw [real_inner_smul_right]
  have e : c • x - (c * ⟪φ, x⟫_ℝ) • φ = c • (x - ⟪φ, x⟫_ℝ • φ) := by rw [smul_sub, smul_smul]
  rw [e, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

theorem s3_eT_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) (hφ : ‖φ‖ = 1) :
    ⟪φ, eT φ x⟫_ℝ = 0 := by
  unfold eT
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ]
  ring

theorem s3_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) (h : ⟪φ, x⟫_ℝ ≠ 0) :
    x = ⟪φ, x⟫_ℝ • (φ + eT φ x) := by
  rw [eT_eq φ x h]
  have e : φ + ((⟪φ, x⟫_ℝ)⁻¹ • x - φ) = (⟪φ, x⟫_ℝ)⁻¹ • x := by abel
  rw [e, smul_smul, mul_inv_cancel₀ h, one_smul]

/-! ### unit vectors -/

theorem s3_unit_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : ⟪a, b⟫_ℝ = 1 - ‖a - b‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, ha, hb]; ring

/-- two unit vectors within √2 θ of a third, θ < 1/2, have ⟨a, b⟩ ≥ 0 -/
theorem s3_orient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b v : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) {θ : ℝ} (hθ : θ < 1 / 2) (hθ0 : 0 ≤ θ) (hva : ‖v - a‖ ≤ Real.sqrt 2 * θ)
    (hvb : ‖v - b‖ ≤ Real.sqrt 2 * θ) : 0 ≤ ⟪a, b⟫_ℝ := by
  rw [s3_unit_inner ha hb]
  have h1 : ‖a - b‖ ≤ 2 * (Real.sqrt 2 * θ) := by
    calc ‖a - b‖ = ‖(v - b) - (v - a)‖ := by congr 1; abel
      _ ≤ ‖v - b‖ + ‖v - a‖ := norm_sub_le _ _
      _ ≤ 2 * (Real.sqrt 2 * θ) := by linarith
  have h3 := mul_self_le_mul_self (norm_nonneg _) h1
  have e : 2 * (Real.sqrt 2 * θ) * (2 * (Real.sqrt 2 * θ)) = 8 * θ ^ 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination (4 * θ ^ 2) * this
  rw [e] at h3
  have h4 : θ ^ 2 < 1 / 4 := by nlinarith
  nlinarith

/-- **κ0** (UNIF_NOTES 9.15): x = u(φS + e) with e ⊥ φS, ‖e‖ ≤ ε, and φT within the sine s of φS give
⟨φT, x⟩ ≥ (1 - s(1 + ε)) u and ‖x‖ ≤ (1 + ε) u -/
theorem s3_kappa {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φT φS x : E} {s ε : ℝ}
    (hT : ‖φT‖ = 1) (hS : ‖φS‖ = 1) (hc : 0 ≤ ⟪φT, φS⟫_ℝ) (hs : ‖φS - ⟪φT, φS⟫_ℝ • φT‖ ≤ s)
    (hu : 0 < ⟪φS, x⟫_ℝ) (he : ‖eT φS x‖ ≤ ε) :
    (1 - s * (1 + ε)) * ⟪φS, x⟫_ℝ ≤ ⟪φT, x⟫_ℝ ∧ ‖x‖ ≤ (1 + ε) * ⟪φS, x⟫_ℝ := by
  have hx : x = ⟪φS, x⟫_ℝ • (φS + eT φS x) := s3_decomp φS x hu.ne'
  have hSe : ⟪φS, eT φS x⟫_ℝ = 0 := s3_eT_orth φS x hS
  have hs0 : 0 ≤ s := le_trans (norm_nonneg _) hs
  have hsq1 : ‖φS - ⟪φT, φS⟫_ℝ • φT‖ ^ 2 = 1 - ⟪φT, φS⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hS, hT, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      real_inner_comm φT φS]
    ring
  have hsq2 : ‖φT - ⟪φT, φS⟫_ℝ • φS‖ ^ 2 = 1 - ⟪φT, φS⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hT, hS, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  have hss : ‖φS - ⟪φT, φS⟫_ℝ • φT‖ * ‖φS - ⟪φT, φS⟫_ℝ • φT‖ ≤ s * s := mul_self_le_mul_self (norm_nonneg _) hs
  have hsT : ‖φT - ⟪φT, φS⟫_ℝ • φS‖ ≤ s := by
    have h2 : ‖φT - ⟪φT, φS⟫_ℝ • φS‖ ^ 2 ≤ s ^ 2 := by rw [hsq2, ← hsq1]; nlinarith [hss]
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hs0] at this
  have hc1 : 1 - s ≤ ⟪φT, φS⟫_ℝ := by
    rcases le_or_gt s 1 with h1 | h1
    · have h2 : (1 - s) ^ 2 ≤ ⟪φT, φS⟫_ℝ ^ 2 := by
        have e : ⟪φT, φS⟫_ℝ ^ 2 = 1 - ‖φS - ⟪φT, φS⟫_ℝ • φT‖ ^ 2 := by rw [hsq1]; ring
        rw [e]; nlinarith [hss, mul_nonneg hs0 (sub_nonneg.mpr h1)]
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq hc] at this
    · linarith
  have hTe : |⟪φT, eT φS x⟫_ℝ| ≤ s * ε := by
    have e1 : ⟪φT, eT φS x⟫_ℝ = ⟪φT - ⟪φT, φS⟫_ℝ • φS, eT φS x⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, hSe, mul_zero, sub_zero]
    rw [e1]
    exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul hsT he (norm_nonneg _) hs0)
  have hTx : ⟪φT, x⟫_ℝ = ⟪φS, x⟫_ℝ * (⟪φT, φS⟫_ℝ + ⟪φT, eT φS x⟫_ℝ) := by
    conv_lhs => rw [hx]
    rw [real_inner_smul_right, inner_add_right]
  constructor
  · rw [hTx]
    have h3 : 1 - s * (1 + ε) ≤ ⟪φT, φS⟫_ℝ + ⟪φT, eT φS x⟫_ℝ := by linarith [(abs_le.mp hTe).1]
    calc (1 - s * (1 + ε)) * ⟪φS, x⟫_ℝ = ⟪φS, x⟫_ℝ * (1 - s * (1 + ε)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hu.le
  · conv_lhs => rw [hx]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
    calc ⟪φS, x⟫_ℝ * ‖φS + eT φS x‖ ≤ ⟪φS, x⟫_ℝ * (1 + ε) :=
          mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (by rw [hS]; linarith)) hu.le
      _ = (1 + ε) * ⟪φS, x⟫_ℝ := by ring

/-- **the normalized deviation** (UNIF_NOTES 9.15): ‖X - x‖ ≤ T u, ⟨φ, x⟩ ≥ κ u and ‖x‖ ≤ Y ⟨φ, x⟩ give
⟨φ, X⟩ ≥ (κ - T) u and ‖eT(φ, X) - eT(φ, x)‖ ≤ T (1 + Y)/(κ - T) -/
theorem s3_norm_dev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ X x : E} {u T κ Y : ℝ}
    (hφ : ‖φ‖ = 1) (hu : 0 < u) (hT : 0 ≤ T) (hTk : T < κ) (hk : κ * u ≤ ⟪φ, x⟫_ℝ) (hX : ‖X - x‖ ≤ T * u)
    (hY : ‖x‖ ≤ Y * ⟪φ, x⟫_ℝ) :
    (κ - T) * u ≤ ⟪φ, X⟫_ℝ ∧ ‖eT φ X - eT φ x‖ ≤ T * (1 + Y) / (κ - T) := by
  have hκ : 0 < κ := lt_of_le_of_lt hT hTk
  have hb : 0 < ⟪φ, x⟫_ℝ := lt_of_lt_of_le (mul_pos hκ hu) hk
  have hD : |⟪φ, X - x⟫_ℝ| ≤ ‖X - x‖ := by
    have := abs_real_inner_le_norm φ (X - x); rwa [hφ, one_mul] at this
  have ha : (κ - T) * u ≤ ⟪φ, X⟫_ℝ := by
    have e : ⟪φ, X⟫_ℝ = ⟪φ, x⟫_ℝ + ⟪φ, X - x⟫_ℝ := by rw [inner_sub_right]; ring
    rw [e]; linarith [(abs_le.mp hD).1]
  refine ⟨ha, ?_⟩
  have hκT : 0 < κ - T := by linarith
  have ha0 : 0 < ⟪φ, X⟫_ℝ := lt_of_lt_of_le (mul_pos hκT hu) ha
  have hY0 : 0 ≤ Y := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hb
    linarith [norm_nonneg x]
  have hXne := ha0.ne'
  have hxne := hb.ne'
  rw [eT_eq φ X hXne, eT_eq φ x hxne]
  have hs : (⟪φ, x⟫_ℝ)⁻¹ = (⟪φ, X⟫_ℝ)⁻¹ + (⟪φ, X⟫_ℝ - ⟪φ, x⟫_ℝ) / (⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ) := by
    field_simp; ring
  have e2 : (⟪φ, X⟫_ℝ)⁻¹ • X - φ - ((⟪φ, x⟫_ℝ)⁻¹ • x - φ) =
      (⟪φ, X⟫_ℝ)⁻¹ • (X - x) - ((⟪φ, X - x⟫_ℝ) / (⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ)) • x := by
    rw [inner_sub_right, hs, add_smul, smul_sub]; abel
  rw [e2]
  have hab : 0 < ⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ := mul_pos ha0 hb
  have h1Y : 0 ≤ 1 + Y := by linarith
  calc ‖(⟪φ, X⟫_ℝ)⁻¹ • (X - x) - ((⟪φ, X - x⟫_ℝ) / (⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ)) • x‖
      ≤ ‖(⟪φ, X⟫_ℝ)⁻¹ • (X - x)‖ + ‖((⟪φ, X - x⟫_ℝ) / (⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ)) • x‖ := norm_sub_le _ _
    _ = ‖X - x‖ / ⟪φ, X⟫_ℝ + |⟪φ, X - x⟫_ℝ| / (⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ) * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ha0, abs_div,
          abs_of_pos hab]
        ring
    _ ≤ ‖X - x‖ / ⟪φ, X⟫_ℝ + ‖X - x‖ / (⟪φ, X⟫_ℝ * ⟪φ, x⟫_ℝ) * (Y * ⟪φ, x⟫_ℝ) :=
        add_le_add le_rfl (mul_le_mul (div_le_div_of_nonneg_right hD hab.le) hY (norm_nonneg _)
          (div_nonneg (norm_nonneg _) hab.le))
    _ = ‖X - x‖ * (1 + Y) / ⟪φ, X⟫_ℝ := by field_simp
    _ ≤ T * u * (1 + Y) / ⟪φ, X⟫_ℝ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX h1Y) ha0.le
    _ ≤ T * u * (1 + Y) / ((κ - T) * u) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hT hu.le) h1Y) (mul_pos hκT hu) ha
    _ = T * (1 + Y) / (κ - T) := by rw [mul_right_comm T u (1 + Y), mul_div_mul_right _ _ hu.ne']

/-! ### the deep iterates -/

/-- **the deep bound**: for the top eigenvector φ = σ φ_1 of T on H with ⟨φ, b⟩ > 0 and any n, i, a positive multiple of
T^i b lies within ((1 + T_) R e + T_) ‖x‖ of x, once M T^n b lies within T_ ‖x‖ of x, ‖eT(φ, Mb b)‖ ≤ e and
(λ_2/λ_1)^i + (λ_2/λ_1)^n ≤ R -/
theorem s3_deep {J : ℝ} (hJ : 0 < J) {σ : ℝ} (hσ : σ * σ = 1) {M Mb T_ e R : ℝ} (hM : 0 < M) (hMb : 0 < Mb)
    {x : Lp ℝ 2 (mu3 4)} {n i : ℕ} (hX : ‖M • (Top 4 J ^ n) (bvec 4 J) - x‖ ≤ T_ * ‖x‖)
    (hβ : 0 < ⟪σ • phi 4 J 1, bvec 4 J⟫_ℝ) (he : ‖eT (σ • phi 4 J 1) (Mb • bvec 4 J)‖ ≤ e)
    (hR : (lam 4 J 2 / lam 4 J 1) ^ i + (lam 4 J 2 / lam 4 J 1) ^ n ≤ R) :
    ∃ μ : ℝ, 0 < μ ∧ ‖μ • (Top 4 J ^ i) (bvec 4 J) - x‖ ≤ ((1 + T_) * R * e + T_) * ‖x‖ := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hg := S0op_good hN hJ
  have hphi : phi 4 J 1 = dPhi (S0op 4 J) 0 := rfl
  have hl1e : lam 4 J 1 = dLam (S0op 4 J) 0 := rfl
  have hl2e : lam 4 J 2 = dLam (S0op 4 J) 1 := rfl
  rw [hphi] at hβ he
  rw [hl1e, hl2e] at hR
  have hl1 : 0 < dLam (S0op 4 J) 0 := lam1_pos hN hJ
  have hl2 : 0 ≤ dLam (S0op 4 J) 1 := dLam_nonneg _ hg 1
  have hd1 : ‖dPhi (S0op 4 J) 0‖ = 1 := dPhi_unit_of_pos _ hg 0 hl1
  have hσa : |σ| = 1 := by
    have h := abs_mul_abs_self σ
    rw [hσ] at h
    have h2 : (|σ| - 1) * (|σ| + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith [abs_nonneg σ]
  have hφ1 : ‖σ • dPhi (S0op 4 J) 0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hd1, one_mul]
  have hbH : bvec 4 J ∈ Hinv 4 := bvec_mem hN hJ
  have hd0H : dPhi (S0op 4 J) 0 ∈ Hinv 4 := dPhi_mem hN hJ 0
  have hTd : ∀ k : ℕ, (Top 4 J ^ k) (dPhi (S0op 4 J) 0) = dLam (S0op 4 J) 0 ^ k • dPhi (S0op 4 J) 0 :=
    fun k => Top_pow_dPhi hN hJ 0 k
  set d0 := dPhi (S0op 4 J) 0 with hd0
  set b := bvec 4 J with hb
  set φ := σ • d0 with hφ
  set β := ⟪φ, b⟫_ℝ with hβdef
  set w := b - β • φ with hw
  set l1 := dLam (S0op 4 J) 0 with hl1d
  set l2 := dLam (S0op 4 J) 1 with hl2d
  have hwH : w ∈ Hinv 4 := (Hinv 4).sub_mem hbH ((Hinv 4).smul_mem _ ((Hinv 4).smul_mem _ hd0H))
  have hw0 : ⟪d0, w⟫_ℝ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, hφ, real_inner_smul_right, real_inner_self_eq_norm_sq, hd1,
      hβdef, hφ, real_inner_smul_left]
    linear_combination (-⟪d0, b⟫_ℝ) * hσ
  have hTφ : ∀ k : ℕ, (Top 4 J ^ k) φ = l1 ^ k • φ := fun k => by
    rw [hφ, map_smul, hTd, smul_comm]
  have hTw0 : ∀ k : ℕ, ⟪φ, (Top 4 J ^ k) w⟫_ℝ = 0 := fun k => by
    rw [← Top_pow_isSelfAdjoint hN hJ k φ w, hTφ, real_inner_smul_left, hφ, real_inner_smul_left, hw0, mul_zero,
      mul_zero]
  have hTwn : ∀ k : ℕ, ‖(Top 4 J ^ k) w‖ ≤ l2 ^ k * ‖w‖ := fun k =>
    norm_Top_pow_le hN hJ 1 w hwH (fun j hj => by obtain rfl : j = 0 := (by omega); exact hw0) k
  have hbd : b = β • φ + w := by rw [hw]; abel
  have hTb : ∀ k : ℕ, (Top 4 J ^ k) b = (β * l1 ^ k) • φ + (Top 4 J ^ k) w := fun k => by
    conv_lhs => rw [hbd]
    rw [map_add, map_smul, hTφ, smul_smul]
  have hl1n : l1 ^ n ≠ 0 := (pow_pos hl1 n).ne'
  have hl1i : l1 ^ i ≠ 0 := (pow_pos hl1 i).ne'
  have hX0 : ⟪φ, (Top 4 J ^ n) b⟫_ℝ = β * l1 ^ n := by
    rw [hTb, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ1, hTw0]; ring
  set X := M • (Top 4 J ^ n) b with hXd
  have hφX : ⟪φ, X⟫_ℝ = M * (β * l1 ^ n) := by rw [hXd, real_inner_smul_right, hX0]
  have hφXle : ⟪φ, X⟫_ℝ ≤ ‖X‖ := by have := real_inner_le_norm φ X; rwa [hφ1, one_mul] at this
  set μ := M * l1 ^ n / l1 ^ i with hμd
  have hμ : 0 < μ := div_pos (mul_pos hM (pow_pos hl1 n)) (pow_pos hl1 i)
  have hμl : μ * (β * l1 ^ i) = M * (β * l1 ^ n) := by
    rw [hμd]
    calc M * l1 ^ n / l1 ^ i * (β * l1 ^ i) = M * (β * l1 ^ n) * (l1 ^ i / l1 ^ i) := by ring
      _ = M * (β * l1 ^ n) := by rw [div_self hl1i, mul_one]
  have hdiff : μ • (Top 4 J ^ i) b - X = μ • (Top 4 J ^ i) w - M • (Top 4 J ^ n) w := by
    rw [hXd, hTb i, hTb n, smul_add, smul_add, smul_smul μ (β * l1 ^ i) φ, smul_smul M (β * l1 ^ n) φ, hμl]
    abel
  have hnd : ‖μ • (Top 4 J ^ i) w - M • (Top 4 J ^ n) w‖ ≤ M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) := by
    calc ‖μ • (Top 4 J ^ i) w - M • (Top 4 J ^ n) w‖ ≤ ‖μ • (Top 4 J ^ i) w‖ + ‖M • (Top 4 J ^ n) w‖ :=
          norm_sub_le _ _
      _ = μ * ‖(Top 4 J ^ i) w‖ + M * ‖(Top 4 J ^ n) w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ, abs_of_pos hM]
      _ ≤ μ * (l2 ^ i * ‖w‖) + M * (l2 ^ n * ‖w‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hTwn i) hμ.le) (mul_le_mul_of_nonneg_left (hTwn n) hM.le)
      _ = M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) := by
          have e2 : M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) =
              M * l1 ^ n / l1 ^ i * (l2 ^ i * ‖w‖) + M * (l2 ^ n * ‖w‖) * (l1 ^ n / l1 ^ n) := by
            rw [div_pow, div_pow]; ring
          rw [e2, div_self hl1n, mul_one, hμd]
  have heTb : eT φ b = β⁻¹ • w := by
    rw [eT_eq φ b hβ.ne', ← hβdef]
    conv_lhs => rw [hbd]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  have hwβ : ‖eT φ b‖ = ‖w‖ / β := by
    rw [heTb, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hβ]; ring
  have hte : ‖w‖ / β ≤ e := by rw [← hwβ, ← s3_eT_smul φ b hMb.ne']; exact he
  have hwβ0 : 0 ≤ ‖w‖ / β := div_nonneg (norm_nonneg _) hβ.le
  refine ⟨μ, hμ, ?_⟩
  have hXn : ‖X‖ ≤ (1 + T_) * ‖x‖ := by
    have := norm_sub_norm_le X x
    linarith [hX]
  have hXn0 : 0 ≤ (1 + T_) * ‖x‖ := le_trans (norm_nonneg _) hXn
  have hRt0 : 0 ≤ (l2 / l1) ^ i + (l2 / l1) ^ n :=
    add_nonneg (pow_nonneg (div_nonneg hl2 hl1.le) _) (pow_nonneg (div_nonneg hl2 hl1.le) _)
  have hMw : M * l1 ^ n * ‖w‖ ≤ ‖X‖ * (‖w‖ / β) := by
    have e3 : ⟪φ, X⟫_ℝ * (‖w‖ / β) = M * l1 ^ n * ‖w‖ := by
      rw [hφX]
      calc M * (β * l1 ^ n) * (‖w‖ / β) = M * l1 ^ n * ‖w‖ * (β / β) := by ring
        _ = M * l1 ^ n * ‖w‖ := by rw [div_self hβ.ne', mul_one]
    rw [← e3]; exact mul_le_mul_of_nonneg_right hφXle hwβ0
  calc ‖μ • (Top 4 J ^ i) b - x‖ ≤ ‖μ • (Top 4 J ^ i) b - X‖ + ‖X - x‖ := by
        calc ‖μ • (Top 4 J ^ i) b - x‖ = ‖(μ • (Top 4 J ^ i) b - X) + (X - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
    _ ≤ M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) + T_ * ‖x‖ := by rw [hdiff]; exact add_le_add hnd hX
    _ ≤ ‖X‖ * (‖w‖ / β) * ((l2 / l1) ^ i + (l2 / l1) ^ n) + T_ * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hMw hRt0) le_rfl
    _ ≤ (1 + T_) * ‖x‖ * e * R + T_ * ‖x‖ :=
        add_le_add (mul_le_mul (mul_le_mul hXn hte hwβ0 hXn0) hR hRt0
          (mul_nonneg hXn0 (le_trans hwβ0 hte))) le_rfl
    _ = ((1 + T_) * R * e + T_) * ‖x‖ := by ring

/-! ### the class (0,0), θ_0 and the core's arithmetic -/

theorem s3_clsOf_zero (iv : IvData) (s : ItSt) :
    0 < (clsOf iv s).size ∧ (clsOf iv s)[0]! = (0, 0, s.1[0]!, vdm (ctxOf iv) (rtOf iv)[0]! s.1[0]!) := by
  constructor
  · exact Nat.succ_pos _
  · unfold clsOf
    rfl

/-- the class (0,0) of the cut start vector: for every ψ within √2 θ_0 of v̂_0, ⟨ψ, x_0⟩ > 0 and ‖eT(ψ, x_0)‖ ≤ eps0 -/
theorem s3_eps0_class0 (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {s : ItSt}
    {data0 : Array CData} (hd : data0Of iv s = some data0) {φ : ℝ → ℕ → ℝ}
    (hφ : VT.Encl (G2Num.L5.hQ iv) s.1[0]! (nSt iv) φ) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 4))
    (hψ : ‖vhatL iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    0 < ⟪ψ, embS 4 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ ∧
      ‖eT ψ (embS 4 (stE iv) (vecAt (nSt iv) φ t))‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hsz, h0c⟩ := s3_clsOf_zero iv s
  have hd' : (clsOf iv s).mapM (classDataOf iv s) = some data0 := hd
  obtain ⟨hsz', hk⟩ := array_mapM_some (classDataOf iv s) (clsOf iv s) data0 hd'
  have hcd := hk 0 hsz
  rw [h0c] at hcd
  obtain ⟨-, hlt, -, -, -, hpos, -, -⟩ := classData_neps hcd
  obtain ⟨hU, hE⟩ := class_eps h0 hC2 hF hcd hφ ht ψ hψ
  refine ⟨lt_of_lt_of_le ?_ hU, le_trans hE ?_⟩
  · exact div_pos (by exact_mod_cast (show (0 : ℤ) < cdUun iv s.1[0]! - cdDU iv s.1[0]! by omega)) hQ0
  · apply div_le_div_of_nonneg_right _ hQ0.le
    exact_mod_cast s3_eps0_ge (by omega) hpos

/-- θ_0 < 1/2 and 1/2 < dene ≤ 1 from the checks ve > 0 and 2 dene > 1 (ve = 1 - θ_0 - e, dene = (ve ve).lo) -/
theorem s3_theta_gen {ve : SI} {θ e : ℤ} (hm : ve.Mem (1 - (θ : ℝ) / 2 ^ Q - (e : ℝ) / 2 ^ Q)) (hve : 0 < ve.lo)
    (hdene : SQ < 2 * (ve * ve).lo) (hth : 0 ≤ (θ : ℝ)) (hE : 0 ≤ (e : ℝ)) :
    (θ : ℝ) / 2 ^ Q < 1 / 2 ∧ 1 / 2 < ((ve * ve).lo : ℝ) / 2 ^ Q ∧ ((ve * ve).lo : ℝ) / 2 ^ Q ≤ 1 := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have ht0 := div_nonneg hth hQ0.le
  have he0 := div_nonneg hE hQ0.le
  generalize hv : 1 - (θ : ℝ) / 2 ^ Q - (e : ℝ) / 2 ^ Q = v at hm
  have hv0 : 0 < v := by
    have h1 : ((ve.lo : ℤ) : ℝ) ≤ v * 2 ^ Q := hm.1
    have h2 : (0 : ℝ) < (ve.lo : ℝ) := by exact_mod_cast hve
    have h3 : 0 * 2 ^ Q < v * 2 ^ Q := by rw [zero_mul]; exact lt_of_lt_of_le h2 h1
    exact lt_of_mul_lt_mul_right h3 hQ0.le
  have hd1 : (((ve * ve).lo : ℤ) : ℝ) ≤ v * v * 2 ^ Q := (SI.mem_mul hm hm).1
  have hd2 : (2 : ℝ) ^ Q < 2 * (((ve * ve).lo : ℤ) : ℝ) := by
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (ve * ve).lo : ℤ) : ℝ) by exact_mod_cast hdene)
    rw [SQ_cast] at h; push_cast at h; exact h
  have hDe1 : ((ve * ve).lo : ℝ) / 2 ^ Q ≤ v * v := by rw [div_le_iff₀ hQ0]; exact hd1
  have hDe2 : 1 / 2 < ((ve * ve).lo : ℝ) / 2 ^ Q := by rw [lt_div_iff₀ hQ0]; linarith
  have hvv : 1 / 2 < v * v := lt_of_lt_of_le hDe2 hDe1
  have hv1 : v ≤ 1 := by rw [← hv]; linarith
  have hvh : 1 / 2 < v := by nlinarith
  refine ⟨by linarith, hDe2, le_trans hDe1 (by nlinarith)⟩

/-- the core's arithmetic of stage 10: trel ≤ dy, κ0 > 0, and (1 + trel) R e + trel ≤ dy + ed with e = eps0 + dy -/
theorem s3_arith {Tr K Yv D Ep Rr De Ed th : ℝ} (hTr : 0 ≤ Tr) (hKT : 1 / 2 < K - Tr)
    (hK1 : K ≤ 1 - th * (1 + Ep)) (hth : 0 ≤ th) (hEp : 0 ≤ Ep) (hYv : (1 + Ep) / K ≤ Yv)
    (hD : Tr * (1 + Yv) / (K - Tr) ≤ D) (hRr : 0 ≤ Rr) (hDe0 : 0 < De) (hDe1 : De ≤ 1)
    (hEd : 2 * (1 + (Ep + D)) * Rr * (Ep + D) / De ≤ Ed) :
    Tr ≤ D ∧ 0 < K ∧ (1 + Tr) * Rr * (Ep + D) + Tr ≤ D + Ed ∧ 0 ≤ Ed := by
  have hK0 : 0 < K := by linarith
  have h1E : 0 ≤ th * (1 + Ep) := mul_nonneg hth (by linarith)
  have hKT0 : 0 < K - Tr := by linarith
  have hYv0 : 0 ≤ Yv := le_trans (div_nonneg (by linarith) hK0.le) hYv
  have hq : 1 ≤ (1 + Yv) / (K - Tr) := by rw [le_div_iff₀ hKT0]; linarith
  have hTD : Tr ≤ D := by
    calc Tr = Tr * 1 := (mul_one _).symm
      _ ≤ Tr * ((1 + Yv) / (K - Tr)) := mul_le_mul_of_nonneg_left hq hTr
      _ = Tr * (1 + Yv) / (K - Tr) := by ring
      _ ≤ D := hD
  have hD0 : 0 ≤ D := le_trans hTr hTD
  have hE0 : 0 ≤ Ep + D := add_nonneg hEp hD0
  have hRE : 0 ≤ Rr * (Ep + D) := mul_nonneg hRr hE0
  have hX0 : 0 ≤ 2 * (1 + (Ep + D)) * Rr * (Ep + D) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hRr) hE0
  have hXd : 2 * (1 + (Ep + D)) * Rr * (Ep + D) ≤ 2 * (1 + (Ep + D)) * Rr * (Ep + D) / De := by
    rw [le_div_iff₀ hDe0]
    nlinarith [mul_nonneg hX0 (sub_nonneg.mpr hDe1)]
  have hEd2 : 2 * Rr * (Ep + D) ≤ Ed := by
    have : 2 * Rr * (Ep + D) ≤ 2 * (1 + (Ep + D)) * Rr * (Ep + D) := by nlinarith [mul_nonneg hE0 hRE]
    linarith
  have hT1 : Tr ≤ 1 := by linarith
  refine ⟨hTD, hK0, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hT1) hRE]
  · nlinarith [hRE]

/-! ### IterFacts -/

/-- **IterFacts** (stages 8 and 10) for an interval passing the verdict's stage-10 checks, from the S0 chain, the
pointwise S5 facts at k = 0, 1 (the Schur leaks cQs, τ, the compression's λ ≥ llo_0, λ_1 ≥ llo_0, λ_2 ≤ lhi_1), the S6
facts at l = 0 (D4's two sines, the cos-sine bound of v̂_0 at σφ_1) and the conditions of the leak bound (D6) -/
theorem s3_iterFacts (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    (hpt : ∀ t, InI iv t →
      sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamS iv t ∧
      ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q ∧
      ‖phiS0 iv t - ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ • phi 4 (J0F iv + t) 1‖ ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q ∧
      ‖vhatL iv 0 t - sigF iv 0 t • phi 4 (J0F iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ∧
      (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lam 4 (J0F iv + t) 1 ∧
      sR iv t * lam 4 (J0F iv + t) 2 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q) :
    IterFacts iv s data0 := by
  intro t ht i
  obtain ⟨h5c, h5t, h5l, hdk, htr, hS6, hl1, hl2⟩ := hpt t ht
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, hkt, hk0, hve, hdene, -⟩ := s3_tco htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  -- the angle data
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by unfold thetaOf; push_cast; linarith
  -- the truncation bound
  obtain ⟨q0, hq0, hb⟩ := trel_bound h0 hC2 hF htc hgrid hs hcxl hbeta hu0b htl ht0 ht h5c h5t h5l hdk htr0
  obtain ⟨q0', hq0', -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  rw [hq0] at hq0'
  obtain rfl : q0 = q0' := Option.some.inj hq0'
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  -- the radii
  have htrel := s3_trel_nonneg hC2 htc s htl ht0 hu0b
  have hTr0 : (0 : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOf iv s < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hth : (0 : ℝ) ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q := div_nonneg htr0 hQ0.le
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  -- λ_1, λ_2, r21
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lam 4 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hla1 : 0 < lam 4 (J0F iv + t) 1 := lam1_pos hN hJ
  have hla2 : 0 ≤ lam 4 (J0F iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 4 (J0F iv + t) 2 ≤ lam 4 (J0F iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21 : 0 ≤ r21Of iv := s3_r21_nonneg hllo hlhi
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast hr21
  have hr_le : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    have e : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 =
        (sR iv t * lam 4 (J0F iv + t) 2) / (sR iv t * lam 4 (J0F iv + t) 1) := (mul_div_mul_left _ _ hs0.ne').symm
    rw [e]
    calc (sR iv t * lam 4 (J0F iv + t) 2) / (sR iv t * lam 4 (J0F iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 4 (J0F iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hr0 : 0 ≤ lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hrr : ∀ k : ℕ, (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hr0 hr_le k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hRr : (0 : ℝ) ≤ ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
    push_cast; rw [add_div]
    exact add_nonneg (le_trans (pow_nonneg hr0 _) (hrr _)) (le_trans (pow_nonneg hr0 _) (hrr _))
  -- ve, dene, ed
  have hef : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOf iv s data := rfl
  have hef' : eps0fOf iv s data0 = eps0Of data0 + dyOf iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hde : deneOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOf iv s data * veOf iv s data).lo := rfl
  have hde' : deneOf iv s data0 = (veOf iv s data0 * veOf iv s data0).lo := congrFun (congrFun (congrFun hde iv) s) data0
  have hvf : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl
  have hvf' : veOf iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hE0 : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOf iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  have hdene' : 0 < deneOf iv s data0 := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  rw [hde'] at hdene
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hEd := s3_ed_ge (iv := iv) (s := s) (data := data0) hdene'
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  rw [hEf] at hEd
  obtain ⟨hTD, -, hdeep, hEd0⟩ := s3_arith hTr0 hKT hK1 hth hEp hYv hD hRr (by linarith) hDe1 hEd
  -- the vectors at t
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hsl0 : 0 < sR iv t * lamS iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamS iv t := pos_of_mul_pos_right hsl0 hsR0
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμS
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφS1 : ‖phiS iv t‖ = 1 := phiS_unit iv hJ hμS
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 4 (J0F iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hφT1 : ‖sigF iv 0 t • phi 4 (J0F iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  have hS6' : ‖vhatL iv 0 t - sigF iv 0 t • phi 4 (J0F iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := hS6
  have horient : 0 ≤ ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ :=
    s3_orient hφT1 hφS1 hθh (div_nonneg hth0 hQ0.le) hS6' hnear
  have hsg : sgnS iv t * sgnS iv t = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsga : |sgnS iv t| = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsθ : ‖phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF iv 0 t * (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * sigF iv 0 t =
        sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ := by
      linear_combination (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * hσ
    have e : phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1) =
        sgnS iv t • (phiS0 iv t - ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ • phi 4 (J0F iv + t) 1) := by
      show sgnS iv t • phiS0 iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, sgnS iv t • phiS0 iv t⟫_ℝ •
        (sigF iv 0 t • phi 4 (J0F iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- step 0: the class (0,0) at φS and φT, κ0 and the normalized deviation
  have hx0e : xIt iv s q0 t 0 = embS 4 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 0) t) := rfl
  obtain ⟨-, heS⟩ := s3_eps0_class0 h0 hC2 hF hd (hφi 0 (by omega)) ht (phiS iv t) hnear
  obtain ⟨-, heT⟩ := s3_eps0_class0 h0 hC2 hF hd (hφi 0 (by omega)) ht _ hS6'
  rw [← hx0e] at heS heT
  obtain ⟨hu0, hM0, hX0⟩ := hb 0 (by omega)
  have hT0 : (Top 4 (J0F iv + t) ^ 0) (bvec 4 (J0F iv + t)) = bvec 4 (J0F iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hX0
  obtain ⟨hk1, hk2⟩ := s3_kappa hφT1 hφS1 horient hsθ hu0 heS
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ :=
    le_trans (mul_le_mul_of_nonneg_right hK1 hu0.le) hk1
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYx : ‖xIt iv s q0 t 0‖ ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ := by
    have hpT : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hu0) hKu
    calc ‖xIt iv s q0 t 0‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ := hk2
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hpT.le
  obtain ⟨hpos, hdev⟩ := s3_norm_dev hφT1 hu0 hTr0 (by linarith) hKu hX0 hYx
  have heX0 : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (MIt iv s q0 t 0 • bvec 4 (J0F iv + t))‖ ≤
      (eps0Of data0 : ℝ) / 2 ^ Q + (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    have h1 := norm_sub_norm_le (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (MIt iv s q0 t 0 • bvec 4 (J0F iv + t)))
      (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t 0))
    linarith [le_trans hdev hD]
  have hβpos : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, bvec 4 (J0F iv + t)⟫_ℝ := by
    have h1 : 0 < ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ :=
      mul_pos (by linarith) hu0
    have h2 := lt_of_lt_of_le h1 hpos
    rw [real_inner_smul_right] at h2
    exact pos_of_mul_pos_right h2 hM0.le
  -- the two cases
  by_cases hi : i ≤ II + 1
  · have hmin : min i (II + 1) = i := min_eq_left hi
    obtain ⟨hui, hMi, hXi⟩ := hb i hi
    refine ⟨MIt iv s q0 t i, phiIt iv s q0 i, hMi, by rw [hmin]; exact hφi i hi, ?_⟩
    have hnx : ‖xIt iv s q0 t i‖ = ‖vecAt (nSt iv) (phiIt iv s q0 i) t‖ := norm_embS hst _
    have hux : ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ≤ ‖xIt iv s q0 t i‖ := by
      have := real_inner_le_norm (phiS iv t) (xIt iv s q0 t i); rwa [hφS1, one_mul] at this
    have hrad : (trelOf iv s : ℝ) / 2 ^ Q ≤
        ((dyOf iv s data0 + (if II + 1 ≤ i then edOf iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q := by
      split_ifs
      · push_cast; rw [add_div]
        have : (0 : ℝ) ≤ (edOf iv s data0 : ℝ) / 2 ^ Q := hEd0
        linarith
      · push_cast; rw [add_zero]; exact hTD
    calc ‖MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) -
          embS 4 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 i) t)‖ ≤ (trelOf iv s : ℝ) / 2 ^ Q *
          ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := hXi
      _ ≤ (trelOf iv s : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ := mul_le_mul_of_nonneg_left hux hTr0
      _ ≤ ((dyOf iv s data0 + (if II + 1 ≤ i then edOf iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ :=
          mul_le_mul_of_nonneg_right hrad (norm_nonneg _)
      _ = _ := by rw [hnx]
  · replace hi : II + 1 < i := by omega
    have hmin : min i (II + 1) = II + 1 := min_eq_right hi.le
    obtain ⟨hun, hMn, hXn⟩ := hb (II + 1) le_rfl
    have hux : ⟪phiS iv t, xIt iv s q0 t (II + 1)⟫_ℝ ≤ ‖xIt iv s q0 t (II + 1)‖ := by
      have := real_inner_le_norm (phiS iv t) (xIt iv s q0 t (II + 1)); rwa [hφS1, one_mul] at this
    have hXn' : ‖MIt iv s q0 t (II + 1) • (Top 4 (J0F iv + t) ^ (II + 1)) (bvec 4 (J0F iv + t)) -
        xIt iv s q0 t (II + 1)‖ ≤ (trelOf iv s : ℝ) / 2 ^ Q * ‖xIt iv s q0 t (II + 1)‖ :=
      le_trans hXn (mul_le_mul_of_nonneg_left hux hTr0)
    have hR : (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ i +
        (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ (II + 1) ≤
          ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
      have h3 := pow_le_pow_of_le_one hr0 hr1 (show II + 2 ≤ i by omega)
      push_cast; rw [add_div]
      linarith [hrr (II + 1), hrr (II + 2)]
    obtain ⟨μ, hμ, hbd⟩ := s3_deep hJ hσ hMn hM0 hXn' hβpos heX0 hR
    refine ⟨μ, phiIt iv s q0 (II + 1), hμ, by rw [hmin]; exact hφi (II + 1) le_rfl, ?_⟩
    have hnx : ‖xIt iv s q0 t (II + 1)‖ = ‖vecAt (nSt iv) (phiIt iv s q0 (II + 1)) t‖ := norm_embS hst _
    calc ‖μ • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) -
          embS 4 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 (II + 1)) t)‖ ≤
          ((1 + (trelOf iv s : ℝ) / 2 ^ Q) * (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) *
            ((eps0Of data0 : ℝ) / 2 ^ Q + (dyOf iv s data0 : ℝ) / 2 ^ Q) + (trelOf iv s : ℝ) / 2 ^ Q) *
            ‖xIt iv s q0 t (II + 1)‖ := hbd
      _ ≤ ((dyOf iv s data0 : ℝ) / 2 ^ Q + (edOf iv s data0 : ℝ) / 2 ^ Q) * ‖xIt iv s q0 t (II + 1)‖ :=
          mul_le_mul_of_nonneg_right hdeep (norm_nonneg _)
      _ = _ := by rw [ite_eq_left (show II + 1 ≤ i by omega), hnx]; push_cast; rw [add_div]

end G2Num.Cert5c
