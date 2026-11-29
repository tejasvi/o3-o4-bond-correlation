/-
G2Num.S3S10Vt1 (S10b, the vertical classes, part 1; core 5c, model 4): generic lemmas.
(1) s3_contract: the cut iterates x_{k+1} = c_k (P S0 P) x_k contract towards the top eigenvector φS of the compression: with
    e_k = eT(φS, x_k) ⊥ φS, e_{k+1} = (P S0 P) e_k / λS, so ‖e_{k+1}‖ ≤ (λS_2/λS) ‖e_k‖ (deflOp 1 has norm dLam 1).
(2) s3_nratio: x = u (φ + e), e ⊥ φ, ‖e‖ ≤ ε, ‖v - φ‖ ≤ δ give ⟨v, x⟩ ≥ u (1 - δ²/2 - δε) and ‖x‖ ≤ (1 + 2ε + δ) ⟨v, x⟩ when
    δ (1 + δ + 2ε) ≤ 1; s3_cond gives that condition from 1 - θ - E > 0 and (1 - θ - E)² > 1/2 (the core's ve, dene).
(3) s3_five: the five-term bound of the core's nfzv for ‖uT(ψ, A, B) - uT(ψ, a, b)‖; s3_dvv: the normalized pair (dvv).
(4) s3_alo: the cut ratio at ψ from the ratio at v̂0 (the core's alo, dAl).
-/
import G2NumX.S3S9Q5M

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### (1) contraction of the compression iterates -/

theorem s3_eT_add_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ w : E) (hφ : ‖φ‖ = 1)
    (hw : ⟪φ, w⟫_ℝ = 0) : eT φ (φ + w) = w := by
  have h1 : ⟪φ, φ + w⟫_ℝ = 1 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hφ, hw]; norm_num
  rw [eT_eq φ _ (by rw [h1]; norm_num), h1, inv_one, one_smul]; abel

theorem s3_contract {A : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)} (hA : GoodOp A) (hl : 0 < dLam A 0)
    {σ : ℝ} (hσ : σ * σ = 1) {x : Lp ℝ 2 (mu3 4)} {c : ℝ} (hc : 0 < c) (hu : 0 < ⟪σ • dPhi A 0, x⟫_ℝ) :
    0 < ⟪σ • dPhi A 0, c • A x⟫_ℝ ∧
      ‖eT (σ • dPhi A 0) (c • A x)‖ ≤ dLam A 1 / dLam A 0 * ‖eT (σ • dPhi A 0) x‖ := by
  have hd1 : ‖dPhi A 0‖ = 1 := dPhi0_unit A hA hl
  have hσa : |σ| = 1 := by
    have h := abs_mul_abs_self σ
    rw [hσ] at h
    have h2 : (|σ| - 1) * (|σ| + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith [abs_nonneg σ]
  have hφ1 : ‖σ • dPhi A 0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hd1, one_mul]
  have hAφ : A (σ • dPhi A 0) = dLam A 0 • (σ • dPhi A 0) := by
    rw [map_smul, apply_dPhi A hA 0, smul_comm]
  have he0 : ⟪σ • dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ = 0 := s3_eT_orth _ x hφ1
  have hde : ⟪dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ = 0 := by
    have h := he0
    rw [real_inner_smul_left] at h
    have e : σ * (σ * ⟪dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ) = ⟪dPhi A 0, eT (σ • dPhi A 0) x⟫_ℝ := by
      rw [← mul_assoc, hσ, one_mul]
    rw [← e, h, mul_zero]
  have hx : x = ⟪σ • dPhi A 0, x⟫_ℝ • (σ • dPhi A 0 + eT (σ • dPhi A 0) x) := s3_decomp _ x hu.ne'
  have hAe : A (eT (σ • dPhi A 0) x) = deflOp A 1 (eT (σ • dPhi A 0) x) :=
    (deflOp_apply_of_orth A 1 _ (fun j hj => by obtain rfl : j = 0 := (by omega); exact hde)).symm
  have hφAe : ⟪σ • dPhi A 0, A (eT (σ • dPhi A 0) x)⟫_ℝ = 0 := by
    rw [← inner_map_sa A hA.2.1, hAφ, real_inner_smul_left, he0, mul_zero]
  have hAx : A x = (⟪σ • dPhi A 0, x⟫_ℝ * dLam A 0) •
      (σ • dPhi A 0 + (dLam A 0)⁻¹ • A (eT (σ • dPhi A 0) x)) := by
    have e1 : A x = ⟪σ • dPhi A 0, x⟫_ℝ • (dLam A 0 • (σ • dPhi A 0) + A (eT (σ • dPhi A 0) x)) := by
      conv_lhs => rw [hx]
      rw [map_smul, map_add, hAφ]
    rw [e1, smul_add, smul_add, smul_smul ⟪σ • dPhi A 0, x⟫_ℝ (dLam A 0),
      smul_smul (⟪σ • dPhi A 0, x⟫_ℝ * dLam A 0) (dLam A 0)⁻¹, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
  have hpos : 0 < ⟪σ • dPhi A 0, c • A x⟫_ℝ := by
    rw [real_inner_smul_right, ← inner_map_sa A hA.2.1, hAφ, real_inner_smul_left]
    exact mul_pos hc (mul_pos hl hu)
  refine ⟨hpos, ?_⟩
  have hne : ⟪σ • dPhi A 0, x⟫_ℝ * dLam A 0 ≠ 0 := (mul_pos hu hl).ne'
  have horth : ⟪σ • dPhi A 0, (dLam A 0)⁻¹ • A (eT (σ • dPhi A 0) x)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hφAe, mul_zero]
  rw [s3_eT_smul _ _ hc.ne', hAx, s3_eT_smul _ _ hne, s3_eT_add_orth _ _ hφ1 horth, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hl, hAe]
  have hn : ‖deflOp A 1 (eT (σ • dPhi A 0) x)‖ ≤ dLam A 1 * ‖eT (σ • dPhi A 0) x‖ := by
    rw [dLam_eq_norm A hA 1]; exact ContinuousLinearMap.le_opNorm _ _
  calc (dLam A 0)⁻¹ * ‖deflOp A 1 (eT (σ • dPhi A 0) x)‖ ≤ (dLam A 0)⁻¹ * (dLam A 1 * ‖eT (σ • dPhi A 0) x‖) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hl.le)
    _ = dLam A 1 / dLam A 0 * ‖eT (σ • dPhi A 0) x‖ := by ring

/-! ### (2) the normalization at a nearby unit vector -/

theorem s3_nratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ v x : E} {δ ε : ℝ}
    (hφ : ‖φ‖ = 1) (hv : ‖v‖ = 1) (hvφ : ‖v - φ‖ ≤ δ) (hu : 0 < ⟪φ, x⟫_ℝ) (he : ‖eT φ x‖ ≤ ε)
    (hc : δ * (1 + δ + 2 * ε) ≤ 1) :
    0 < ⟪v, x⟫_ℝ ∧ ‖x‖ ≤ (1 + 2 * ε + δ) * ⟪v, x⟫_ℝ := by
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hvφ
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) he
  have hw0 : ⟪φ, eT φ x⟫_ℝ = 0 := s3_eT_orth φ x hφ
  have hx : x = ⟪φ, x⟫_ℝ • (φ + eT φ x) := s3_decomp φ x hu.ne'
  have hvp : ⟪v, φ⟫_ℝ = 1 - ‖v - φ‖ ^ 2 / 2 := s3_unit_inner hv hφ
  have hvw : -(δ * ε) ≤ ⟪v, eT φ x⟫_ℝ := by
    have e : ⟪v, eT φ x⟫_ℝ = ⟪v - φ, eT φ x⟫_ℝ := by rw [inner_sub_left, hw0, sub_zero]
    rw [e]
    have h1 := abs_real_inner_le_norm (v - φ) (eT φ x)
    have h2 : ‖v - φ‖ * ‖eT φ x‖ ≤ δ * ε := mul_le_mul hvφ he (norm_nonneg _) hδ
    linarith [neg_abs_le ⟪v - φ, eT φ x⟫_ℝ]
  have hsq : ‖v - φ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvφ 2
  have hvx : ⟪v, x⟫_ℝ = ⟪φ, x⟫_ℝ * (⟪v, φ⟫_ℝ + ⟪v, eT φ x⟫_ℝ) := by
    conv_lhs => rw [hx]
    rw [real_inner_smul_right, inner_add_right]
  have hlow : ⟪φ, x⟫_ℝ * (1 - δ ^ 2 / 2 - δ * ε) ≤ ⟪v, x⟫_ℝ := by
    rw [hvx]; apply mul_le_mul_of_nonneg_left _ hu.le; rw [hvp]; linarith
  have hnx : ‖x‖ ≤ ⟪φ, x⟫_ℝ * (1 + ε) := by
    conv_lhs => rw [hx]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
    apply mul_le_mul_of_nonneg_left _ hu.le
    calc ‖φ + eT φ x‖ ≤ ‖φ‖ + ‖eT φ x‖ := norm_add_le _ _
      _ ≤ 1 + ε := by rw [hφ]; linarith
  have hc' : δ + δ ^ 2 + 2 * (δ * ε) ≤ 1 := by nlinarith [hc]
  have h1 : 0 ≤ δ / 2 + ε := by linarith
  have hk : 1 + ε ≤ (1 + 2 * ε + δ) * (1 - δ ^ 2 / 2 - δ * ε) := by
    nlinarith [mul_le_mul_of_nonneg_left hc h1]
  have hk0 : 0 < 1 - δ ^ 2 / 2 - δ * ε := by nlinarith [hc']
  have hvx0 : 0 < ⟪v, x⟫_ℝ := lt_of_lt_of_le (mul_pos hu hk0) hlow
  refine ⟨hvx0, ?_⟩
  calc ‖x‖ ≤ ⟪φ, x⟫_ℝ * (1 + ε) := hnx
    _ ≤ ⟪φ, x⟫_ℝ * ((1 + 2 * ε + δ) * (1 - δ ^ 2 / 2 - δ * ε)) := mul_le_mul_of_nonneg_left hk hu.le
    _ = (1 + 2 * ε + δ) * (⟪φ, x⟫_ℝ * (1 - δ ^ 2 / 2 - δ * ε)) := by ring
    _ ≤ (1 + 2 * ε + δ) * ⟪v, x⟫_ℝ := mul_le_mul_of_nonneg_left hlow (by linarith)

/-- the condition of s3_nratio from the core's ve > 0 and 2 dene > SQ -/
theorem s3_cond {θ ε E : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hεE : ε ≤ E) (hw : 0 < 1 - θ - E)
    (hsq : 1 / 2 < (1 - θ - E) ^ 2) : Real.sqrt 2 * θ * (1 + Real.sqrt 2 * θ + 2 * ε) ≤ 1 := by
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := by positivity
  have hrl : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hE : 0 ≤ E := le_trans hε hεE
  have hs3 : θ + E < 3 / 10 := by nlinarith
  have hA : Real.sqrt 2 * θ ≤ 3 / 2 * (θ + E) := by nlinarith
  have hB : 1 + Real.sqrt 2 * θ + 2 * ε ≤ 1 + 2 * (θ + E) := by nlinarith
  have hA0 : 0 ≤ Real.sqrt 2 * θ := mul_nonneg hr0.le hθ
  calc Real.sqrt 2 * θ * (1 + Real.sqrt 2 * θ + 2 * ε) ≤ (3 / 2 * (θ + E)) * (1 + 2 * (θ + E)) :=
        mul_le_mul hA hB (by linarith) (by linarith)
    _ ≤ 1 := by nlinarith

/-! ### (3) the five-term bound and the normalized pair -/

theorem s3_inv_sub {u U Ai Mi D : ℝ} (hAi : 0 < Ai) (hMi : 0 < Mi) (hu : Ai ≤ u) (hU : Mi ≤ U)
    (hD : |u - U| ≤ D) : |U⁻¹ - u⁻¹| ≤ D / Ai / Mi := by
  have hu0 : 0 < u := lt_of_lt_of_le hAi hu
  have hU0 : 0 < U := lt_of_lt_of_le hMi hU
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hD
  rw [inv_sub_inv hU0.ne' hu0.ne', abs_div, abs_of_pos (mul_pos hU0 hu0), div_div]
  have hm : Ai * Mi ≤ U * u := by nlinarith [mul_le_mul hu hU hMi.le hu0.le]
  exact le_trans (div_le_div_of_nonneg_right hD (mul_pos hU0 hu0).le)
    (div_le_div_of_nonneg_left hD0 (mul_pos hAi hMi) hm)

theorem s3_five {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ A B a b : E)
    {Ai Mi D1 DE L1n LEn eab : ℝ} (hψ : ‖ψ‖ = 1) (hAi : 0 < Ai) (hMi : 0 < Mi)
    (hu : Ai ≤ ⟪ψ, a⟫_ℝ) (hU : Mi ≤ ⟪ψ, A⟫_ℝ) (hD1 : ‖A - a‖ ≤ D1) (hDE : ‖B - b‖ ≤ DE)
    (hL1 : ‖a‖ ≤ L1n) (hLE : ‖b‖ ≤ LEn) (heab : |⟪ψ, b⟫_ℝ| ≤ eab) :
    ‖uT ψ A B - uT ψ a b‖ ≤ DE / Mi + LEn * D1 / Ai / Mi + DE * (L1n + D1) / Mi / Mi + eab * D1 / Mi / Mi +
      eab * L1n * D1 * (2 * Ai + D1) / Ai / Ai / Mi / Mi := by
  have key : uT ψ A B - uT ψ a b = (⟪ψ, A⟫_ℝ)⁻¹ • (B - b) + ((⟪ψ, A⟫_ℝ)⁻¹ - (⟪ψ, a⟫_ℝ)⁻¹) • b -
      ((⟪ψ, B⟫_ℝ - ⟪ψ, b⟫_ℝ) / ⟪ψ, A⟫_ℝ ^ 2) • A - (⟪ψ, b⟫_ℝ / ⟪ψ, A⟫_ℝ ^ 2) • (A - a) -
      (⟪ψ, b⟫_ℝ / ⟪ψ, A⟫_ℝ ^ 2 - ⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2) • a := by
    rw [s3_uT_eq, s3_uT_eq]
    simp only [smul_sub, sub_smul, sub_div]
    abel
  rw [key]
  set u := ⟪ψ, a⟫_ℝ with hud
  set U := ⟪ψ, A⟫_ℝ with hUd
  set β := ⟪ψ, b⟫_ℝ with hβd
  set β' := ⟪ψ, B⟫_ℝ with hβ'd
  have hu0 : 0 < u := lt_of_lt_of_le hAi hu
  have hU0 : 0 < U := lt_of_lt_of_le hMi hU
  have hD10 : 0 ≤ D1 := le_trans (norm_nonneg _) hD1
  have hDE0 : 0 ≤ DE := le_trans (norm_nonneg _) hDE
  have hL10 : 0 ≤ L1n := le_trans (norm_nonneg _) hL1
  have hLE0 : 0 ≤ LEn := le_trans (norm_nonneg _) hLE
  have heab0 : 0 ≤ eab := le_trans (abs_nonneg _) heab
  have hin : ∀ z : E, |⟪ψ, z⟫_ℝ| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm ψ z; rwa [hψ, one_mul] at this
  have huU : |u - U| ≤ D1 := by
    have e : u - U = ⟪ψ, a - A⟫_ℝ := by rw [inner_sub_right]
    rw [e]; exact le_trans (hin _) (by rw [norm_sub_rev]; exact hD1)
  have hββ : |β' - β| ≤ DE := by
    have e : β' - β = ⟪ψ, B - b⟫_ℝ := by rw [inner_sub_right]
    rw [e]; exact le_trans (hin _) hDE
  have hinv := s3_inv_sub hAi hMi hu hU huU
  have hU2 : Mi * Mi ≤ U ^ 2 := by rw [sq]; exact mul_le_mul hU hU hMi.le hU0.le
  have hU2p : 0 < U ^ 2 := pow_pos hU0 2
  have hMM : 0 < Mi * Mi := mul_pos hMi hMi
  have t1 : ‖U⁻¹ • (B - b)‖ ≤ DE / Mi := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hU0, ← div_eq_inv_mul]
    exact le_trans (div_le_div_of_nonneg_right hDE hU0.le) (div_le_div_of_nonneg_left hDE0 hMi hU)
  have t2 : ‖(U⁻¹ - u⁻¹) • b‖ ≤ LEn * D1 / Ai / Mi := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |U⁻¹ - u⁻¹| * ‖b‖ ≤ D1 / Ai / Mi * LEn :=
          mul_le_mul hinv hLE (norm_nonneg _) (div_nonneg (div_nonneg hD10 hAi.le) hMi.le)
      _ = LEn * D1 / Ai / Mi := by ring
  have hA : ‖A‖ ≤ L1n + D1 := by
    calc ‖A‖ = ‖a + (A - a)‖ := by congr 1; abel
      _ ≤ ‖a‖ + ‖A - a‖ := norm_add_le _ _
      _ ≤ L1n + D1 := add_le_add hL1 hD1
  have t3 : ‖((β' - β) / U ^ 2) • A‖ ≤ DE * (L1n + D1) / Mi / Mi := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hU2p]
    calc |β' - β| / U ^ 2 * ‖A‖ ≤ DE / (Mi * Mi) * (L1n + D1) :=
          mul_le_mul (le_trans (div_le_div_of_nonneg_right hββ hU2p.le)
            (div_le_div_of_nonneg_left hDE0 hMM hU2)) hA (norm_nonneg _) (div_nonneg hDE0 hMM.le)
      _ = DE * (L1n + D1) / Mi / Mi := by ring
  have t4 : ‖(β / U ^ 2) • (A - a)‖ ≤ eab * D1 / Mi / Mi := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hU2p]
    calc |β| / U ^ 2 * ‖A - a‖ ≤ eab / (Mi * Mi) * D1 :=
          mul_le_mul (le_trans (div_le_div_of_nonneg_right heab hU2p.le)
            (div_le_div_of_nonneg_left heab0 hMM hU2)) hD1 (norm_nonneg _) (div_nonneg heab0 hMM.le)
      _ = eab * D1 / Mi / Mi := by ring
  have t5 : ‖(β / U ^ 2 - β / u ^ 2) • a‖ ≤ eab * L1n * D1 * (2 * Ai + D1) / Ai / Ai / Mi / Mi := by
    rw [norm_smul, Real.norm_eq_abs]
    have hu2p : 0 < u ^ 2 := pow_pos hu0 2
    have e5 : β / U ^ 2 - β / u ^ 2 = β * ((u - U) * (u + U)) / (u ^ 2 * U ^ 2) := by
      rw [div_sub_div _ _ hU2p.ne' hu2p.ne']; ring
    have hsum : u + U ≤ 2 * u + D1 := by have := (abs_le.mp huU).1; linarith
    have hpos : 0 ≤ u + U := by linarith
    have hprod : |(u - U) * (u + U)| ≤ D1 * (2 * u + D1) := by
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul huU hsum hpos hD10
    have hden : u ^ 2 * (Mi * Mi) ≤ u ^ 2 * U ^ 2 := mul_le_mul_of_nonneg_left hU2 hu2p.le
    have h5 : |β / U ^ 2 - β / u ^ 2| ≤ eab * (D1 * (2 * u + D1)) / (u ^ 2 * (Mi * Mi)) := by
      rw [e5, abs_div, abs_of_pos (mul_pos hu2p hU2p), abs_mul]
      have hnum : |β| * |(u - U) * (u + U)| ≤ eab * (D1 * (2 * u + D1)) :=
        mul_le_mul heab hprod (abs_nonneg _) heab0
      have hn0 : 0 ≤ eab * (D1 * (2 * u + D1)) := mul_nonneg heab0 (mul_nonneg hD10 (by linarith))
      exact le_trans (div_le_div_of_nonneg_right hnum (mul_pos hu2p hU2p).le)
        (div_le_div_of_nonneg_left hn0 (mul_pos hu2p hMM) hden)
    have hmono : (2 * u + D1) / u ^ 2 ≤ (2 * Ai + D1) / Ai ^ 2 := by
      rw [div_le_div_iff₀ hu2p (pow_pos hAi 2)]
      nlinarith [mul_nonneg (mul_nonneg hAi.le hu0.le) (sub_nonneg.mpr hu),
        mul_nonneg (mul_nonneg hD10 (sub_nonneg.mpr hu)) (add_nonneg hu0.le hAi.le)]
    have hc0 : 0 ≤ eab * L1n * D1 := mul_nonneg (mul_nonneg heab0 hL10) hD10
    calc |β / U ^ 2 - β / u ^ 2| * ‖a‖ ≤ eab * (D1 * (2 * u + D1)) / (u ^ 2 * (Mi * Mi)) * L1n :=
          mul_le_mul h5 hL1 (norm_nonneg _) (div_nonneg (mul_nonneg heab0 (mul_nonneg hD10 (by linarith)))
            (mul_pos hu2p hMM).le)
      _ = eab * L1n * D1 * ((2 * u + D1) / u ^ 2) / (Mi * Mi) := by ring
      _ ≤ eab * L1n * D1 * ((2 * Ai + D1) / Ai ^ 2) / (Mi * Mi) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hc0) hMM.le
      _ = eab * L1n * D1 * (2 * Ai + D1) / Ai / Ai / Mi / Mi := by ring
  calc ‖U⁻¹ • (B - b) + (U⁻¹ - u⁻¹) • b - ((β' - β) / U ^ 2) • A - (β / U ^ 2) • (A - a) -
        (β / U ^ 2 - β / u ^ 2) • a‖
      ≤ ‖U⁻¹ • (B - b)‖ + ‖(U⁻¹ - u⁻¹) • b‖ + ‖((β' - β) / U ^ 2) • A‖ + ‖(β / U ^ 2) • (A - a)‖ +
        ‖(β / U ^ 2 - β / u ^ 2) • a‖ := by
        refine le_trans (norm_sub_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (norm_sub_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (norm_sub_le _ _) (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ _ := by linarith

theorem s3_dvv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ A B a b : E)
    {Ai Mi D1 DE L1n LEn : ℝ} (hψ : ‖ψ‖ = 1) (hAi : 0 < Ai) (hMi : 0 < Mi)
    (hu : Ai ≤ ⟪ψ, a⟫_ℝ) (hU : Mi ≤ ⟪ψ, A⟫_ℝ) (hD1 : ‖A - a‖ ≤ D1) (hDE : ‖B - b‖ ≤ DE)
    (hL1 : ‖a‖ ≤ L1n) (hLE : ‖b‖ ≤ LEn) :
    ‖(⟪ψ, A⟫_ℝ)⁻¹ • A - (⟪ψ, a⟫_ℝ)⁻¹ • a‖ ≤ (D1 + L1n * D1 / Ai) / Mi ∧
      ‖(⟪ψ, A⟫_ℝ)⁻¹ • B - (⟪ψ, a⟫_ℝ)⁻¹ • b‖ ≤ (DE + LEn * D1 / Ai) / Mi := by
  have hU0 : 0 < ⟪ψ, A⟫_ℝ := lt_of_lt_of_le hMi hU
  have hD10 : 0 ≤ D1 := le_trans (norm_nonneg _) hD1
  have hDE0 : 0 ≤ DE := le_trans (norm_nonneg _) hDE
  have huU : |⟪ψ, a⟫_ℝ - ⟪ψ, A⟫_ℝ| ≤ D1 := by
    have e : ⟪ψ, a⟫_ℝ - ⟪ψ, A⟫_ℝ = ⟪ψ, a - A⟫_ℝ := by rw [inner_sub_right]
    rw [e]
    have := abs_real_inner_le_norm ψ (a - A)
    rw [hψ, one_mul, norm_sub_rev] at this
    exact le_trans this hD1
  have hinv := s3_inv_sub hAi hMi hu hU huU
  have hc0 : 0 ≤ D1 / Ai / Mi := div_nonneg (div_nonneg hD10 hAi.le) hMi.le
  have hgen : ∀ (X x : E) (D Ln : ℝ), ‖X - x‖ ≤ D → ‖x‖ ≤ Ln → 0 ≤ D →
      ‖(⟪ψ, A⟫_ℝ)⁻¹ • X - (⟪ψ, a⟫_ℝ)⁻¹ • x‖ ≤ (D + Ln * D1 / Ai) / Mi := by
    intro X x D Ln hX hx hD0
    have e : (⟪ψ, A⟫_ℝ)⁻¹ • X - (⟪ψ, a⟫_ℝ)⁻¹ • x =
        (⟪ψ, A⟫_ℝ)⁻¹ • (X - x) + ((⟪ψ, A⟫_ℝ)⁻¹ - (⟪ψ, a⟫_ℝ)⁻¹) • x := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    have h1 : ‖(⟪ψ, A⟫_ℝ)⁻¹ • (X - x)‖ ≤ D / Mi := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hU0, ← div_eq_inv_mul]
      exact le_trans (div_le_div_of_nonneg_right hX hU0.le) (div_le_div_of_nonneg_left hD0 hMi hU)
    have h2 : ‖((⟪ψ, A⟫_ℝ)⁻¹ - (⟪ψ, a⟫_ℝ)⁻¹) • x‖ ≤ D1 / Ai / Mi * Ln := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hinv hx (norm_nonneg _) hc0
    calc _ ≤ ‖(⟪ψ, A⟫_ℝ)⁻¹ • (X - x)‖ + ‖((⟪ψ, A⟫_ℝ)⁻¹ - (⟪ψ, a⟫_ℝ)⁻¹) • x‖ := norm_add_le _ _
      _ ≤ D / Mi + D1 / Ai / Mi * Ln := add_le_add h1 h2
      _ = (D + Ln * D1 / Ai) / Mi := by ring
  exact ⟨hgen A a D1 L1n hD1 hL1 hD10, hgen B b DE LEn hDE hLE hDE0⟩

/-! ### (4) the cut ratio at ψ from the ratio at v̂0 -/

theorem s3_alo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ v x y : E)
    {δ Sn ab Nb Sb Ai : ℝ} (hvψ : ‖ψ - v‖ ≤ δ) (hw : 0 < ⟪v, x⟫_ℝ) (hy : ‖y‖ ≤ Sn * ‖x‖)
    (hab : ab * ⟪v, x⟫_ℝ ≤ ⟪v, y⟫_ℝ) (hN : ‖x‖ ≤ Nb * ⟪v, x⟫_ℝ) (hSb : Sn ≤ Sb) (hSn : 0 ≤ Sn)
    (hAi0 : 0 ≤ Ai) (hAi : Ai * (1 + δ * Nb) ≤ ab - δ * Sb * Nb) : Ai * ⟪ψ, x⟫_ℝ ≤ ⟪ψ, y⟫_ℝ := by
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hvψ
  have hNb : 0 ≤ Nb := by
    by_contra h
    have h' : Nb < 0 := lt_of_not_ge h
    have := mul_neg_of_neg_of_pos h' hw
    linarith [norm_nonneg x]
  have hy1 : ⟪v, y⟫_ℝ - δ * ‖y‖ ≤ ⟪ψ, y⟫_ℝ := by
    have e : ⟪ψ, y⟫_ℝ = ⟪v, y⟫_ℝ + ⟪ψ - v, y⟫_ℝ := by rw [inner_sub_left]; ring
    have h1 := abs_real_inner_le_norm (ψ - v) y
    have h2 : ‖ψ - v‖ * ‖y‖ ≤ δ * ‖y‖ := mul_le_mul_of_nonneg_right hvψ (norm_nonneg _)
    rw [e]; linarith [neg_abs_le ⟪ψ - v, y⟫_ℝ]
  have hx1 : ⟪ψ, x⟫_ℝ ≤ ⟪v, x⟫_ℝ + δ * ‖x‖ := by
    have e : ⟪ψ, x⟫_ℝ = ⟪v, x⟫_ℝ + ⟪ψ - v, x⟫_ℝ := by rw [inner_sub_left]; ring
    have h1 := abs_real_inner_le_norm (ψ - v) x
    have h2 : ‖ψ - v‖ * ‖x‖ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hvψ (norm_nonneg _)
    rw [e]; linarith [le_abs_self ⟪ψ - v, x⟫_ℝ]
  have hyS : δ * ‖y‖ ≤ δ * Sb * Nb * ⟪v, x⟫_ℝ := by
    have h1 : ‖y‖ ≤ Sb * (Nb * ⟪v, x⟫_ℝ) :=
      le_trans hy (mul_le_mul hSb hN (norm_nonneg _) (le_trans hSn hSb))
    calc δ * ‖y‖ ≤ δ * (Sb * (Nb * ⟪v, x⟫_ℝ)) := mul_le_mul_of_nonneg_left h1 hδ
      _ = δ * Sb * Nb * ⟪v, x⟫_ℝ := by ring
  have hxN : ⟪ψ, x⟫_ℝ ≤ (1 + δ * Nb) * ⟪v, x⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left hN hδ
    nlinarith
  calc Ai * ⟪ψ, x⟫_ℝ ≤ Ai * ((1 + δ * Nb) * ⟪v, x⟫_ℝ) := mul_le_mul_of_nonneg_left hxN hAi0
    _ = Ai * (1 + δ * Nb) * ⟪v, x⟫_ℝ := by ring
    _ ≤ (ab - δ * Sb * Nb) * ⟪v, x⟫_ℝ := mul_le_mul_of_nonneg_right hAi hw.le
    _ ≤ ⟪ψ, y⟫_ℝ := by nlinarith

end G2Num.Cert5c
