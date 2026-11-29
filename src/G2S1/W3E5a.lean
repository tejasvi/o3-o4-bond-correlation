/-
G2S1.W3E5a (W3d;: generic tools for (E5) of Lemma A.4.
â_l = ⟨φ_l, ũ⟩ = ⟨ψ̂_l, Pũ⟩ + ⟨χ_l, Qũ⟩ and ψ̂_l = ⟨ψ_l, ψ̂_l⟩ψ_l + w_l in the four-state coordinates (e5_core).
In the directions ψ_l ⊥ ψ_1 the centring constants drop out: for the horizontal types Pũ = (r_0 - c_e)g + ρ D_τ g with
g = P(φ_1 + ε_L), so ⟨ψ_l, Pũ⟩ ∓ ⟨ψ_l, cvec ρ D_τ ψ_1 ψ_1⟩ = (r_0 - c_e)⟨ψ_l, δ⟩ + ρ⟨D_τψ_l, δ⟩ with δ = g ∓ ψ_1 (hor_diff);
the paper's model distance d is not needed for (E5).
-/
import G2S1.W3C7a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem embw_coordw (x : Lp ℝ 2 (mu3 N)) : embw N (coordw N x) = Pw N x := by
  rw [embw, Pw_apply]; rfl

/-- ⟨φ, x⟩ = ⟨coord φ, coord x⟩ + ⟨Q_wφ, Q_wx⟩ for x ∈ H -/
theorem inner_split (hN : 2 ≤ N) (φ x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    ⟪φ, x⟫_ℝ = ⟪coordw N φ, coordw N x⟫_ℝ + ⟪Qw N φ, Qw N x⟫_ℝ := by
  rw [inner_coordw_left, embw_coordw, Qw_symm, Qw_Qw hN, ← inner_add_right, Pw_add_Qw x hx]

theorem perp_orth (ψ v : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ‖ = 1) : ⟪ψ, G2Num.Eigen.perpPart ψ v⟫_ℝ = 0 := by
  unfold G2Num.Eigen.perpPart
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hψ]; ring

theorem coef_sq (ψ v : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ‖ = 1) :
    ‖v‖ ^ 2 = ⟪ψ, v⟫_ℝ ^ 2 + ‖G2Num.Eigen.perpPart ψ v‖ ^ 2 := by
  have h0 : ⟪⟪ψ, v⟫_ℝ • ψ, G2Num.Eigen.perpPart ψ v⟫_ℝ = 0 := by
    rw [real_inner_smul_left, perp_orth ψ v hψ, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [← perp_decomp ψ v, norm_smul, Real.norm_eq_abs, hψ, mul_one] at h
  have h2 := sq_abs ⟪ψ, v⟫_ℝ
  nlinarith [h, h2]

/-- 1 - |⟨ψ, ψ̂⟩| ≤ ‖w‖² + ‖χ‖² for a unit φ ∈ H -/
theorem coef_abs (hN : 2 ≤ N) (φ : Lp ℝ 2 (mu3 N)) (hφ : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1)
    (ψ : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ‖ = 1) :
    1 - |⟪ψ, coordw N φ⟫_ℝ| ≤ ‖G2Num.Eigen.perpPart ψ (coordw N φ)‖ ^ 2 + ‖Qw N φ‖ ^ 2 := by
  have h1 := coef_sq ψ (coordw N φ) hψ
  have h2 : ‖coordw N φ‖ ^ 2 + ‖Qw N φ‖ ^ 2 = 1 := by
    rw [norm_coordw hN]
    have h0 : ⟪Pw N φ, Qw N φ⟫_ℝ = 0 := inner_H4_orth hN _ _ (Pw_mem_H4 _) (Qw_orth hN _)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [Pw_add_Qw φ hφ, hφ1] at h
    nlinarith [h]
  have hsq := sq_abs ⟪ψ, coordw N φ⟫_ℝ
  have hab := abs_nonneg ⟪ψ, coordw N φ⟫_ℝ
  have ha : |⟪ψ, coordw N φ⟫_ℝ| ≤ 1 := by
    nlinarith [sq_nonneg ‖G2Num.Eigen.perpPart ψ (coordw N φ)‖, sq_nonneg ‖Qw N φ‖]
  have hp := mul_nonneg hab (sub_nonneg.mpr ha)
  nlinarith [hp]

/-- **the (E5) composition**: if |⟨ψ, coord x⟩ - σm| ≤ Δ then, with s = sgn⟨ψ, coord φ⟩·σ,
|s⟨φ, x⟩ - m| ≤ Δ + (‖w‖² + ‖χ‖²)‖coord x‖ + ‖w‖‖coord x‖ + ‖χ‖‖Q_w x‖ -/
theorem e5_core (hN : 2 ≤ N) (φ x : Lp ℝ 2 (mu3 N)) (hφ : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (hx : x ∈ Hinv N)
    (ψ : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ‖ = 1) (σ m Δ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hd : |⟪ψ, coordw N x⟫_ℝ - σ * m| ≤ Δ) :
    |(if 0 ≤ ⟪ψ, coordw N φ⟫_ℝ then 1 else -1) * σ * ⟪φ, x⟫_ℝ - m| ≤ Δ +
      (‖G2Num.Eigen.perpPart ψ (coordw N φ)‖ ^ 2 + ‖Qw N φ‖ ^ 2) * ‖coordw N x‖ +
      ‖G2Num.Eigen.perpPart ψ (coordw N φ)‖ * ‖coordw N x‖ + ‖Qw N φ‖ * ‖Qw N x‖ := by
  have hdec : ⟪φ, x⟫_ℝ = ⟪ψ, coordw N φ⟫_ℝ * ⟪ψ, coordw N x⟫_ℝ +
      ⟪G2Num.Eigen.perpPart ψ (coordw N φ), coordw N x⟫_ℝ + ⟪Qw N φ, Qw N x⟫_ℝ := by
    rw [inner_split hN φ x hx]
    conv_lhs => rw [perp_decomp ψ (coordw N φ)]
    rw [inner_add_left, real_inner_smul_left]
  have hcab := coef_abs hN φ hφ hφ1 ψ hψ
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪ψ, coordw N φ⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪ψ, coordw N x⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = G2Num.Eigen.perpPart ψ (coordw N φ) := ⟨_, rfl⟩
  rw [← ha, ← hA, ← hw] at hdec
  rw [← ha, ← hw]
  rw [← ha, ← hw] at hcab
  rw [← hA] at hd
  obtain ⟨t, ht⟩ : ∃ t, t = (if 0 ≤ a then (1 : ℝ) else -1) := ⟨_, rfl⟩
  rw [← ht]
  have hta : t * a = |a| := by
    rw [ht]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have htt : t = 1 ∨ t = -1 := by rw [ht]; split_ifs <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hid : t * σ * ⟪φ, x⟫_ℝ - m = σ * (A - σ * m) - σ * ((1 - |a|) * A) +
      t * σ * (⟪w, coordw N x⟫_ℝ + ⟪Qw N φ, Qw N x⟫_ℝ) := by
    rw [hdec]; linear_combination (σ * A) * hta + m * hσσ
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht1 : |t| = 1 := by rcases htt with rfl | rfl <;> norm_num
  have hA1 : |A| ≤ ‖coordw N x‖ := by
    rw [hA]; exact (abs_real_inner_le_norm _ _).trans (by rw [hψ, one_mul])
  have ha1 : |a| ≤ 1 := by
    rw [ha]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hψ, one_mul, norm_coordw hN]
    exact (norm_Pw_le hN φ).trans hφ1.le
  have h1a : 0 ≤ 1 - |a| := by linarith
  have b1 : |σ * (A - σ * m)| ≤ Δ := by rw [abs_mul, hσ1, one_mul]; exact hd
  have b2 : |σ * ((1 - |a|) * A)| ≤ (‖w‖ ^ 2 + ‖Qw N φ‖ ^ 2) * ‖coordw N x‖ := by
    rw [abs_mul, hσ1, one_mul, abs_mul, abs_of_nonneg h1a]
    have h1a' : 1 - |a| ≤ ‖w‖ ^ 2 + ‖Qw N φ‖ ^ 2 := hcab
    exact mul_le_mul h1a' hA1 (abs_nonneg _) (by positivity)
  have b3 : |t * σ * (⟪w, coordw N x⟫_ℝ + ⟪Qw N φ, Qw N x⟫_ℝ)| ≤
      ‖w‖ * ‖coordw N x‖ + ‖Qw N φ‖ * ‖Qw N x‖ := by
    rw [abs_mul, abs_mul, ht1, hσ1, one_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  rw [hid]
  calc |σ * (A - σ * m) - σ * ((1 - |a|) * A) + t * σ * (⟪w, coordw N x⟫_ℝ + ⟪Qw N φ, Qw N x⟫_ℝ)|
      ≤ |σ * (A - σ * m)| + |σ * ((1 - |a|) * A)| + |t * σ * (⟪w, coordw N x⟫_ℝ + ⟪Qw N φ, Qw N x⟫_ℝ)| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith [b1, b2, b3]

/-! ### The horizontal types: coordinates of Pũ and the deep model -/

/-- the edge diagonals D_t, D_h, D_bb by row τ -/
def Drow (τ : Fin 3) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := ![Dt, Dh, Dbb] τ

theorem Drow_apply (τ : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    Drow τ v k = if sIdx k τ = 1 then v k else 0 := by
  fin_cases τ <;> fin_cases k <;> rfl

theorem Drow_add (τ : Fin 3) (u v : EuclideanSpace ℝ (Fin 4)) : Drow τ (u + v) = Drow τ u + Drow τ v := by
  ext k; rw [PiLp.add_apply, Drow_apply, Drow_apply, Drow_apply, PiLp.add_apply]; split_ifs <;> simp

theorem Drow_smul (τ : Fin 3) (r : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : Drow τ (r • v) = r • Drow τ v := by
  ext k; rw [PiLp.smul_apply, Drow_apply, Drow_apply, PiLp.smul_apply]; split_ifs <;> simp

theorem Drow_sub (τ : Fin 3) (u v : EuclideanSpace ℝ (Fin 4)) : Drow τ (u - v) = Drow τ u - Drow τ v := by
  ext k; rw [PiLp.sub_apply, Drow_apply, Drow_apply, Drow_apply, PiLp.sub_apply]; split_ifs <;> simp

theorem inner_Drow (τ : Fin 3) (u v : EuclideanSpace ℝ (Fin 4)) : ⟪u, Drow τ v⟫_ℝ = ⟪Drow τ u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, Drow_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem norm_Drow_le (τ : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) : ‖Drow τ v‖ ≤ ‖v‖ := by
  have h : ‖Drow τ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Drow_apply]; split_ifs <;> simp [sq_nonneg]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- c_R(s_k) = r_{s_k(τ)} √κ_k on the four states -/
theorem cR_rate (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (k : Fin 4) :
    cR N J τ (sIdx k) = rate N (sIdx k τ) J * Real.sqrt (kap N J k) := by
  have hc0 := cR_nonneg hN hJ τ (sIdx k)
  have hr0 := rate_nonneg hN hJ (sIdx k τ)
  have hsq := cR_sq hN hJ τ (sIdx k)
  have hkap : kap N J k = kConc N (sIdx k 0) J * kConc N (sIdx k 1) J * kConc N (sIdx k 2) J := by
    fin_cases k
    · show momJ N 0 J ^ 3 = kConc N 0 J * kConc N 0 J * kConc N 0 J
      rw [momJ_zero_eq hN]; ring
    · show momJ N 1 J ^ 2 * momJ N 0 J = kConc N 1 J * kConc N 1 J * kConc N 0 J
      rw [momJ_zero_eq hN, momJ_one_eq hN]; ring
    · show momJ N 1 J ^ 2 * momJ N 0 J = kConc N 1 J * kConc N 0 J * kConc N 1 J
      rw [momJ_zero_eq hN, momJ_one_eq hN]; ring
    · show momJ N 1 J ^ 2 * momJ N 0 J = kConc N 0 J * kConc N 1 J * kConc N 1 J
      rw [momJ_zero_eq hN, momJ_one_eq hN]; ring
  rw [hkap, ← Real.sqrt_sq hc0, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0]

theorem coordw_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (y : Lp ℝ 2 (mu3 N)) (k : Fin 4) :
    coordw N (RKhalf N J τ y) k = rate N (sIdx k τ) J * coordw N (Khalf N J y) k := by
  rw [coordw_apply, coordw_apply, ← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ), RKhalf_eL hN hJ τ k,
    real_inner_smul_left, ← sa_inner _ (Khalf_isSelfAdjoint hN hJ), Khalf_eL hN hJ k, real_inner_smul_left,
    cR_rate hN hJ τ k]
  ring

/-- R_τ = r_0 + ρD_τ on the four states -/
theorem coordw_RKhalf_diag (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (y : Lp ℝ 2 (mu3 N)) :
    coordw N (RKhalf N J τ y) = rate N 0 J • coordw N (Khalf N J y) +
      rhoE N J • Drow τ (coordw N (Khalf N J y)) := by
  ext k
  rw [coordw_RKhalf hN hJ τ y k, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    Drow_apply]
  have hρ : rhoE N J = rate N 1 J - rate N 0 J := rfl
  have h01 : sIdx k τ = 0 ∨ sIdx k τ = 1 := by fin_cases τ <;> fin_cases k <;> simp [sIdx]
  rcases h01 with h | h
  · rw [h, if_neg (by norm_num)]; ring
  · rw [h, if_pos rfl, hρ]; ring

/-- Pũ for the horizontal types: coord ũ = (r_0 - c_e)g + ρD_τ g with g = coord(L¹)/u¹₁ -/
theorem coordw_uTil_hor (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 N J ty i = Khalf N J (chainVec N J i)) (hLE : LE N J ty i = RKhalf N J τ (chainVec N J i)) :
    coordw N (uTil N J ty i) =
      (rate N 0 J - ⟪G2S4a.phi1 N J, RKhalf N J τ (chainVec N J i)⟫_ℝ /
          ⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ) •
        ((⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ)⁻¹ • coordw N (Khalf N J (chainVec N J i))) +
      rhoE N J • Drow τ ((⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ)⁻¹ •
        coordw N (Khalf N J (chainVec N J i))) := by
  rw [uTil_hor_eq ty τ i hL1 hLE, coordw_smul, coordw_sub, coordw_smul, coordw_RKhalf_diag hN hJ τ, Drow_smul]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **the horizontal comparison with the deep model**: in a direction ψ_l ⊥ ψ_1 only δ = g - σψ_1 remains -/
theorem hor_diff (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ) (l : Fin 4) (hl : l ≠ 0)
    (τ : Fin 3) (r c ρ σ : ℝ) (g : EuclideanSpace ℝ (Fin 4)) :
    |⟪ψ l, (r - c) • g + ρ • Drow τ g⟫_ℝ - σ * ⟪ψ l, cvec ρ (Drow τ) (ψ 0) (ψ 0)⟫_ℝ| ≤
      (|r - c| + |ρ| * ‖Drow τ (ψ l)‖) * ‖g - σ • ψ 0‖ := by
  have h00 : ⟪ψ 0, ψ 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hon.1 0]; norm_num
  have hl0 : ⟪ψ l, ψ 0⟫_ℝ = 0 := hon.2 hl
  have hcv : ⟪ψ l, cvec ρ (Drow τ) (ψ 0) (ψ 0)⟫_ℝ = ρ * ⟪ψ l, Drow τ (ψ 0)⟫_ℝ := by
    unfold cvec
    rw [h00, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hl0]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = g - σ • ψ 0 := ⟨_, rfl⟩
  have hg : g = δ + σ • ψ 0 := by rw [hδ]; abel
  have e1 : ⟪ψ l, g⟫_ℝ = ⟪ψ l, δ⟫_ℝ := by rw [hg, inner_add_right, real_inner_smul_right, hl0, mul_zero, add_zero]
  have e2 : ⟪ψ l, Drow τ g⟫_ℝ = ⟪Drow τ (ψ l), δ⟫_ℝ + σ * ⟪ψ l, Drow τ (ψ 0)⟫_ℝ := by
    rw [hg, Drow_add, Drow_smul, inner_add_right, real_inner_smul_right, inner_Drow τ (ψ l) δ]
  have e3 : ⟪ψ l, (r - c) • g + ρ • Drow τ g⟫_ℝ = (r - c) * ⟪ψ l, g⟫_ℝ + ρ * ⟪ψ l, Drow τ g⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e3, e1, e2, hcv, ← hδ]
  have e : (r - c) * ⟪ψ l, δ⟫_ℝ + ρ * (⟪Drow τ (ψ l), δ⟫_ℝ + σ * ⟪ψ l, Drow τ (ψ 0)⟫_ℝ) -
      σ * (ρ * ⟪ψ l, Drow τ (ψ 0)⟫_ℝ) = (r - c) * ⟪ψ l, δ⟫_ℝ + ρ * ⟪Drow τ (ψ l), δ⟫_ℝ := by ring
  rw [e]
  have h1 : |⟪ψ l, δ⟫_ℝ| ≤ ‖δ‖ := (abs_real_inner_le_norm _ _).trans (by rw [hon.1 l, one_mul])
  have h2 := abs_real_inner_le_norm (Drow τ (ψ l)) δ
  calc |(r - c) * ⟪ψ l, δ⟫_ℝ + ρ * ⟪Drow τ (ψ l), δ⟫_ℝ| ≤ |r - c| * ‖δ‖ + |ρ| * (‖Drow τ (ψ l)‖ * ‖δ‖) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (|r - c| + |ρ| * ‖Drow τ (ψ l)‖) * ‖δ‖ := by ring

/-- g = coord(L¹)/u¹₁ = coord φ_1 + coord ε_L, so ‖g - σψ_1‖ ≤ ‖coord φ_1 - σψ_1‖ + ‖ε_L‖ -/
theorem g_split (hN : 2 ≤ N) {J : ℝ} (ty : EType) (i : ℕ) (σ : ℝ) (ψ0 : EuclideanSpace ℝ (Fin 4))
    (hu : ⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ ≠ 0) :
    ‖(⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ)⁻¹ • coordw N (L1 N J ty i) - σ • ψ0‖ ≤
      ‖coordw N (G2S4a.phi1 N J) - σ • ψ0‖ + ‖epsL N J ty i‖ := by
  have he : (⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ)⁻¹ • L1 N J ty i = G2S4a.phi1 N J + epsL N J ty i := by
    unfold epsL eT
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hu, one_smul]; abel
  have hc : (⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ)⁻¹ • coordw N (L1 N J ty i) =
      coordw N (G2S4a.phi1 N J) + coordw N (epsL N J ty i) := by
    rw [← coordw_smul, he]
    ext k; simp only [coordw_apply, PiLp.add_apply, inner_add_right]
  rw [hc]
  have hce : ‖coordw N (epsL N J ty i)‖ ≤ ‖epsL N J ty i‖ := by
    rw [norm_coordw hN]; exact norm_Pw_le hN _
  calc ‖coordw N (G2S4a.phi1 N J) + coordw N (epsL N J ty i) - σ • ψ0‖
      = ‖(coordw N (G2S4a.phi1 N J) - σ • ψ0) + coordw N (epsL N J ty i)‖ := by congr 1; abel
    _ ≤ ‖coordw N (G2S4a.phi1 N J) - σ • ψ0‖ + ‖coordw N (epsL N J ty i)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- ‖coord φ_1 - σψ_1‖ ≤ ‖w_1‖² + ‖χ_1‖² + ‖w_1‖ with σ = sgn⟨ψ_1, coord φ_1⟩ -/
theorem coord_phi1_close (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hφ1 : ‖G2S4a.phi1 N J‖ = 1)
    (ψ0 : EuclideanSpace ℝ (Fin 4)) (hψ : ‖ψ0‖ = 1) :
    ‖coordw N (G2S4a.phi1 N J) - (if 0 ≤ ⟪ψ0, coordw N (G2S4a.phi1 N J)⟫_ℝ then (1 : ℝ) else -1) • ψ0‖ ≤
      ‖G2Num.Eigen.perpPart ψ0 (coordw N (G2S4a.phi1 N J))‖ ^ 2 + ‖Qw N (G2S4a.phi1 N J)‖ ^ 2 +
      ‖G2Num.Eigen.perpPart ψ0 (coordw N (G2S4a.phi1 N J))‖ := by
  have hcab := coef_abs hN _ (dPhi_mem hN hJ 0) hφ1 ψ0 hψ
  have hdec0 := perp_decomp ψ0 (coordw N (G2S4a.phi1 N J))
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪ψ0, coordw N (G2S4a.phi1 N J)⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = G2Num.Eigen.perpPart ψ0 (coordw N (G2S4a.phi1 N J)) := ⟨_, rfl⟩
  rw [← ha, ← hw] at hcab hdec0
  rw [← ha, ← hw]
  obtain ⟨t, ht⟩ : ∃ t, t = (if 0 ≤ a then (1 : ℝ) else -1) := ⟨_, rfl⟩
  rw [← ht]
  have ha1 : |a| ≤ 1 := by
    rw [ha]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hψ, one_mul, norm_coordw hN]
    exact (norm_Pw_le hN _).trans hφ1.le
  have hat : |a - t| = 1 - |a| := by
    rw [ht]; split_ifs with h
    · have h1 : a ≤ 1 := by have := le_abs_self a; linarith
      rw [abs_of_nonneg h, abs_of_nonpos (by linarith : a - 1 ≤ 0)]; ring
    · have h2 : -1 ≤ a := by have := neg_abs_le a; linarith
      rw [abs_of_neg (not_le.mp h), abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - -1)]; ring
  calc ‖coordw N (G2S4a.phi1 N J) - t • ψ0‖ = ‖(a - t) • ψ0 + w‖ := by
        rw [hdec0, sub_smul]; congr 1; abel
    _ ≤ |a - t| * ‖ψ0‖ + ‖w‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by rw [hat, hψ, mul_one]; linarith

end G2S1W
