/-
G2S4a.VecN3R (post-freeze; the N = 3 port of BetaR): the rate-weighted N = 3
Combes–Thomas vector bound. For x ∈ P_L H, δ > 0 and M ≥ |r_{s_τ}| √k_s e^{-δΨ(s)} on the admissible s ∉ box L,
  ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ M Λ₀(δ)²/(1 - e^{-2δ}) ‖e^{δΨ} K^{1/2} x‖,
and at δ = 0 (any N), for x ∈ H, ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ max(r_max, r_Q) √κ_Q^Δ e^{2J} ‖K^{1/2} x‖.
vec_core3W is generated from VecN3b's vec_core3 (fa618a39) by: the output weight ω enters the
pointwise step only (|ω s| √k_s e^{-δΨ(s)} ≤ M in place of G_Q). The output entries of R_τ K^{1/2} V K^{1/2} are
r_{s_τ} ⟪e_s, T x⟫ (hasSum_QL_RT_gen), so ω s = r_{s_τ}; rate_GQ_le3 (rate_GQ_le with 4 → 3) gives
M = max(r_max, r_Q) G_Q(δ).
-/
import G2S4a.VecN3b
import G2S4a.VecMode3

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- ★ the rate-weighted N = 3 Combes–Thomas estimate on a finite set F of admissible output states above the cutoff: the
output weight ω enters the pointwise step only, through |ω s| √k_s e^{-δΨ(s)} ≤ M (in place of G_Q) -/
theorem vec_core3W (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (hR3 : ∀ L, hRecoupling3 sixj three0 L) (h3 : ∀ x y z, three0 x y z ≠ 0 → adm x y z)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 < δ) (L : ℕ) (Λ0 : ℝ)
    (hΛ0 : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p ≤ Λ0)
    (x : Lp ℝ 2 (mu3 3)) (hx : x ∈ Hinv 3) (hPx : PL 3 L x = x) (ω : (Fin 3 → ℕ) → ℝ) (M : ℝ)
    (hωM : ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) → |ω s| * (Real.sqrt (kS 3 J s) * Real.exp (-(δ * Psi s))) ≤ M)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ s ∈ F, s ∉ box L ∧ adm (s 0) (s 1) (s 2)) :
    ∑ s' ∈ F, (ω s' * ⟪eS 3 s', Top 3 J x⟫_ℝ) ^ 2 ≤
      (M * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))))) ^ 2 *
        ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := by
  have h3' : (2 : ℕ) ≤ 3 := by norm_num
  have hD : 0 < 1 - Real.exp (-(2 * δ)) := by
    have h := Real.exp_lt_exp.mpr (show -(2 * δ) < 0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  -- the enlarged box
  obtain ⟨L', hL'⟩ : ∃ L', L' = L + ∑ s'' ∈ F, (s'' 0 + s'' 1 + s'' 2) := ⟨_, rfl⟩
  have hFL' : ∀ s' ∈ F, s' ∈ admBox L' := by
    intro s' hs'
    have h1 : s' 0 + s' 1 + s' 2 ≤ ∑ s'' ∈ F, (s'' 0 + s'' 1 + s'' 2) :=
      Finset.single_le_sum (f := fun s'' : Fin 3 → ℕ => s'' 0 + s'' 1 + s'' 2) (fun _ _ => Nat.zero_le _) hs'
    exact Finset.mem_filter.mpr ⟨box_mono (by omega) (mem_box_sum s'), (hF s' hs').2⟩
  have hLL' : ∀ s ∈ admBox L, s ∈ admBox L' := by
    intro s hs
    obtain ⟨hb, ha⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨box_mono (by omega) hb, ha⟩
  have hn1 : ∀ s, adm (s 0) (s 1) (s 2) → ‖eS 3 s‖ = 1 := fun s ha => norm_eS3_adm sixj three0 hR3 ha
  have hA1 : ∀ s ∈ admBox L, ‖eS 3 s‖ = 1 := fun s hs => hn1 s (Finset.mem_filter.mp hs).2
  have hF1 : ∀ s ∈ F, ‖eS 3 s‖ = 1 := fun s hs => hn1 s (hF s hs).2
  have hAe : ∀ s ∈ admBox L, Even (s 0 + s 1 + s 2) := fun s hs => (Finset.mem_filter.mp hs).2.1
  have hFe : ∀ s ∈ F, Even (s 0 + s 1 + s 2) := fun s hs => (hF s hs).2.1
  have hxe := expand_PL3 sixj three0 hR3 L x hx hPx
  have hk0 : ∀ p, 0 ≤ kConc 3 p J := fun p => (kConc_pos h3' p hJ).le
  obtain ⟨y, hy⟩ : ∃ y : (Fin 3 → ℕ) → ℝ, y = fun s => Real.sqrt (kS 3 J s) * ⟪eS 3 s, x⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨SA, hSA⟩ : ∃ SA, SA = ∑ s ∈ admBox L, (Real.exp (δ * Psi s) * y s) ^ 2 := ⟨_, rfl⟩
  have hSA0 : 0 ≤ SA := by
    rw [hSA]
    exact Finset.sum_nonneg fun s _ => sq_nonneg _
  have hSAeq : SA = ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := by
    rw [hSA]
    simp only [hy]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hk := (kS_posN h3' hJ s).le
    have he : Real.exp (δ * Psi s) ^ 2 = Real.exp (2 * δ * Psi s) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hk, he]
    ring
  -- the matrix entries of T through the zonal products
  have hent : ∀ s ∈ admBox L, ∀ s' ∈ F, ⟪eS 3 s', Top 3 J (eS 3 s)⟫_ℝ =
      Real.sqrt (kS 3 J s') * Real.sqrt (kS 3 J s) * ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) * ⟪eS 3 s', mop (mu3 3) (Zpq 3 (2 * L') p q) (eS 3 s)⟫_ℝ := by
    intro s hs s' hs'
    rw [((hR3 L').2.2.2 J hJ s (hLL' s hs) s' (hFL' s' hs')).1, vertMat_eqN h3' hJ, vertC_decomp, mop_sum,
      ContinuousLinearMap.sum_apply, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mop_sum, ContinuousLinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mop_smul, ContinuousLinearMap.smul_apply, real_inner_smul_right]
  have hTx : ∀ s' ∈ F, ⟪eS 3 s', Top 3 J x⟫_ℝ = Real.sqrt (kS 3 J s') *
      ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1), (kConc 3 p J * kConc 3 q J) *
        ∑ s ∈ admBox L, y s * ⟪eS 3 s', mop (mu3 3) (Zpq 3 (2 * L') p q) (eS 3 s)⟫_ℝ := by
    intro s' hs'
    have h1 : ⟪eS 3 s', Top 3 J x⟫_ℝ = ∑ s ∈ admBox L, ⟪eS 3 s, x⟫_ℝ * (Real.sqrt (kS 3 J s') *
        Real.sqrt (kS 3 J s) * ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
          (kConc 3 p J * kConc 3 q J) * ⟪eS 3 s', mop (mu3 3) (Zpq 3 (2 * L') p q) (eS 3 s)⟫_ℝ) := by
      conv_lhs => rw [hxe]
      rw [map_sum, inner_sum]
      exact Finset.sum_congr rfl fun s hs => by rw [map_smul, real_inner_smul_right, hent s hs s' hs']
    rw [h1]
    simp only [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  -- pointwise: |⟪e_s', T x⟫| ≤ G_Q |Σ_{p,q} k_p k_q G_pq(s')|
  have hptw : ∀ s' ∈ F, (ω s' * ⟪eS 3 s', Top 3 J x⟫_ℝ) ^ 2 ≤ M ^ 2 *
      (∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) * Gco δ L L' y p q s') ^ 2 := by
    intro s' hs'
    obtain ⟨hb, ha⟩ := hF s' hs'
    have hG := hωM s' hb ha
    have hg0 : 0 ≤ Real.sqrt (kS 3 J s') * Real.exp (-(δ * Psi s')) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    obtain ⟨X, hX⟩ : ∃ X, X = ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) * ∑ s ∈ admBox L, y s * ⟪eS 3 s', mop (mu3 3) (Zpq 3 (2 * L') p q) (eS 3 s)⟫_ℝ :=
      ⟨_, rfl⟩
    have hpull : ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) * Gco δ L L' y p q s' = Real.exp (δ * Psi s') * X := by
      rw [hX, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Gco]
      ring
    rw [hpull, hTx s' hs', ← hX]
    have hsplit : ω s' * (Real.sqrt (kS 3 J s') * X) =
        (ω s' * (Real.sqrt (kS 3 J s') * Real.exp (-(δ * Psi s')))) * (Real.exp (δ * Psi s') * X) := by
      rw [show (ω s' * (Real.sqrt (kS 3 J s') * Real.exp (-(δ * Psi s')))) * (Real.exp (δ * Psi s') * X) =
          ω s' * (Real.sqrt (kS 3 J s') * (Real.exp (-(δ * Psi s')) * Real.exp (δ * Psi s')) * X) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hw : (ω s' * (Real.sqrt (kS 3 J s') * Real.exp (-(δ * Psi s')))) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_nonneg hg0]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hg0) hG 2
    rw [hsplit, mul_pow]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hstep1 : ∑ s' ∈ F, (ω s' * ⟪eS 3 s', Top 3 J x⟫_ℝ) ^ 2 ≤
      M ^ 2 * ∑ s' ∈ F, (∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) * Gco δ L L' y p q s') ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hptw
  have hstep2 : ∑ s' ∈ F, (∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) * Gco δ L L' y p q s') ^ 2 =
      ‖∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) • ∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ^ 2 := by
    rw [← norm_sq_sum_eS h3' F hF1]
    congr 2
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  -- each band operator
  have hW : ∀ p ∈ Finset.range (2 * L' + 1), ∀ q ∈ Finset.range (2 * L' + 1),
      (kConc 3 p J * kConc 3 q J) * ‖∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ≤
        (cexp (fun a => kConc 3 a J) δ p * dConc 3 p) * (cexp (fun a => kConc 3 a J) δ q * dConc 3 q) *
          (Real.sqrt SA / (1 - Real.exp (-(2 * δ)))) := by
    intro p hp q hq
    have hp' : p ≤ 2 * L' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq' : q ≤ 2 * L' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hband := band_bound h3' (mop (mu3 3) (Zpq 3 (2 * L') p q)) (p + q) hδ (admBox L) F hA1 hF1 hAe hFe
      (fun s hs s' hs' hne => sel3 sixj three0 hR3 h3 L' (2 * L') p q hp' hq' s s' (hLL' s hs) (hFL' s' hs') hne) y
    rw [← hSA] at hband
    have hE0 := band_const_nonneg hδ (p + q)
    have hband' : ‖∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ^ 2 ≤
        (‖mop (mu3 3) (Zpq 3 (2 * L') p q)‖ *
          (Real.exp (2 * δ * ((p + q : ℕ) : ℝ)) / (1 - Real.exp (-(2 * δ)))) * Real.sqrt SA) ^ 2 := by
      rw [norm_sq_sum_eS h3' F hF1, mul_pow _ (Real.sqrt SA), Real.sq_sqrt hSA0]
      exact hband
    have h1 : ‖∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ≤
        ‖mop (mu3 3) (Zpq 3 (2 * L') p q)‖ * (Real.exp (2 * δ * ((p + q : ℕ) : ℝ)) / (1 - Real.exp (-(2 * δ)))) *
          Real.sqrt SA :=
      le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (mul_nonneg (norm_nonneg _) hE0) (Real.sqrt_nonneg _)) hband'
    have hnW : ‖∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ≤
        dConc 3 p * dConc 3 q * (Real.exp (2 * δ * ((p + q : ℕ) : ℝ)) / (1 - Real.exp (-(2 * δ)))) *
          Real.sqrt SA :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mop_Zpq_le h3' hp' hq') hE0)
        (Real.sqrt_nonneg _))
    have hexp : Real.exp (2 * δ * ((p + q : ℕ) : ℝ)) = Real.exp (2 * δ * p) * Real.exp (2 * δ * q) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc (kConc 3 p J * kConc 3 q J) * ‖∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖
        ≤ (kConc 3 p J * kConc 3 q J) * (dConc 3 p * dConc 3 q *
            (Real.exp (2 * δ * ((p + q : ℕ) : ℝ)) / (1 - Real.exp (-(2 * δ)))) * Real.sqrt SA) :=
          mul_le_mul_of_nonneg_left hnW (mul_nonneg (hk0 p) (hk0 q))
      _ = (cexp (fun a => kConc 3 a J) δ p * dConc 3 p) * (cexp (fun a => kConc 3 a J) δ q * dConc 3 q) *
          (Real.sqrt SA / (1 - Real.exp (-(2 * δ)))) := by
          rw [hexp]
          simp only [cexp]
          ring
  have hsumA : ∑ p ∈ Finset.range (2 * L' + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p ≤ Λ0 := hΛ0 (2 * L')
  have hsumA0 : 0 ≤ ∑ p ∈ Finset.range (2 * L' + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (cexp_nonneg hk0 δ p) (dConc_pos_S1 h3' p).le
  have hstep3 : ‖∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
        (kConc 3 p J * kConc 3 q J) • ∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ≤
      Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))) * Real.sqrt SA := by
    calc ‖∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
          (kConc 3 p J * kConc 3 q J) • ∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖
        ≤ ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
          (kConc 3 p J * kConc 3 q J) * ‖∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (le_of_eq ?_))
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 p) (hk0 q))]
      _ ≤ ∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
          (cexp (fun a => kConc 3 a J) δ p * dConc 3 p) * (cexp (fun a => kConc 3 a J) δ q * dConc 3 q) *
            (Real.sqrt SA / (1 - Real.exp (-(2 * δ)))) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hW p hp q hq
      _ = (∑ p ∈ Finset.range (2 * L' + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p) *
          (∑ q ∈ Finset.range (2 * L' + 1), cexp (fun a => kConc 3 a J) δ q * dConc 3 q) *
            (Real.sqrt SA / (1 - Real.exp (-(2 * δ)))) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
      _ ≤ Λ0 * Λ0 * (Real.sqrt SA / (1 - Real.exp (-(2 * δ)))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsumA hsumA hsumA0 (hsumA0.trans hsumA))
            (div_nonneg (Real.sqrt_nonneg _) hD.le)
      _ = Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))) * Real.sqrt SA := by ring
  calc ∑ s' ∈ F, (ω s' * ⟪eS 3 s', Top 3 J x⟫_ℝ) ^ 2
      ≤ M ^ 2 * ‖∑ p ∈ Finset.range (2 * L' + 1), ∑ q ∈ Finset.range (2 * L' + 1),
          (kConc 3 p J * kConc 3 q J) • ∑ s' ∈ F, Gco δ L L' y p q s' • eS 3 s'‖ ^ 2 := by
        rw [← hstep2]
        exact hstep1
    _ ≤ M ^ 2 * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))) * Real.sqrt SA) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstep3 2) (sq_nonneg _)
    _ = (M * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))))) ^ 2 * SA := by
        rw [mul_pow (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ)))) (Real.sqrt SA), Real.sq_sqrt hSA0]
        ring
    _ = _ := by rw [hSAeq]

/-- ‖Q_L R_τ K^{1/2} V K^{1/2} x‖² as a sum over the admissible output states (multiplicity one, any N): the output entry
is r_{s_τ} ⟪e_s, T x⟫ -/
theorem hasSum_QL_RT_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N)
    (hmult : ∀ s, adm (s 0) (s 1) (s 2) → ∀ w ∈ Hinv N, PiS N s w = ⟪eS N s, w⟫_ℝ • eS N s)
    (hn1 : ∀ s, adm (s 0) (s 1) (s 2) → ‖eS N s‖ = 1) (L : ℕ) (τ : Fin 3) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    HasSum (fun s => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else (rate N (s τ) J * ⟪eS N s, Top N J x⟫_ℝ) ^ 2)
      (‖QL N L (RKhalf N J τ (Vop N J (Khalf N J x)))‖ ^ 2) := by
  have hTx : Top N J x ∈ Hinv N := Top_mem hN hJ x hx
  have hv : Vop N J (Khalf N J x) ∈ Hinv N := Vop_mem J _ (Khalf_mem hN hJ x hx)
  have key : ∀ s, (if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else (rate N (s τ) J * ⟪eS N s, Top N J x⟫_ℝ) ^ 2) =
      (if s ∈ box L then 0 else
        (rate N (s τ) J * Real.sqrt (kS N J s)) ^ 2 * ‖PiS N s (Vop N J (Khalf N J x))‖ ^ 2) := by
    intro s
    by_cases hs : s ∈ box L
    · simp [hs]
    · rw [if_neg hs]
      by_cases ha : adm (s 0) (s 1) (s 2)
      · have hn : ¬(s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2)) := fun h => h.elim hs fun h' => h' ha
        have hPK : PiS N s (Top N J x) = Real.sqrt (kS N J s) • PiS N s (Vop N J (Khalf N J x)) := by
          rw [show Top N J x = Khalf N J (Vop N J (Khalf N J x)) from rfl, ← ContinuousLinearMap.comp_apply,
            PiS_comp_Khalf hN hJ, ContinuousLinearMap.smul_apply]
        have h1 : ‖PiS N s (Top N J x)‖ = |⟪eS N s, Top N J x⟫_ℝ| := by
          rw [hmult s ha _ hTx, norm_smul, hn1 s ha, mul_one, Real.norm_eq_abs]
        have h2 : ‖PiS N s (Top N J x)‖ = Real.sqrt (kS N J s) * ‖PiS N s (Vop N J (Khalf N J x))‖ := by
          rw [hPK, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h3 : ⟪eS N s, Top N J x⟫_ℝ ^ 2 =
            Real.sqrt (kS N J s) ^ 2 * ‖PiS N s (Vop N J (Khalf N J x))‖ ^ 2 := by
          rw [← sq_abs ⟪eS N s, Top N J x⟫_ℝ, ← h1, h2, mul_pow]
        rw [if_neg hn, mul_pow (rate N (s τ) J) ⟪eS N s, Top N J x⟫_ℝ, h3]
        ring
      · rw [if_pos (Or.inr ha), hA s _ hv ha, norm_zero]
        ring
  exact (hasSum_norm_sq_QL hN L _ _ (hasSum_RKhalf hN hJ τ) (Vop N J (Khalf N J x))).congr_fun key

/-- ★ the rate-weighted N = 3 vector bound (δ > 0): ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ M Λ₀(δ)²/(1 - e^{-2δ}) ‖e^{δΨ} K^{1/2} x‖
for x ∈ P_L H and M ≥ |r_{s_τ}| √k_s e^{-δΨ(s)} on the admissible s ∉ box L -/
theorem norm_QL_RT_vec3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (hR3 : ∀ L, hRecoupling3 sixj three0 L) (h3 : ∀ x y z, three0 x y z ≠ 0 → adm x y z)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 < δ) (L : ℕ) (τ : Fin 3) (Λ0 : ℝ)
    (hΛ0 : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p ≤ Λ0)
    (M : ℝ) (hM : 0 ≤ M)
    (hrM : ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) →
      |rate 3 (s τ) J| * (Real.sqrt (kS 3 J s) * Real.exp (-(δ * Psi s))) ≤ M)
    (x : Lp ℝ 2 (mu3 3)) (hx : x ∈ Hinv 3) (hPx : PL 3 L x = x) :
    ‖QL 3 L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ ≤ M * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ)))) *
      Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2) := by
  have h3' : (2 : ℕ) ≤ 3 := by norm_num
  have hD : 0 < 1 - Real.exp (-(2 * δ)) := by
    have h := Real.exp_lt_exp.mpr (show -(2 * δ) < 0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (kS_posN h3' hJ s).le) (sq_nonneg _)
  have hsum := hasSum_QL_RT_gen h3' hJ (hAdmVanish_of_hRecoupling3 sixj three0 hR3)
    (fun s ha w hw => mult3 sixj three0 hR3 s ha w hw) (fun s ha => norm_eS3_adm sixj three0 hR3 ha) L τ x hx
  have hle : ‖QL 3 L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ ^ 2 ≤
      (M * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))))) ^ 2 * S := by
    refine hasSum_le_of_sum_le hsum fun G => ?_
    have hF : ∀ s ∈ G.filter (fun s => s ∉ box L ∧ adm (s 0) (s 1) (s 2)), s ∉ box L ∧ adm (s 0) (s 1) (s 2) :=
      fun s hs => (Finset.mem_filter.mp hs).2
    have hc := vec_core3W sixj three0 hR3 h3 hJ hδ L Λ0 hΛ0 x hx hPx (fun s => rate 3 (s τ) J) M hrM _ hF
    rw [← hS] at hc
    refine Eq.trans_le ?_ hc
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ box L
    · simp [hs]
    · by_cases ha : adm (s 0) (s 1) (s 2)
      · simp [hs, ha]
      · simp [hs, ha]
  have hsq : ‖QL 3 L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ ^ 2 ≤
      (M * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ)))) * Real.sqrt S) ^ 2 := by
    rw [mul_pow (M * (Λ0 ^ 2 / (1 - Real.exp (-(2 * δ))))), Real.sq_sqrt hS0]
    exact hle
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (mul_nonneg hM (div_nonneg (sq_nonneg _) hD.le)) (Real.sqrt_nonneg _)) hsq

/-- ★ the rate-weighted bound at δ = 0 (any N): ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ max(r_max, r_Q) √κ_Q^Δ e^{2J} ‖K^{1/2} x‖ for
x ∈ H (VecMode3's ‖Q_L R_τ K^{1/2} P_H‖ ≤ max(r_max, r_Q) √κ_Q^Δ and ‖V‖ ≤ e^{2J}) -/
theorem norm_QL_RT_vec0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) (τ : Fin 3) (rmax rQ : ℝ)
    (hrmax : ∀ l, l ≤ L → |rate N l J| ≤ rmax)
    (hrQ : ∀ l, L + 1 ≤ l → |rate N l J| * Real.sqrt (kConc N l J) ≤ rQ * Real.sqrt (kConc N (L + 1) J))
    (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    ‖QL N L (RKhalf N J τ (Vop N J (Khalf N J x)))‖ ≤
      max rmax rQ * (Real.sqrt (kapQtri N J L) * Real.exp (2 * J) * ‖Khalf N J x‖) := by
  have hv : Vop N J (Khalf N J x) ∈ Hinv N := Vop_mem J _ (Khalf_mem hN hJ x hx)
  have hm0 : 0 ≤ max rmax rQ := ((abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))).trans (le_max_left _ _)
  have heq : QL N L (RKhalf N J τ (Vop N J (Khalf N J x))) =
      (QL N L ∘L RKhalf N J τ ∘L PH N) (Vop N J (Khalf N J x)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, PH_of_mem _ hv]
  rw [heq]
  calc ‖(QL N L ∘L RKhalf N J τ ∘L PH N) (Vop N J (Khalf N J x))‖
      ≤ ‖QL N L ∘L RKhalf N J τ ∘L PH N‖ * ‖Vop N J (Khalf N J x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (max rmax rQ * Real.sqrt (kapQtri N J L)) * (Real.exp (2 * J) * ‖Khalf N J x‖) :=
        mul_le_mul (norm_QL_RKhalf_PH_le_rQ hN hJ hA L τ rmax rQ hrmax hrQ)
          ((Vop N J).le_of_opNorm_le (norm_Vop_le hJ.le) _) (norm_nonneg _) (mul_nonneg hm0 (Real.sqrt_nonneg _))
    _ = max rmax rQ * (Real.sqrt (kapQtri N J L) * Real.exp (2 * J) * ‖Khalf N J x‖) := by ring

/-- |r_{s_τ}| √k_s e^{-δΨ(s)} ≤ max(r_max, r_Q) G_Q(δ) on the admissible states above the cutoff (N = 3; 
rate_GQ_le with 4 → 3) -/
theorem rate_GQ_le3 {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (τ : Fin 3) (rmax rQ : ℝ)
    (hrmax : ∀ l, l ≤ L → |rate 3 l J| ≤ rmax)
    (hrQ : ∀ l, L + 1 ≤ l → |rate 3 l J| * Real.sqrt (kConc 3 l J) ≤ rQ * Real.sqrt (kConc 3 (L + 1) J))
    (s : Fin 3 → ℕ) (hs : s ∉ box L) (ha : adm (s 0) (s 1) (s 2)) :
    |rate 3 (s τ) J| * (Real.sqrt (kS 3 J s) * Real.exp (-(δ * Psi s))) ≤ max rmax rQ * GQ 3 J δ L := by
  have h1 := rate_sqrt_kS_le_tri (N := 3) (by norm_num) hJ L τ rmax rQ hrmax hrQ s hs ha
  have h2 : Real.exp (-(δ * Psi s)) ≤ Real.exp (-(2 * δ * ((L : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have := Psi_ge_of_not_box L s hs ha
    nlinarith
  have hm0 : 0 ≤ max rmax rQ := ((abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))).trans (le_max_left _ _)
  unfold GQ
  calc |rate 3 (s τ) J| * (Real.sqrt (kS 3 J s) * Real.exp (-(δ * Psi s)))
      = (|rate 3 (s τ) J| * Real.sqrt (kS 3 J s)) * Real.exp (-(δ * Psi s)) := by ring
    _ ≤ (max rmax rQ * Real.sqrt (kapQtri 3 J L)) * Real.exp (-(2 * δ * ((L : ℝ) + 1))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hm0 (Real.sqrt_nonneg _))
    _ = max rmax rQ * (Real.exp (-(2 * δ * ((L : ℝ) + 1))) * Real.sqrt (kapQtri 3 J L)) := by ring

end G2S4a
