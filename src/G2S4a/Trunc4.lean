/-
G2S4a.Trunc4 (Phase 2): certint6's op-mode truncation constants and the row-insertion operator above the cutoff
(proof of Theorem 6.6, tex l.1863-1868; certint6 `trunc_consts`, op mode).
- κ_Q = k_{L+1} k_0² bounds k_s above the box and κ_P = k_0³ inside (k_{ℓ+1} < k_ℓ: S2's `kConc_succ_lt`), so
  ‖Q_L T Q_L‖ ≤ e^{2J} κ_Q (tau_inf) and ‖Q_L T P_L‖ ≤ e^{2J} √(κ_P κ_Q) (cQ), and the same for T_X, T_Y, T_XY;
- R_τ K^{1/2} = Σ_s r_{s_τ} √k_s Π_s, so ‖Q_L R_τ K^{1/2}‖ ≤ sup_{s ∉ box L} |r_{s_τ}| √k_s (rQ);
- Q_L Π_s = 0 or Π_s; K^{1/2} = Σ' √k_s Π_s; the scalar tail of the character expansion.
-/
import G2S4a.Trunc3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### κ_Q and κ_P -/

theorem kConc_antitone (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Antitone fun l => kConc N l J :=
  antitone_nat_of_succ_le fun l => (kConc_succ_lt N hN l hJ).le

theorem kS_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (s : Fin 3 → ℕ) : 0 ≤ kS N J s :=
  Finset.prod_nonneg fun τ _ => kConc_nonneg' hN _ hJ

theorem sqrt_kS (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (s : Fin 3 → ℕ) : Real.sqrt (kS N J s) = ∏ τ, sqk N J (s τ) := by
  simp only [kS, sqk, Fin.prod_univ_three]
  rw [Real.sqrt_mul (mul_nonneg (kConc_nonneg' hN _ hJ) (kConc_nonneg' hN _ hJ)), Real.sqrt_mul (kConc_nonneg' hN _ hJ)]

theorem kS_le_kapP (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) : kS N J s ≤ kConc N 0 J ^ 3 := by
  have h0 : ∀ l, kConc N l J ≤ kConc N 0 J := fun l => kConc_antitone hN hJ (Nat.zero_le l)
  have hn : ∀ l, 0 ≤ kConc N l J := fun l => kConc_nonneg' hN l hJ.le
  calc kS N J s = ∏ τ, kConc N (s τ) J := rfl
    _ ≤ ∏ _τ : Fin 3, kConc N 0 J := Finset.prod_le_prod₀ (fun τ _ => hn _) (fun τ _ => h0 _)
    _ = kConc N 0 J ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem kS_le_kapQ (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (s : Fin 3 → ℕ) (hs : s ∉ box L) :
    kS N J s ≤ kConc N (L + 1) J * kConc N 0 J ^ 2 := by
  have h0 : ∀ l, kConc N l J ≤ kConc N 0 J := fun l => kConc_antitone hN hJ (Nat.zero_le l)
  have hn : ∀ l, 0 ≤ kConc N l J := fun l => kConc_nonneg' hN l hJ.le
  obtain ⟨τ, hτ⟩ : ∃ τ, L + 1 ≤ s τ := by
    by_contra hc
    push Not at hc
    apply hs
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]
    exact hc
  have hL : kConc N (s τ) J ≤ kConc N (L + 1) J := kConc_antitone hN hJ hτ
  have hsplit : kS N J s = kConc N (s τ) J * ∏ τ' ∈ Finset.univ.erase τ, kConc N (s τ') J :=
    (Finset.mul_prod_erase Finset.univ (fun τ' => kConc N (s τ') J) (Finset.mem_univ τ)).symm
  have hrest : ∏ τ' ∈ Finset.univ.erase τ, kConc N (s τ') J ≤ kConc N 0 J ^ 2 := by
    calc ∏ τ' ∈ Finset.univ.erase τ, kConc N (s τ') J ≤ ∏ _τ' ∈ Finset.univ.erase τ, kConc N 0 J :=
          Finset.prod_le_prod₀ (fun τ' _ => hn _) (fun τ' _ => h0 _)
      _ = kConc N 0 J ^ 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ, Fintype.card_fin]
  rw [hsplit]
  exact mul_le_mul hL hrest (Finset.prod_nonneg fun τ' _ => hn _) (hn _)

/-! ### The sandwich bounds -/

/-- ‖Q_L K^{1/2} M K^{1/2} Q_L‖ ≤ ‖M‖ κ_Q -/
theorem norm_QL_sandwich_QL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ)
    (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (κQ : ℝ) (hκQ : 0 ≤ κQ) (hk : ∀ s, s ∉ box L → kS N J s ≤ κQ) :
    ‖QL N L ∘L (Khalf N J ∘L M ∘L Khalf N J) ∘L QL N L‖ ≤ ‖M‖ * κQ := by
  have h : QL N L ∘L (Khalf N J ∘L M ∘L Khalf N J) ∘L QL N L =
      (QL N L ∘L Khalf N J) ∘L M ∘L (QL N L ∘L Khalf N J) := by
    ext1 x
    have hx := congrArg (fun A => A x) (Khalf_comp_QL hN hJ L)
    simp only [ContinuousLinearMap.comp_apply] at hx
    simp only [ContinuousLinearMap.comp_apply]
    rw [hx]
  rw [h]
  have hq := norm_QL_Khalf_le hN hJ L κQ hκQ hk
  calc ‖(QL N L ∘L Khalf N J) ∘L M ∘L (QL N L ∘L Khalf N J)‖
      ≤ ‖QL N L ∘L Khalf N J‖ * (‖M‖ * ‖QL N L ∘L Khalf N J‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt κQ * (‖M‖ * Real.sqrt κQ) := by gcongr
    _ = ‖M‖ * κQ := by
        rw [show Real.sqrt κQ * (‖M‖ * Real.sqrt κQ) = ‖M‖ * (Real.sqrt κQ * Real.sqrt κQ) by ring,
          Real.mul_self_sqrt hκQ]

/-- ‖Q_L K^{1/2} M K^{1/2} P_L‖ ≤ ‖M‖ √(κ_Q κ_P) -/
theorem norm_QL_sandwich_PL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ)
    (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (κQ κP : ℝ) (hκQ : 0 ≤ κQ) (hκP : 0 ≤ κP)
    (hkQ : ∀ s, s ∉ box L → kS N J s ≤ κQ) (hkP : ∀ s, s ∈ box L → kS N J s ≤ κP) :
    ‖QL N L ∘L (Khalf N J ∘L M ∘L Khalf N J) ∘L PL N L‖ ≤ ‖M‖ * Real.sqrt (κQ * κP) := by
  have hKP : Khalf N J ∘L PL N L = PL N L ∘L Khalf N J := by rw [Khalf_comp_PL hN hJ, PL_comp_Khalf hN hJ]
  have h : QL N L ∘L (Khalf N J ∘L M ∘L Khalf N J) ∘L PL N L =
      (QL N L ∘L Khalf N J) ∘L M ∘L (PL N L ∘L Khalf N J) := by
    ext1 x
    have hx := congrArg (fun A => A x) hKP
    simp only [ContinuousLinearMap.comp_apply] at hx
    simp only [ContinuousLinearMap.comp_apply]
    rw [hx]
  rw [h]
  have hq := norm_QL_Khalf_le hN hJ L κQ hκQ hkQ
  have hp := norm_PL_Khalf_le hN hJ L κP hκP hkP
  calc ‖(QL N L ∘L Khalf N J) ∘L M ∘L (PL N L ∘L Khalf N J)‖
      ≤ ‖QL N L ∘L Khalf N J‖ * (‖M‖ * ‖PL N L ∘L Khalf N J‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt κQ * (‖M‖ * Real.sqrt κP) := by gcongr
    _ = ‖M‖ * Real.sqrt (κQ * κP) := by rw [Real.sqrt_mul hκQ]; ring

theorem abs_vJ_le {J : ℝ} (hJ : 0 ≤ J) (x : Col N) : |vJ N J x| ≤ Real.exp (2 * J) := by
  simp only [vJ, ContinuousMap.coe_mk, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h1 := abs_dot_le (x 0) (x 1)
  have h2 := abs_dot_le (x 1) (x 2)
  unfold Xf Yf
  nlinarith [abs_le.mp h1, abs_le.mp h2]

theorem norm_mop_vJ_mul_le {J : ℝ} (hJ : 0 ≤ J) (g : C(Col N, ℝ)) (hg : ∀ x, |g x| ≤ 1) :
    ‖mop (mu3 N) (vJ N J * g)‖ ≤ Real.exp (2 * J) := by
  refine (norm_mop_le _).trans ((ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_)
  rw [ContinuousMap.mul_apply, Real.norm_eq_abs, abs_mul]
  calc |vJ N J x| * |g x| ≤ Real.exp (2 * J) * 1 :=
        mul_le_mul (abs_vJ_le hJ x) (hg x) (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * J) := mul_one _

theorem norm_XVop_le {J : ℝ} (hJ : 0 ≤ J) : ‖XVop N J‖ ≤ Real.exp (2 * J) :=
  norm_mop_vJ_mul_le hJ (XC N) fun x => abs_dot_le (x 0) (x 1)

theorem norm_YVop_le {J : ℝ} (hJ : 0 ≤ J) : ‖YVop N J‖ ≤ Real.exp (2 * J) :=
  norm_mop_vJ_mul_le hJ (YC N) fun x => abs_dot_le (x 1) (x 2)

theorem norm_XYVop_le {J : ℝ} (hJ : 0 ≤ J) : ‖XYVop N J‖ ≤ Real.exp (2 * J) := by
  have h := norm_mop_vJ_mul_le hJ (XC N * YC N) fun x => by
    rw [ContinuousMap.mul_apply, abs_mul]
    calc |dot (x 0) (x 1)| * |dot (x 1) (x 2)| ≤ 1 * 1 :=
          mul_le_mul (abs_dot_le (x 0) (x 1)) (abs_dot_le (x 1) (x 2)) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  rw [← mul_assoc] at h
  exact h

/-! ### The op-mode constants (certint6 tau_inf, cQ) -/

theorem kapQ_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) : 0 ≤ kConc N (L + 1) J * kConc N 0 J ^ 2 :=
  mul_nonneg (kConc_nonneg' hN _ hJ.le) (sq_nonneg _)

theorem norm_QL_sandwich_QL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ)
    (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hM : ‖M‖ ≤ Real.exp (2 * J)) :
    ‖QL N L ∘L (Khalf N J ∘L M ∘L Khalf N J) ∘L QL N L‖ ≤ Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2) :=
  (norm_QL_sandwich_QL_le hN hJ L M _ (kapQ_nonneg hN hJ L) fun s hs => kS_le_kapQ hN hJ L s hs).trans
    (mul_le_mul_of_nonneg_right hM (kapQ_nonneg hN hJ L))

theorem norm_QL_sandwich_PL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ)
    (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hM : ‖M‖ ≤ Real.exp (2 * J)) :
    ‖QL N L ∘L (Khalf N J ∘L M ∘L Khalf N J) ∘L PL N L‖ ≤
      Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * (kConc N (L + 1) J * kConc N 0 J ^ 2)) := by
  have hκP : 0 ≤ kConc N 0 J ^ 3 := pow_nonneg (kConc_nonneg' hN _ hJ.le) 3
  have h := norm_QL_sandwich_PL_le hN hJ L M _ _ (kapQ_nonneg hN hJ L) hκP (fun s hs => kS_le_kapQ hN hJ L s hs)
    (fun s _ => kS_le_kapP hN hJ s)
  rw [mul_comm (kConc N 0 J ^ 3)]
  exact h.trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))

/-- ★ certint6 tau_inf (op): ‖Q_L T Q_L‖ ≤ e^{2J} k_{L+1} k_0² -/
theorem norm_QL_Top_QL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L Top N J ∘L QL N L‖ ≤ Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2) :=
  norm_QL_sandwich_QL_le_op hN hJ L (Vop N J) (norm_Vop_le hJ.le)

/-- ★ certint6 cQ (op): ‖Q_L T P_L‖ ≤ e^{2J} √(k_0³ k_{L+1} k_0²) -/
theorem norm_QL_Top_PL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L Top N J ∘L PL N L‖ ≤
      Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * (kConc N (L + 1) J * kConc N 0 J ^ 2)) :=
  norm_QL_sandwich_PL_le_op hN hJ L (Vop N J) (norm_Vop_le hJ.le)

theorem norm_QL_TX_QL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L TX N J ∘L QL N L‖ ≤ Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2) :=
  norm_QL_sandwich_QL_le_op hN hJ L (XVop N J) (norm_XVop_le hJ.le)

theorem norm_QL_TX_PL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L TX N J ∘L PL N L‖ ≤
      Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * (kConc N (L + 1) J * kConc N 0 J ^ 2)) :=
  norm_QL_sandwich_PL_le_op hN hJ L (XVop N J) (norm_XVop_le hJ.le)

theorem norm_QL_TY_QL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L TY N J ∘L QL N L‖ ≤ Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2) :=
  norm_QL_sandwich_QL_le_op hN hJ L (YVop N J) (norm_YVop_le hJ.le)

theorem norm_QL_TY_PL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L TY N J ∘L PL N L‖ ≤
      Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * (kConc N (L + 1) J * kConc N 0 J ^ 2)) :=
  norm_QL_sandwich_PL_le_op hN hJ L (YVop N J) (norm_YVop_le hJ.le)

theorem norm_QL_TXY_QL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L TXY N J ∘L QL N L‖ ≤ Real.exp (2 * J) * (kConc N (L + 1) J * kConc N 0 J ^ 2) :=
  norm_QL_sandwich_QL_le_op hN hJ L (XYVop N J) (norm_XYVop_le hJ.le)

theorem norm_QL_TXY_PL_le_op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖QL N L ∘L TXY N J ∘L PL N L‖ ≤
      Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * (kConc N (L + 1) J * kConc N 0 J ^ 2)) :=
  norm_QL_sandwich_PL_le_op hN hJ L (XYVop N J) (norm_XYVop_le hJ.le)

/-- INTERFACE v1's `Khalf_eq_tsum` -/
theorem Khalf_eq_tsum (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Khalf N J = ∑' s, Real.sqrt (kS N J s) • PiS N s :=
  (hasSum_Khalf hN hJ).tsum_eq.symm

/-! ### R_τ K^{1/2} = Σ_s r_{s_τ} √k_s Π_s -/

/-- the row coefficients of `kerC N J S`: r_ℓ √k_ℓ in the rows of S, √k_ℓ in the others -/
def rowCoef (N : ℕ) (J : ℝ) (S : Finset (Fin 3)) (τ : Fin 3) (l : ℕ) : ℝ :=
  if τ ∈ S then rsk N J l else sqk N J l

theorem hasSum_kerC (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S : Finset (Fin 3)) :
    HasSum (fun s : Fin 3 → ℕ => (∏ τ, rowCoef N J S τ (s τ)) • PiS N s) (kop (mu3 N) (kerC N J S)) := by
  have hsum : ∀ τ, Summable fun l => |rowCoef N J S τ l| * dConc N l := by
    intro τ
    unfold rowCoef
    by_cases h : τ ∈ S
    · simp only [h, if_true]; exact summable_rsk hN hJ
    · simp only [h, if_false]; exact summable_sqk hN hJ.le
  have hnorm : Summable fun s : Fin 3 → ℕ => ‖(∏ τ, rowCoef N J S τ (s τ)) • zonalSC N s‖ := by
    have hp := hasSum_prod_three (fun τ l => |rowCoef N J S τ l| * dConc N l)
      (fun τ => (hsum τ).congr fun l => by
        rw [Real.norm_eq_abs (|rowCoef N J S τ l| * dConc N l),
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN l).le)])
    refine Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => ?_) hp.summable
    rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    calc (∏ τ, |rowCoef N J S τ (s τ)|) * ‖zonalSC N s‖ ≤ (∏ τ, |rowCoef N J S τ (s τ)|) * ∏ τ, dConc N (s τ) :=
          mul_le_mul_of_nonneg_left (norm_zonalSC_le hN s) (Finset.prod_nonneg fun τ _ => abs_nonneg _)
      _ = ∏ τ, |rowCoef N J S τ (s τ)| * dConc N (s τ) := by rw [← Finset.prod_mul_distrib]
  obtain ⟨F, hF⟩ := hnorm.of_norm
  have hFk : F = kerC N J S := by
    ext p
    have hp := hF.map (ContinuousMap.evalCLM ℝ p) (ContinuousMap.evalCLM ℝ p).continuous
    have hp2 := hasSum_prod_three (fun τ l => rowCoef N J S τ l * zonal N l (p.1 τ) (p.2 τ))
      (fun τ => by
        refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) (hsum τ)
        rw [norm_mul, Real.norm_eq_abs (rowCoef N J S τ l)]
        exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_zonal_le hN _ _ _) (abs_nonneg _))
    have hrow : ∀ τ, ∑' l, rowCoef N J S τ l * zonal N l (p.1 τ) (p.2 τ) = rowK N J S τ (p.1 τ) (p.2 τ) := by
      intro τ
      by_cases h : τ ∈ S
      · simp only [rowCoef, rowK, h, if_true, gRate, zser]
      · simp only [rowCoef, rowK, h, if_false, gHalf, zser]
    rw [kerC_apply hN hJ]
    simp only [kerFn, ← hrow]
    refine hp.unique (hp2.congr_fun fun s => ?_)
    simp only [Function.comp, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, zonalSC,
      ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  rw [hFk] at hF
  have h := hF.map (kopL (mu3 N)) (kopL (mu3 N)).continuous
  have e2 : (⇑(kopL (mu3 N)) ∘ fun s => (∏ τ, rowCoef N J S τ (s τ)) • zonalSC N s) =
      fun s => (∏ τ, rowCoef N J S τ (s τ)) • PiS N s := by
    funext s
    simp only [Function.comp_apply, map_smul, kopL_apply, PiS]
  rw [e2, kopL_apply] at h
  exact h

theorem prod_rowCoef_single (J : ℝ) (τ : Fin 3) (s : Fin 3 → ℕ) :
    ∏ τ', rowCoef N J {τ} τ' (s τ') = rate N (s τ) J * ∏ τ', sqk N J (s τ') := by
  have h : ∀ τ', rowCoef N J {τ} τ' (s τ') = (if τ' = τ then rate N (s τ') J else 1) * sqk N J (s τ') := by
    intro τ'
    by_cases h : τ' = τ
    · subst h
      simp [rowCoef, rsk, sqk]
    · simp [rowCoef, h]
  rw [Finset.prod_congr rfl fun τ' _ => h τ', Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ τ)]

/-- ★ R_τ K^{1/2} = Σ_s r_{s_τ} √k_s Π_s (operator norm) -/
theorem hasSum_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) :
    HasSum (fun s : Fin 3 → ℕ => (rate N (s τ) J * Real.sqrt (kS N J s)) • PiS N s) (RKhalf N J τ) :=
  (hasSum_kerC hN hJ {τ}).congr_fun fun s => by rw [sqrt_kS hN hJ.le, prod_rowCoef_single]

/-! ### Q_L on the projections -/

theorem QL_PiS (hN : 2 ≤ N) (L : ℕ) (s : Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 N)) :
    QL N L (PiS N s x) = if s ∈ box L then 0 else PiS N s x := by
  have h1 : ∀ s', PiS N s' (PiS N s x) = if s' = s then PiS N s x else 0 := by
    intro s'
    rw [← ContinuousLinearMap.comp_apply, PiS_comp hN]
    split_ifs with h
    · rw [h]
    · rfl
  have hP : PL N L (PiS N s x) = if s ∈ box L then PiS N s x else 0 := by
    simp only [PL, ContinuousLinearMap.sum_apply, h1]
    exact Finset.sum_ite_eq' (box L) s (fun _ => PiS N s x)
  simp only [QL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hP]
  split_ifs <;> simp

theorem QL_comp_PiS (hN : 2 ≤ N) (L : ℕ) (s : Fin 3 → ℕ) :
    QL N L ∘L PiS N s = if s ∈ box L then 0 else PiS N s := by
  ext1 x
  rw [ContinuousLinearMap.comp_apply, QL_PiS hN]
  split_ifs <;> simp

theorem hasSum_QL_comp (hN : 2 ≤ N) (L : ℕ) (c : (Fin 3 → ℕ) → ℝ) (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (hA : HasSum (fun s => c s • PiS N s) A) :
    HasSum (fun s => (if s ∈ box L then 0 else c s) • PiS N s) (QL N L ∘L A) := by
  have h := hA.map (ContinuousLinearMap.compL ℝ (Lp ℝ 2 (mu3 N)) (Lp ℝ 2 (mu3 N)) (Lp ℝ 2 (mu3 N)) (QL N L))
    (ContinuousLinearMap.continuous _)
  rw [ContinuousLinearMap.compL_apply] at h
  refine h.congr_fun fun s => ?_
  rw [Function.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_smul, QL_comp_PiS hN]
  split_ifs <;> simp

/-- ★ certint6 rQ: ‖Q_L R_τ K^{1/2}‖ ≤ M when |r_{s_τ}| √k_s ≤ M for every s ∉ box L -/
theorem norm_QL_RKhalf_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (τ : Fin 3) (M : ℝ) (hM : 0 ≤ M)
    (hk : ∀ s, s ∉ box L → |rate N (s τ) J| * Real.sqrt (kS N J s) ≤ M) : ‖QL N L ∘L RKhalf N J τ‖ ≤ M := by
  refine norm_diag_le hN _ _ (hasSum_QL_comp hN L _ _ (hasSum_RKhalf hN hJ τ)) M hM fun s => ?_
  split_ifs with h
  · simpa using hM
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hk s h

/-! ### The scalar tail of the character expansion -/

/-- |e^{J x·y} - Σ_{a ≤ A} k_a Π_a(x, y)| ≤ Σ_{a > A} |k_a| d_a (INTERFACE v1 `vertical_tail`) -/
theorem vertical_tail (hN : 2 ≤ N) (J : ℝ) (A : ℕ) (x y : Sph N) :
    |Real.exp (J * dot x y) - ∑ a ∈ Finset.range (A + 1), kConc N a J * zonal N a x y| ≤
      ∑' a, if a ∈ Finset.range (A + 1) then 0 else |kConc N a J| * dConc N a := by
  have h1 := exp_dot_hasSum hN J x y
  have h2 : HasSum (fun a => if a ∈ Finset.range (A + 1) then kConc N a J * zonal N a x y else 0)
      (∑ a ∈ Finset.range (A + 1), (if a ∈ Finset.range (A + 1) then kConc N a J * zonal N a x y else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun a ha => by simp [ha])
  rw [Finset.sum_ite_of_true (fun a ha => ha)] at h2
  have h3 := h1.sub h2
  have hb : Summable fun a => if a ∈ Finset.range (A + 1) then (0 : ℝ) else |kConc N a J| * dConc N a := by
    refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (summable_kConc_dConc hN J)
    · split_ifs
      · exact le_rfl
      · exact summable_kConc_dConc_nonneg hN J a
    · split_ifs
      · exact summable_kConc_dConc_nonneg hN J a
      · exact le_rfl
  have h4 := h3.norm_le_of_bounded hb.hasSum fun a => by
    by_cases ha : a ∈ Finset.range (A + 1)
    · simp [ha]
    · simp only [ha, if_false, sub_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_zonal_le hN a x y) (abs_nonneg _)
  rwa [Real.norm_eq_abs] at h4

end G2S4a
