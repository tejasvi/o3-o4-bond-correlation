/- generated from G2SJ3.CertS5RS 62953c76 -/
/- generated from CertS5R.lean 75408bf7; hand patches follow (small-J S10 port) -/
/-
G2SJ3.CertS5RS, N = 3 proofs ported to the small-J world): H2-SJ,
stmt_S5_rLeakH_SJ3 (StmtsS10a), from CertS5R. With M = max rmax rQ, κ the tri constant and J = J0S + t:
- Q (R K^{1/2} V K^{1/2} P_H) P_L = (Q R K^{1/2} P_H) V (K^{1/2} P_L): ‖·‖ ≤ M e^{2J} √(k0³ κ), the tri branch of cQs with the
  S4 row cQ (s3_cq_row) and the scale;
- the square-root branch (rleak_sqrt_le, generic): ‖·‖ ≤ M √κ √(e^{2J} ‖P S0 P‖), with s e^{2J} κ ≤ τ_s (the S4 row
  tauInf, s3_tau_row) and s ‖P S0 P‖ ≤ lam1Sup + epsVs (CertS5VS s3_psp_le): the stage-5 branch √((lam1Sup + epsVs) τ_s);
- Q (R K^{1/2} V K^{1/2}) Q P_H = (Q R K^{1/2} P_H) V (Q K^{1/2} P_H): ‖·‖ ≤ M e^{2J} κ, the τ part.
-/
import G2NumX.CertS5VS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

section Generic

variable {N : ℕ}

theorem mem_of_PH_eq {v : Lp ℝ 2 (mu3 N)} (h : PH N v = v) : v ∈ Hinv N := by
  rw [← h]
  exact PH_mem v

/-- ‖R K^{1/2} Q y‖ ≤ ‖Q R K^{1/2} P_H‖ ‖y‖ on H (self-adjoint pairing) -/
theorem norm_RKhalf_QL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (τ : Fin 3) (y : Lp ℝ 2 (mu3 N))
    (hy : y ∈ Hinv N) : ‖RKhalf N J τ (QL N L y)‖ ≤ ‖QL N L ∘L RKhalf N J τ ∘L PH N‖ * ‖y‖ := by
  obtain ⟨w, hw⟩ : ∃ w, w = RKhalf N J τ (QL N L y) := ⟨_, rfl⟩
  rw [← hw]
  have hQyH : QL N L y ∈ Hinv N := mem_of_PH_eq (by rw [PH_QL, PH_of_mem _ hy])
  have hwH : PH N w = w := by rw [hw]; exact PH_of_mem _ (RKhalf_mem hN hJ τ _ hQyH)
  have h1 : ‖w‖ * ‖w‖ ≤ (‖QL N L ∘L RKhalf N J τ ∘L PH N‖ * ‖y‖) * ‖w‖ := by
    calc ‖w‖ * ‖w‖ = ⟪w, w⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; ring
      _ = ⟪QL N L y, RKhalf N J τ w⟫_ℝ := by
          nth_rewrite 1 [hw]
          exact sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ) _ _
      _ = ⟪y, QL N L (RKhalf N J τ w)⟫_ℝ := QL_inner L y _
      _ = ⟪y, (QL N L ∘L RKhalf N J τ ∘L PH N) w⟫_ℝ := by
          simp only [ContinuousLinearMap.comp_apply, hwH]
      _ ≤ ‖y‖ * ‖(QL N L ∘L RKhalf N J τ ∘L PH N) w‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖QL N L ∘L RKhalf N J τ ∘L PH N‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖QL N L ∘L RKhalf N J τ ∘L PH N‖ * ‖y‖) * ‖w‖ := by ring
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_right h1 hpos

/-- ★ the square-root branch of the rate-weighted leak on H -/
theorem rleak_sqrt_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (τ : Fin 3) (M : ℝ)
    (hM : ‖QL N L ∘L RKhalf N J τ ∘L PH N‖ ≤ M) :
    ‖QL N L ∘L (RKhalf N J τ ∘L Vop N J ∘L Khalf N J ∘L PH N) ∘L PL N L‖ ≤
      M * Real.sqrt (Real.exp (2 * J) * ‖PL N L ∘L S0op N J ∘L PL N L‖) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM
  have hPsa := PL_isSelfAdjoint (N := N) L
  have hV0 : 0 ≤ Real.exp (2 * J) := (Real.exp_pos _).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (Real.sqrt_nonneg _)) fun x => ?_
  obtain ⟨g, hg⟩ : ∃ g, g = PH N (PL N L x) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = QL N L (RKhalf N J τ (Vop N J (Khalf N J g))) := ⟨_, rfl⟩
  have hAx : (QL N L ∘L (RKhalf N J τ ∘L Vop N J ∘L Khalf N J ∘L PH N) ∘L PL N L) x = y := by
    rw [hy, hg]
    rfl
  rw [hAx]
  have hgH : g ∈ Hinv N := by rw [hg]; exact PH_mem _
  have hKg : Khalf N J g ∈ Hinv N := Khalf_mem hN hJ g hgH
  have hVKg : Vop N J (Khalf N J g) ∈ Hinv N := mem_of_PH_eq (by rw [Vop_comm_PH, PH_of_mem _ hKg])
  have hRVKg : RKhalf N J τ (Vop N J (Khalf N J g)) ∈ Hinv N := RKhalf_mem hN hJ τ _ hVKg
  have hyH : y ∈ Hinv N := mem_of_PH_eq (by rw [hy, PH_QL, PH_of_mem _ hRVKg])
  have hQy : QL N L y = y := by rw [hy, QL_QL hN]
  -- V = V^{1/2} V^{1/2}
  have hVsq : ∀ u v : Lp ℝ 2 (mu3 N), ⟪u, Vop N J v⟫_ℝ = ⟪mop (mu3 N) (vh N J) u, mop (mu3 N) (vh N J) v⟫_ℝ := by
    intro u v
    have e : Vop N J = mop (mu3 N) (vh N J) ∘L mop (mu3 N) (vh N J) := by
      rw [mop_comp_mop, vh_mul_vh]
      rfl
    rw [e, ContinuousLinearMap.comp_apply, ← sa_inner _ (mop_isSelfAdjoint _ (vh N J))]
  have hnorm : ∀ u : Lp ℝ 2 (mu3 N), ‖mop (mu3 N) (vh N J) u‖ ^ 2 = ⟪u, Vop N J u⟫_ℝ := by
    intro u
    rw [hVsq, real_inner_self_eq_norm_sq]
  -- the two factors
  obtain ⟨a, ha⟩ : ∃ a, a = RKhalf N J τ y := ⟨_, rfl⟩
  have hb2 : ‖mop (mu3 N) (vh N J) (Khalf N J g)‖ ^ 2 ≤ ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ ^ 2 := by
    rw [hnorm, sa_inner _ (Khalf_isSelfAdjoint hN hJ)]
    have e1 : Khalf N J (Vop N J (Khalf N J g)) = S0op N J g := by
      show Khalf N J (Vop N J (Khalf N J g)) = Top N J (PH N g)
      rw [PH_of_mem _ hgH]
      rfl
    have hgu : g = PL N L (PH N x) := by rw [hg, PL_comm_PH]
    have e2 : ⟪g, S0op N J g⟫_ℝ = ⟪PH N x, (PL N L ∘L S0op N J ∘L PL N L) (PH N x)⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hgu, ← sa_inner _ hPsa, ← hgu]
    rw [e1, e2]
    calc ⟪PH N x, (PL N L ∘L S0op N J ∘L PL N L) (PH N x)⟫_ℝ
        ≤ ‖PH N x‖ * ‖(PL N L ∘L S0op N J ∘L PL N L) (PH N x)‖ := real_inner_le_norm _ _
      _ ≤ ‖PH N x‖ * (‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖PH N x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖PH N x‖ ^ 2 := by ring
      _ ≤ ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_PH_le x) 2) (norm_nonneg _)
  have ha2 : ‖mop (mu3 N) (vh N J) a‖ ^ 2 ≤ Real.exp (2 * J) * (M * ‖y‖) ^ 2 := by
    have haM : ‖a‖ ≤ M * ‖y‖ := by
      have h := norm_RKhalf_QL_le hN hJ L τ y hyH
      rw [hQy] at h
      rw [ha]
      exact h.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    rw [hnorm]
    calc ⟪a, Vop N J a⟫_ℝ ≤ ‖a‖ * ‖Vop N J a‖ := real_inner_le_norm _ _
      _ ≤ ‖a‖ * (‖Vop N J‖ * ‖a‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖Vop N J‖ * ‖a‖ ^ 2 := by ring
      _ ≤ Real.exp (2 * J) * (M * ‖y‖) ^ 2 :=
          mul_le_mul (norm_Vop_le hJ.le) (pow_le_pow_left₀ (norm_nonneg _) haM 2) (sq_nonneg _) hV0
  have hb : ‖mop (mu3 N) (vh N J) (Khalf N J g)‖ ≤ Real.sqrt ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ := by
    have := Real.sqrt_le_sqrt hb2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have ha' : ‖mop (mu3 N) (vh N J) a‖ ≤ Real.sqrt (Real.exp (2 * J)) * (M * ‖y‖) := by
    have := Real.sqrt_le_sqrt ha2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hV0, Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg _))] at this
  have hmain : ‖y‖ * ‖y‖ ≤ (M * Real.sqrt (Real.exp (2 * J) * ‖PL N L ∘L S0op N J ∘L PL N L‖) * ‖x‖) * ‖y‖ := by
    calc ‖y‖ * ‖y‖ = ⟪y, y⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; ring
      _ = ⟪y, QL N L (RKhalf N J τ (Vop N J (Khalf N J g)))⟫_ℝ := by nth_rewrite 2 [hy]; rfl
      _ = ⟪QL N L y, RKhalf N J τ (Vop N J (Khalf N J g))⟫_ℝ := (QL_inner L y _).symm
      _ = ⟪a, Vop N J (Khalf N J g)⟫_ℝ := by
          rw [hQy, ha]
          exact (sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ) _ _).symm
      _ = ⟪mop (mu3 N) (vh N J) a, mop (mu3 N) (vh N J) (Khalf N J g)⟫_ℝ := hVsq _ _
      _ ≤ ‖mop (mu3 N) (vh N J) a‖ * ‖mop (mu3 N) (vh N J) (Khalf N J g)‖ := real_inner_le_norm _ _
      _ ≤ (Real.sqrt (Real.exp (2 * J)) * (M * ‖y‖)) * (Real.sqrt ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖) :=
          mul_le_mul ha' hb (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM0 (norm_nonneg _)))
      _ = (M * Real.sqrt (Real.exp (2 * J) * ‖PL N L ∘L S0op N J ∘L PL N L‖) * ‖x‖) * ‖y‖ := by
          rw [Real.sqrt_mul hV0]
          ring
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hM0 (Real.sqrt_nonneg _)) (norm_nonneg _)
  · exact le_of_mul_le_mul_right hmain hpos

end Generic

/-- the S4 row cQ at t: e^{2J} √(k0³ κ^tri) ≤ cQ/2^Q (κ^Δ ≤ κ^op; P5.norm_QP_le) -/
theorem s3_cq_row (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) {t : ℝ} (hI : InI iv t) :
    Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L) ≤
      ((tcOf iv).cQ : ℝ) / 2 ^ Q := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH hI
  have hk := kapQtri_le_kapQ (N := 3) (by norm_num) hJ iv.L
  have hk0 : 0 ≤ kConc 3 0 (J0S3 iv + t) ^ 3 := pow_nonneg (kConc_nonneg' (N := 3) (by norm_num) 0 hJ.le) 3
  have hrow := h4.2.2.2.2.2.2.2.2.1 iv _ (P5.hypS_of hH) (P5.tc_ok htr) _ (P5.ivl_of hH hI)
  rw [← P14.tcOf_eq] at hrow
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hk0)) (Real.exp_pos _).le).trans hrow

/-- the S4 row tauInf at t: e^{2J} κ^tri ≤ tauInf/2^Q (κ^Δ ≤ κ^op; P5.norm_QQ_le) -/
theorem s3_tau_row (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) {t : ℝ} (hI : InI iv t) :
    Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L ≤ ((tcOf iv).tauInf : ℝ) / 2 ^ Q := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH hI
  have hk := kapQtri_le_kapQ (N := 3) (by norm_num) hJ iv.L
  have hrow := h4.2.2.2.2.2.2.2.1 iv _ (P5.hypS_of hH) (P5.tc_ok htr) _ (P5.ivl_of hH hI)
  rw [← P14.tcOf_eq] at hrow
  exact (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans hrow

/-- ★ H2-SJ from the S0b, S1, S2 and S4 rows -/
theorem stmt_S5_rLeakH_SJ3_of (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5) :
    stmt_S5_rLeakH_SJ3 := by
  intro iv hH hX hfr hpt hgp htr hs1 _hs2 hord t ht τ rmax rQ hrmax hrQ
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH ht
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < P5.sF iv t := P5.sF_pos hcR t
  have hsc : P5.sF iv t ≤ ((s5Of iv).sc : ℝ) / 2 ^ Q := P14.sc_ge hcR ht
  have hA := hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hH.2.1
  -- s ‖P S0 P‖ ≤ lam1Sup + epsVs (CertS5VS)
  have hP0 := s3_PSP_le h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht
  -- the constants
  have hN : 2 ≤ 3 := by norm_num
  have hM0 : 0 ≤ max rmax rQ := le_trans (le_trans (abs_nonneg _) (hrmax 0 (Nat.zero_le _))) (le_max_left _ _)
  have hκ := kapQtri_nonneg hN hJ iv.L (N := 3)
  have hk3 : 0 ≤ kConc 3 0 (J0S3 iv + t) ^ 3 := pow_nonneg (kConc_nonneg' hN 0 hJ.le) 3
  have hE0 : 0 ≤ Real.exp (2 * (J0S3 iv + t)) := (Real.exp_pos _).le
  have hRQ := norm_QL_RKhalf_PH_le_rQ hN hJ hA iv.L τ rmax rQ hrmax hrQ
  have hV := norm_Vop_le (N := 3) hJ.le
  -- the first operator
  have eA : QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L
      Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L =
      (QL 3 iv.L ∘L RKhalf 3 (J0S3 iv + t) τ ∘L PH 3) ∘L Vop 3 (J0S3 iv + t) ∘L
        (Khalf 3 (J0S3 iv + t) ∘L PL 3 iv.L) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [Vop_comm_PH, Khalf_comm_PH hN hJ]
  have hA1 : ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L
      Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) *
        Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L)) := by
    rw [eA]
    calc ‖(QL 3 iv.L ∘L RKhalf 3 (J0S3 iv + t) τ ∘L PH 3) ∘L Vop 3 (J0S3 iv + t) ∘L
          (Khalf 3 (J0S3 iv + t) ∘L PL 3 iv.L)‖
        ≤ ‖QL 3 iv.L ∘L RKhalf 3 (J0S3 iv + t) τ ∘L PH 3‖ *
            (‖Vop 3 (J0S3 iv + t)‖ * ‖Khalf 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (max rmax rQ * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) *
            (Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3)) :=
          mul_le_mul hRQ (mul_le_mul hV (norm_Khalf_PL_le hN hJ iv.L) (norm_nonneg _) hE0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) *
            Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L)) := by
          rw [Real.sqrt_mul hk3]
          ring
  have hA2 := rleak_sqrt_le hN hJ iv.L τ _ hRQ
  -- the second operator
  have hKQ : ∀ y, Khalf 3 (J0S3 iv + t) (QL 3 iv.L y) = QL 3 iv.L (Khalf 3 (J0S3 iv + t) y) :=
    fun y => by
      have := congrArg (fun A => A y) (Khalf_comp_QL hN hJ iv.L)
      simpa using this
  have hPP : ∀ y, PH 3 (PH 3 y) = PH 3 y := fun y => PH_of_mem _ (PH_mem y)
  have eB : QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L
      Khalf 3 (J0S3 iv + t)) ∘L QL 3 iv.L ∘L PH 3 =
      (QL 3 iv.L ∘L RKhalf 3 (J0S3 iv + t) τ ∘L PH 3) ∘L Vop 3 (J0S3 iv + t) ∘L
        (QL 3 iv.L ∘L Khalf 3 (J0S3 iv + t) ∘L PH 3) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [hKQ, Vop_comm_PH, PH_QL, Khalf_comm_PH hN hJ, hPP]
  have hB : ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L
      Khalf 3 (J0S3 iv + t)) ∘L QL 3 iv.L ∘L PH 3‖ ≤
      max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L) := by
    rw [eB]
    calc ‖(QL 3 iv.L ∘L RKhalf 3 (J0S3 iv + t) τ ∘L PH 3) ∘L Vop 3 (J0S3 iv + t) ∘L
          (QL 3 iv.L ∘L Khalf 3 (J0S3 iv + t) ∘L PH 3)‖
        ≤ ‖QL 3 iv.L ∘L RKhalf 3 (J0S3 iv + t) τ ∘L PH 3‖ *
            (‖Vop 3 (J0S3 iv + t)‖ * ‖QL 3 iv.L ∘L Khalf 3 (J0S3 iv + t) ∘L PH 3‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (max rmax rQ * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) *
            (Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) :=
          mul_le_mul hRQ (mul_le_mul hV (norm_QL_Khalf_PH_le hN hJ hA iv.L) (norm_nonneg _) hE0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L) := by
          rw [show (max rmax rQ * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) *
              (Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) =
              max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) *
                (Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L) *
                  Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L))) by ring, Real.mul_self_sqrt hκ]
  -- the scale
  have hcqJ := s3_cq_row h4 hH htr ht
  have htauJ := s3_tau_row h4 hH htr ht
  have hW0 : 0 ≤ Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L :=
    mul_nonneg hE0 hκ
  have hX0 : 0 ≤ Real.exp (2 * (J0S3 iv + t)) *
      Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L) :=
    mul_nonneg hE0 (Real.sqrt_nonneg _)
  have hsX := P5.umul_scale _ _ _ _ hs.le hsc hX0 hcqJ
  have hsW' : P5.sF iv t * (Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L) ≤
      (tausOf iv : ℝ) / 2 ^ Q := by
    rw [P5.taus_eq]
    exact P5.umul_scale _ _ _ _ hs.le hsc hW0 htauJ
  have hsW : P5.sF iv t * (Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L) ≤
      ((s5Of iv).taus : ℝ) / 2 ^ Q := hsW'
  -- the first bound, both branches
  have hA1s : P5.sF iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L
      Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      max rmax rQ * ((umul (tcOf iv).cQ (s5Of iv).sc : ℝ) / 2 ^ Q) := by
    calc _ ≤ P5.sF iv t * (max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) *
            Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L))) :=
          mul_le_mul_of_nonneg_left hA1 hs.le
      _ = max rmax rQ * (P5.sF iv t * (Real.exp (2 * (J0S3 iv + t)) *
            Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsX hM0
  have hA2s : P5.sF iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L
      Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      max rmax rQ * (((SI.sqrt (SI.pt (P5.lam1R iv + (s5Of iv).epsVs) * SI.pt (s5Of iv).taus)).hi : ℝ) / 2 ^ Q) := by
    have e : P5.sF iv t * ((max rmax rQ * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) *
        Real.sqrt (Real.exp (2 * (J0S3 iv + t)) *
          ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖)) =
        max rmax rQ * Real.sqrt ((P5.sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
          (P5.sF iv t * (Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L))) := by
      rw [show (P5.sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
          (P5.sF iv t * (Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L)) =
          (P5.sF iv t * P5.sF iv t) * (kapQtri 3 (J0S3 iv + t) iv.L *
            (Real.exp (2 * (J0S3 iv + t)) *
              ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖)) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le, Real.sqrt_mul hκ]
      ring
    calc _ ≤ P5.sF iv t * ((max rmax rQ * Real.sqrt (kapQtri 3 (J0S3 iv + t) iv.L)) *
            Real.sqrt (Real.exp (2 * (J0S3 iv + t)) *
              ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖)) :=
          mul_le_mul_of_nonneg_left hA2 hs.le
      _ = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left (P5.sq_gen _ _ _ _ (mul_nonneg hs.le (norm_nonneg _))
            (mul_nonneg hs.le hW0) hP0 hsW) hM0
  refine ⟨?_, ?_⟩
  · show P5.sF iv t * _ ≤ _
    rw [P5.cQs_eq, Int.cast_min, ← min_div_div_right hQp.le, mul_min_of_nonneg _ _ hM0]
    exact le_min hA1s hA2s
  · show P5.sF iv t * _ ≤ _
    calc _ ≤ P5.sF iv t * (max rmax rQ * (Real.exp (2 * (J0S3 iv + t)) *
            kapQtri 3 (J0S3 iv + t) iv.L)) := mul_le_mul_of_nonneg_left hB hs.le
      _ = max rmax rQ * (P5.sF iv t * (Real.exp (2 * (J0S3 iv + t)) *
            kapQtri 3 (J0S3 iv + t) iv.L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsW' hM0

/-- ★ H2-SJ, closed (closed S0b, S1, S2 and S4 rows) -/
theorem stmt_S5_rLeakH_SJ3_holds : stmt_S5_rLeakH_SJ3 :=
  stmt_S5_rLeakH_SJ3_of T3.S0_applyK_full T3.S1_frame_full (CL3.S2_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full) BL3.S4_L5_holds

end G2Num.CertSJ3Y.S10
