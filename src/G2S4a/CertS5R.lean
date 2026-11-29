/-
G2S4a.CertS5R (kernel-only;: stmt_S5_rLeakH (G2NumX/CertStmts15b, H2 on H). With M = max rmax rQ, κ the
tri constant and J = J0 + t:
- Q (R K^{1/2} V K^{1/2} P_H) P_L = (Q R K^{1/2} P_H) V (K^{1/2} P_L), so ‖·‖ ≤ M √κ e^{2J} √(k0³) (VecMode3 rate bound,
  Trunc3, TriMode), the tri branch of cQs with stmt_cQ and the scale;
- Cauchy-Schwarz in V = V^{1/2} V^{1/2} on y = Q R K^{1/2} V K^{1/2} g ∈ H (g = P_H P_L x), with ‖R K^{1/2} Q y‖ ≤
  ‖Q R K^{1/2} P_H‖ ‖y‖ (self-adjoint pairing) and ⟨g, T g⟩ = ⟨g, S0 g⟩ ≤ ‖P S0 P‖ ‖x‖²: ‖·‖ ≤ M √κ √(e^{2J} ‖P S0 P‖), the
  square-root branch with s e^{2J} κ ≤ τ_s (stmt_tauInf, scale) and s ‖P S0 P‖ ≤ lam1Sup (as in S5);
- Q (R K^{1/2} V K^{1/2}) Q P_H = (Q R K^{1/2} P_H) V (Q K^{1/2} P_H), so ‖·‖ ≤ M e^{2J} κ, the τ part.
-/
import G2S4a.CertS5V
import G2NumX.CertStmts15b

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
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

/-- ★ stmt_S5_rLeakH (H2 on H) -/
theorem stmt_S5_rLeakH_holds (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf)
    (hcq : G2Num.L5.stmt_cQ) : stmt_S5_rLeakH := by
  intro iv hC2 hX hfr hgp htr hs1 _hs2 hord t ht τ rmax rQ hrmax hrQ
  have hsep := (xok_parts hX).1
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < G2Num.Link5c.J0F iv + t := pos_of_InI hC ht
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hρ := rho_order h1 hC2 hfr hgp hs1 hord ht
  have hs : 0 < sF iv t := s_pos_of_order hcw (hρ 0 1 (by norm_num) (by norm_num))
  have hsc := s_le_sc hC2 ht
  obtain ⟨hck, _, _⟩ := checks_at hgp hs1
  have hG := S0op_good (N := 4) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 4) iv.L
  have hGc := good_compress (PL 4 iv.L) hPsa (S0op 4 (G2Num.Link5c.J0F iv + t)) hG
  have hlink := eigR_Xtil hC ht hs
  have hM3 : ∀ k < 4, |eigR (Xtil iv .S t) k - rhoR iv k t| ≤ ktR iv k := fun k hk =>
    (s3_core h1 h2 hC2 hfr hgp hsep ht hρ k hk).1
  have hS1 : ∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR iv k) := fun k hk => (h1 iv hC2 hfr k hk).2.1
  simp only [truncOk, Bool.and_eq_true] at htr
  have htc : (G2Num.L5.tcOf iv (cfOf iv)).ok = true := by rw [← tcC_eq]; exact htr.1
  have hH4 := hyp4_of hC
  have hJI := mem_Ivl_of_InI hC ht
  have hA := hAdmVanish_of_hRecoupling4 G2Num.Link.sixjSqR hC.2.2.1
  -- s ‖P S0 P‖ ≤ lam1Sup (as in S5_pt)
  have hP0 : sF iv t * ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖ ≤
      (lam1SupOf iv : ℝ) / 2 ^ Q := by
    rw [← dLam_zero_eq_norm _ hGc, ← hlink 0]
    obtain ⟨hg0, hd0, _⟩ := hck 0 (by norm_num)
    have hm := (abs_le.mp (hM3 0 (by norm_num))).2
    have hup : rhoR iv 0 t * 2 ^ Q ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) :=
      TM.le_upper (hS1 0 (by norm_num)) ht
    have hup' : rhoR iv 0 t ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQp]
      exact hup
    rw [lam1SupOf_eq]
    have hl1 := l1_gen (TM.upper (ctxOf iv) (frRho iv 0)) (frRk iv 0) (gapOf iv 0) (denloOf iv 0) hg0 hd0
    unfold ktR at hm
    linarith
  -- the constants
  have hN : 2 ≤ 4 := by norm_num
  have hM0 : 0 ≤ max rmax rQ := le_trans (le_trans (abs_nonneg _) (hrmax 0 (Nat.zero_le _))) (le_max_left _ _)
  have hκ := kapQtri_nonneg hN hJ iv.L (N := 4)
  have hk3 : 0 ≤ kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 := pow_nonneg (kConc_nonneg' hN 0 hJ.le) 3
  have hE0 : 0 ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) := (Real.exp_pos _).le
  have hRQ := norm_QL_RKhalf_PH_le_rQ hN hJ hA iv.L τ rmax rQ hrmax hrQ
  have hV := norm_Vop_le (N := 4) hJ.le
  -- the first operator
  have eA : QL 4 iv.L ∘L (RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L =
      (QL 4 iv.L ∘L RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L PH 4) ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
        (Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [Vop_comm_PH, Khalf_comm_PH hN hJ]
  have hA1 : ‖QL 4 iv.L ∘L (RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤
      max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
        Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) := by
    rw [eA]
    calc ‖(QL 4 iv.L ∘L RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L PH 4) ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
          (Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L)‖
        ≤ ‖QL 4 iv.L ∘L RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L PH 4‖ *
            (‖Vop 4 (G2Num.Link5c.J0F iv + t)‖ * ‖Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (max rmax rQ * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) *
            (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3)) :=
          mul_le_mul hRQ (mul_le_mul hV (norm_Khalf_PL_le hN hJ iv.L) (norm_nonneg _) hE0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) := by
          rw [Real.sqrt_mul hk3]
          ring
  have hA2 := rleak_sqrt_le hN hJ iv.L τ _ hRQ
  -- the second operator
  have hKQ : ∀ y, Khalf 4 (G2Num.Link5c.J0F iv + t) (QL 4 iv.L y) = QL 4 iv.L (Khalf 4 (G2Num.Link5c.J0F iv + t) y) :=
    fun y => by
      have := congrArg (fun A => A y) (Khalf_comp_QL hN hJ iv.L)
      simpa using this
  have hPP : ∀ y, PH 4 (PH 4 y) = PH 4 y := fun y => PH_of_mem _ (PH_mem y)
  have eB : QL 4 iv.L ∘L (RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 4 (G2Num.Link5c.J0F iv + t)) ∘L QL 4 iv.L ∘L PH 4 =
      (QL 4 iv.L ∘L RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L PH 4) ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
        (QL 4 iv.L ∘L Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [hKQ, Vop_comm_PH, PH_QL, Khalf_comm_PH hN hJ, hPP]
  have hB : ‖QL 4 iv.L ∘L (RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 4 (G2Num.Link5c.J0F iv + t)) ∘L QL 4 iv.L ∘L PH 4‖ ≤
      max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) := by
    rw [eB]
    calc ‖(QL 4 iv.L ∘L RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L PH 4) ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
          (QL 4 iv.L ∘L Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4)‖
        ≤ ‖QL 4 iv.L ∘L RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L PH 4‖ *
            (‖Vop 4 (G2Num.Link5c.J0F iv + t)‖ * ‖QL 4 iv.L ∘L Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (max rmax rQ * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) *
            (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) :=
          mul_le_mul hRQ (mul_le_mul hV (norm_QL_Khalf_PH_le hN hJ hA iv.L) (norm_nonneg _) hE0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) := by
          rw [show (max rmax rQ * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) *
              (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) =
              max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
                (Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) *
                  Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L))) by ring, Real.mul_self_sqrt hκ]
  -- the scale
  have hcqJ : Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
      Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) ≤
      ((tcC iv).cQ : ℝ) / 2 ^ Q := by
    rw [tcC_eq]
    exact hcq iv (cfOf iv) hH4 htc _ hJI
  have htauJ : Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L ≤
      ((tcC iv).tauInf : ℝ) / 2 ^ Q := by
    rw [tcC_eq]
    exact htau iv (cfOf iv) hH4 htc _ hJI
  have hW0 : 0 ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L :=
    mul_nonneg hE0 hκ
  have hX0 : 0 ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
      Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) :=
    mul_nonneg hE0 (Real.sqrt_nonneg _)
  have hsX := umul_scale _ _ _ _ hs.le hsc hX0 hcqJ
  have hsW : sF iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) ≤
      (tausOf iv : ℝ) / 2 ^ Q := by
    rw [tausOf_eq]
    exact umul_scale _ _ _ _ hs.le hsc hW0 htauJ
  -- the first bound, both branches
  have hA1s : sF iv t * ‖QL 4 iv.L ∘L (RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤
      max rmax rQ * ((umul (tcC iv).cQ (scOf iv) : ℝ) / 2 ^ Q) := by
    calc _ ≤ sF iv t * (max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L))) :=
          mul_le_mul_of_nonneg_left hA1 hs.le
      _ = max rmax rQ * (sF iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsX hM0
  have hA2s : sF iv t * ‖QL 4 iv.L ∘L (RKhalf 4 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 4 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 4 (G2Num.Link5c.J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤
      max rmax rQ * (((SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi : ℝ) / 2 ^ Q) := by
    have e : sF iv t * ((max rmax rQ * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) *
        Real.sqrt (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
          ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖)) =
        max rmax rQ * Real.sqrt ((sF iv t * ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖) *
          (sF iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L))) := by
      rw [show (sF iv t * ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖) *
          (sF iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) =
          (sF iv t * sF iv t) * (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L *
            (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
              ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖)) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le, Real.sqrt_mul hκ]
      ring
    calc _ ≤ sF iv t * ((max rmax rQ * Real.sqrt (kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) *
            Real.sqrt (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
              ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖)) :=
          mul_le_mul_of_nonneg_left hA2 hs.le
      _ = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_gen _ _ _ _ (mul_nonneg hs.le (norm_nonneg _))
            (mul_nonneg hs.le hW0) hP0 hsW) hM0
  refine ⟨?_, ?_⟩
  · show sF iv t * _ ≤ _
    rw [cQsOf_eq, Int.cast_min, ← min_div_div_right hQp.le, mul_min_of_nonneg _ _ hM0]
    exact le_min hA1s hA2s
  · show sF iv t * _ ≤ _
    calc _ ≤ sF iv t * (max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) := mul_le_mul_of_nonneg_left hB hs.le
      _ = max rmax rQ * (sF iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsW hM0

end G2S4a.Cert

#check @G2S4a.Cert.stmt_S5_rLeakH_holds
#print axioms G2S4a.Cert.rleak_sqrt_le
#print axioms G2S4a.Cert.stmt_S5_rLeakH_holds
