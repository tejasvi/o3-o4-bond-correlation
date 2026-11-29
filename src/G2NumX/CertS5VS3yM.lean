/- generated from G2SJ3.CertS5VS 1b7730c6 -/
/- generated from CertS5V.lean 7cbd5e92; hand patches follow (small-J S10 port) -/
/-
G2SJ3.CertS5VS, N = 3 proofs ported to the small-J world): D8-SJ,
stmt_S5_vertLeak_SJ3 (StmtsS10a): s ‖Q_L (T_K ∘ P_H) P_L‖ ≤ cQs for K = X, Y at every t of a certified interval, by the two
branches of the stage-5 min (P5.cQs_eq):
- TriMode norm_QL_TX_PL_le_tri / _TY_ with κ^Δ ≤ κ^op and the S4 row cQ (s3_kind_QP_le, as P5.norm_QP_le), scaled by sc;
- M1 (kind_offdiag_le, generic, unchanged): ‖Q (T_K P_H) P‖ ≤ (‖P S0 P‖ ‖Q S0 Q‖)^{1/2}, with s‖P S0 P‖ ≤
  lam1Sup + epsVs (s3_PSP_le, the step hP0 of P5.S5_pt: Weyl in op mode plus the S3 frame bound) and s‖Q S0 Q‖ ≤ τ_s (S5_pt).
The rows S0b, S1, S2, S4 enter as hypotheses in stmt_S5_vertLeak_SJ3_of and through closed rows in
stmt_S5_vertLeak_SJ3_holds.
-/
import G2NumX.As4S3yM
import G2S4a.KindNorm1
import G2Num.SJ3Y.CertS5H
import G2SJ.ClosedSJ3YcH
import G2NumX.S4L5Br3YM
import G2S4a.TriN3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

section Generic

variable {N : ℕ}

theorem PH_TX (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (w : Lp ℝ 2 (mu3 N)) : PH N (TX N J w) = TX N J (PH N w) := by
  simp only [TX, ContinuousLinearMap.comp_apply]
  rw [Khalf_comm_PH hN hJ, XVop_comm_PH, Khalf_comm_PH hN hJ]

theorem PH_TY (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (w : Lp ℝ 2 (mu3 N)) : PH N (TY N J w) = TY N J (PH N w) := by
  simp only [TY, ContinuousLinearMap.comp_apply]
  rw [Khalf_comm_PH hN hJ, YVop_comm_PH, Khalf_comm_PH hN hJ]

theorem QL_inner (L : ℕ) (u v : Lp ℝ 2 (mu3 N)) : ⟪QL N L u, v⟫_ℝ = ⟪u, QL N L v⟫_ℝ := by
  unfold QL
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, inner_sub_right, sa_inner _ (PL_isSelfAdjoint L)]

theorem QL_QL (hN : 2 ≤ N) (L : ℕ) (u : Lp ℝ 2 (mu3 N)) : QL N L (QL N L u) = QL N L u :=
  compl_apply_idem (PL N L) (PL_idem hN L) u

/-- ★ the M1 branch: the leak of a kind K that preserves H and satisfies M1 -/
theorem kind_offdiag_le (hN : 2 ≤ N) {J : ℝ} (L : ℕ) (K : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (hK : ∀ w, PH N (K w) = K (PH N w))
    (hM : ∀ f g, |⟪f, K g⟫_ℝ| ≤ Real.sqrt ⟪f, Top N J f⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ) :
    ‖QL N L ∘L (K ∘L PH N) ∘L PL N L‖ ≤
      Real.sqrt (‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖QL N L ∘L S0op N J ∘L QL N L‖) := by
  have hPsa := PL_isSelfAdjoint (N := N) L
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  obtain ⟨g, hg⟩ : ∃ g, g = PH N (PL N L x) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = QL N L (K g) := ⟨_, rfl⟩
  have hAx : (QL N L ∘L (K ∘L PH N) ∘L PL N L) x = y := by
    rw [hy, hg]
    rfl
  rw [hAx]
  have hgH : PH N g = g := by
    rw [hg]
    exact PH_of_mem _ (PH_mem _)
  have hyH : PH N y = y := by rw [hy, PH_QL, hK, hgH]
  have hQy : QL N L y = y := by rw [hy, QL_QL hN]
  have h1 : ‖y‖ ^ 2 = ⟪y, K g⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hy]
    rw [← QL_inner, hQy]
  have hfT : ⟪y, Top N J y⟫_ℝ ≤ ‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖ ^ 2 := by
    have e : ⟪y, Top N J y⟫_ℝ = ⟪y, (QL N L ∘L S0op N J ∘L QL N L) y⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQy, ← QL_inner, hQy]
      show ⟪y, Top N J y⟫_ℝ = ⟪y, Top N J (PH N y)⟫_ℝ
      rw [hyH]
    rw [e]
    calc ⟪y, (QL N L ∘L S0op N J ∘L QL N L) y⟫_ℝ ≤ ‖y‖ * ‖(QL N L ∘L S0op N J ∘L QL N L) y‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖ ^ 2 := by ring
  have hgT : ⟪g, Top N J g⟫_ℝ ≤ ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ ^ 2 := by
    have hgu : g = PL N L (PH N x) := by rw [hg, PL_comm_PH]
    have e1 : Top N J g = S0op N J g := by
      show Top N J g = Top N J (PH N g)
      rw [hgH]
    have e : ⟪g, Top N J g⟫_ℝ = ⟪PH N x, (PL N L ∘L S0op N J ∘L PL N L) (PH N x)⟫_ℝ := by
      rw [e1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hgu, ← sa_inner _ hPsa, ← hgu]
    have hu : ‖PH N x‖ ≤ ‖x‖ := by
      calc ‖PH N x‖ ≤ ‖PH N‖ * ‖x‖ := (PH N).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right opNorm_PH_le (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    rw [e]
    calc ⟪PH N x, (PL N L ∘L S0op N J ∘L PL N L) (PH N x)⟫_ℝ ≤
          ‖PH N x‖ * ‖(PL N L ∘L S0op N J ∘L PL N L) (PH N x)‖ := real_inner_le_norm _ _
      _ ≤ ‖PH N x‖ * (‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖PH N x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖PH N x‖ ^ 2 := by ring
      _ ≤ ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (norm_nonneg _)
  have hs1 : Real.sqrt ⟪y, Top N J y⟫_ℝ ≤ Real.sqrt ‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖ := by
    calc Real.sqrt ⟪y, Top N J y⟫_ℝ ≤ Real.sqrt (‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖ ^ 2) := Real.sqrt_le_sqrt hfT
      _ = Real.sqrt ‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖ := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs2 : Real.sqrt ⟪g, Top N J g⟫_ℝ ≤ Real.sqrt ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ := by
    calc Real.sqrt ⟪g, Top N J g⟫_ℝ ≤ Real.sqrt (‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hgT
      _ = Real.sqrt ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖ := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hmain : ‖y‖ * ‖y‖ ≤ (Real.sqrt (‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖QL N L ∘L S0op N J ∘L QL N L‖) * ‖x‖) * ‖y‖ := by
    calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := by ring
      _ = ⟪y, K g⟫_ℝ := h1
      _ ≤ |⟪y, K g⟫_ℝ| := le_abs_self _
      _ ≤ Real.sqrt ⟪y, Top N J y⟫_ℝ * Real.sqrt ⟪g, Top N J g⟫_ℝ := hM y g
      _ ≤ (Real.sqrt ‖QL N L ∘L S0op N J ∘L QL N L‖ * ‖y‖) * (Real.sqrt ‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖x‖) :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = (Real.sqrt (‖PL N L ∘L S0op N J ∘L PL N L‖ * ‖QL N L ∘L S0op N J ∘L QL N L‖) * ‖x‖) * ‖y‖ := by
          rw [Real.sqrt_mul (norm_nonneg _)]
          ring
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_right hmain hpos

end Generic

/-! ### D8-SJ (small J, op mode) -/

/-- the TriMode branch for a kind K: ‖Q_L (K ∘ P_H) P_L‖ ≤ cQ/2^Q from the TriMode bound of K (κ^Δ ≤ κ^op and the S4 row
cQ, as P5.norm_QP_le) -/
theorem s3_kind_QP_le (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) {t : ℝ}
    (hI : InI iv t) (K : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (hT : ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L)) :
    ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ ((tcOf iv).cQ : ℝ) / 2 ^ Q := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH hI
  have hk := kapQtri_le_kapQ (N := 3) (by norm_num) hJ iv.L
  have hk0 : 0 ≤ kConc 3 0 (J0S3 iv + t) ^ 3 := pow_nonneg (kConc_nonneg' (N := 3) (by norm_num) 0 hJ.le) 3
  have hrow := h4.2.2.2.2.2.2.2.2.1 iv _ (P5.hypS_of hH) (P5.tc_ok htr) _ (P5.ivl_of hH hI)
  rw [← P14.tcOf_eq] at hrow
  calc ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L) := hT
    _ ≤ Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 *
          (kConc 3 (iv.L + 1) (J0S3 iv + t) * kConc 3 0 (J0S3 iv + t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hk0)) (Real.exp_pos _).le
    _ ≤ ((tcOf iv).cQ : ℝ) / 2 ^ Q := hrow

/-- s ‖P_L S0 P_L‖ ≤ (lam1Sup + epsVs)/2^Q (the step hP0 of P5.S5_pt) -/
theorem s3_PSP_le (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    {t : ℝ} (ht : InI iv t) :
    P5.sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ ((P5.lam1R iv + (s5Of iv).epsVs : ℤ) : ℝ) / 2 ^ Q := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH ht
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < P5.sF iv t := P5.sF_pos hcR t
  have hev := P5.tail_le_epsVs h4 hH htr hcR ht
  have hρ := P3.rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht
  have hM3 : ∀ k < 4, |eigR (Xtil iv .S t) k - rhoR iv k t| ≤ P5.ktR iv k := fun k hk =>
    (P3.s3_core h0b h1 h2 hH hfr hpt hgp (P3.sepOk_of_X hX) ht hρ k hk).1
  have hWe : ∀ k, |eigR (Xtil iv .S t) k - P5.sF iv t * dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) k| ≤
      ((s5Of iv).epsVs : ℝ) / 2 ^ Q := fun k => (P5.eig_weyl h0b hH ht hs k).trans hev
  obtain ⟨hden, hgap⟩ := IR.s3_gaps hgp
  have hS1 : ∀ k < 4, TM.Encl (s0Of iv).hq (frRho iv k) (rhoR iv k) := fun k hk => (h1 iv hH hfr k hk).2.1
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hGc := good_compress (PL 3 iv.L) hPsa (S0op 3 (J0S3 iv + t)) hG
  rw [← dLam_zero_eq_norm _ hGc]
  have hw := (abs_le.mp (hWe 0)).1
  have hm := (abs_le.mp (hM3 0 (by norm_num))).2
  have hup : rhoR iv 0 t ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q :=
    IR.s3_le_upper_at (IR.s3_memAt_of_encl (hS1 0 (by norm_num)) ht) ht
  have hl1 : ((TM.upper (ctxOf iv) (frRho iv 0) : ℤ) : ℝ) / 2 ^ Q + P5.ktR iv 0 ≤ (P5.lam1R iv : ℝ) / 2 ^ Q :=
    P5.l1_gen (TM.upper (s0Of iv).c (s1Of iv).rhos[0]!) ((s1Of iv).rkh[0]!) ((s3Of iv).gaps[0]!)
      ((s3Of iv).denlo[0]!) (hgap 0 (by norm_num)) (hden 0 (by norm_num))
  rw [Int.cast_add, add_div]
  linarith

/-- ★ D8-SJ from the S0b, S1, S2 and S4 rows -/
theorem stmt_S5_vertLeak_SJ3_of (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5) :
    stmt_S5_vertLeak_SJ3 := by
  intro iv hH hX hfr hpt hgp htr hs1 _hs2 hord t ht
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH ht
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < P5.sF iv t := P5.sF_pos hcR t
  have hsc : P5.sF iv t ≤ ((s5Of iv).sc : ℝ) / 2 ^ Q := P14.sc_ge hcR ht
  have hTau := (P5.S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).2.2.2.1
  have hP0 := s3_PSP_le h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht
  have hA := hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hH.2.1
  -- the two branches of the min for a kind K
  have key : ∀ K : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3),
      ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ Real.exp (2 * (J0S3 iv + t)) *
        Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L) →
      ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) →
      P5.sF iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q := by
    intro K hT hM
    have hB1 := s3_kind_QP_le h4 hH htr ht K hT
    have hCQ1 : P5.sF iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        (umul (tcOf iv).cQ (s5Of iv).sc : ℝ) / 2 ^ Q :=
      P5.umul_scale _ _ _ _ hs.le hsc (norm_nonneg _) hB1
    have hCQ2 : P5.sF iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        ((SI.sqrt (SI.pt (P5.lam1R iv + (s5Of iv).epsVs) * SI.pt (s5Of iv).taus)).hi : ℝ) / 2 ^ Q := by
      have e : P5.sF iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
            ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) =
          Real.sqrt ((P5.sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
            (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖)) := by
        rw [show (P5.sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
            (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) =
            (P5.sF iv t * P5.sF iv t) * (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
              ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) by ring,
          Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le]
      have hTau' : P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ ((s5Of iv).taus : ℝ) / 2 ^ Q := hTau
      calc P5.sF iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖
          ≤ P5.sF iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
            ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) := mul_le_mul_of_nonneg_left hM hs.le
        _ = _ := e
        _ ≤ _ := P5.sq_gen _ _ _ _ (mul_nonneg hs.le (norm_nonneg _)) (mul_nonneg hs.le (norm_nonneg _)) hP0 hTau'
    rw [P5.cQs_eq, Int.cast_min, le_div_iff₀ hQp]
    exact le_min ((le_div_iff₀ hQp).mp hCQ1) ((le_div_iff₀ hQp).mp hCQ2)
  have hN : 2 ≤ 3 := by norm_num
  exact ⟨key _ (norm_QL_TX_PL_le_tri hN hJ hA iv.L) (kind_offdiag_le hN iv.L _ (PH_TX hN hJ) (M1_TX hN hJ)),
    key _ (norm_QL_TY_PL_le_tri hN hJ hA iv.L) (kind_offdiag_le hN iv.L _ (PH_TY hN hJ) (M1_TY hN hJ))⟩

/-- ★ D8-SJ, closed (closed S0b, S1, S2 and S4 rows) -/
theorem stmt_S5_vertLeak_SJ3_holds : stmt_S5_vertLeak_SJ3 :=
  stmt_S5_vertLeak_SJ3_of T3.S0_applyK_full T3.S1_frame_full (CL3.S2_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full) BL3.S4_L5_holds

end G2Num.CertSJ3Y.S10
