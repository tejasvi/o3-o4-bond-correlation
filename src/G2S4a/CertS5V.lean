/-
G2S4a.CertS5V (kernel-only;: stmt_S5_vertLeak (G2NumX/CertStmts14 4f7655e5, D8):
s ‖Q_L (T_K ∘ P_H) P_L‖ ≤ cQs for K = X, Y at every t of a certified interval, by S5's two branches of the min:
- TriMode norm_QL_TX_PL_le_tri / _TY_ have the right side of norm_QL_S0_PL_le_tri, so L5's stmt_cQ and the scale give the
  first branch;
- M1 (KindNorm1): for y = Q T_K g with g = P_H P x, y lies in H and Q y = y, so ‖y‖² = ⟨y, T_K g⟩ ≤ √⟨y, T y⟩ √⟨g, T g⟩,
  and on H ⟨f, T f⟩ = ⟨f, S0 f⟩; hence ‖Q (T_K P_H) P‖ ≤ (‖P S0 P‖ ‖Q S0 Q‖)^{1/2} (kind_offdiag_le). With s‖P S0 P‖ ≤
  lam1Sup (as in S5_pt) and s‖Q S0 Q‖ ≤ τ_s (S5_pt) this is the second branch.
-/
import G2S4a.CertW1
import G2NumX.CertStmts14
import G2S4a.KindNorm1

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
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

/-- ★ stmt_S5_vertLeak (D8) -/
theorem stmt_S5_vertLeak_holds (h1 : stmt_S1_frame2) (h2 : stmt_S2_lam5_2) (htau : G2Num.L5.stmt_tauInf)
    (hcq : G2Num.L5.stmt_cQ) : stmt_S5_vertLeak := by
  intro iv hC2 hX hfr hgp htr hs1 _hs2 hord t ht
  have hsep := (xok_parts hX).1
  have hTau := (S5_pt h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht).2.2.2.1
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
  -- the two branches of the min for a kind K
  have key : ∀ K : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4),
      ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖ ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
        Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 4 (G2Num.Link5c.J0F iv + t) iv.L) →
      ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖ ≤
        Real.sqrt (‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖ *
          ‖QL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖) →
      sF iv t * ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q := by
    intro K hT hM
    have hB1 : ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖ ≤ ((tcC iv).cQ : ℝ) / 2 ^ Q := by
      rw [tcC_eq]
      exact hT.trans (hcq iv (cfOf iv) hH4 htc _ hJI)
    have hCQ1 : sF iv t * ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖ ≤ (umul (tcC iv).cQ (scOf iv) : ℝ) / 2 ^ Q :=
      umul_scale _ _ _ _ hs.le hsc (norm_nonneg _) hB1
    have hCQ2 : sF iv t * ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖ ≤
        ((SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi : ℝ) / 2 ^ Q := by
      have e : sF iv t * Real.sqrt (‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖ *
            ‖QL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖) =
          Real.sqrt ((sF iv t * ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖) *
            (sF iv t * ‖QL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖)) := by
        rw [show (sF iv t * ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖) *
            (sF iv t * ‖QL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖) =
            (sF iv t * sF iv t) * (‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖ *
              ‖QL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖) by ring,
          Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le]
      calc sF iv t * ‖QL 4 iv.L ∘L (K ∘L PH 4) ∘L PL 4 iv.L‖
          ≤ sF iv t * Real.sqrt (‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L PL 4 iv.L‖ *
            ‖QL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖) := mul_le_mul_of_nonneg_left hM hs.le
        _ = _ := e
        _ ≤ _ := sq_gen _ _ _ _ (mul_nonneg hs.le (norm_nonneg _)) (mul_nonneg hs.le (norm_nonneg _)) hP0 hTau
    rw [cQsOf_eq, Int.cast_min, le_div_iff₀ hQp]
    exact le_min ((le_div_iff₀ hQp).mp hCQ1) ((le_div_iff₀ hQp).mp hCQ2)
  have hN : 2 ≤ 4 := by norm_num
  exact ⟨key _ (norm_QL_TX_PL_le_tri hN hJ hA iv.L) (kind_offdiag_le hN iv.L _ (PH_TX hN hJ) (M1_TX hN hJ)),
    key _ (norm_QL_TY_PL_le_tri hN hJ hA iv.L) (kind_offdiag_le hN iv.L _ (PH_TY hN hJ) (M1_TY hN hJ))⟩

end G2S4a.Cert

#check @G2S4a.Cert.stmt_S5_vertLeak_holds
#print axioms G2S4a.Cert.stmt_S5_vertLeak_holds
#print axioms G2S4a.Cert.kind_offdiag_le
