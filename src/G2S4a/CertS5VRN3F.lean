/- N = 3 port of G2S4a.CertS5VR generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
import G2S4a.CertS5R
import G2S4a.CertW1aN3F
import G2NumX.CertStmts15b_3F

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- ★ stmt_S5_vertLeak (D8) -/
theorem stmt_S5_vertLeak_holdsN3F (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3)
    (hcq : G2Num.L5.stmt_cQ3) : stmt_S5_vertLeak_3F := by
  intro iv hC2 hX hfr hgp htr hs1 _hs2 hord t ht
  have hsep := (xok_partsN3F hX).1
  have hTau := (S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht).2.2.2.1
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < G2Num.Link5c.J0F iv + t := pos_of_InIN3 hC ht
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hρ := rho_orderN3 h1 hC2 hfr hgp hs1 hord ht
  have hs : 0 < sFN3 iv t := s_pos_of_orderN3 hcw (hρ 0 1 (by norm_num) (by norm_num))
  have hsc := s_le_scN3 hC2 ht
  obtain ⟨hck, _, _⟩ := checks_atN3 hgp hs1
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hGc := good_compress (PL 3 iv.L) hPsa (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  have hlink := eigR_XtilN3 hC ht hs
  have hM3 : ∀ k < 4, |eigR (Xtil3 iv .S t) k - rhoR3 iv k t| ≤ ktRN3 iv k := fun k hk =>
    (s3_coreN3 h1 h2 hC2 hfr hgp hsep ht hρ k hk).1
  have hS1 : ∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR3 iv k) := fun k hk => (h1 iv hC2 hfr k hk).2.1
  simp only [truncOk, Bool.and_eq_true] at htr
  have htc : (G2Num.L5.tcOf iv (cfOf iv)).ok = true := by rw [← tcC_eqN3]; exact htr.1
  have hH4 := hyp4_ofN3 hC
  have hJI := mem_Ivl_of_InIN3 hC ht
  have hA := hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hC.2.2.1
  -- s ‖P S0 P‖ ≤ lam1Sup (as in S5_ptN3)
  have hP0 : sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
      (lam1SupOf iv : ℝ) / 2 ^ Q := by
    rw [← dLam_zero_eq_norm _ hGc, ← hlink 0]
    obtain ⟨hg0, hd0, _⟩ := hck 0 (by norm_num)
    have hm := (abs_le.mp (hM3 0 (by norm_num))).2
    have hup : rhoR3 iv 0 t * 2 ^ Q ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) :=
      TM.le_upper (hS1 0 (by norm_num)) ht
    have hup' : rhoR3 iv 0 t ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQp]
      exact hup
    rw [lam1SupOf_eqN3]
    have hl1 := l1_genN3 (TM.upper (ctxOf iv) (frRho iv 0)) (frRk iv 0) (gapOf iv 0) (denloOf iv 0) hg0 hd0
    unfold ktRN3 at hm
    linarith
  -- the two branches of the min for a kind K
  have key : ∀ K : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3),
      ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
        Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) →
      ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) →
      sFN3 iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q := by
    intro K hT hM
    have hB1 : ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ ((tcC iv).cQ : ℝ) / 2 ^ Q := by
      rw [tcC_eqN3]
      exact hT.trans (hcq iv (cfOf iv) hH4 htc _ hJI)
    have hCQ1 : sFN3 iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (umul (tcC iv).cQ (scOf iv) : ℝ) / 2 ^ Q :=
      umul_scaleN3 _ _ _ _ hs.le hsc (norm_nonneg _) hB1
    have hCQ2 : sFN3 iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖ ≤
        ((SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi : ℝ) / 2 ^ Q := by
      have e : sFN3 iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
            ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) =
          Real.sqrt ((sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) *
            (sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖)) := by
        rw [show (sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) *
            (sFN3 iv t * ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) =
            (sFN3 iv t * sFN3 iv t) * (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
              ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) by ring,
          Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le]
      calc sFN3 iv t * ‖QL 3 iv.L ∘L (K ∘L PH 3) ∘L PL 3 iv.L‖
          ≤ sFN3 iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ *
            ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖) := mul_le_mul_of_nonneg_left hM hs.le
        _ = _ := e
        _ ≤ _ := sq_genN3 _ _ _ _ (mul_nonneg hs.le (norm_nonneg _)) (mul_nonneg hs.le (norm_nonneg _)) hP0 hTau
    rw [cQsOf_eqN3, Int.cast_min, le_div_iff₀ hQp]
    exact le_min ((le_div_iff₀ hQp).mp hCQ1) ((le_div_iff₀ hQp).mp hCQ2)
  have hN : 2 ≤ 3 := by norm_num
  exact ⟨key _ (norm_QL_TX_PL_le_tri hN hJ hA iv.L) (kind_offdiag_le hN iv.L _ (PH_TX hN hJ) (M1_TX hN hJ)),
    key _ (norm_QL_TY_PL_le_tri hN hJ hA iv.L) (kind_offdiag_le hN iv.L _ (PH_TY hN hJ) (M1_TY hN hJ))⟩

/-- ★ stmt_S5_rLeakH (H2 on H) -/
theorem stmt_S5_rLeakH_holdsN3F (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3)
    (hcq : G2Num.L5.stmt_cQ3) : stmt_S5_rLeakH_3F := by
  intro iv hC2 hX hfr hgp htr hs1 _hs2 hord t ht τ rmax rQ hrmax hrQ
  have hsep := (xok_partsN3F hX).1
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < G2Num.Link5c.J0F iv + t := pos_of_InIN3 hC ht
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hρ := rho_orderN3 h1 hC2 hfr hgp hs1 hord ht
  have hs : 0 < sFN3 iv t := s_pos_of_orderN3 hcw (hρ 0 1 (by norm_num) (by norm_num))
  have hsc := s_le_scN3 hC2 ht
  obtain ⟨hck, _, _⟩ := checks_atN3 hgp hs1
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hGc := good_compress (PL 3 iv.L) hPsa (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  have hlink := eigR_XtilN3 hC ht hs
  have hM3 : ∀ k < 4, |eigR (Xtil3 iv .S t) k - rhoR3 iv k t| ≤ ktRN3 iv k := fun k hk =>
    (s3_coreN3 h1 h2 hC2 hfr hgp hsep ht hρ k hk).1
  have hS1 : ∀ k < 4, TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR3 iv k) := fun k hk => (h1 iv hC2 hfr k hk).2.1
  simp only [truncOk, Bool.and_eq_true] at htr
  have htc : (G2Num.L5.tcOf iv (cfOf iv)).ok = true := by rw [← tcC_eqN3]; exact htr.1
  have hH4 := hyp4_ofN3 hC
  have hJI := mem_Ivl_of_InIN3 hC ht
  have hA := hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hC.2.2.1
  -- s ‖P S0 P‖ ≤ lam1Sup (as in S5_ptN3)
  have hP0 : sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤
      (lam1SupOf iv : ℝ) / 2 ^ Q := by
    rw [← dLam_zero_eq_norm _ hGc, ← hlink 0]
    obtain ⟨hg0, hd0, _⟩ := hck 0 (by norm_num)
    have hm := (abs_le.mp (hM3 0 (by norm_num))).2
    have hup : rhoR3 iv 0 t * 2 ^ Q ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) :=
      TM.le_upper (hS1 0 (by norm_num)) ht
    have hup' : rhoR3 iv 0 t ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQp]
      exact hup
    rw [lam1SupOf_eqN3]
    have hl1 := l1_genN3 (TM.upper (ctxOf iv) (frRho iv 0)) (frRk iv 0) (gapOf iv 0) (denloOf iv 0) hg0 hd0
    unfold ktRN3 at hm
    linarith
  -- the constants
  have hN : 2 ≤ 3 := by norm_num
  have hM0 : 0 ≤ max rmax rQ := le_trans (le_trans (abs_nonneg _) (hrmax 0 (Nat.zero_le _))) (le_max_left _ _)
  have hκ := kapQtri_nonneg hN hJ iv.L (N := 3)
  have hk3 : 0 ≤ kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 := pow_nonneg (kConc_nonneg' hN 0 hJ.le) 3
  have hE0 : 0 ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) := (Real.exp_pos _).le
  have hRQ := norm_QL_RKhalf_PH_le_rQ hN hJ hA iv.L τ rmax rQ hrmax hrQ
  have hV := norm_Vop_le (N := 3) hJ.le
  -- the first operator
  have eA : QL 3 iv.L ∘L (RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L =
      (QL 3 iv.L ∘L RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L PH 3) ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
        (Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [Vop_comm_PH, Khalf_comm_PH hN hJ]
  have hA1 : ‖QL 3 iv.L ∘L (RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
        Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) := by
    rw [eA]
    calc ‖(QL 3 iv.L ∘L RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L PH 3) ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
          (Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L)‖
        ≤ ‖QL 3 iv.L ∘L RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L PH 3‖ *
            (‖Vop 3 (G2Num.Link5c.J0F iv + t)‖ * ‖Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (max rmax rQ * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) *
            (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3)) :=
          mul_le_mul hRQ (mul_le_mul hV (norm_Khalf_PL_le hN hJ iv.L) (norm_nonneg _) hE0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) := by
          rw [Real.sqrt_mul hk3]
          ring
  have hA2 := rleak_sqrt_le hN hJ iv.L τ _ hRQ
  -- the second operator
  have hKQ : ∀ y, Khalf 3 (G2Num.Link5c.J0F iv + t) (QL 3 iv.L y) = QL 3 iv.L (Khalf 3 (G2Num.Link5c.J0F iv + t) y) :=
    fun y => by
      have := congrArg (fun A => A y) (Khalf_comp_QL hN hJ iv.L)
      simpa using this
  have hPP : ∀ y, PH 3 (PH 3 y) = PH 3 y := fun y => PH_of_mem _ (PH_mem y)
  have eB : QL 3 iv.L ∘L (RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 3 (G2Num.Link5c.J0F iv + t)) ∘L QL 3 iv.L ∘L PH 3 =
      (QL 3 iv.L ∘L RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L PH 3) ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
        (QL 3 iv.L ∘L Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [hKQ, Vop_comm_PH, PH_QL, Khalf_comm_PH hN hJ, hPP]
  have hB : ‖QL 3 iv.L ∘L (RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 3 (G2Num.Link5c.J0F iv + t)) ∘L QL 3 iv.L ∘L PH 3‖ ≤
      max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) := by
    rw [eB]
    calc ‖(QL 3 iv.L ∘L RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L PH 3) ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
          (QL 3 iv.L ∘L Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3)‖
        ≤ ‖QL 3 iv.L ∘L RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L PH 3‖ *
            (‖Vop 3 (G2Num.Link5c.J0F iv + t)‖ * ‖QL 3 iv.L ∘L Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (max rmax rQ * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) *
            (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) :=
          mul_le_mul hRQ (mul_le_mul hV (norm_QL_Khalf_PH_le hN hJ hA iv.L) (norm_nonneg _) hE0)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) := by
          rw [show (max rmax rQ * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) *
              (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) =
              max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
                (Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) *
                  Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L))) by ring, Real.mul_self_sqrt hκ]
  -- the scale
  have hcqJ : Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
      Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) ≤
      ((tcC iv).cQ : ℝ) / 2 ^ Q := by
    rw [tcC_eqN3]
    exact hcq iv (cfOf iv) hH4 htc _ hJI
  have htauJ : Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L ≤
      ((tcC iv).tauInf : ℝ) / 2 ^ Q := by
    rw [tcC_eqN3]
    exact htau iv (cfOf iv) hH4 htc _ hJI
  have hW0 : 0 ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L :=
    mul_nonneg hE0 hκ
  have hX0 : 0 ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
      Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) :=
    mul_nonneg hE0 (Real.sqrt_nonneg _)
  have hsX := umul_scaleN3 _ _ _ _ hs.le hsc hX0 hcqJ
  have hsW : sFN3 iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L) ≤
      (tausOf iv : ℝ) / 2 ^ Q := by
    rw [tausOf_eqN3]
    exact umul_scaleN3 _ _ _ _ hs.le hsc hW0 htauJ
  -- the first bound, both branches
  have hA1s : sFN3 iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      max rmax rQ * ((umul (tcC iv).cQ (scOf iv) : ℝ) / 2 ^ Q) := by
    calc _ ≤ sFN3 iv t * (max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L))) :=
          mul_le_mul_of_nonneg_left hA1 hs.le
      _ = max rmax rQ * (sFN3 iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + t) ^ 3 * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsX hM0
  have hA2s : sFN3 iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (G2Num.Link5c.J0F iv + t) τ ∘L Vop 3 (G2Num.Link5c.J0F iv + t) ∘L
      Khalf 3 (G2Num.Link5c.J0F iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤
      max rmax rQ * (((SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi : ℝ) / 2 ^ Q) := by
    have e : sFN3 iv t * ((max rmax rQ * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) *
        Real.sqrt (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
          ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖)) =
        max rmax rQ * Real.sqrt ((sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) *
          (sFN3 iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L))) := by
      rw [show (sFN3 iv t * ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖) *
          (sFN3 iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) * kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) =
          (sFN3 iv t * sFN3 iv t) * (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L *
            (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
              ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖)) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le, Real.sqrt_mul hκ]
      ring
    calc _ ≤ sFN3 iv t * ((max rmax rQ * Real.sqrt (kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) *
            Real.sqrt (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
              ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖)) :=
          mul_le_mul_of_nonneg_left hA2 hs.le
      _ = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_genN3 _ _ _ _ (mul_nonneg hs.le (norm_nonneg _))
            (mul_nonneg hs.le hW0) hP0 hsW) hM0
  refine ⟨?_, ?_⟩
  · show sFN3 iv t * _ ≤ _
    rw [cQsOf_eqN3, Int.cast_min, ← min_div_div_right hQp.le, mul_min_of_nonneg _ _ hM0]
    exact le_min hA1s hA2s
  · show sFN3 iv t * _ ≤ _
    calc _ ≤ sFN3 iv t * (max rmax rQ * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) := mul_le_mul_of_nonneg_left hB hs.le
      _ = max rmax rQ * (sFN3 iv t * (Real.exp (2 * (G2Num.Link5c.J0F iv + t)) *
            kapQtri 3 (G2Num.Link5c.J0F iv + t) iv.L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsW hM0

end G2S4a.Cert

#check @G2S4a.Cert.stmt_S5_vertLeak_holdsN3F
#check @G2S4a.Cert.stmt_S5_rLeakH_holdsN3F
#print axioms G2S4a.Cert.stmt_S5_vertLeak_holdsN3F
#print axioms G2S4a.Cert.stmt_S5_rLeakH_holdsN3F
