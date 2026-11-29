/-
G2S4a.S10HzWN3 (kernel-only; generated from G2S4a.S10HzW with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2S4a.S10HzW used by S10. Hand blocks
scripts/n3s10hand/S10HzWN3__<name>.lean replace generated blocks; model-free declarations are used from G2S4a.S10HzW.
-/
import G2S4a.S10HzVN3F
import G2NumX.CertStmts15b_3F

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- ★★ **S10, horizontal classes** (stmt_S10_horiz_3F of CertStmts16) -/
theorem stmt_S10_horiz_holdsN3F (h0 : stmt_S0_vtmv2_3) (h5 : stmt_S5_schur5_3F) (h6 : stmt_S6_angles5_3F) (hvL : stmt_S5_vertLeak_3F)
    (hrL : stmt_S5_rLeakH_3F) : stmt_S10_horiz_3F := by
  intro iv hC2 hX hv s hs data0 hd etav av amv hdf t ht ty i hty
  obtain ⟨hF, hG, hT, hS1, hS2, htco⟩ := s3_verdict_partsIR3F hv hs hd
  obtain ⟨hA, -, hav, hamv, hO⟩ := s3_verdict_moreN3F hv hs hd hdf
  obtain ⟨hsc, hgrid, hbeta⟩ := s3_xokN3F hX hs
  have htc := s3_truncOk_tc hT
  obtain ⟨ht0, -⟩ := s3_schur1 hS1
  have hll := s3_schur2 hS2
  have htl := hll 0 (by norm_num)
  have hpt := s3_pt_ofN3F h5 h6 hvL hC2 hX hF hG hT hS1 hS2 hA hO ht
  have hcxl := s3_cxl_posN3F hC2 htc htco htl ht0 hsc
    (by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hpt.2.2.2.2.1))
  have hdeep : ∃ a am' η, deepOfF iv s data0 (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am' := by
    have hcl : (3, II + 1, s.1[II + 1]!, vsmul (ctxOf iv) s.2.1[II + 1]! ((s.2.2.2[II + 1 - 1]!)[1]!)) ∈ clsOf iv s := by
      unfold clsOf
      simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inr ⟨(3, 1), Or.inl rfl, II + 1, ⟨by omega, by omega⟩, rfl⟩
    obtain ⟨d0, hd0, hcd⟩ := (s3_memD0 hd).2 _ hcl
    have har := s3_carep hcd
    simp only [ge_iff_le, le_refl, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at har
    exact s3_deepFoldN3F hdf (Array.mem_toList_iff.mpr hd0) har
  obtain ⟨τ, hτ, hpos, hLE⟩ : ∃ τ : Fin 3, typOf ty = τ.val ∧ pos ty i = i ∧
      LE 3 (J0F iv + t) ty i = RKhalf 3 (J0F iv + t) τ (chainVec 3 (J0F iv + t) i) := by
    cases ty <;> first | exact ⟨0, rfl, rfl, rfl⟩ | exact ⟨1, rfl, rfl, rfl⟩ | exact ⟨2, rfl, rfl, rfl⟩ | simp [typOf] at hty
  simp only [L1, posOf, hτ, hpos, hLE]
  obtain ⟨p, hp⟩ : ∃ p, min i (II + 1) = p := ⟨_, rfl⟩
  rw [hp]
  have hpI : p ≤ II + 1 := by omega
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  obtain ⟨-, hS6, -, -, -⟩ := h6 iv hC2 hX hF hG hT hS1 hS2 hA hO t ht
  obtain ⟨hlam, -, -⟩ := h5 iv hC2 hX hF hG hT hS1 hS2 hO
  have hC := hC2.1
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hrm, hrq⟩ := s4h_ratesN3F hC htc ht
  have hrm0 : (0 : ℝ) ≤ (rmaxOf iv : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) (hrm 0 (Nat.zero_le _))
  have hrmj : ∀ j, |rate 3 (stE iv j τ) (J0F iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q := fun j => hrm _ (stE_le iv j.isLt τ)
  obtain ⟨hL1, hL2⟩ := hrL iv hC2 hX hF hG hT hS1 hS2 hO t ht τ _ _ hrm hrq
  rw [max_div_div_right hQ0.le, ← Int.cast_max, ← rQmOf.eq_1] at hL1 hL2
  have hsR0 : 0 ≤ sR iv t := mul_nonneg (pow_nonneg (div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le) 5) (Real.exp_pos _).le
  have hlpos : ∀ m < 4, 0 < lam 3 (J0F iv + t) (m + 1) := fun m hm => pos_of_mul_pos_right (lt_of_lt_of_le (div_pos
    (by exact_mod_cast (show (0 : ℤ) < lloOf iv m by have := hll m hm; omega)) hQ0) (s3_lower_le_at (hlam m hm t ht) ht)) hsR0
  have hunit : ∀ m < 4, ‖sigF3 iv m t • phi 3 (J0F iv + t) (m + 1)‖ = 1 := fun m hm => by
    rw [norm_smul, Real.norm_eq_abs, show |sigF3 iv m t| = 1 by unfold sigF3 sgnR; split_ifs <;> norm_num, one_mul]
    exact dPhi_unit_of_pos _ (S0op_good hN hJ) m (hlpos m hm)
  have hRp : ∀ m < 4, ∃ R : Lp ℝ 2 (mu3 3), ⟪sigF3 iv m t • phi 3 (J0F iv + t) (m + 1), RKhalf 3 (J0F iv + t) τ
      (chainVec 3 (J0F iv + t) p)⟫_ℝ = ⟪R, (Top 3 (J0F iv + t) ^ p) (bvec 3 (J0F iv + t))⟫_ℝ ∧
      ⟪sigF3 iv m t • phi 3 (J0F iv + t) (m + 1), s4hRcN3F iv (J0F iv + t) τ (xItN3 iv s q0 t p)⟫_ℝ = ⟪R, xItN3 iv s q0 t p⟫_ℝ ∧
      ‖R‖ ≤ (RqOf iv : ℝ) / 2 ^ Q := fun m hm => by
    obtain ⟨R, e1, e2, e3⟩ := s4h_RfrN3F (φ := sigF3 iv m t • phi 3 (J0F iv + t) (m + 1)) (G2S4a.Cert.S1_frame2_of_vtmv2N3 h0)
      hC2 hF ht τ hm (hlpos m hm) (by rw [map_smul, smul_comm]; exact congrArg (sigF3 iv m t • ·) (Top_dPhi hN hJ m))
      ((Hinv 3).smul_mem _ (dPhi_mem hN hJ m)) (hunit m hm) (hS6 m hm) (s3_lower_le_at (hlam m hm t ht) ht)
      (by have := hll m hm; omega) hsR0 hrm0 hrmj (Int.cast_nonneg (s3_int_nonneg_of_div
        (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hS6 m hm)) (by positivity)))) hL1 hL2
    exact ⟨R, by rw [e1, Khalf_chainVec hN hJ], e2 _ (PL_embSN3 hst _), e3⟩
  have hxE : embS3 (stE iv) (vecAt (nSt iv) (fun t' j => rate 3 (labA iv τ)[j]! (J0F iv + t') * phiItN3 iv s q0 p t' j) t) =
      s4hRcN3F iv (J0F iv + t) τ (xItN3 iv s q0 t p) := by
    rw [xItN3, s4h_Rc_embSN3F hst]; congr 1; unfold vecAt; congr 1; funext j
    show rate 3 (labA iv τ)[j.val]! (J0F iv + t) * phiItN3 iv s q0 p t j.val =
      rate 3 (stE iv ⟨j.val, j.isLt⟩ τ) (J0F iv + t) * phiItN3 iv s q0 p t j.val
    rw [labA_getN3 iv hC.1 τ j.isLt]
  obtain ⟨hψ, hκ, htr, hpts⟩ := s4h_setupN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨hmo, hdevs⟩ := s4h_modelN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨-, hr0, hr1, hr21, hr21', hdn0, hdn1, hE0⟩ := hmo 0
  obtain ⟨hgeo, -⟩ := s3_epsPosN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  have hRD := s4h_RtailN3F h0 hC2 hF htc hgrid hs hcxl hbeta (s3_tcoIR3F htco).1 htl ht0 ht hpt hq0 τ hL1 hL2 p hpI
  obtain ⟨hu, hM, hXp, hKu, hY⟩ := hpts p hpI
  obtain ⟨hu0, hM0, hX0, hKu0, hY0⟩ := hpts 0 (Nat.zero_le _)
  have hσ : sigF3 iv 0 t * sigF3 iv 0 t = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hβ : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, bvec 3 (J0F iv + t)⟫_ℝ := by
    have h := lt_of_lt_of_le (mul_pos (by linarith) hu0) (s3_norm_dev hψ hu0 htr (by linarith) hKu0 hX0 hY0).1
    rw [pow_zero, ContinuousLinearMap.one_apply, real_inner_smul_right] at h; exact pos_of_mul_pos_right h hM0.le
  have hmod := s3_model_eTN3 hJ hσ hβ
  have hg0 : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (bvec 3 (J0F iv + t))‖ ≤ (geoOfF iv s data0 0 : ℝ) / 2 ^ Q := by
    have h := hgeo 0; rwa [pow_zero, ContinuousLinearMap.one_apply, min_eq_left (Nat.zero_le _)] at h
  have hGe := (hmod p).2.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans hg0)
  have hα : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t p⟫_ℝ := lt_of_lt_of_le (mul_pos (by linarith) hu) hKu
  have hkt : trelOfF iv s < kap0Of iv data0 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hQ0).mp (show (trelOfF iv s : ℝ) / 2 ^ Q < (kap0Of iv data0 : ℝ) / 2 ^ Q by linarith)
  have hRL0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hRD) hu
  have hy0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hY) hα
  have hRd : (0 : ℝ) ≤ RdYOfF iv s data0 := by
    have h := le_hi_of_mem (SI.mem_div (SI.mem_add (SI.mem_pt (RdLrawOfF iv s)) (SI.mem_mul (SI.mem_mul (SI.mem_pt (rmaxOf iv))
      (SI.mem_pt (yv0Of iv data0))) (SI.mem_pt (trelOfF iv s)))) (SI.mem_sub (SI.mem_pt (kap0Of iv data0))
      (SI.mem_pt (trelOfF iv s))) (Or.inl (show (0 : ℤ) < kap0Of iv data0 - trelOfF iv s by omega)))
    exact_mod_cast s3_int_nonneg_of_div (le_trans (div_nonneg (add_nonneg hRL0 (mul_nonneg (mul_nonneg hrm0 hy0) htr))
      (by linarith)) h)
  obtain ⟨hRdY, hnf, htf⟩ := s4h_siN3F iv s data0 hkt (Int.cast_nonneg (s3_int_nonneg_of_div ((norm_nonneg _).trans
    (hdevs p hpI)))) (by obtain ⟨R, -, -, h⟩ := hRp 0 (by norm_num); exact_mod_cast s3_int_nonneg_of_div ((norm_nonneg _).trans h))
    (by exact_mod_cast s3_int_nonneg_of_div ((norm_nonneg _).trans hg0)) (by exact_mod_cast s3_int_nonneg_of_div hy0) hRd
  obtain ⟨c1, c2, c3, c4, c5⟩ := s4h_posN3F hψ hM hu htr (by linarith) hKu hXp hY (hdevs p hpI) hRD
    (s4h_norm_RcN3F hst hrm0 hrmj _) hrm0 hRdY (hRp 0 (by norm_num)) hGe hnf htf
  have hE1 := phiIt_enclN3F h0 hC2 hq0 hx0 hok p hpI
  have horth : ∀ l : ℕ, ⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2), sigF3 iv 0 t • phi 3 (J0F iv + t) 1⟫_ℝ = 0 :=
    fun l => by
      rw [real_inner_smul_left, real_inner_smul_right, show ⟪phi 3 (J0F iv + t) (l + 2), phi 3 (J0F iv + t) 1⟫_ℝ = 0 from
        dPhi_orth hN hJ (l + 1) 0 (by omega), mul_zero, mul_zero]
  have hxn : ‖vecAt (nSt iv) (phiItN3 iv s q0 p) t‖ = ‖xItN3 iv s q0 t p‖ := (norm_embSN3 hst _).symm
  have hx1 : embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 p) t) = xItN3 iv s q0 t p := rfl
  rcases lt_or_ge i (II + 1) with hi | hi
  · rw [show i = p by omega]
    refine ⟨_, _, _, hE1, encl_vdm (rt_enclN3 iv hC τ) hE1, c1, ?_, ?_, ?_, fun l hl => ?_⟩ <;>
      rw [if_neg (show p ≠ II + 1 by omega), add_zero]
    · rw [hxn]; exact c2
    · rw [hxE, hxn]; exact c3
    · rw [hxE]; exact c4
    · rw [hxE, tfzhOfF, Int.cast_min, ← min_div_div_right hQ0.le]
      exact c5 _ (hunit _ (by omega)) (horth l) (hRp _ (by omega))
  obtain rfl : p = II + 1 := by omega
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨a, am', η, hdo, hη, hava, hamva⟩ := hdeep
  have hla := s4h_deep_aN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0 Kind.TX _ (Or.inl ⟨rfl, rfl⟩) hdo hη
    hava hamva hav hamv (i := II) le_rfl
  obtain ⟨-, -, ham, -, ha0, -⟩ := s3_deepOf_specN3F hdo
  have hal : a ≤ lhiOf iv 0 := by exact_mod_cast (div_le_div_iff_of_pos_right hQ0).mp (hla.trans hpt.2.2.2.2.2.2.2.2.1)
  have hRP : ∀ k, (lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k =>
    (pow_le_pow_left₀ hr0 hr21 k).trans (by rw [le_div_iff₀ hQ0]; exact s3_r21P_ge iv hr21' k)
  have hRQ : ∀ k, (r21POf iv k : ℝ) / 2 ^ Q ≤ ((r21POf iv k + r21POf iv (k + 1) : ℤ) : ℝ) / 2 ^ Q := fun k => by
    rw [Int.cast_add, add_div]
    linarith [div_nonneg ((mul_nonneg (pow_nonneg (div_nonneg hr21' hQ0.le) (k + 1)) hQ0.le).trans
      (s3_r21P_ge iv hr21' (k + 1))) hQ0.le]
  have hdn : 0 < deneOfF iv s data0 := by exact_mod_cast (div_pos_iff_of_pos_right hQ0).mp hdn0
  have he1 := (norm_sub_le _ _).trans ((add_le_add (hmo (j + 1)).1 (hmo (II + 1)).1).trans (s4h_dec2N3F (pow_nonneg hr0 _)
    ((pow_le_pow_of_le_one hr0 hr1 (show II + 1 ≤ j + 1 by omega)).trans (hRP (II + 1))) (hRP (II + 1)) (hRQ (II + 1)) hE0
    hdn0 hdn1 (s3_ed_geIR3F hdn)))
  have he2 := (norm_sub_le _ _).trans ((add_le_add (hmo j).1 (hmo II).1).trans (s4h_dec2N3F (pow_nonneg hr0 _)
    ((pow_le_pow_of_le_one hr0 hr1 (show II ≤ j by omega)).trans (hRP II)) (hRP II) (hRQ II) hE0 hdn0 hdn1 (s3_edv_geN3F hdn)))
  have hsq0 : (0 : ℝ) ≤ (sq2C : ℝ) / 2 ^ Q := (Real.sqrt_nonneg 2).trans s3_sq2_ge'
  have hθ0 : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hS6 0 (by norm_num))) (by positivity)
  have hYk : ∀ k ≤ II + 1, ‖sigF3 iv 0 t • phi 3 (J0F iv + t) 1 + eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1)
      ((Top 3 (J0F iv + t) ^ k) (bvec 3 (J0F iv + t)))‖ ≤ ((SQ + geoOfF iv s data0 k + umul sq2C (thetaOf iv 0) : ℤ) : ℝ) / 2 ^ Q :=
    fun k hk => by
      have h := hgeo k; rw [min_eq_left hk] at h
      rw [Int.cast_add, Int.cast_add, SQ_cast, add_div, add_div, div_self hQ0.ne']
      exact (norm_add_le _ _).trans (by rw [hψ]; linarith [s3_umul_ge sq2C (thetaOf iv 0), mul_nonneg hsq0 hθ0])
  have hl1 : 0 < lam 3 (J0F iv + t) 1 := hlpos 0 (by norm_num)
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 by omega)) hQ0
  have hrQm : (rmaxOf iv : ℝ) / 2 ^ Q ≤ (rQmOf iv : ℝ) / 2 ^ Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (rmaxOf iv) (tcC iv).rQ) hQ0.le
  have hcQs0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) hpt.1
  have hta0 : (0 : ℝ) ≤ (tausOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hK := s4h_rTf_geN3F (show 0 < lloOf iv 0 by omega)
  have hK0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg (hrm0.trans hrQm) (add_nonneg zero_le_one (div_nonneg (add_nonneg hcQs0 hta0) hlo0.le))) hK
  have hRT : ∀ w ∈ Hinv 3, ‖RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t) w))‖ ≤
      lam 3 (J0F iv + t) 1 * ((rTfOf iv : ℝ) / 2 ^ Q) * ‖w‖ := fun w hw => by
    have h1 := s4h_RT_normN3F hC hJ τ hsR0 hrm0 hrmj (fun z hz => s3_norm_le_lamN3 hl1.le _ z hz (Top_mem hN hJ z hz)
      (fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).1)) hL1 hL2 w hw
    have h2 := s4h_step_algN3F (bq := 0) (bl := 0) (ρ := 1) (E := ‖w‖) (hrm0.trans hrQm) hrQm (mul_nonneg hsR0 hl1.le)
      (one_mul _).ge hcQs0 hta0 hlo0 hpt.2.2.2.2.2.2.1 le_rfl hK (norm_nonneg w) (zero_mul _).symm le_rfl
    exact le_of_mul_le_mul_left (by linarith) (pos_of_mul_pos_left (lt_of_lt_of_le hlo0 hpt.2.2.2.2.2.2.1) hl1.le)
  have hum : 0 ≤ umul (lhiOf iv 0) (edvOfF iv s data0) := s3_int_nonneg_of_div ((mul_nonneg (div_nonneg (Int.cast_nonneg
    (show (0 : ℤ) ≤ lhiOf iv 0 by omega)) hQ0.le) ((norm_nonneg _).trans he2)).trans (s3_umul_ge _ _))
  obtain ⟨hdR, hXe⟩ := s4h_si_deepN3F iv s data0 hav hamv (by omega) (by omega)
    (s3_int_nonneg_of_div ((norm_nonneg _).trans (hYk II (Nat.le_succ _)))) (s3_int_nonneg_of_div hK0)
    (s3_int_nonneg_of_div ((norm_nonneg _).trans he2)) (s3_int_nonneg_of_div ((norm_nonneg _).trans he1))
    (s3_int_nonneg_of_div ((norm_nonneg _).trans (hYk (II + 1) le_rfl)))
  obtain ⟨d1, d2, d3⟩ := s4h_deepMN3F (S := Hinv 3) (T := Top 3 (J0F iv + t))
    (RT := RKhalf 3 (J0F iv + t) τ ∘L Vop 3 (J0F iv + t) ∘L Khalf 3 (J0F iv + t))
    (fun k => RKhalf 3 (J0F iv + t) τ (chainVec 3 (J0F iv + t) k)) II j hψ (topPow_memN3 hJ) (fun k => (hmod k).1)
    (fun k => by rw [s3_inner_powN3 hJ, s3_inner_powN3 hJ]; ring) hl1 (fun k => s4h_chain_succN3F hJ τ k) hRT hK0 he1 he2
    (hYk (II + 1) le_rfl) (hYk II (Nat.le_succ _)) hdR hXe c2 c3
  refine ⟨_, _, _, hE1, encl_vdm (rt_enclN3 iv hC τ) hE1, mul_pos hα (inv_pos.mpr (hmod (j + 1)).1), ?_, ?_, ?_,
    fun l hl => ?_⟩ <;> rw [if_pos rfl, Int.cast_add, add_div]
  · rw [hxn, add_comm ((dyOfF iv s data0 : ℝ) / 2 ^ Q)]; exact d1
  · rw [hxE, hxn, add_comm ((RdYOfF iv s data0 : ℝ) / 2 ^ Q)]; exact d2
  · rw [hxE]; exact (d3 _).1 _ c4
  · rw [hxE, hx1, tfzhOfF, Int.cast_min, ← min_div_div_right hQ0.le]
    refine (d3 _).2 _ (hunit (l + 1) (by omega)) _ ?_
    exact c5 _ (hunit (l + 1) (by omega)) (horth l) (hRp (l + 1) (by omega))

end G2Num.Cert5c
