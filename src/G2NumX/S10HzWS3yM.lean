/- generated from G2SJ3.S10HzWS cc50d15b -/
/- generated from S10HzW.lean b339db40; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzWS, S10HzW ported to the small-J world): stmt_S10_horiz_SJ3 (StmtsS10a)
from the S4 rows, stmt_S5_schur4i and stmt_S6_angles4i (Spec4i), D8-SJ and H2-SJ. Gates and the deep class as in my
As4S s3_classes3_SJ3; one class position p = min i (II + 1) by s4h_pos; for i ≥ II + 1 the model change from p = II + 1 by
s4h_deepM; the rate-weighted difference by the op-mode rate tail s4h_Rtail.
-/
import G2NumX.S10HzVS3yM
import G2NumX.S10HzDS3yM
import G2NumX.S10HzMS3yM
import G2NumX.As4S3yM
import G2Num.SJ3Y.CertS5iH
import G2Num.SJ3Y.CertS6fH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- ★★ **S10-SJ, horizontal classes** (StmtsS10a stmt_S10_horiz_SJ3) -/
theorem stmt_S10_horiz_SJ3_of (h4 : stmt_S4_L5) (h5 : stmt_S5_schur4i) (h6 : stmt_S6_angles4i) (hvL : stmt_S5_vertLeak_SJ3)
    (hrL : stmt_S5_rLeakH_SJ3) : stmt_S10_horiz_SJ3 := by
  intro iv hH hX hv s hs data0 hd etav av amv hdf t ht ty i hty
  obtain ⟨hF, hP, hG, hT, hS1, hS2, hA, hO, -⟩ := verdict_parts hv
  obtain ⟨-, -, -, -, -, htcoR⟩ := IR.s3_verdict_parts hv hs hd
  have htco := s3_truncClassOk_of htcoR
  obtain ⟨-, -, hav, hamv, -⟩ := s3_verdict_more hv hs hd hdf
  have htc := hT
  have hgp := hG
  have hs1 := hS1
  have hord := hO
  have hcR : 0 < cR iv := IR.s3_cR_pos T3.S1_frame_full hH hF hS1
  obtain ⟨ht0R, -⟩ := IR.s3_schur1 hS1
  have ht0 : 0 ≤ tausOf iv := ht0R
  have hllR := IR.s3_schur2 hS2
  have hll : ∀ k < 4, tausOf iv < lloOf iv k := fun k hk => hllR k hk
  have htl : tausOf iv < lloOf iv 0 := hll 0 (by norm_num)
  have hpt := s3_pt_of h4 h5 h6 hvL hH hX hF hP hG hT hS1 hS2 hA hO hcR ht
  have h0u : eigR (Xtil iv .S t) 0 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q :=
    s3_eig_le_lhi_i h5 hH hX hF hP hG hT hS1 hS2 hO ht (k := 0) (by norm_num)
  have hdfF : deepFoldF iv s data0 = some (etav, av, amv) := by rw [← s3_deepFold_eq]; exact hdf
  have hdeep : ∃ a am' η, deepOf iv s data0 (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am' := by
    have hcl : (3, iv.II + 1, s.1[iv.II + 1]!, vsmul (ctxOf iv) s.2.1[iv.II + 1]! ((s.2.2.2[iv.II + 1 - 1]!)[1]!)) ∈ clsOf iv s := by
      unfold clsOf clsS
      rw [show (s0Of iv).II = iv.II from rfl]
      simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inr ⟨(3, 1), Or.inl rfl, iv.II + 1, ⟨by omega, by omega⟩, rfl⟩
    obtain ⟨d0, hd0, hcd⟩ := (s3_memD0 hd).2 _ hcl
    have har := s3_carep hcd
    simp only [ge_iff_le, le_refl, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at har
    exact s3_deepFold hdfF (Array.mem_toList_iff.mpr hd0) har
  rw [dy_eq, RdY_eq, s3_dRy_eq, nfzh_eq, tfzh_eq, s3_etahS_eq]
  obtain ⟨τ, hτ, hpos, hLE⟩ : ∃ τ : Fin 3, typOf ty = τ.val ∧ pos ty i = i ∧
      LE 3 (J0S3 iv + t) ty i = RKhalf 3 (J0S3 iv + t) τ (chainVec 3 (J0S3 iv + t) i) := by
    cases ty <;> first | exact ⟨0, rfl, rfl, rfl⟩ | exact ⟨1, rfl, rfl, rfl⟩ | exact ⟨2, rfl, rfl, rfl⟩ | simp [typOf] at hty
  simp only [L1, posOf, hτ, hpos, hLE]
  obtain ⟨p, hp⟩ : ∃ p, min i (iv.II + 1) = p := ⟨_, rfl⟩
  rw [hp]
  have hpI : p ≤ iv.II + 1 := by omega
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  obtain ⟨-, hS6, -, -, -⟩ := h6 iv hH hX hF hP hG hT hS1 hS2 hO hA t ht
  obtain ⟨hlam, -, -⟩ := h5 iv hH hX hF hP hG hT hS1 hS2 hO
  have hC := hH
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := S0b.InI_pos3 iv hH ht
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  obtain ⟨hrm, hrq⟩ := s4h_rates h4 hH htc ht
  have hrm0 : (0 : ℝ) ≤ (rmaxOf iv : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) (hrm 0 (Nat.zero_le _))
  have hrmj : ∀ j, |rate 3 (stE iv j τ) (J0S3 iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q := fun j => hrm _ (s3_stE_le iv j τ)
  obtain ⟨hL1, hL2⟩ := hrL iv hH hX hF hP hG hT hS1 hS2 hO t ht τ _ _ hrm hrq
  rw [max_div_div_right hQ0.le, ← Int.cast_max, ← rQmOf.eq_1] at hL1 hL2
  have hsR0 : 0 ≤ sR iv t := s3_sR_nonneg iv t
  have hlo : ∀ m < 4, (lloOf iv m : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0S3 iv + t) (m + 1) := fun m hm => by
    have h1 := IR.s3_lower_le_at (hlam m hm t ht) ht
    rw [show lamTOf iv m = (s5Of iv).lamT[m]! from rfl, ← (llo_eq iv (k := m) hm).1] at h1
    exact h1
  have hlpos : ∀ m < 4, 0 < lam 3 (J0S3 iv + t) (m + 1) := fun m hm => pos_of_mul_pos_right (lt_of_lt_of_le (div_pos
    (by exact_mod_cast (show (0 : ℤ) < lloOf iv m by have := hll m hm; omega)) hQ0) (hlo m hm)) hsR0
  have hunit : ∀ m < 4, ‖sigF iv m t • phi 3 (J0S3 iv + t) (m + 1)‖ = 1 := fun m hm => by
    rw [norm_smul, Real.norm_eq_abs, show |sigF iv m t| = 1 by unfold sigF sgnR; split_ifs <;> norm_num, one_mul]
    exact dPhi_unit_of_pos _ (S0op_good hN hJ) m (hlpos m hm)
  have hRp : ∀ m < 4, ∃ R : Lp ℝ 2 (mu3 3), ⟪sigF iv m t • phi 3 (J0S3 iv + t) (m + 1), RKhalf 3 (J0S3 iv + t) τ
      (chainVec 3 (J0S3 iv + t) p)⟫_ℝ = ⟪R, (Top 3 (J0S3 iv + t) ^ p) (bvec 3 (J0S3 iv + t))⟫_ℝ ∧
      ⟪sigF iv m t • phi 3 (J0S3 iv + t) (m + 1), s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t p)⟫_ℝ = ⟪R, xIt iv s q0 t p⟫_ℝ ∧
      ‖R‖ ≤ (RqOf iv : ℝ) / 2 ^ Q := fun m hm => by
    obtain ⟨R, e1, e2, e3⟩ := s4h_Rfr (φ := sigF iv m t • phi 3 (J0S3 iv + t) (m + 1))
      hH hF ht τ hm (hlpos m hm) (by rw [map_smul, smul_comm]; exact congrArg (sigF iv m t • ·) (Top_dPhi hN hJ m))
      ((Hinv 3).smul_mem _ (dPhi_mem hN hJ m)) (hunit m hm) (hS6 m hm) (hlo m hm)
      (by have := hll m hm; omega) hsR0 hrm0 hrmj (Int.cast_nonneg (s3_int_nonneg_of_div
        (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hS6 m hm)) (by positivity)))) hL1 hL2
    exact ⟨R, by rw [e1, Khalf_chainVec hN hJ], e2 _ (PL_embSN3 hst _), e3⟩
  have hxE : embS3 (stE iv) (vecAt (nSt iv) (fun t' j => rate 3 (M.S10.labA iv τ)[j]! (J0S3 iv + t') * phiIt iv s q0 p t' j) t) =
      s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t p) := by
    rw [xIt, s4h_Rc_embS hst]; congr 1; unfold vecAt; congr 1; funext j
    show rate 3 (M.S10.labA iv τ)[j.val]! (J0S3 iv + t) * phiIt iv s q0 p t j.val =
      rate 3 (stE iv ⟨j.val, j.isLt⟩ τ) (J0S3 iv + t) * phiIt iv s q0 p t j.val
    rw [s3_labA_get hH τ j]
  obtain ⟨hψ, hκ, htr, hpts⟩ := s4h_setup h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  obtain ⟨hmo, hdevs⟩ := s4h_model h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  obtain ⟨-, hr0, hr1, hr21, hr21', hdn0, hdn1, hE0⟩ := hmo 0
  obtain ⟨hgeo, -⟩ := s3_epsPos h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  have hRD := s4h_Rtail h4 hH hF htc hgp hs1 hord hcR hs hd (s3_tco htco).1 htl ht0 ht hpt hq0 τ hL1 hL2 p hpI
  obtain ⟨hu, hM, hXp, hKu, hY⟩ := hpts p hpI
  obtain ⟨hu0, hM0, hX0, hKu0, hY0⟩ := hpts 0 (Nat.zero_le _)
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hβ : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, bvec 3 (J0S3 iv + t)⟫_ℝ := by
    have h := lt_of_lt_of_le (mul_pos (by linarith) hu0) (s3_norm_dev hψ hu0 htr (by linarith) hKu0 hX0 hY0).1
    rw [pow_zero, ContinuousLinearMap.one_apply, real_inner_smul_right] at h; exact pos_of_mul_pos_right h hM0.le
  have hmod := s3_model_eT hJ hσ hβ
  have hg0 : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (bvec 3 (J0S3 iv + t))‖ ≤ (geoOf iv s data0 0 : ℝ) / 2 ^ Q := by
    have h := hgeo 0; rwa [pow_zero, ContinuousLinearMap.one_apply, min_eq_left (Nat.zero_le _)] at h
  have hGe := (hmod p).2.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans hg0)
  have hα : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t p⟫_ℝ := lt_of_lt_of_le (mul_pos (by linarith) hu) hKu
  have hkt : trelOf iv s data0 < kap0Of iv data0 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hQ0).mp (show (trelOf iv s data0 : ℝ) / 2 ^ Q < (kap0Of iv data0 : ℝ) / 2 ^ Q by linarith)
  have hRL0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hRD) hu
  have hy0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hY) hα
  have hRd : (0 : ℝ) ≤ RdYOf iv s data0 := by
    have h := le_hi_of_mem (SI.mem_div (SI.mem_add (SI.mem_pt (RdLrawOf iv s data0)) (SI.mem_mul (SI.mem_mul (SI.mem_pt (rmaxOf iv))
      (SI.mem_pt (yv0Of iv data0))) (SI.mem_pt (trelOf iv s data0)))) (SI.mem_sub (SI.mem_pt (kap0Of iv data0))
      (SI.mem_pt (trelOf iv s data0))) (Or.inl (show (0 : ℤ) < kap0Of iv data0 - trelOf iv s data0 by omega)))
    exact_mod_cast s3_int_nonneg_of_div (le_trans (div_nonneg (add_nonneg hRL0 (mul_nonneg (mul_nonneg hrm0 hy0) htr))
      (by linarith)) h)
  obtain ⟨hRdY, hnf, htf⟩ := s4h_si iv s data0 hkt (Int.cast_nonneg (s3_int_nonneg_of_div ((norm_nonneg _).trans
    (hdevs p hpI)))) (by obtain ⟨R, -, -, h⟩ := hRp 0 (by norm_num); exact_mod_cast s3_int_nonneg_of_div ((norm_nonneg _).trans h))
    (by exact_mod_cast s3_int_nonneg_of_div ((norm_nonneg _).trans hg0)) (by exact_mod_cast s3_int_nonneg_of_div hy0) hRd
  obtain ⟨c1, c2, c3, c4, c5⟩ := s4h_pos hψ hM hu htr (by linarith) hKu hXp hY (hdevs p hpI) hRD
    (s4h_norm_Rc hst hrm0 hrmj _) hrm0 hRdY (hRp 0 (by norm_num)) hGe hnf htf
  have hE1 := phiIt_encl hH hq0 hx0 hok p hpI
  have horth : ∀ l : ℕ, ⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2), sigF iv 0 t • phi 3 (J0S3 iv + t) 1⟫_ℝ = 0 :=
    fun l => by
      rw [real_inner_smul_left, real_inner_smul_right, show ⟪phi 3 (J0S3 iv + t) (l + 2), phi 3 (J0S3 iv + t) 1⟫_ℝ = 0 from
        dPhi_orth hN hJ (l + 1) 0 (by omega), mul_zero, mul_zero]
  have hxn : ‖vecAt (nSt iv) (phiIt iv s q0 p) t‖ = ‖xIt iv s q0 t p‖ := (norm_embSN3 hst _).symm
  have hx1 : embS3 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 p) t) = xIt iv s q0 t p := rfl
  rcases lt_or_ge i (iv.II + 1) with hi | hi
  · rw [show i = p by omega]
    refine ⟨_, _, _, hE1, encl_vdm (M.S10.rt_encl_S iv hH τ) hE1, c1, ?_, ?_, ?_, fun l hl => ?_⟩ <;>
      rw [if_neg (show p ≠ iv.II + 1 by omega), add_zero]
    · rw [hxn]; exact c2
    · rw [hxE, hxn]; exact c3
    · rw [hxE]; exact c4
    · rw [hxE, tfzhOf, Int.cast_min, ← min_div_div_right hQ0.le]
      exact c5 _ (hunit _ (by omega)) (horth l) (hRp _ (by omega))
  obtain rfl : p = iv.II + 1 := by omega
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨a, am', η, hdo, hη, hava, hamva⟩ := hdeep
  have hla := s4h_deep_a h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt h0u hq0 Kind.TX _ (Or.inl ⟨rfl, rfl⟩) hdo hη
    hava hamva hav hamv (i := iv.II) le_rfl
  obtain ⟨-, -, ham, -, ha0, -⟩ := s3_deepOf_spec hdo
  have hal : a ≤ lhiOf iv 0 := by exact_mod_cast (div_le_div_iff_of_pos_right hQ0).mp (hla.trans hpt.2.2.2.2.1)
  have hRP : ∀ k, (lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k =>
    (pow_le_pow_left₀ hr0 hr21 k).trans (by rw [le_div_iff₀ hQ0]; exact s3_r21P_ge iv hr21' k)
  have hRQ : ∀ k, (r21POf iv k : ℝ) / 2 ^ Q ≤ ((r21POf iv k + r21POf iv (k + 1) : ℤ) : ℝ) / 2 ^ Q := fun k => by
    rw [Int.cast_add, add_div]
    linarith [div_nonneg ((mul_nonneg (pow_nonneg (div_nonneg hr21' hQ0.le) (k + 1)) hQ0.le).trans
      (s3_r21P_ge iv hr21' (k + 1))) hQ0.le]
  have hdn : 0 < (s10Of iv s data0).dene := by exact_mod_cast (div_pos_iff_of_pos_right hQ0).mp hdn0
  have he1 := (norm_sub_le _ _).trans ((add_le_add (hmo (j + 1)).1 (hmo (iv.II + 1)).1).trans (s4h_dec2 (pow_nonneg hr0 _)
    ((pow_le_pow_of_le_one hr0 hr1 (show iv.II + 1 ≤ j + 1 by omega)).trans (hRP (iv.II + 1))) (hRP (iv.II + 1)) (hRQ (iv.II + 1)) hE0
    hdn0 hdn1 (s3_ed_ge hdn)))
  have he2 := (norm_sub_le _ _).trans ((add_le_add (hmo j).1 (hmo iv.II).1).trans (s4h_dec2 (pow_nonneg hr0 _)
    ((pow_le_pow_of_le_one hr0 hr1 (show iv.II ≤ j by omega)).trans (hRP iv.II)) (hRP iv.II) (hRQ iv.II) hE0 hdn0 hdn1 (s3_edv_ge hdn)))
  have hsq0 : (0 : ℝ) ≤ (sq2C : ℝ) / 2 ^ Q := (Real.sqrt_nonneg 2).trans s3_sq2_ge'
  have hθ0 : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hS6 0 (by norm_num))) (by positivity)
  have hYk : ∀ k ≤ iv.II + 1, ‖sigF iv 0 t • phi 3 (J0S3 iv + t) 1 + eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)
      ((Top 3 (J0S3 iv + t) ^ k) (bvec 3 (J0S3 iv + t)))‖ ≤ ((SQ + geoOf iv s data0 k + umul sq2C (thetaOf iv 0) : ℤ) : ℝ) / 2 ^ Q :=
    fun k hk => by
      have h := hgeo k; rw [min_eq_left hk] at h
      rw [Int.cast_add, Int.cast_add, SQ_cast, add_div, add_div, div_self hQ0.ne']
      exact (norm_add_le _ _).trans (by rw [hψ]; linarith [s3_umul_ge2 sq2C (thetaOf iv 0), mul_nonneg hsq0 hθ0])
  have hl1 : 0 < lam 3 (J0S3 iv + t) 1 := hlpos 0 (by norm_num)
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 by omega)) hQ0
  have hrQm : (rmaxOf iv : ℝ) / 2 ^ Q ≤ (rQmOf iv : ℝ) / 2 ^ Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (rmaxOf iv) (tcOf iv).rQ) hQ0.le
  have hcQs0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) hpt.1.1
  have hta0 : (0 : ℝ) ≤ (tausOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hK := s4h_rTf_ge (show 0 < lloOf iv 0 by omega)
  have hK0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg (hrm0.trans hrQm) (add_nonneg zero_le_one (div_nonneg (add_nonneg hcQs0 hta0) hlo0.le))) hK
  have hRT : ∀ w ∈ Hinv 3, ‖RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) w))‖ ≤
      lam 3 (J0S3 iv + t) 1 * ((rTfOf iv : ℝ) / 2 ^ Q) * ‖w‖ := fun w hw => by
    have h1 := s4h_RT_norm hC hJ τ hsR0 hrm0 hrmj (fun z hz => s3_norm_le_lam hl1.le _ z hz (Top_mem hN hJ z hz)
      (fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).1)) hL1 hL2 w hw
    have h2 := s4h_step_alg (bq := 0) (bl := 0) (ρ := 1) (E := ‖w‖) (hrm0.trans hrQm) hrQm (mul_nonneg hsR0 hl1.le)
      (one_mul _).ge hcQs0 hta0 hlo0 hpt.2.2.1 le_rfl hK (norm_nonneg w) (zero_mul _).symm le_rfl
    exact le_of_mul_le_mul_left (by linarith) (pos_of_mul_pos_left (lt_of_lt_of_le hlo0 hpt.2.2.1) hl1.le)
  have hum : 0 ≤ umul (lhiOf iv 0) ((s10Of iv s data0).edv) := s3_int_nonneg_of_div ((mul_nonneg (div_nonneg (Int.cast_nonneg
    (show (0 : ℤ) ≤ lhiOf iv 0 by omega)) hQ0.le) ((norm_nonneg _).trans he2)).trans (s3_umul_ge2 _ _))
  obtain ⟨hdR, hXe⟩ := s4h_si_deep iv s data0 hav hamv (by omega) (by omega)
    (s3_int_nonneg_of_div ((norm_nonneg _).trans (hYk iv.II (Nat.le_succ _)))) (s3_int_nonneg_of_div hK0)
    (s3_int_nonneg_of_div ((norm_nonneg _).trans he2)) (s3_int_nonneg_of_div ((norm_nonneg _).trans he1))
    (s3_int_nonneg_of_div ((norm_nonneg _).trans (hYk (iv.II + 1) le_rfl)))
  obtain ⟨d1, d2, d3⟩ := s4h_deepM (S := Hinv 3) (T := Top 3 (J0S3 iv + t))
    (RT := RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t))
    (fun k => RKhalf 3 (J0S3 iv + t) τ (chainVec 3 (J0S3 iv + t) k)) iv.II j hψ (topPow_mem hJ) (fun k => (hmod k).1)
    (fun k => by rw [s3_inner_pow hJ, s3_inner_pow hJ]; ring) hl1 (fun k => s4h_chain_succ hJ τ k) hRT hK0 he1 he2
    (hYk (iv.II + 1) le_rfl) (hYk iv.II (Nat.le_succ _)) hdR hXe c2 c3
  refine ⟨_, _, _, hE1, encl_vdm (M.S10.rt_encl_S iv hH τ) hE1, mul_pos hα (inv_pos.mpr (hmod (j + 1)).1), ?_, ?_, ?_,
    fun l hl => ?_⟩ <;> rw [if_pos rfl, Int.cast_add, add_div]
  · rw [hxn, add_comm ((dyF iv s data0 : ℝ) / 2 ^ Q)]; exact d1
  · rw [hxE, hxn, add_comm ((RdYOf iv s data0 : ℝ) / 2 ^ Q)]; exact d2
  · rw [hxE]; exact (d3 _).1 _ c4
  · rw [hxE, hx1, tfzhOf, Int.cast_min, ← min_div_div_right hQ0.le]
    refine (d3 _).2 _ (hunit (l + 1) (by omega)) _ ?_
    exact c5 _ (hunit (l + 1) (by omega)) (horth l) (hRp (l + 1) (by omega))

/-- ★★ **S10-SJ, horizontal classes, closed** (closed S4 rows, S5i and S6i; D8-SJ and H2-SJ closed here) -/
theorem stmt_S10_horiz_SJ3_holds : stmt_S10_horiz_SJ3 :=
  stmt_S10_horiz_SJ3_of BL3.S4_L5_holds (P5.S5i_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full BL3.S4_L5_holds) (P6.S6i_of T3.S0_applyK_full T3.S0_dense_full T3.S1_frame_full BL3.S4_L5_holds) stmt_S5_vertLeak_SJ3_holds stmt_S5_rLeakH_SJ3_holds

end G2Num.CertSJ3Y.S10
