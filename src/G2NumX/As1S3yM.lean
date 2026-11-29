/- generated from G2SJ3.As1S 9ce2e416 -/
/- generated from S3S10As1.lean 746a827c; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10As1 (S10b assembly part 1; core 5c, model 3): the stage facts at t from the named stage statements, the
parts of the verdict the classes use, and the eps bound of every class: ‖ε_L‖ = ‖eT(φ_1, T^k b)‖ ≤ min(neps, geo p) + dy
(geo(iv.II + 1) + dy at the last position), from the model's decay and the normalized deviation dy at every position.
Small-J, op mode (2026-11-28): s3Pt from S4, stmt_S5_schur4i and stmt_S6_angles4i (Spec4i) and D8-SJ
(StmtsS10a), the vertical tails from P14.tail_vtl; the verdict through records (verdict_parts, IR.s3_verdict_parts,
the matches of verdictOfB) with bridges to my stage-10 getters (vertNormOk, truncClassOk); core 5c's cxl > 0 and the XOK grid
and beta parts are not needed (no Combes-Thomas terms).
-/
import G2NumX.Dp2S3yM
import G2SJ.BridgeS4iS3y
import G2SJ.StmtsS10a3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- the verdict's checks the classes use beyond IR.s3_verdict_parts: the angle and order checks (P14.verdict_parts), the
vertical normalization and the deep signs (the matches of iterS, data0S and deepFoldS) -/
theorem s3_verdict_more {iv : IvData} (hv : verdictOfB iv = true) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) {etav av amv : Int}
    (hdf : deepFoldOf iv s data0 = some (etav, av, amv)) :
    angleOk iv = true ∧ vertNormOkR (s10Of iv s data0) = true ∧ 0 < av ∧ 0 < amv ∧ orderOkOf iv = true := by
  obtain ⟨-, -, -, -, -, -, hA, hO, -⟩ := verdict_parts hv
  unfold verdictOfB at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := hv
  split at hm
  · exact absurd hm Bool.false_ne_true
  · rename_i s' hs'
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    split at hm
    · exact absurd hm Bool.false_ne_true
    · rename_i d0 h0'
      obtain rfl : d0 = data0 := Option.some.inj (h0'.symm.trans hd)
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨-, hvn⟩, hm2⟩ := hm
      split at hm2
      · exact absurd hm2 Bool.false_ne_true
      · rename_i e a' m' hdf'
        have he : some (e, a', m') = some (etav, av, amv) := hdf'.symm.trans hdf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
        exact ⟨hA, hvn, hm2.1.1, hm2.1.2, hO⟩

/-- the record's vertical normalization is my getter's (dAl_eq, am_eq) -/
theorem s3_vertNorm_of {iv : IvData} {s : ItSt} {d : Array CData} (h : vertNormOkR (s10Of iv s d) = true) :
    vertNormOk iv s d = true := by
  unfold vertNormOkR at h
  unfold vertNormOk
  rw [← dAl_eq, ← am_eq]
  exact h

/-- the record's truncation check is my getter's (s3_u0b_eq, kap0_eq, trel_eq, ve_eq) -/
theorem s3_truncClassOk_of {iv : IvData} {s : ItSt} {d : Array CData} (h : truncClassOkR (s6Of iv) (s10Of iv s d) = true) :
    truncClassOk iv s d = true := by
  unfold truncClassOkR at h
  unfold truncClassOk
  rw [← s3_u0b_eq iv s d, ← kap0_eq iv s d, ← trel_eq iv s d, ← ve_eq iv s d]
  exact h

/-- **the stage facts at t** (s3Pt, op mode) from S4, stmt_S5_schur4i, stmt_S6_angles4i (Spec4i) and D8-SJ
(stmt_S5_vertLeak_SJ3); the vertical tails of the kinds S, T_X, T_Y from P14.tail_vtl -/
theorem s3_pt_of (h4 : stmt_S4_L5) (h5 : stmt_S5_schur4i) (h6 : stmt_S6_angles4i) (hvL : stmt_S5_vertLeak_SJ3)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hF : frameOk iv = true) (hP : pointOk iv = true)
    (hG : gapsOk iv = true) (hT : truncOk iv = true) (hS1 : schurOk1 iv = true) (hS2 : schurOk2 iv = true)
    (hA : angleOk iv = true) (hO : orderOkOf iv = true) (hcR : 0 < cR iv) {t : ℝ} (ht : InI iv t) :
    s3Pt iv t := by
  obtain ⟨hlam, -, hpt⟩ := h5 iv hH hX hF hP hG hT hS1 hS2 hO
  obtain ⟨hc, hτ, hll⟩ := hpt t ht
  obtain ⟨-, hS6, -, -, hDK⟩ := h6 iv hH hX hF hP hG hT hS1 hS2 hO hA t ht
  obtain ⟨hdk, htr⟩ := hDK 0 (by norm_num)
  obtain ⟨hX1, hY1⟩ := hvL iv hH hX hF hP hG hT hS1 hS2 hO t ht
  have h0 := IR.s3_lower_le_at (hlam 0 (by norm_num) t ht) ht
  have h0u := IR.s3_le_upper_at (hlam 0 (by norm_num) t ht) ht
  have h1u := IR.s3_le_upper_at (hlam 1 (by norm_num) t ht) ht
  rw [show lamTOf iv 0 = (s5Of iv).lamT[0]! from rfl, ← (llo_eq iv (k := 0) (by norm_num)).1] at h0
  rw [show lamTOf iv 0 = (s5Of iv).lamT[0]! from rfl, ← (llo_eq iv (k := 0) (by norm_num)).2] at h0u
  rw [show lamTOf iv 1 = (s5Of iv).lamT[1]! from rfl, ← (llo_eq iv (k := 1) (by norm_num)).2] at h1u
  exact ⟨⟨hc, hτ, (hll 0 (by norm_num)).1, (hll 3 (by norm_num)).1, (hll 1 (by norm_num)).2,
      tail_vtl h4 hH hT hcR ht (k := 0) (by norm_num), hdk, htr⟩,
    hS6 0 (by norm_num), h0, h1u, h0u, hX1, hY1, tail_vtl h4 hH hT hcR ht (k := 1) (by norm_num),
    tail_vtl h4 hH hT hcR ht (k := 2) (by norm_num)⟩

/-- eT is unchanged by a sign of φ -/
theorem s3_eT_sig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ * σ = 1) (φ x : E) :
    ‖eT (σ • φ) x‖ = ‖eT φ x‖ := by
  have h : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h with rfl | rfl
  · rw [one_smul]
  · have e : eT ((-1 : ℝ) • φ) x = -eT φ x := by
      unfold eT; rw [neg_one_smul, inner_neg_left, inv_neg, neg_smul_neg, neg_smul]
    rw [e, norm_neg]

/-- **the normalized deviation at every position** (ψ = σ_0 φ_1): ⟨ψ, b⟩ > 0, ‖eT(ψ, b)‖ ≤ eps0 + dy, and for every
p ≤ iv.II + 1, ‖eT(ψ, T^p b) - eT(ψ, x_p)‖ ≤ dy -/
theorem s3_epsPos (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) :
    (∀ k, ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ k) (bvec 3 (J0S3 iv + t)))‖ ≤
      (geoOf iv s data0 (min k (iv.II + 1)) : ℝ) / 2 ^ Q) ∧
    ∀ p ≤ iv.II + 1, ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ p) (bvec 3 (J0S3 iv + t))) -
      eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t p)‖ ≤ (dyF iv s data0 : ℝ) / 2 ^ Q := by
  have hpt0 := hpt
  obtain ⟨⟨-, -, h5l, h5l3, hu1, htl5, hdk, htr⟩, hS6, hl1, hl2, -, -, -, htX, htY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := S0b.InI_pos3 iv hH ht
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tco htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, -⟩ := s3_vsetup h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl hH hq0 hx0 hok
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h := hdk0; unfold thDKOf at h; push_cast at h; linarith
  have hθ' : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := div_nonneg hth0 hQ0.le
  have he : 0 ≤ epsVsOf iv := IR.s3_epsVs_nonneg h4 hH htc hcR
  obtain ⟨hcq, hqb⟩ := IR.s3_tc_rows h4 hH htc
  have hcQ : 0 ≤ cQsOf iv :=
    IR.s3_cQs_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv) hcq (IR.s3_sc_nonneg hcR)
  have htrel := s3_trel_nonneg s data0 hllo hu0b (rho_ge_one htl ht0 he) (by exact_mod_cast hqb)
    (le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (IR.s3_inI_zero iv)))
    (add_nonneg (div_nonneg (by exact_mod_cast he) hQ0.le) (div_nonneg (by exact_mod_cast hcQ) hQ0.le))
  have hTr0 : (0 : ℝ) ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOf iv s data0 < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s data0) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hsR0 : 0 ≤ sR iv t := s3_sR_nonneg iv t
  have hla1 : 0 < lam 3 (J0S3 iv + t) 1 := lam1_pos hN hJ
  have hv1 := vhatL_unit hH hF (k := 0) (by norm_num) ht
  have hl0p : 0 < eigR (Xtil iv .S t) 0 := lt_of_lt_of_le hlo0 h5l
  have hn := s3_nSt_pos hl0p
  have hS1 : ‖phiS0 iv t‖ = 1 := s3_phiS0_unit hH t hn
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφS1 : ‖phiS iv t‖ = 1 := s3_phiS_unit hH t hn
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 3 (J0S3 iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hψ1 : ‖sigF iv 0 t • phi 3 (J0S3 iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  -- θ_0 < 1/2 (ve, dene)
  have hef : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyF iv s data := rfl
  have hef' : eps0fOf iv s data0 = eps0Of data0 + dyF iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hvf : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl
  have hvf' : veOf iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hde' : (s10Of iv s data0).dene = (veOf iv s data0 * veOf iv s data0).lo := dene_def iv s data0
  have hE0 : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOf iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  rw [hde'] at hdene
  have hdene' : 0 < (veOf iv s data0 * veOf iv s data0).lo := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  obtain ⟨hθh, -, hDe1⟩ := s3_theta_gen hm hve hdene hth0 hE0
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyF iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  -- the orientation of φS and its sine against ψ
  have horient : 0 ≤ ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, phiS iv t⟫_ℝ := s3_orient hψ1 hφS1 hθh hθ' hS6 hnear
  have hsga : |sgnS iv t| = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsθ : ‖phiS iv t - ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF iv 0 t * (sgnS iv t * ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ) * sigF iv 0 t =
        sgnS iv t * ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ := by
      linear_combination (sgnS iv t * ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ) * hσ
    have e : phiS iv t - ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) =
        sgnS iv t • (phiS0 iv t - ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ • phi 3 (J0S3 iv + t) 1) := by
      show sgnS iv t • phiS0 iv t - ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, sgnS iv t • phiS0 iv t⟫_ℝ •
        (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- every position p ≤ iv.II + 1
  have hpos : ∀ p ≤ iv.II + 1, 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1,
      MIt iv s q0 t p • (Top 3 (J0S3 iv + t) ^ p) (bvec 3 (J0S3 iv + t))⟫_ℝ ∧ 0 < MIt iv s q0 t p ∧
      ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ p) (bvec 3 (J0S3 iv + t))) -
        eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t p)‖ ≤ (dyF iv s data0 : ℝ) / 2 ^ Q := by
    intro p hp
    obtain ⟨hux, hMx, hXx, hex⟩ := hit p hp
    have hexE : ‖eT (phiS iv t) (xIt iv s q0 t p)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
      le_trans hex (mul_le_of_le_one_left (div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le)
        (pow_le_one₀ hρ0 hρ1))
    obtain ⟨hk1, hk2⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
    have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ ≤
        ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t p⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
    have hψx : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t p⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
    have hYx : ‖xIt iv s q0 t p‖ ≤
        (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t p⟫_ℝ := by
      calc ‖xIt iv s q0 t p‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ := hk2
        _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
              ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
        _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
              ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t p⟫_ℝ :=
            mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx.le
    obtain ⟨hps, hdev⟩ := s3_norm_dev hψ1 hux hTr0 (by linarith) hKu hXx hYx
    refine ⟨lt_of_lt_of_le (mul_pos (by linarith) hux) hps, hMx, ?_⟩
    rw [← s3_eT_smul _ _ hMx.ne']
    exact le_trans hdev hD
  obtain ⟨hp0, hM0, hd0⟩ := hpos 0 (Nat.zero_le _)
  have hT0 : (Top 3 (J0S3 iv + t) ^ 0) (bvec 3 (J0S3 iv + t)) = bvec 3 (J0S3 iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hp0 hd0
  obtain ⟨-, heT0⟩ := s3_eps0_class0 hH hF hd (hφi 0 (by omega)) ht _ hS6
  refine ⟨fun k => ?_, fun p hp => (hpos p hp).2.2⟩
  have hβ : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, bvec 3 (J0S3 iv + t)⟫_ℝ := by
    rw [real_inner_smul_right] at hp0
    exact pos_of_mul_pos_right hp0 hM0.le
  have heb : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (bvec 3 (J0S3 iv + t))‖ ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := by
    have heT0' : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := heT0
    have h1 := norm_sub_norm_le (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (bvec 3 (J0S3 iv + t)))
      (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t 0))
    rw [hEf]; linarith
  -- the model's decay at rate λ_2/λ_1 ≤ r21 and the geo bound
  have hsl : 0 < sR iv t * lam 3 (J0S3 iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := pos_of_mul_pos_left hsl hla1.le
  have hla2 : 0 ≤ lam 3 (J0S3 iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 3 (J0S3 iv + t) 2 ≤ lam 3 (J0S3 iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi1 : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast s3_r21_nonneg hllo hlhi1
  have hr0 : 0 ≤ lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hr_le : lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    rw [← mul_div_mul_left _ _ hs0.ne']
    calc (sR iv t * lam 3 (J0S3 iv + t) 2) / (sR iv t * lam 3 (J0S3 iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 3 (J0S3 iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi1) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hm := (s3_model_eT hJ hσ hβ k).2
  have hk1 : (lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1) ^ k ≤ (r21POf iv (min k (iv.II + 1)) : ℝ) / 2 ^ Q := by
    have h1 := pow_le_pow_left₀ hr0 hr_le (min k (iv.II + 1))
    have h2 := s3_r21P_ge iv hr21' (min k (iv.II + 1))
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right (le_trans (pow_le_pow_of_le_one hr0 hr1 (min_le_left k (iv.II + 1))) h1)
      hQ0.le) h2
  have hR : (0 : ℝ) ≤ (r21POf iv (min k (iv.II + 1)) : ℝ) / 2 ^ Q := le_trans (pow_nonneg hr0 k) hk1
  have hE' : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
  rw [← hde'] at hdene' hDe1
  have hdene0 : (0 : ℝ) < ((s10Of iv s data0).dene : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdene') hQ0
  have hg := s3_geo_ge hdene' (min k (iv.II + 1))
  have h4 := s3_geo4 hE' hR hdene0 hDe1
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  calc _ ≤ (lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1) ^ k *
        ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (bvec 3 (J0S3 iv + t))‖ := hm
    _ ≤ (r21POf iv (min k (iv.II + 1)) : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) :=
        mul_le_mul hk1 heb (norm_nonneg _) hR
    _ ≤ _ := by linarith [mul_nonneg hR hE', div_nonneg hthtr hQ0.le]

end G2Num.CertSJ3Y.S10
