/- generated from G2SJ3.S10HzDS 533561c7 -/
/- generated from S10HzD.lean 86791c6f; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzDS (S10HzD in the small-J world, last position): deepOf's a ≤ s λ_1. The body of s4h_deep_a is
the part of my small-J s3_vert_deep (G2SJ3/Dp2S, the frozen set) before its deep core, lines " have hpt0 := hpt" .. haS,
extracted unchanged by; the statement is s3_vert_deep's (with its hypothesis h0u) with the conclusion haS.
-/
import G2NumX.Dp2S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 1000000 in
/-- deepOf's a ≤ s λ_1 at the deep class of the core (from s3_vert_deep) -/
theorem s4h_deep_a (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    (h0u : eigR (Xtil iv .S t) 0 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q)
    {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (hk : (k = Kind.TX ∧ Op = TX 3 (J0S3 iv + t)) ∨ (k = Kind.TY ∧ Op = TY 3 (J0S3 iv + t)))
    {a am' η etav av amv : Int} (hdo : deepOf iv s data0 (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!) = some (a, am', η))
    (hη : η ≤ etav) (hav : av ≤ a) (hamv : amv ≤ am') (hav0 : 0 < av) (hamv0 : 0 < amv) {i : ℕ} (hi : iv.II ≤ i) :
    (a : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0S3 iv + t) 1 := by
  have hpt0 := hpt
  obtain ⟨⟨h5c, h5t, h5l, h5l3, hu1, htl5, hdk, htr⟩, hS6, hl1, hl2, hlh0, hTX, hTY, htX, htY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := S0b.InI_pos3 iv hH ht
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tco htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, hrk⟩ := s3_vsetup h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  obtain ⟨hux, -, -, hex⟩ := hit iv.II (by omega)
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl hH hq0 hx0 hok
  have h2i := itOf_spec2 hs iv.II (by omega)
  -- the kind
  have hOp : (∀ y ∈ Hinv 3, Op y ∈ Hinv 3) ∧
      (∀ f g, f ∈ Hinv 3 → g ∈ Hinv 3 → |⟪f, Op g⟫_ℝ| ≤ lam 3 (J0S3 iv + t) 1 * (‖f‖ * ‖g‖)) := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s3_TX_mem hJ, fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).2.1⟩
    · exact ⟨s3_TY_mem hJ, fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).2.2.1⟩
  obtain ⟨hOpH, hOpM⟩ := hOp
  -- scalars
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h := hdk0; unfold thDKOf at h; push_cast at h; linarith
  have hθ0 : 0 ≤ thetaOf iv 0 := by exact_mod_cast hth0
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
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  have hdy0' : (0 : ℝ) ≤ (dyF iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdy0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYv0 : (0 : ℝ) ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (by linarith) hK0.le) hYv
  have hsR0 : 0 ≤ sR iv t := s3_sR_nonneg iv t
  have hsl : 0 < sR iv t * lam 3 (J0S3 iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hla1 : 0 < lam 3 (J0S3 iv + t) 1 := lam1_pos hN hJ
  have hlhi0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q := le_trans hsl.le hlh0
  have hlh0i : 0 ≤ lhiOf iv 0 := s3_int_nonneg_of_div hlhi0
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  have hEv0 : (0 : ℝ) ≤ (epsVsOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he) hQ0.le
  -- the unit vectors and the angles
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
  -- ve, dene: θ_0 < 1/2 and the condition of s3_nratio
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
  have hdene' : 0 < (s10Of iv s data0).dene := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  have hdene2 := hdene
  rw [hde'] at hdene2
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene2 hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hw : 0 < 1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hve) hQ0) (s3_lo_le_of_mem hm)
  have hsq : 1 / 2 < (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) ^ 2 := by
    have h' : ((veOf iv s data0 * veOf iv s data0).lo : ℝ) / 2 ^ Q ≤
        (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) *
          (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := s3_lo_le_of_mem (SI.mem_mul hm hm)
    rw [← hde'] at h'
    rw [sq]; linarith
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyF iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  have hcond := s3_cond hθ' hEp (show (eps0Of data0 : ℝ) / 2 ^ Q ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q by
    rw [hEf]; linarith) hw hsq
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
  -- the operators
  have hTopN : ∀ z ∈ Hinv 3, ‖Top 3 (J0S3 iv + t) z‖ ≤ lam 3 (J0S3 iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le _ z hz (Top_mem hN hJ z hz) (fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).1)
  have hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam 3 (J0S3 iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le Op z hz (hOpH z hz) hOpM
  have hTψ : Top 3 (J0S3 iv + t) (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) =
      lam 3 (J0S3 iv + t) 1 • (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) := by
    rw [map_smul, show phi 3 (J0S3 iv + t) 1 = dPhi (S0op 3 (J0S3 iv + t)) 0 from rfl, Top_dPhi hN hJ 0, smul_comm]; rfl
  -- iterate 0: ⟨ψ, b⟩ > 0 and ‖eT(ψ, b)‖ ≤ eps0 + dy
  obtain ⟨hux0, hM0, hX0, hex0⟩ := hit 0 (by omega)
  have hexE0 : ‖eT (phiS iv t) (xIt iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := by
    have := hex0; rwa [pow_zero, one_mul] at this
  obtain ⟨hk01, hk02⟩ := s3_kappa hψ1 hφS1 horient hsθ hux0 hexE0
  have hKu0 : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t 0⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux0.le) hk01
  have hψx0 : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t 0⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux0) hKu0
  have hYx0 : ‖xIt iv s q0 t 0‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t 0⟫_ℝ := by
    calc ‖xIt iv s q0 t 0‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ := hk02
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t 0⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu0 (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx0.le
  have hT0 : (Top 3 (J0S3 iv + t) ^ 0) (bvec 3 (J0S3 iv + t)) = bvec 3 (J0S3 iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hX0
  obtain ⟨hpos0, hdev0⟩ := s3_norm_dev hψ1 hux0 hTr0 (by linarith) hKu0 hX0 hYx0
  obtain ⟨-, heT0⟩ := s3_eps0_class0 hH hF hd (hφi 0 (by omega)) ht _ hS6
  have hβ : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, bvec 3 (J0S3 iv + t)⟫_ℝ := by
    have h1 : 0 < ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ :=
      mul_pos (by linarith) hux0
    have h2 := lt_of_lt_of_le h1 hpos0
    rw [real_inner_smul_right] at h2
    exact pos_of_mul_pos_right h2 hM0.le
  have heb : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (bvec 3 (J0S3 iv + t))‖ ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [← s3_eT_smul _ _ hM0.ne', hEf]
    have h1 := norm_sub_norm_le (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (MIt iv s q0 t 0 • bvec 3 (J0S3 iv + t)))
      (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t 0))
    have heT0' : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := heT0
    linarith [le_trans hdev0 hD]
  -- the model: decay at rate λ_2/λ_1 ≤ r21
  have hla2 : 0 ≤ lam 3 (J0S3 iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 3 (J0S3 iv + t) 2 ≤ lam 3 (J0S3 iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi1 : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast s3_r21_nonneg hllo hlhi1
  have hr0 : 0 ≤ lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hr_le : lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    have e : lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1 =
        (sR iv t * lam 3 (J0S3 iv + t) 2) / (sR iv t * lam 3 (J0S3 iv + t) 1) := (mul_div_mul_left _ _ hs0.ne').symm
    rw [e]
    calc (sR iv t * lam 3 (J0S3 iv + t) 2) / (sR iv t * lam 3 (J0S3 iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 3 (J0S3 iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi1) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hrr : ∀ k : ℕ, (lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hr0 hr_le k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hR : ∀ k : ℕ, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => le_trans (pow_nonneg hr0 k) (hrr k)
  have hme := s3_model_eT hJ hσ hβ
  have hE' : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
  have hdene0 : (0 : ℝ) < ((s10Of iv s data0).dene : ℝ) / 2 ^ Q := by linarith
  have hedv := s3_edv_ge (iv := iv) (s := s) (data := data0) hdene'
  have hRR : (((r21POf iv iv.II + r21POf iv (iv.II + 1) : ℤ) : ℝ) / 2 ^ Q) =
      (r21POf iv iv.II : ℝ) / 2 ^ Q + (r21POf iv (iv.II + 1) : ℝ) / 2 ^ Q := by push_cast; rw [add_div]
  rw [hRR] at hedv
  have hedvR : ((r21POf iv iv.II : ℝ) / 2 ^ Q + (r21POf iv (iv.II + 1) : ℝ) / 2 ^ Q) * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) ≤
      ((s10Of iv s data0).edv : ℝ) / 2 ^ Q := by
    have h := s3_geo4 hE' (add_nonneg (hR iv.II) (hR (iv.II + 1))) hdene0 hDe1
    linarith [mul_nonneg (add_nonneg (hR iv.II) (hR (iv.II + 1))) hE']
  have hedv0 : (0 : ℝ) ≤ ((s10Of iv s data0).edv : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg (add_nonneg (hR iv.II) (hR (iv.II + 1))) hE') hedvR
  have hdevm : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) -
      eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ iv.II) (bvec 3 (J0S3 iv + t)))‖ ≤
      ((s10Of iv s data0).edv : ℝ) / 2 ^ Q := by
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [← h, sub_self, norm_zero]; exact hedv0
    · have h1 := (hme i).2
      have h2 := (hme iv.II).2
      have h3 : (lam 3 (J0S3 iv + t) 2 / lam 3 (J0S3 iv + t) 1) ^ i ≤ (r21POf iv (iv.II + 1) : ℝ) / 2 ^ Q :=
        le_trans (pow_le_pow_of_le_one hr0 hr1 (show iv.II + 1 ≤ i by omega)) (hrr _)
      have h4 := hrr iv.II
      have hn0 := norm_nonneg (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (bvec 3 (J0S3 iv + t)))
      calc _ ≤ ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)))‖ +
            ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ iv.II) (bvec 3 (J0S3 iv + t)))‖ := norm_sub_le _ _
        _ ≤ (r21POf iv (iv.II + 1) : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) +
            (r21POf iv iv.II : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) :=
          add_le_add (le_trans h1 (mul_le_mul h3 heb hn0 (hR _))) (le_trans h2 (mul_le_mul h4 heb hn0 (hR _)))
        _ ≤ _ := by linarith
  have hgeo := s3_geo_ge hdene' iv.II
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  have hyveq := s3_yv_eq iv s data0
  have hsq2u : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' hθ') (s3_umul_ge2 _ _)
  have hgeo2 := s3_geo4 hE' (hR iv.II) hdene0 hDe1
  have hth0' : (0 : ℝ) ≤ (thtr0Of iv : ℝ) / 2 ^ Q := div_nonneg hthtr hQ0.le
  have hyvm : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ iv.II) (bvec 3 (J0S3 iv + t)))‖ + 1 ≤
      (yvOf iv s data0 : ℝ) / 2 ^ Q := by
    have h1 := le_trans (hme iv.II).2 (mul_le_mul (hrr iv.II) heb (norm_nonneg _) (hR _))
    have h2 := mul_nonneg (hR iv.II) hE'
    have h3 := mul_nonneg (Real.sqrt_nonneg 2) hθ'
    linarith
  -- deepOf's a ≤ s λ_1 (the cut ratio at ψ of x_II)
  obtain ⟨hdAa, haE, hamE, ham'0, ha0, hηE⟩ := s3_deepOf_spec hdo
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ℓ = ((SI.pt (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!) -
      SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOf iv s data0))) /
      (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data0)))).lo := ⟨_, rfl⟩
  have hlg := s3_alo_gen (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!)
    (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOf iv s data0))
    (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data0)) hdAa
  rw [← hℓ] at hlg haE
  have hyv0i : 0 ≤ yvOf iv s data0 := by
    have h := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hyvm
    exact s3_int_nonneg_of_div (le_trans zero_le_one h)
  have h2u := s3_sq2u (thetaOf iv 0) (yvOf iv s data0) hθ0 hyv0i
  have h3u := s3_sq2u3 (thetaOf iv 0) (lhiOf iv 0) (yvOf iv s data0) hθ0 hlh0i hyv0i
  have hum := s3_umul_ge2 (lhiOf iv 0) (dyF iv s data0)
  have hum0 : (0 : ℝ) ≤ (umul (lhiOf iv 0) (dyF iv s data0) : ℝ) / 2 ^ Q := le_trans (mul_nonneg hlhi0 hdy0') hum
  have haℓ : (a : ℝ) / 2 ^ Q = (ℓ : ℝ) / 2 ^ Q - (umul (lhiOf iv 0) (dyF iv s data0) : ℝ) / 2 ^ Q := by
    rw [haE]; push_cast; rw [sub_div]
  have ha0' : (0 : ℝ) < (a : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast ha0) hQ0
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) / 2 ^ Q := by linarith
  have hAiN : (ℓ : ℝ) / 2 ^ Q * (1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data0 : ℝ) / 2 ^ Q)) ≤
      ((TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]! : ℤ) : ℝ) / 2 ^ Q -
        Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data0 : ℝ) / 2 ^ Q) := by
    have h4 := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) *
      ((yvOf iv s data0 : ℝ) / 2 ^ Q) ≤ 1 + (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data0) : ℝ) / 2 ^ Q by
        linarith) hℓ0
    linarith
  -- x_II: κ0, the normalization at v̂_0 with yv, ‖x_II‖ ≤ yv0 ⟨ψ, x_II⟩
  have hexE : ‖eT (phiS iv t) (xIt iv s q0 t iv.II)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    le_trans hex (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1))
  obtain ⟨hk1, hk2⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t iv.II⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
  have hψx : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
  have hYx : ‖xIt iv s q0 t iv.II‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ := by
    calc ‖xIt iv s q0 t iv.II‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t iv.II⟫_ℝ := hk2
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t iv.II⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx.le
  have hεN0 : 0 ≤ rS iv t ^ iv.II * ((eps0Of data0 : ℝ) / 2 ^ Q) := mul_nonneg (pow_nonneg hρ0 _) hEp
  have hεNE : rS iv t ^ iv.II * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q :=
    le_trans (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1)) (by rw [hEf]; linarith)
  obtain ⟨hvxN, hNN⟩ := s3_nratio hφS1 hv1 hnear hux hex (s3_cond hθ' hεN0 hεNE hw hsq)
  have hyvN : 1 + 2 * (rS iv t ^ iv.II * ((eps0Of data0 : ℝ) / 2 ^ Q)) +
      Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (yvOf iv s data0 : ℝ) / 2 ^ Q := by
    have h1 : rS iv t ^ iv.II * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤
        (r21POf iv iv.II : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) :=
      mul_le_mul (hrk iv.II) (by rw [hEf]; linarith) hEp (hR iv.II)
    linarith
  have hNbN : ‖xIt iv s q0 t iv.II‖ ≤ (yvOf iv s data0 : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t iv.II⟫_ℝ :=
    le_trans hNN (mul_le_mul_of_nonneg_right hyvN hvxN.le)
  -- the cut vector y1 = embS3 (X~_S c) of x_II (op mode)
  obtain ⟨y1, hy1d⟩ : ∃ y1 : Lp ℝ 2 (mu3 3), y1 = embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k' * phiIt iv s q0 iv.II t k'.val else 0) t) := ⟨_, rfl⟩
  have hxH : xIt iv s q0 t iv.II ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hxe : xIt iv s q0 t iv.II = embS3 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 iv.II) t) := rfl
  have hxn : ‖xIt iv s q0 t iv.II‖ = ‖vecAt (nSt iv) (phiIt iv s q0 iv.II) t‖ := by rw [hxe, norm_embSN3 hst]
  have hy1X : y1 = embS3 (stE iv) (Matrix.toEuclideanLin (Xtil iv .S t) (vecAt (nSt iv) (phiIt iv s q0 iv.II) t)) := by
    rw [hy1d, s3_vecAt_X]
  have hy1M : y1 = sR iv t • embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 iv.II) t)) := by
    rw [hy1X, Xtil_S_eq, map_smul, LinearMap.smul_apply, embS_smul]
  have hel := s3_eps_le_lhi1 hH hF hgp hs1 he
  have hν := s3_nu_le hH hs1 hord h5l3 hu1 htl5 hel
  have hy1n : ‖y1‖ ≤ eigR (Xtil iv .S t) 0 * ‖xIt iv s q0 t iv.II‖ := by
    rw [hy1X, norm_embSN3 hst, hxn]
    refine s3_norm_apply_le (s3_Xsymm iv hH t) hl0p.le (fun j hj => ?_) _
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · rw [hj0, abs_of_pos hl0p]
    · exact le_trans (s3_nu_bound hH hJ j hjp hj) hν.1
  have hnst := s3_nst_le hH hF h2i (hφi iv.II (by omega)) ht
  rw [← hy1d] at hnst
  have hab : ((TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]! : ℤ) : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t iv.II⟫_ℝ ≤
      ⟪vhatL iv 0 t, y1⟫_ℝ := by
    have h2 : ((TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]! : ℤ) : ℝ) / 2 ^ Q ≤
        ⟪vhatL iv 0 t, y1⟫_ℝ / ⟪vhatL iv 0 t, xIt iv s q0 t iv.II⟫_ℝ := by rw [div_le_iff₀ hQ0]; exact hnst
    calc ((TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]! : ℤ) : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t iv.II⟫_ℝ ≤
        ⟪vhatL iv 0 t, y1⟫_ℝ / ⟪vhatL iv 0 t, xIt iv s q0 t iv.II⟫_ℝ * ⟪vhatL iv 0 t, xIt iv s q0 t iv.II⟫_ℝ :=
        mul_le_mul_of_nonneg_right h2 hvxN.le
      _ = _ := div_mul_cancel₀ _ hvxN.ne'
  have hcutN := s3_alo (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (vhatL iv 0 t) (xIt iv s q0 t iv.II) y1
    (by rw [norm_sub_rev]; exact hS6) hvxN hy1n hab hNbN h0u hl0p.le hℓ0 hAiN
  -- the cut ratio at ψ is at most s λ_1 + Sn dy: the op-mode leak (epsVs + cQs) ‖x_II‖ ≤ lhi0 dy ⟨ψ, x_II⟩
  have hS0x : S0op 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) = Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) := by
    show Top 3 (J0S3 iv + t) (PH 3 (xIt iv s q0 t iv.II)) = _; rw [PH_of_mem _ hxH]
  have hlS : ‖sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) - y1‖ ≤
      ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * ‖xIt iv s q0 t iv.II‖ := by
    have hcl := s3_cut_leak hH hJ (vecAt (nSt iv) (phiIt iv s q0 iv.II) t)
    rw [← hxe, ← hxn, hS0x] at hcl
    rw [hy1M, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR iv t * ‖Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) -
          embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 iv.II) t))‖ ≤
        sR iv t * (‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ * ‖xIt iv s q0 t iv.II‖ +
          tailK .S (J0S3 iv + t) iv.L * ‖xIt iv s q0 t iv.II‖) := mul_le_mul_of_nonneg_left hcl hs0.le
      _ = sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ * ‖xIt iv s q0 t iv.II‖ +
          sR iv t * tailK .S (J0S3 iv + t) iv.L * ‖xIt iv s q0 t iv.II‖ := by ring
      _ ≤ (cQsOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t iv.II‖ + (epsVsOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t iv.II‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h5c (norm_nonneg _)) (mul_le_mul_of_nonneg_right htl5 (norm_nonneg _))
      _ = _ := by ring
  have hupper : ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, y1⟫_ℝ ≤
      sR iv t * lam 3 (J0S3 iv + t) 1 * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ +
        ‖sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) - y1‖ := by
    have e1 : ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II)⟫_ℝ =
        sR iv t * lam 3 (J0S3 iv + t) 1 * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ := by
      rw [real_inner_smul_right, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left, mul_assoc]
    have h2 : ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, y1⟫_ℝ =
        ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II)⟫_ℝ -
          ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) - y1⟫_ℝ := by
      rw [inner_sub_right]; ring
    have h3 := abs_real_inner_le_norm (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)
      (sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) - y1)
    rw [hψ1, one_mul] at h3
    rw [h2, e1]
    linarith [neg_abs_le ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) - y1⟫_ℝ]
  have hleak : ‖sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t iv.II) - y1‖ ≤
      (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyF iv s data0 : ℝ) / 2 ^ Q) *
        ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ :=
    s3_chain hlS hYx (add_nonneg hEv0 hcQ0)
      (s3_leak_dy s data0 htl ht0 hu0b (by exact_mod_cast hqb) he hcQ hkt' hKT htr0 hYv0 (le_trans hl1 hlh0)) hψx.le
  have hlsl : (ℓ : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ ≤
      (sR iv t * lam 3 (J0S3 iv + t) 1 + (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyF iv s data0 : ℝ) / 2 ^ Q)) *
        ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t iv.II⟫_ℝ := by
    linarith [hcutN, hupper, hleak]
  have haS : (a : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0S3 iv + t) 1 := by
    have h1 := le_of_mul_le_mul_right hlsl hψx
    linarith
  exact haS

end G2Num.CertSJ3Y.S10
