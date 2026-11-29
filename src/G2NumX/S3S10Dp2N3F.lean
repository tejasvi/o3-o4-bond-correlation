/-
G2NumX.S3S10Dp2N3 (kernel-only; generated from G2NumX.S3S10Dp2M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Dp2M used by S10. Hand blocks
scripts/n3s10hand/S3S10Dp2N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Dp2M.
-/
import G2NumX.S3S10Dp2M
import G2NumX.S3S10Dp1N3F
import G2NumX.S3S10Dp2N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 1000000 in
theorem s3_vert_deepN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t)
    {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0)
    (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (hk : (k = Kind.TX ∧ Op = TX 3 (J0F iv + t)) ∨ (k = Kind.TY ∧ Op = TY 3 (J0F iv + t)))
    {a am' η etav av amv : Int} (hdo : deepOfF iv s data0 (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) = some (a, am', η))
    (hη : η ≤ etav) (hav : av ≤ a) (hamv : amv ≤ am') (hav0 : 0 < av) (hamv0 : 0 < amv) {i : ℕ} (hi : II ≤ i) :
    ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)))
        (Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))) -
      uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t)))
        (Op ((Top 3 (J0F iv + t) ^ II) (bvec 3 (J0F iv + t))))‖ ≤ (etav : ℝ) / 2 ^ Q ∧
    ‖(⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ)⁻¹ •
        (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)) -
      (⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t))⟫_ℝ)⁻¹ •
        (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t))‖ ≤
      (lhiOf iv 0 : ℝ) / 2 ^ Q * ((((SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data0) / SI.pt av) / SI.pt amv *
        SI.pt (edvOfF iv s data0)).hi : ℝ) / 2 ^ Q) ∧
    ‖(⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ)⁻¹ •
        Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) -
      (⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t))⟫_ℝ)⁻¹ •
        Op ((Top 3 (J0F iv + t) ^ II) (bvec 3 (J0F iv + t)))‖ ≤
      (lhiOf iv 0 : ℝ) / 2 ^ Q * ((((SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data0) / SI.pt av) / SI.pt amv *
        SI.pt (edvOfF iv s data0)).hi : ℝ) / 2 ^ Q) := by
  have hpt0 := hpt
  obtain ⟨h5c, h5t, h5l, hdk, htr, hS6, hl1, hl2, hlh0, hTX, hTY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tcoIR3F htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, hrk⟩ := s3_vsetupN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨hux, -, -, hex⟩ := hit II (by omega)
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  have h2i := itOf_spec2N3F hs II (by omega)
  -- the kind
  have hOp : (∀ y ∈ Hinv 3, Op y ∈ Hinv 3) ∧ (∀ f g, ⟪Op f, g⟫_ℝ = ⟪f, Op g⟫_ℝ) ∧
      (∀ f g, f ∈ Hinv 3 → g ∈ Hinv 3 → |⟪f, Op g⟫_ℝ| ≤ lam 3 (J0F iv + t) 1 * (‖f‖ * ‖g‖)) ∧
      (∀ i' j', MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 k (J0F iv + t)) (wQ3 k (J0F iv + t)) (stE iv) i' j' =
        ⟪eS3 (stE iv i'), Op (eS3 (stE iv j'))⟫_ℝ) ∧
      sR iv t * ‖QL 3 iv.L ∘L (Op ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      ∃ q < 2, (#[Kind.TX, Kind.TY])[q]! = k := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s3_TX_memN3 hJ, s3_TX_saN3 hJ, fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).2.1, s3_ent_TXN3 hC hJ, hTX,
        0, by norm_num, rfl⟩
    · exact ⟨s3_TY_memN3 hJ, s3_TY_saN3 hJ, fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).2.2.1, s3_ent_TYN3 hC hJ,
        hTY, 1, by norm_num, rfl⟩
  obtain ⟨hOpH, -, hOpM, -, -, -⟩ := hOp
  -- scalars
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by unfold thetaOf; push_cast; linarith
  have hθ0 : 0 ≤ thetaOf iv 0 := by exact_mod_cast hth0
  have hθ' : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := div_nonneg hth0 hQ0.le
  have htrel := s3_trel_nonnegIR3F hC2 htc s htl ht0 hu0b
  have hTr0 : (0 : ℝ) ≤ (trelOfF iv s : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOfF iv s < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOfF iv s) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_geIR3F (iv := iv) (s := s) (data := data0) hkt'
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hdy0 := s3_dy_nonnegIR3F htrel hkt hk0
  have hdy0' : (0 : ℝ) ≤ (dyOfF iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdy0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYv0 : (0 : ℝ) ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (by linarith) hK0.le) hYv
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lam 3 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hla1 : 0 < lam 3 (J0F iv + t) 1 := lam1_pos hN hJ
  have hlhi0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q := le_trans hsl.le hlh0
  have hlh0i : 0 ≤ lhiOf iv 0 := s3_int_nonneg_of_div hlhi0
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  -- the unit vectors and the angles
  have hv1 := vhatL_unitN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hsl0 : 0 < sR iv t * lamSN3 iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamSN3 iv t := pos_of_mul_pos_right hsl0 hsR0
  have hS1 : ‖phiS0N3 iv t‖ = 1 := dPhi0_unitN3 _ (compS_goodN3 iv hJ) hμS
  have hnear := phiS_nearN3 hv1 hS1 hdk htr0
  have hφS1 : ‖phiSN3 iv t‖ = 1 := phiS_unitN3 iv hJ hμS
  have hσ : sigF3 iv 0 t * sigF3 iv 0 t = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hσa : |sigF3 iv 0 t| = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 3 (J0F iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hψ1 : ‖sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  -- ve, dene: θ_0 < 1/2 and the condition of s3_nratio
  have hef : eps0fOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOfF iv s data := rfl
  have hef' : eps0fOfF iv s data0 = eps0Of data0 + dyOfF iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hvf : veOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data) := rfl
  have hvf' : veOfF iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hde : deneOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOfF iv s data * veOfF iv s data).lo := rfl
  have hde' : deneOfF iv s data0 = (veOfF iv s data0 * veOfF iv s data0).lo := congrFun (congrFun (congrFun hde iv) s) data0
  have hE0 : (0 : ℝ) ≤ (eps0fOfF iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOfF iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOfF iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  have hdene' : 0 < deneOfF iv s data0 := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  have hdene2 := hdene
  rw [hde'] at hdene2
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene2 hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hw : 0 < 1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOfF iv s data0 : ℝ) / 2 ^ Q :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hve) hQ0) (s3_lo_le_of_mem hm)
  have hsq : 1 / 2 < (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOfF iv s data0 : ℝ) / 2 ^ Q) ^ 2 := by
    have h' : ((veOfF iv s data0 * veOfF iv s data0).lo : ℝ) / 2 ^ Q ≤
        (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOfF iv s data0 : ℝ) / 2 ^ Q) *
          (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOfF iv s data0 : ℝ) / 2 ^ Q) := s3_lo_le_of_mem (SI.mem_mul hm hm)
    rw [← hde'] at h'
    rw [sq]; linarith
  have hEf : (eps0fOfF iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyOfF iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  have hcond := s3_cond hθ' hEp (show (eps0Of data0 : ℝ) / 2 ^ Q ≤ (eps0fOfF iv s data0 : ℝ) / 2 ^ Q by
    rw [hEf]; linarith) hw hsq
  -- the orientation of φS and its sine against ψ
  have horient : 0 ≤ ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, phiSN3 iv t⟫_ℝ := s3_orient hψ1 hφS1 hθh hθ' hS6 hnear
  have hsga : |sgnSN3 iv t| = 1 := by unfold sgnSN3; split_ifs <;> norm_num
  have hsθ : ‖phiSN3 iv t - ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, phiSN3 iv t⟫_ℝ • (sigF3 iv 0 t • phi 3 (J0F iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF3 iv 0 t * (sgnSN3 iv t * ⟪phi 3 (J0F iv + t) 1, phiS0N3 iv t⟫_ℝ) * sigF3 iv 0 t =
        sgnSN3 iv t * ⟪phi 3 (J0F iv + t) 1, phiS0N3 iv t⟫_ℝ := by
      linear_combination (sgnSN3 iv t * ⟪phi 3 (J0F iv + t) 1, phiS0N3 iv t⟫_ℝ) * hσ
    have e : phiSN3 iv t - ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, phiSN3 iv t⟫_ℝ • (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) =
        sgnSN3 iv t • (phiS0N3 iv t - ⟪phi 3 (J0F iv + t) 1, phiS0N3 iv t⟫_ℝ • phi 3 (J0F iv + t) 1) := by
      show sgnSN3 iv t • phiS0N3 iv t - ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, sgnSN3 iv t • phiS0N3 iv t⟫_ℝ •
        (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- the operators
  have hTopN : ∀ z ∈ Hinv 3, ‖Top 3 (J0F iv + t) z‖ ≤ lam 3 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lamN3 hla1.le _ z hz (Top_mem hN hJ z hz) (fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).1)
  have hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam 3 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lamN3 hla1.le Op z hz (hOpH z hz) hOpM
  have hTψ : Top 3 (J0F iv + t) (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) =
      lam 3 (J0F iv + t) 1 • (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) := by
    rw [map_smul, show phi 3 (J0F iv + t) 1 = dPhi (S0op 3 (J0F iv + t)) 0 from rfl, Top_dPhi hN hJ 0, smul_comm]; rfl
  -- iterate 0: ⟨ψ, b⟩ > 0 and ‖eT(ψ, b)‖ ≤ eps0 + dy
  obtain ⟨hux0, hM0, hX0, hex0⟩ := hit 0 (by omega)
  have hexE0 : ‖eT (phiSN3 iv t) (xItN3 iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := by
    have := hex0; rwa [pow_zero, one_mul] at this
  obtain ⟨hk01, hk02⟩ := s3_kappa hψ1 hφS1 horient hsθ hux0 hexE0
  have hKu0 : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ ≤
      ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux0.le) hk01
  have hψx0 : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux0) hKu0
  have hYx0 : ‖xItN3 iv s q0 t 0‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ := by
    calc ‖xItN3 iv s q0 t 0‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ := hk02
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu0 (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx0.le
  have hT0 : (Top 3 (J0F iv + t) ^ 0) (bvec 3 (J0F iv + t)) = bvec 3 (J0F iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hX0
  obtain ⟨hpos0, hdev0⟩ := s3_norm_dev hψ1 hux0 hTr0 (by linarith) hKu0 hX0 hYx0
  obtain ⟨-, heT0⟩ := s3_eps0_class0N3 h0 hC2 hF hd (hφi 0 (by omega)) ht _ hS6
  have hβ : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, bvec 3 (J0F iv + t)⟫_ℝ := by
    have h1 : 0 < ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ :=
      mul_pos (by linarith) hux0
    have h2 := lt_of_lt_of_le h1 hpos0
    rw [real_inner_smul_right] at h2
    exact pos_of_mul_pos_right h2 hM0.le
  have heb : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (bvec 3 (J0F iv + t))‖ ≤ (eps0fOfF iv s data0 : ℝ) / 2 ^ Q := by
    rw [← s3_eT_smul _ _ hM0.ne', hEf]
    have h1 := norm_sub_norm_le (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (MIt iv s q0 t 0 • bvec 3 (J0F iv + t)))
      (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t 0))
    have heT0' : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := heT0
    linarith [le_trans hdev0 hD]
  -- the model: decay at rate λ_2/λ_1 ≤ r21
  have hla2 : 0 ≤ lam 3 (J0F iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 3 (J0F iv + t) 2 ≤ lam 3 (J0F iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi1 : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast s3_r21_nonneg hllo hlhi1
  have hr0 : 0 ≤ lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hr_le : lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    have e : lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 =
        (sR iv t * lam 3 (J0F iv + t) 2) / (sR iv t * lam 3 (J0F iv + t) 1) := (mul_div_mul_left _ _ hs0.ne').symm
    rw [e]
    calc (sR iv t * lam 3 (J0F iv + t) 2) / (sR iv t * lam 3 (J0F iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 3 (J0F iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi1) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hrr : ∀ k : ℕ, (lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hr0 hr_le k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hR : ∀ k : ℕ, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => le_trans (pow_nonneg hr0 k) (hrr k)
  have hme := s3_model_eTN3 hJ hσ hβ
  have hE' : (0 : ℝ) ≤ (eps0fOfF iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
  have hdene0 : (0 : ℝ) < (deneOfF iv s data0 : ℝ) / 2 ^ Q := by linarith
  have hedv := s3_edv_geN3F (iv := iv) (s := s) (data := data0) hdene'
  have hRR : (((r21POf iv II + r21POf iv (II + 1) : ℤ) : ℝ) / 2 ^ Q) =
      (r21POf iv II : ℝ) / 2 ^ Q + (r21POf iv (II + 1) : ℝ) / 2 ^ Q := by push_cast; rw [add_div]
  rw [hRR] at hedv
  have hedvR : ((r21POf iv II : ℝ) / 2 ^ Q + (r21POf iv (II + 1) : ℝ) / 2 ^ Q) * ((eps0fOfF iv s data0 : ℝ) / 2 ^ Q) ≤
      (edvOfF iv s data0 : ℝ) / 2 ^ Q := by
    have h := s3_geo4 hE' (add_nonneg (hR II) (hR (II + 1))) hdene0 hDe1
    linarith [mul_nonneg (add_nonneg (hR II) (hR (II + 1))) hE']
  have hedv0 : (0 : ℝ) ≤ (edvOfF iv s data0 : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg (add_nonneg (hR II) (hR (II + 1))) hE') hedvR
  have hdevm : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) -
      eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ II) (bvec 3 (J0F iv + t)))‖ ≤
      (edvOfF iv s data0 : ℝ) / 2 ^ Q := by
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [← h, sub_self, norm_zero]; exact hedv0
    · have h1 := (hme i).2
      have h2 := (hme II).2
      have h3 : (lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1) ^ i ≤ (r21POf iv (II + 1) : ℝ) / 2 ^ Q :=
        le_trans (pow_le_pow_of_le_one hr0 hr1 (show II + 1 ≤ i by omega)) (hrr _)
      have h4 := hrr II
      have hn0 := norm_nonneg (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (bvec 3 (J0F iv + t)))
      calc _ ≤ ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))‖ +
            ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ II) (bvec 3 (J0F iv + t)))‖ := norm_sub_le _ _
        _ ≤ (r21POf iv (II + 1) : ℝ) / 2 ^ Q * ((eps0fOfF iv s data0 : ℝ) / 2 ^ Q) +
            (r21POf iv II : ℝ) / 2 ^ Q * ((eps0fOfF iv s data0 : ℝ) / 2 ^ Q) :=
          add_le_add (le_trans h1 (mul_le_mul h3 heb hn0 (hR _))) (le_trans h2 (mul_le_mul h4 heb hn0 (hR _)))
        _ ≤ _ := by linarith
  have hgeo := s3_geo_geN3F hdene' II
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  have hyveq := s3_yv_eqN3F iv s data0
  have hsq2u : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' hθ') (s3_umul_ge _ _)
  have hgeo2 := s3_geo4 hE' (hR II) hdene0 hDe1
  have hth0' : (0 : ℝ) ≤ (thtr0Of iv : ℝ) / 2 ^ Q := div_nonneg hthtr hQ0.le
  have hyvm : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ II) (bvec 3 (J0F iv + t)))‖ + 1 ≤
      (yvOfF iv s data0 : ℝ) / 2 ^ Q := by
    have h1 := le_trans (hme II).2 (mul_le_mul (hrr II) heb (norm_nonneg _) (hR _))
    have h2 := mul_nonneg (hR II) hE'
    have h3 := mul_nonneg (Real.sqrt_nonneg 2) hθ'
    linarith
  -- deepOf's a ≤ s λ_1 (the cut ratio at ψ of x_II)
  obtain ⟨hdAa, haE, hamE, ham'0, ha0, hηE⟩ := s3_deepOf_specN3F hdo
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ℓ = ((SI.pt (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) -
      SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOfF iv s data0))) /
      (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOfF iv s data0)))).lo := ⟨_, rfl⟩
  have hlg := s3_alo_gen (TM.lower (ctxOf iv) s.2.2.1[II + 1]!)
    (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOfF iv s data0))
    (umul (umul sq2C (thetaOf iv 0)) (yvOfF iv s data0)) hdAa
  rw [← hℓ] at hlg haE
  have hyv0i : 0 ≤ yvOfF iv s data0 := by
    have h := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hyvm
    exact s3_int_nonneg_of_div (le_trans zero_le_one h)
  have h2u := s3_sq2u (thetaOf iv 0) (yvOfF iv s data0) hθ0 hyv0i
  have h3u := s3_sq2u3 (thetaOf iv 0) (lhiOf iv 0) (yvOfF iv s data0) hθ0 hlh0i hyv0i
  have hum := s3_umul_ge (lhiOf iv 0) (dyOfF iv s data0)
  have hum0 : (0 : ℝ) ≤ (umul (lhiOf iv 0) (dyOfF iv s data0) : ℝ) / 2 ^ Q := le_trans (mul_nonneg hlhi0 hdy0') hum
  have haℓ : (a : ℝ) / 2 ^ Q = (ℓ : ℝ) / 2 ^ Q - (umul (lhiOf iv 0) (dyOfF iv s data0) : ℝ) / 2 ^ Q := by
    rw [haE]; push_cast; rw [sub_div]
  have ha0' : (0 : ℝ) < (a : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast ha0) hQ0
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) / 2 ^ Q := by linarith
  have hAiN : (ℓ : ℝ) / 2 ^ Q * (1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((yvOfF iv s data0 : ℝ) / 2 ^ Q)) ≤
      ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q -
        Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOfF iv s data0 : ℝ) / 2 ^ Q) := by
    have h4 := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) *
      ((yvOfF iv s data0 : ℝ) / 2 ^ Q) ≤ 1 + (umul (umul sq2C (thetaOf iv 0)) (yvOfF iv s data0) : ℝ) / 2 ^ Q by
        linarith) hℓ0
    linarith
  -- x_II: κ0, the normalization at v̂_0 with yv
  have hexE : ‖eT (phiSN3 iv t) (xItN3 iv s q0 t II)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    le_trans hex (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1))
  obtain ⟨hk1, -⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ ≤
      ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
  have hψx : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
  have hεN0 : 0 ≤ (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q) :=
    mul_nonneg (pow_nonneg hρ0 _) hEp
  have hεNE : (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤ (eps0fOfF iv s data0 : ℝ) / 2 ^ Q :=
    le_trans (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1)) (by rw [hEf]; linarith)
  obtain ⟨hvxN, hNN⟩ := s3_nratio hφS1 hv1 hnear hux hex (s3_cond hθ' hεN0 hεNE hw hsq)
  have hyvN : 1 + 2 * ((dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q)) +
      Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (yvOfF iv s data0 : ℝ) / 2 ^ Q := by
    have h1 : (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤
        (r21POf iv II : ℝ) / 2 ^ Q * ((eps0fOfF iv s data0 : ℝ) / 2 ^ Q) :=
      mul_le_mul (hrk II) (by rw [hEf]; linarith) hEp (hR II)
    linarith
  have hNbN : ‖xItN3 iv s q0 t II‖ ≤ (yvOfF iv s data0 : ℝ) / 2 ^ Q * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t II⟫_ℝ :=
    le_trans hNN (mul_le_mul_of_nonneg_right hyvN hvxN.le)
  have hy : embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil3 iv .S t ⟨j, h⟩ k' * phiItN3 iv s q0 II t k'.val else 0) t) =
      sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II)) :=
    s3_embS_kfunN3 hC .S (S0op 3 (J0F iv + t)) (fun z _ => Top_mem hN hJ _ (PH_mem z))
      (fun i' j' => M3_eq_inner G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hJ hst i' j') _
  have hnst := s3_nst_leN3 h0 hC2 hF h2i (hφi II (by omega)) ht
  rw [hy] at hnst
  have hab : ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t II⟫_ℝ ≤
      ⟪vhatL3 iv 0 t, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ := by
    have h2 : ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q ≤
        ⟪vhatL3 iv 0 t, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ /
          ⟪vhatL3 iv 0 t, xItN3 iv s q0 t II⟫_ℝ := by rw [div_le_iff₀ hQ0]; exact hnst
    calc ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t II⟫_ℝ ≤
        ⟪vhatL3 iv 0 t, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ /
          ⟪vhatL3 iv 0 t, xItN3 iv s q0 t II⟫_ℝ * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t II⟫_ℝ :=
        mul_le_mul_of_nonneg_right h2 hvxN.le
      _ = _ := div_mul_cancel₀ _ hvxN.ne'
  have hxH : xItN3 iv s q0 t II ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hS0x : S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) = Top 3 (J0F iv + t) (xItN3 iv s q0 t II) := by
    show Top 3 (J0F iv + t) (PH 3 (xItN3 iv s q0 t II)) = _; rw [PH_of_mem _ hxH]
  have hySN : ‖sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))‖ ≤
      sR iv t * lam 3 (J0F iv + t) 1 * ‖xItN3 iv s q0 t II‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_leN3 _ _) (by rw [hS0x]; exact hTopN _ hxH)) hs0.le
  have hcutN := s3_alo (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (vhatL3 iv 0 t) (xItN3 iv s q0 t II)
    (sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))) (by rw [norm_sub_rev]; exact hS6) hvxN hySN hab hNbN
    hlh0 (mul_nonneg hsR0 hla1.le) hℓ0 hAiN
  -- the cut ratio at ψ is at most s λ_1 + bx_II/κ0
  obtain ⟨htb, hbx0⟩ := trunc_hbN3 h0 hC2 hF htc hgrid (hφi II (by omega)) (hcxl II (by omega)) (hbeta II (by omega)) ht
    hnear hs0
  have hupper : ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ ≤
      sR iv t * lam 3 (J0F iv + t) 1 * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ +
        (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ := by
    have e1 : ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, S0op 3 (J0F iv + t) (xItN3 iv s q0 t II)⟫_ℝ =
        lam 3 (J0F iv + t) 1 * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ := by
      rw [hS0x, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left]
    have e2 : ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ =
        sR iv t * (⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, S0op 3 (J0F iv + t) (xItN3 iv s q0 t II)⟫_ℝ -
          ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) -
            PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ) := by
      rw [real_inner_smul_right, inner_sub_right]; ring
    have h3 : -⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) -
        PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ ≤
        ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))‖ := by
      have := abs_real_inner_le_norm (sigF3 iv 0 t • phi 3 (J0F iv + t) 1)
        (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II)))
      rw [hψ1, one_mul] at this
      linarith [neg_abs_le ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) -
        PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))⟫_ℝ]
    have h4 : sR iv t * ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t II) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t II))‖ ≤
        (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ := by
      have hb1 := mul_le_mul_of_nonneg_left htb hs0.le
      rwa [show sR iv t * ((bxOf iv s II : ℝ) / 2 ^ Q / sR iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ) =
        (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ by
          rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hs0.ne']] at hb1
    rw [e2, e1]
    have h5 := mul_le_mul_of_nonneg_left h3 hs0.le
    linarith
  have hbt := s3_bx_trelN3F hC2 htc s htl ht0 hu0b
  have hl0' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hbxT : (bxOf iv s II : ℝ) / 2 ^ Q ≤ (trelOfF iv s : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) := by
    have h1 : (bxOf iv s II : ℝ) ≤ (trelOfF iv s : ℝ) / 2 ^ Q * (lloOf iv 0 : ℝ) := by
      rw [div_le_iff₀ hl0'] at hbt; exact hbt
    calc (bxOf iv s II : ℝ) / 2 ^ Q ≤ (trelOfF iv s : ℝ) / 2 ^ Q * (lloOf iv 0 : ℝ) / 2 ^ Q :=
          div_le_div_of_nonneg_right h1 hQ0.le
      _ = (trelOfF iv s : ℝ) / 2 ^ Q * ((lloOf iv 0 : ℝ) / 2 ^ Q) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans hl1 hlh0) hTr0
  have hTK : (trelOfF iv s : ℝ) / 2 ^ Q / ((kap0Of iv data0 : ℝ) / 2 ^ Q) ≤ (dyOfF iv s data0 : ℝ) / 2 ^ Q := by
    refine le_trans ?_ hD
    rw [div_le_div_iff₀ hK0 (by linarith)]
    have h1 : (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q ≤
        (1 + (yv0Of iv data0 : ℝ) / 2 ^ Q) * ((kap0Of iv data0 : ℝ) / 2 ^ Q) := by
      linarith [mul_nonneg hYv0 hK0.le, hTr0]
    calc (trelOfF iv s : ℝ) / 2 ^ Q * ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q) ≤
        (trelOfF iv s : ℝ) / 2 ^ Q * ((1 + (yv0Of iv data0 : ℝ) / 2 ^ Q) * ((kap0Of iv data0 : ℝ) / 2 ^ Q)) :=
        mul_le_mul_of_nonneg_left h1 hTr0
      _ = _ := by ring
  have hlsl : (ℓ : ℝ) / 2 ^ Q * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ ≤
      (sR iv t * lam 3 (J0F iv + t) 1 + (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data0 : ℝ) / 2 ^ Q)) *
        ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ := by
    have h1 : (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ ≤
        (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data0 : ℝ) / 2 ^ Q) *
          ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t II⟫_ℝ := by
      have hbK : (bxOf iv s II : ℝ) / 2 ^ Q ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data0 : ℝ) / 2 ^ Q) *
          ((kap0Of iv data0 : ℝ) / 2 ^ Q) := by
        have h2 := mul_le_mul_of_nonneg_left hTK hlhi0
        rw [mul_div_assoc', div_le_iff₀ hK0] at h2
        linarith
      have hbx' : (0 : ℝ) ≤ (bxOf iv s II : ℝ) / 2 ^ Q := div_nonneg hbx0 hQ0.le
      calc (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ ≤
          (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data0 : ℝ) / 2 ^ Q) * ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ := mul_le_mul_of_nonneg_right hbK hux.le
        _ = (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t II⟫_ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hKu (mul_nonneg hlhi0 hdy0')
    linarith
  have haS : (a : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0F iv + t) 1 := by
    have h1 := le_of_mul_le_mul_right hlsl hψx
    linarith
  -- the deep core
  have hamE' : (am' : ℝ) / 2 ^ Q = (a : ℝ) / 2 ^ Q - (umul (lhiOf iv 0) (edvOfF iv s data0) : ℝ) / 2 ^ Q := by
    rw [hamE]; push_cast; rw [sub_div]
  have hume := s3_umul_ge (lhiOf iv 0) (edvOfF iv s data0)
  have hedv0i : 0 ≤ edvOfF iv s data0 := s3_int_nonneg_of_div hedv0
  have hume0 : 0 ≤ umul (lhiOf iv 0) (edvOfF iv s data0) := s3_int_nonneg_of_div (le_trans (mul_nonneg hlhi0 hedv0) hume)
  have hama : am' ≤ a := by rw [hamE]; omega
  have heta := s3_eta_ge (lhiOf iv 0) (edvOfF iv s data0) (yvOfF iv s data0) a am' ha0 ham'0 hlh0i hedv0i hyv0i hama
  rw [← hηE] at heta
  have hfac := le_hi_of_mem (SI.mem_mul (SI.mem_div (SI.mem_add mem_one' (SI.mem_div (SI.mem_mul
    (SI.mem_pt (lhiOf iv 0)) (SI.mem_pt (yvOfF iv s data0))) (SI.mem_pt av) (Or.inl (show (0 : ℤ) < (SI.pt av).lo from
      hav0)))) (SI.mem_pt amv) (Or.inl (show (0 : ℤ) < (SI.pt amv).lo from hamv0))) (SI.mem_pt (edvOfF iv s data0)))
  have hcore := s3_dcoreN3 hJ Op (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) II i hTopN hOpN hTψ hψ1 (hme II).1 (hme i).1
    hdevm hyvm hs0 hlh0 hla1.le haS (div_le_div_of_nonneg_right (by exact_mod_cast hama) hQ0.le)
    (div_pos (by exact_mod_cast ham'0) hQ0) (div_le_div_of_nonneg_right (by exact_mod_cast hav) hQ0.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast hamv) hQ0.le) (div_pos (by exact_mod_cast hav0) hQ0)
    (div_pos (by exact_mod_cast hamv0) hQ0) heta hfac
  refine ⟨le_trans hcore.1 (div_le_div_of_nonneg_right (by exact_mod_cast hη) hQ0.le), hcore.2.1, hcore.2.2⟩

end G2Num.Cert5c
