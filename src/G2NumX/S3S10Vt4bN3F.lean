/-
G2NumX.S3S10Vt4bN3 (kernel-only; generated from G2NumX.S3S10Vt4bM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt4bM used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt4bN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt4bM.
-/
import G2NumX.S3S10Vt4bM
import G2NumX.S3S10Vt3N3F
import G2NumX.S3S10Vt4bN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 1000000 in
theorem s3_vert_fuzzN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (hvn : vertNormOkF iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t)
    {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0) {i : ℕ} (hi : i ≤ II)
    (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (hk : (k = Kind.TX ∧ Op = TX 3 (J0F iv + t)) ∨ (k = Kind.TY ∧ Op = TY 3 (J0F iv + t))) :
    ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)))
        (Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))) -
      uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t (i + 1)) (embS3 (stE iv) (vecAt (nSt iv)
        (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0)) t))‖ ≤
        (nfzvOfF iv s data0 : ℝ) / 2 ^ Q ∧
    ∀ a b : ℤ, dvvOfF iv s data0 = (a, b) → 0 < (⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t (i + 1)⟫_ℝ / ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ) ∧
      ‖(⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t (i + 1)⟫_ℝ / ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ) • (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)) - xItN3 iv s q0 t (i + 1)‖ ≤
        (a : ℝ) / 2 ^ Q * ‖xItN3 iv s q0 t (i + 1)‖ ∧
      ‖(⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t (i + 1)⟫_ℝ / ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ) • Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) - embS3 (stE iv) (vecAt (nSt iv)
        (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0)) t)‖ ≤
        (b : ℝ) / 2 ^ Q * ‖xItN3 iv s q0 t (i + 1)‖ := by
  have hpt0 := hpt
  obtain ⟨h5c, h5t, h5l, hdk, htr, hS6, hl1, hl2, hlh0, hTX, hTY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tcoIR3F htco
  obtain ⟨hdAl, ham, hal⟩ := s3_vnN3F hvn
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, -⟩ := s3_vsetupN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨hux, hMx, hXx, hex⟩ := hit i (by omega)
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  obtain ⟨qj, hqj, -, f2, -⟩ := hok i (by omega)
  have h2i := itOf_spec2N3F hs i (by omega)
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
  obtain ⟨hOpH, hOpsa, hOpM, hent, hleak, q, hq, hqk⟩ := hOp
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
  -- the iterate x_i: κ0, yv0, the normalized deviation, the normalization at v̂_0
  have hexE : ‖eT (phiSN3 iv t) (xItN3 iv s q0 t i)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    le_trans hex (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1))
  obtain ⟨hk1, hk2⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ≤
      ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t i⟫_ℝ :=
    le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
  have hψx : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t i⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
  have hYx : ‖xItN3 iv s q0 t i‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t i⟫_ℝ := by
    calc ‖xItN3 iv s q0 t i‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := hk2
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t i⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx.le
  obtain ⟨hpos, hdev⟩ := s3_norm_dev hψ1 hux hTr0 (by linarith) hKu hXx hYx
  have hψX : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1,
      MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))⟫_ℝ :=
    lt_of_lt_of_le (mul_pos (by linarith) hux) hpos
  obtain ⟨hvx0, hN1⟩ := s3_nratio hφS1 hv1 hnear hux hexE hcond
  -- yvf ≥ 1 + 2 eps0 + √2 θ0
  have hr21 : 0 ≤ r21Of iv := s3_r21_nonneg hllo (s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0
    (dLam_nonneg _ (S0op_good hN hJ) 1)) hl2))
  have hR0 : (1 : ℝ) ≤ (r21POf iv 0 : ℝ) / 2 ^ Q := by
    have h := s3_r21P_ge iv (by exact_mod_cast hr21) 0
    rw [pow_zero, one_mul] at h
    rw [le_div_iff₀ hQ0, one_mul]; exact h
  have hgeo := s3_geo_geN3F hdene' 0
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  have hyvf : 1 + 2 * ((eps0Of data0 : ℝ) / 2 ^ Q) + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤
      (yvfOfF iv s data0 : ℝ) / 2 ^ Q := by
    have hdp : (0 : ℝ) < (deneOfF iv s data0 : ℝ) / 2 ^ Q := by linarith
    have hE' : (0 : ℝ) ≤ (eps0fOfF iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
    have h1 : 2 * ((eps0fOfF iv s data0 : ℝ) / 2 ^ Q) ≤ 2 * (1 + (eps0fOfF iv s data0 : ℝ) / 2 ^ Q) *
        ((r21POf iv 0 : ℝ) / 2 ^ Q) * ((eps0fOfF iv s data0 : ℝ) / 2 ^ Q) / ((deneOfF iv s data0 : ℝ) / 2 ^ Q) := by
      exact s3_geo2 hE' hR0 hdp hDe1
    have h2 : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q :=
      le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' hθ') (s3_umul_ge _ _)
    have h3 : (yvfOfF iv s data0 : ℝ) / 2 ^ Q = 1 + (geoOfF iv s data0 0 : ℝ) / 2 ^ Q +
        (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
      unfold yvfOfF; push_cast; rw [add_div, add_div, SQ_cast, div_self hQ0.ne']
    have h4 : 0 ≤ (thtr0Of iv : ℝ) / 2 ^ Q := div_nonneg hthtr hQ0.le
    rw [h3]
    linarith [h1, hgeo, h2, h4, hEf, hdy0']
  have hyvf0 : 0 ≤ yvfOfF iv s data0 := by
    have h0' : (0 : ℝ) ≤ 1 + 2 * ((eps0Of data0 : ℝ) / 2 ^ Q) + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by
      have := mul_nonneg (Real.sqrt_nonneg 2) hθ'
      linarith
    exact s3_int_nonneg_of_div (le_trans h0' hyvf)
  have hNb : ‖xItN3 iv s q0 t i‖ ≤ (yvfOfF iv s data0 : ℝ) / 2 ^ Q * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t i⟫_ℝ :=
    le_trans hN1 (mul_le_mul_of_nonneg_right hyvf hvx0.le)
  -- the cut ratio at v̂_0 and at ψ
  have hy : embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil3 iv .S t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0) t) =
      sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i)) :=
    s3_embS_kfunN3 hC .S (S0op 3 (J0F iv + t)) (fun z _ => Top_mem hN hJ _ (PH_mem z))
      (fun i' j' => M3_eq_inner G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hJ hst i' j') _
  have hyE : embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0) t) =
      sR iv t • PL 3 iv.L (Op (xItN3 iv s q0 t i)) := s3_embS_kfunN3 hC k Op hOpH hent _
  have hnst := s3_nst_leN3 h0 hC2 hF h2i (hφi i (by omega)) ht
  rw [hy] at hnst
  have hafr : (afrOf iv s : ℝ) ≤ (TM.lower (ctxOf iv) s.2.2.1[i + 1]! : ℝ) := by
    exact_mod_cast s3_afr_le iv s (j := i) (by omega)
  have hab : (afrOf iv s : ℝ) / 2 ^ Q * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t i⟫_ℝ ≤
      ⟪vhatL3 iv 0 t, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))⟫_ℝ := by
    have h1 := le_trans hafr hnst
    have h2 : (afrOf iv s : ℝ) / 2 ^ Q ≤ ⟪vhatL3 iv 0 t, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))⟫_ℝ /
        ⟪vhatL3 iv 0 t, xItN3 iv s q0 t i⟫_ℝ := by rw [div_le_iff₀ hQ0]; exact h1
    calc (afrOf iv s : ℝ) / 2 ^ Q * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t i⟫_ℝ ≤
        ⟪vhatL3 iv 0 t, sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))⟫_ℝ /
          ⟪vhatL3 iv 0 t, xItN3 iv s q0 t i⟫_ℝ * ⟪vhatL3 iv 0 t, xItN3 iv s q0 t i⟫_ℝ :=
        mul_le_mul_of_nonneg_right h2 hvx0.le
      _ = _ := div_mul_cancel₀ _ hvx0.ne'
  have hxH : xItN3 iv s q0 t i ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hPx : PL 3 iv.L (xItN3 iv s q0 t i) = xItN3 iv s q0 t i := PL_embSN3 hst _
  have hTopN : ∀ z ∈ Hinv 3, ‖Top 3 (J0F iv + t) z‖ ≤ lam 3 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lamN3 hla1.le _ z hz (Top_mem hN hJ z hz) (fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).1)
  have hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam 3 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lamN3 hla1.le Op z hz (hOpH z hz) hOpM
  have hS0x : ∀ z ∈ Hinv 3, S0op 3 (J0F iv + t) z = Top 3 (J0F iv + t) z := fun z hz => by
    show Top 3 (J0F iv + t) (PH 3 z) = _; rw [PH_of_mem _ hz]
  have hSn0 : 0 ≤ sR iv t * lam 3 (J0F iv + t) 1 := mul_nonneg hsR0 hla1.le
  have hyS : ‖sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))‖ ≤
      sR iv t * lam 3 (J0F iv + t) 1 * ‖xItN3 iv s q0 t i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_leN3 _ _) (by rw [hS0x _ hxH]; exact hTopN _ hxH)) hs0.le
  have hAi : (aloOfF iv s data0 : ℝ) / 2 ^ Q * (1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((yvfOfF iv s data0 : ℝ) / 2 ^ Q))
      ≤ (afrOf iv s : ℝ) / 2 ^ Q - Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((lhiOf iv 0 : ℝ) / 2 ^ Q) *
        ((yvfOfF iv s data0 : ℝ) / 2 ^ Q) := by
    have h1 := s3_alo_geN3F hdAl
    have h2 := s3_sq2u (thetaOf iv 0) (yvfOfF iv s data0) hθ0 hyvf0
    have h3 := s3_sq2u3 (thetaOf iv 0) (lhiOf iv 0) (yvfOfF iv s data0) hθ0 hlh0i hyvf0
    have hal' : (0 : ℝ) ≤ (aloOfF iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hal.le) hQ0.le
    have h4 := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) *
      ((yvfOfF iv s data0 : ℝ) / 2 ^ Q) ≤ 1 + (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data0) : ℝ) / 2 ^ Q by
        linarith) hal'
    linarith
  have hal0 : (0 : ℝ) < (aloOfF iv s data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hal) hQ0
  have hcut := s3_alo (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (vhatL3 iv 0 t) (xItN3 iv s q0 t i)
    (sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))) (by rw [norm_sub_rev]; exact hS6) hvx0 hyS hab hNb
    hlh0 hSn0 hal0.le hAi
  -- the truncation leak of x_i
  obtain ⟨htb, hbx0⟩ := trunc_hbN3 h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i (by omega)) (hbeta i (by omega)) ht hnear hs0
  have hbxm := s3_bxmax_ge iv s (j := i) (by omega)
  have hd1 := s3_d1_geN3F (iv := iv) (s := s) (data := data0) hk0
  have hdE := s3_dE_geN3F iv s data0
  -- the remaining facts for s3_vcoreN3
  have hψH : sigF3 iv 0 t • phi 3 (J0F iv + t) 1 ∈ Hinv 3 := (Hinv 3).smul_mem _ (dPhi_mem hN hJ 0)
  have hvH : vhatL3 iv 0 t ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hPv : PL 3 iv.L (vhatL3 iv 0 t) = vhatL3 iv 0 t := PL_embSN3 hst _
  have hXH : MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) ∈ Hinv 3 :=
    (Hinv 3).smul_mem _ (topPow_memN3 hJ i)
  have hTψ : Top 3 (J0F iv + t) (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) =
      lam 3 (J0F iv + t) 1 • (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) := by
    rw [map_smul, show phi 3 (J0F iv + t) 1 = dPhi (S0op 3 (J0F iv + t)) 0 from rfl, Top_dPhi hN hJ 0, smul_comm]; rfl
  have hlx : sR iv t * ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t i) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))‖ ≤
      (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
        ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t i⟫_ℝ := by
    have hb1 := mul_le_mul_of_nonneg_left htb hs0.le
    have e : sR iv t * ((bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ) =
        (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := by
      rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hs0.ne']
    rw [e] at hb1
    have hb2 : (bxOf iv s i : ℝ) / 2 ^ Q ≤ (bxmaxOf iv s : ℝ) / 2 ^ Q :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbxm) hQ0.le
    have hbx' : (0 : ℝ) ≤ (bxOf iv s i : ℝ) / 2 ^ Q := div_nonneg hbx0 hQ0.le
    calc sR iv t * ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t i) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))‖ ≤
        (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := hb1
      _ ≤ (bxmaxOf iv s : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := mul_le_mul_of_nonneg_right hb2 hux.le
      _ = (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hK0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hKu (div_nonneg (le_trans hbx' hb2) hK0.le)
  have hvln : VT.Encl (G2Num.L5.hQ iv) (vlnOf iv 0) (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j) := phi0_enclN3 h0 hC2 hF
  have hres := h0 iv hC hC2.2.1 hC2.2.2 #[Kind.TX, Kind.TY] (vlnOf iv 0) _ hvln q (lt_of_lt_of_eq hq rfl)
  rw [hqk] at hres
  have hvnm := vnorm_ge hres ht
  have hkv := s3_embS_kfunN3 hC k Op hOpH hent
    (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j)
  rw [← s3_vhat0_vecN3 iv t] at hkv
  have hPOv : ‖sR iv t • PL 3 iv.L (Op (vhatL3 iv 0 t))‖ ≤
      (vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! : ℝ) / 2 ^ Q := by
    rw [← hkv, norm_embSN3 hst, s3_norm_vecAt, le_div_iff₀ hQ0]
    exact hvnm
  have htq := s3_tqa_ge iv hq
  have htq2 := s3_sq2u' (lhiOf iv 0) (thetaOf iv 0) hlh0i hθ0
  have hTq : ‖sR iv t • PL 3 iv.L (Op (vhatL3 iv 0 t))‖ +
      (lhiOf iv 0 : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) ≤ (TqaOf iv : ℝ) / 2 ^ Q := by
    have h4 := div_le_div_of_nonneg_right (show ((vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv)
      #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv 0) + 2 * cQsOf iv : ℤ) : ℝ) ≤
        (TqaOf iv : ℝ) by exact_mod_cast htq) hQ0.le
    push_cast at h4
    rw [add_div, add_div] at h4
    have h5 : (2 : ℝ) * (cQsOf iv : ℝ) / 2 ^ Q = 2 * ((cQsOf iv : ℝ) / 2 ^ Q) := by ring
    rw [h5] at h4
    linarith
  have ham' : (amOfF iv s data0 : ℝ) / 2 ^ Q = (aloOfF iv s data0 : ℝ) / 2 ^ Q - (d1OfF iv s data0 : ℝ) / 2 ^ Q := by
    unfold amOfF; push_cast; rw [sub_div]
  have ham0 : (0 : ℝ) < (amOfF iv s data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast ham) hQ0
  have hqq : 0 < qFn s.2.1[i + 1]! t := by rw [f2]; exact qpoly_pos hqj ht
  have hT1 : Top 3 (J0F iv + t) (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) =
      MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)) := by rw [map_smul, pow_apply_succ]
  have hTE : Op (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) =
      MIt iv s q0 t i • Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) := map_smul Op _ _
  have hx1 : xItN3 iv s q0 t (i + 1) =
      qFn s.2.1[i + 1]! t • (sR iv t • PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))) := by
    rw [smul_smul]; exact embS_phiIt_succN3 hC s q0 i hJ
  have hxE : embS3 (stE iv) (vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0)) t) =
      qFn s.2.1[i + 1]! t • (sR iv t • PL 3 iv.L (Op (xItN3 iv s q0 t i))) := by
    have e : vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0)) t =
        qFn s.2.1[i + 1]! t • vecAt (nSt iv) (fun t j => if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0) t := s3_vecAt_smul _ _ _ _
    rw [e, embS_smulN3, hyE]
  obtain ⟨a', b', hv', hv1', hv2'⟩ := s3_dvv_geN3F hal ham
  have hcore := s3_vcoreN3 hJ iv.L Op (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (vhatL3 iv 0 t) (xItN3 iv s q0 t i)
    (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))
    ((Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))) (Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))))
    (xItN3 iv s q0 t (i + 1)) (embS3 (stE iv) (vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i t k'.val else 0)) t))
    hTopN hOpN hOpsa hTψ hleak hψ1 hψH hvH hPv (by rw [norm_sub_rev]; exact hS6) hxH hPx hXH hψx hψX
    (le_trans hdev hD) hYx hcut hlx hs0 hlh0 hla1.le hcQ0 hd1 hdE (s3_umul_ge _ _) hTq (s3_umul_ge _ _) ham' hal0 ham0
    hT1 hTE hMx hx1 hxE hqq (s3_nfzv_geN3F hal ham) hv1' hv2'
  refine ⟨hcore.1, fun a0 b0 hab0 => ?_⟩
  rw [hab0] at hv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  exact hcore.2

end G2Num.Cert5c
