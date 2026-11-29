/- generated from G2SJ3.S10HzR3S fe760a40 -/
/- generated from S10HzR3.lean fa3d543c; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzR3S, S10HzR3 ported to the small-J world, op mode): for every position
p ≤ II + 1, ‖M_p R_τ K^{1/2} ℓ_p - s4hRc x_p‖ ≤ RdLraw ⟨φS, x_p⟩. Start by RQb (s4h_RD0); each step by the op-mode identity
s4h_RD_eq, the H2-SJ norm bound s4h_RT_norm on X_i - x_i, the op-mode leak s4h_leakR on x_i (H2-SJ on P_L plus the rate-weighted
vertical tail, ≤ r_Qm (cQs + epsVs)(1 + eps0) ⟨φS, x_i⟩, the S8 step constant times r_Qm) and the S8 recursion of my S8TrelS
(trunc_recY, constant step), whose closed form times rTf lies below RdLraw (s4h_RdL_ge).
-/
import G2NumX.S10HzR2S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- the norm bookkeeping of one step (abstract reals) -/
theorem s4h_comb {q sR na nb nD ui E co r bq K ρ bl lS : ℝ} (hq : 0 ≤ q) (hsR : 0 ≤ sR)
    (ha : sR * na ≤ co * nD) (hb : sR * nb ≤ r * (bq * ui)) (hD : nD ≤ E * ui) (hco : 0 ≤ co) (hui : 0 ≤ ui)
    (halg : co * E + r * bq ≤ K * (ρ * E + bl) * (sR * lS)) :
    q * sR * (na + nb) ≤ K * (ρ * E + bl) * (q * sR * (lS * ui)) := by
  have h1 : sR * (na + nb) ≤ (co * E + r * bq) * ui := by
    have h2 : co * nD ≤ co * (E * ui) := mul_le_mul_of_nonneg_left hD hco
    have e : (co * E + r * bq) * ui = co * (E * ui) + r * (bq * ui) := by ring
    linarith [ha, hb, h2, e]
  have h3 : (co * E + r * bq) * ui ≤ K * (ρ * E + bl) * (sR * lS) * ui := mul_le_mul_of_nonneg_right halg hui
  calc q * sR * (na + nb) = q * (sR * (na + nb)) := by ring
    _ ≤ q * (K * (ρ * E + bl) * (sR * lS) * ui) := mul_le_mul_of_nonneg_left (h1.trans h3) hq
    _ = K * (ρ * E + bl) * (q * sR * (lS * ui)) := by ring

theorem s3_norm_add3 {E : Type*} [SeminormedAddCommGroup E] (a b c : E) : ‖a + b + c‖ ≤ ‖a‖ + (‖b‖ + ‖c‖) := by
  have h1 := norm_add_le (a + b) c
  have h2 := norm_add_le a b
  linarith

/-- the cut-state labels are at most L (staged states) -/
theorem s3_stE_le (iv : IvData) (j : Fin (nSt iv)) (τ : Fin 3) : stE iv j τ ≤ iv.L := by
  rw [S0b.stE_eq iv j]
  exact M.S10.stE_le iv _ τ

/-- ★ the rate-weighted difference at every position p ≤ iv.II + 1 (op mode) -/
theorem s4h_Rtail (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s) {data0 : Array CData} (hd : data0Of iv s = some data0)
    (hu0b : 0 < u0bOf iv) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) (τ : Fin 3)
    (hL1 : sR iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t) ∘L PH 3) ∘L
      PL 3 iv.L‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q))
    (hL2 : sR iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0S3 iv + t) τ ∘L Vop 3 (J0S3 iv + t) ∘L Khalf 3 (J0S3 iv + t)) ∘L
      QL 3 iv.L ∘L PH 3‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :
    ∀ p ≤ iv.II + 1, ‖MIt iv s q0 t p • RKhalf 3 (J0S3 iv + t) τ (chainVec 3 (J0S3 iv + t) p) -
        s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t p)‖ ≤ (RdLrawOf iv s data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ := by
  obtain ⟨h8, -, -, -, -, -, -, -, -⟩ := hpt
  obtain ⟨h5c, h5t, h5l, h5l3, hu1, htl5, hdk, htr⟩ := h8
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := S0b.InI_pos3 iv hH ht
  have hst := s3_hst iv
  have hs0 := s3_sR_pos hcR t
  have he : 0 ≤ epsVsOf iv := IR.s3_epsVs_nonneg h4 hH htc hcR
  have hel := s3_eps_le_lhi1 hH hF hgp hs1 he
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hl : 0 < eigR (Xtil iv .S t) 0 := lt_of_lt_of_le hlo0 h5l
  have hn := s3_nSt_pos hl
  have hν := s3_nu_le hH hs1 hord h5l3 hu1 htl5 hel
  obtain ⟨hr0, hr1, -⟩ := s3_rS_props hJ hlo0 h5l hν
  have hv1 := vhatL_unit hH hF (k := 0) (by norm_num) ht
  have hS1 := s3_phiS0_unit hH t hn
  have hφ1 := s3_phiS_unit hH t hn
  have htr0 : (0 : ℝ) ≤ (thTrOf iv 0 : ℝ) := by
    have := IR.s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
    exact_mod_cast this
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hcon := s3_contract_it hH hF hq0 hx0 hok hd ht hn hl hs0 hnear
  have hE := trunc_E0 h4 hH hF htc (s := s) hq0 ht hnear hu0b
  have hμ : 0 < lamS iv t := div_pos hl hs0
  have hslam : sR iv t * lamS iv t = eigR (Xtil iv .S t) 0 := by unfold lamS; field_simp
  -- the signs of the constants
  obtain ⟨hcq, hqb⟩ := IR.s3_tc_rows h4 hH htc
  have hc : 0 ≤ cQsOf iv :=
    IR.s3_cQs_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv) hcq (IR.s3_sc_nonneg hcR)
  have he' : (0 : ℝ) ≤ (epsVsOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he) hQ0.le
  have hc' : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hc) hQ0.le
  have he0 : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    div_nonneg (by exact_mod_cast IR.s3_eps0_nonneg data0) hQ0.le
  -- the leak of each step
  set B := ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) / sR iv t * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) with hB
  have hB0 : 0 ≤ B := mul_nonneg (div_nonneg (add_nonneg he' hc') hs0.le) (by linarith)
  have hb : ∀ i ≤ iv.II + 1, ‖S0op 3 (J0S3 iv + t) (xIt iv s q0 t i) -
      embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t))‖ ≤
        B * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := by
    intro i hi
    obtain ⟨hu, heT⟩ := hcon i hi
    set c := vecAt (nSt iv) (phiIt iv s q0 i) t with hcdef
    have hl1 := s3_cut_leak hH hJ c
    have hxn : ‖c‖ = ‖xIt iv s q0 t i‖ := by unfold xIt; rw [norm_embSN3 hst]
    have hk : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ + tailK .S (J0S3 iv + t) iv.L ≤
        ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) / sR iv t := by
      rw [le_div_iff₀ hs0]
      have h1 : (‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ + tailK .S (J0S3 iv + t) iv.L) * sR iv t =
          sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ + sR iv t * tailK .S (J0S3 iv + t) iv.L := by ring
      rw [h1]; linarith
    have hrp : rS iv t ^ i ≤ 1 := pow_le_one₀ hr0 hr1
    have hx1 : ‖xIt iv s q0 t i‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := by
      refine le_trans (s3_norm_le_eT hφ1 hu) (mul_le_mul_of_nonneg_right ?_ hu.le)
      have : rS iv t ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
        mul_le_of_le_one_left he0 hrp
      linarith
    have hkn : 0 ≤ ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ + tailK .S (J0S3 iv + t) iv.L :=
      add_nonneg (norm_nonneg _) (s3_tailK_nonneg hJ iv.L)
    calc _ ≤ ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ * ‖c‖ + tailK .S (J0S3 iv + t) iv.L * ‖c‖ := hl1
      _ = (‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ + tailK .S (J0S3 iv + t) iv.L) * ‖xIt iv s q0 t i‖ := by
          rw [hxn]; ring
      _ ≤ ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) / sR iv t *
            ((1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) :=
          mul_le_mul hk hx1 (norm_nonneg _) (div_nonneg (add_nonneg he' hc') hs0.le)
      _ = B * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := by rw [hB]; ring
  have hrec := trunc_recY (S0op 3 (J0S3 iv + t)) (phiS iv t) (lamT := ‖S0op 3 (J0S3 iv + t)‖) (lamS := lamS iv t)
    (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (fun i => qFn s.2.1[i + 1]! t * sR iv t)
    (fun i => MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) (xIt iv s q0 t)
    (fun i => embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t)))
    (fun _ => B) (iv.II + 1) hμ (norm_nonneg _)
    (lamT_le_rho hH hJ hn hs0 h5c h5t h5l htl5 htl ht0 he) (fun y => ContinuousLinearMap.le_opNorm _ y)
    (fun i hi => by obtain ⟨qj, hq, -, f2, -⟩ := hok i hi; show 0 < qFn s.2.1[i + 1]! t * sR iv t; rw [f2]
                    exact mul_pos (qpoly_pos hq ht) hs0)
    (fun i _ => MIt_succ_smul s q0 hJ i)
    (fun i _ => embS_phiIt_succ iv s q0 i t)
    (fun i _ => s3_phiS_cut hH hn hs0 _)
    hE.1
    (fun i hi => hb i (by omega))
  have hρ1 := rho_ge_one htl ht0 he
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hQb : (0 : ℝ) ≤ ((tcOf iv).Qb : ℝ) := by exact_mod_cast hqb
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv ht)
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hE0' : (0 : ℝ) ≤ ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) :=
    div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le
  have hX0 : (fun i => MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) 0 =
      MIt iv s q0 t 0 • bvec 3 (J0S3 iv + t) := by simp only [pow_zero]; rfl
  set E0 := ‖(fun i => MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) 0 - xIt iv s q0 t 0‖ /
    ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ with hE0def
  have hE0le : E0 ≤ ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by rw [hE0def, hX0]; exact hE.2
  have hE0nn : 0 ≤ E0 := div_nonneg (norm_nonneg _) hE.1.le
  set C := ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
    ((lloOf iv 0 : ℝ) / 2 ^ Q) with hC
  have hBC : B / lamS iv t ≤ C := by
    have e : B / lamS iv t = ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
        (sR iv t * lamS iv t) := by rw [hB]; field_simp
    rw [e, hslam, hC]
    exact div_le_div_of_nonneg_left (mul_nonneg (add_nonneg he' hc') (by linarith)) hlo0 h5l
  have hBl0 : 0 ≤ B / lamS iv t := div_nonneg hB0 hμ.le
  have hC0 : 0 ≤ C := le_trans hBl0 hBC
  -- the rate constants
  have hsR0 : 0 ≤ sR iv t := hs0.le
  have hrr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have := mul_nonneg hρ0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  obtain ⟨hrm, -⟩ := s4h_rates h4 hH htc ht
  have hrm0 : (0 : ℝ) ≤ (rmaxOf iv : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) (hrm 0 (Nat.zero_le _))
  have hrQm : (rmaxOf iv : ℝ) / 2 ^ Q ≤ (rQmOf iv : ℝ) / 2 ^ Q := by
    apply div_le_div_of_nonneg_right _ hQ0.le
    unfold rQmOf
    exact_mod_cast le_max_left _ _
  have hrq0 : (0 : ℝ) ≤ (rQmOf iv : ℝ) / 2 ^ Q := le_trans hrm0 hrQm
  have hta0 : (0 : ℝ) ≤ (tausOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hK := s4h_rTf_ge hllo
  have hrTf0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) := by
    have h1 : 0 ≤ (rQmOf iv : ℝ) / 2 ^ Q * (1 + ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) /
        ((lloOf iv 0 : ℝ) / 2 ^ Q)) := mul_nonneg hrq0 (by have := div_nonneg (add_nonneg hc' hta0) hlo0.le; linarith)
    have h2 := mul_nonneg (le_trans h1 hK) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  obtain ⟨hRdL, hRdL0⟩ := s4h_RdL_ge iv s data0 hllo hu0b hrr0 hρ1 hQb hebs (add_nonneg he' hc') he0 hrTf0
  have hrmj : ∀ j : Fin (nSt iv), |rate 3 (stE iv j τ) (J0S3 iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q :=
    fun j => hrm _ (s3_stE_le iv j τ)
  have hT : ∀ y ∈ Hinv 3, ‖Top 3 (J0S3 iv + t) y‖ ≤ ‖S0op 3 (J0S3 iv + t)‖ * ‖y‖ := by
    intro y hy
    have e : S0op 3 (J0S3 iv + t) y = Top 3 (J0S3 iv + t) y := by
      show Top 3 (J0S3 iv + t) (PH 3 y) = _
      rw [PH_of_mem _ hy]
    rw [← e]
    exact ContinuousLinearMap.le_opNorm _ _
  have hlT := lamT_le_rho hH hJ hn hs0 h5c h5t h5l htl5 htl ht0 he
  intro p hp
  rcases p with _ | i
  · exact le_trans (s4h_RD0 h4 hH hF htc hgp hs1 hord hcR hq0 ht hnear hu0b τ)
      (mul_le_mul_of_nonneg_right hRdL0 (hrec 0 (Nat.zero_le _)).1.le)
  · obtain ⟨hui, hDi⟩ := hrec i (by omega)
    have hm : 0 < qFn s.2.1[i + 1]! t * sR iv t := by
      obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
      rw [f2]
      exact mul_pos (qpoly_pos hq ht) hs0
    have hqF : 0 ≤ qFn s.2.1[i + 1]! t := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hs0
      linarith
    have hu1 : ⟪phiS iv t, xIt iv s q0 t (i + 1)⟫_ℝ =
        qFn s.2.1[i + 1]! t * sR iv t * (lamS iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) := by
      rw [show xIt iv s q0 t (i + 1) = _ from embS_phiIt_succ iv s q0 i t, real_inner_smul_right,
        s3_phiS_cut hH hn hs0 _]
      rfl
    have hDH : MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) - xIt iv s q0 t i ∈ Hinv 3 :=
      (Hinv 3).sub_mem ((Hinv 3).smul_mem _ (topPow_mem hJ i)) (embS_mem_HinvN3 _ _)
    have ha := s4h_RT_norm hH hJ τ hsR0 hrm0 hrmj hT hL1 hL2 _ hDH
    -- the op-mode leak of x_i
    have hxn : ‖xIt iv s q0 t i‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := by
      obtain ⟨hu, heT⟩ := hcon i (by omega)
      refine le_trans (s3_norm_le_eT hφ1 hu) (mul_le_mul_of_nonneg_right ?_ hu.le)
      have : rS iv t ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
        mul_le_of_le_one_left he0 (pow_le_one₀ hr0 hr1)
      linarith
    have hlk := s4h_leakR hH hJ τ hsR0 hrm0 hrmj hrQm hL1 htl5 (xIt iv s q0 t i) (embS_mem_HinvN3 _ _) (PL_embSN3 hst _)
    have hbb : sR iv t * (‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) (xIt iv s q0 t i))))‖ +
        ‖s4hRc iv (J0S3 iv + t) τ ((Top 3 (J0S3 iv + t) - kOpV .S (J0S3 iv + t) iv.L) (xIt iv s q0 t i))‖) ≤
        (rQmOf iv : ℝ) / 2 ^ Q * ((((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q)) *
          ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) := by
      calc _ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q + (epsVsOf iv : ℝ) / 2 ^ Q) * ‖xIt iv s q0 t i‖ := hlk
        _ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q + (epsVsOf iv : ℝ) / 2 ^ Q) *
            ((1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hxn (mul_nonneg hrq0 (add_nonneg hc' he'))
        _ = _ := by ring
    -- the recursion value against the closed form
    have hEtr := truncE_le hρ0 le_rfl hE0nn hE0le (fun _ => hBl0) (fun _ => hBC) i
    have hEmono := truncE_mono hρ1 hE0' (fun _ => hC0) (i := i + 1) (iv.II + 2) (by omega)
    have hstep : (rhoOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
          (fun _ => C) i + C =
        truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) (fun _ => C) (i + 1) := rfl
    have hco : 0 ≤ (rmaxOf iv : ℝ) / 2 ^ Q * (sR iv t * ‖S0op 3 (J0S3 iv + t)‖) +
        ((rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) + (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :=
      add_nonneg (mul_nonneg hrm0 (mul_nonneg hsR0 (norm_nonneg _))) (add_nonneg (mul_nonneg hrq0 hc') (mul_nonneg hrq0 hta0))
    have hEi0 : 0 ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun _ => B / lamS iv t) i := truncE_nonneg hρ0 hE0nn (fun _ => hBl0) i
    have halg := s4h_step_alg (r := (rQmOf iv : ℝ) / 2 ^ Q) (rm := (rmaxOf iv : ℝ) / 2 ^ Q)
      (K := (rTfOf iv : ℝ) / 2 ^ Q) (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (A := (cQsOf iv : ℝ) / 2 ^ Q)
      (B := (tausOf iv : ℝ) / 2 ^ Q) (ℓ := (lloOf iv 0 : ℝ) / 2 ^ Q) (sl := sR iv t * lamS iv t)
      (sn := sR iv t * ‖S0op 3 (J0S3 iv + t)‖)
      (bq := ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q)) (bl := C)
      hrq0 hrQm (mul_nonneg hsR0 (norm_nonneg _))
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hlT hsR0) hc' hta0 hlo0 (by rw [hslam]; exact h5l) hρ1 hK
      hEi0 (by rw [hC, div_mul_cancel₀ _ hlo0.ne']) hC0
    have hK0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) / 2 ^ Q := div_nonneg hrTf0 hQ0.le
    have hKE : (rTfOf iv : ℝ) / 2 ^ Q * ((rhoOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0
          (fun _ => B / lamS iv t) i + C) ≤ (RdLrawOf iv s data0 : ℝ) / 2 ^ Q := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hK0) hRdL
      rw [← hstep] at hEmono
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hEtr hρ0) le_rfl) hEmono
    rw [s4h_RD_eq hH s q0 hJ τ i, norm_smul, Real.norm_eq_abs, abs_of_pos hm, hu1]
    have hmain := s4h_comb hqF hsR0 ha hbb hDi hco hui.le halg
    calc _ ≤ qFn s.2.1[i + 1]! t * sR iv t * (‖RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t)
          (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) - xIt iv s q0 t i)))‖ +
          (‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) (xIt iv s q0 t i))))‖ +
          ‖s4hRc iv (J0S3 iv + t) τ ((Top 3 (J0S3 iv + t) - kOpV .S (J0S3 iv + t) iv.L) (xIt iv s q0 t i))‖)) := by
          exact mul_le_mul_of_nonneg_left (s3_norm_add3 _ _ _) hm.le
      _ ≤ _ := hmain
      _ ≤ (RdLrawOf iv s data0 : ℝ) / 2 ^ Q *
          (qFn s.2.1[i + 1]! t * sR iv t * (lamS iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ)) :=
          mul_le_mul_of_nonneg_right hKE (mul_nonneg hm.le (mul_nonneg hμ.le hui.le))

end G2Num.CertSJ3Y.S10
