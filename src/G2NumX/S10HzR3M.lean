/-
G2S4a.S10HzR3 (post-freeze; S10 part 2, the rate-weighted tail, part 3): for every position
p ≤ II + 1, ‖M_p R_τ K^{1/2} ℓ_p - s4hRc x_p‖ ≤ RdLraw ⟨φS, x_p⟩ (start by RQb; each step by s4h_RD_eq, the H2 norm bound,
the betaR leak and recursion trunc_recN, whose closed form RdLraw dominates).
-/
import G2NumX.S10HzR2M

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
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

/-- ★ the rate-weighted difference at every position p ≤ II + 1 -/
theorem s4h_Rtail (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (hu0b : 0 < u0bOf iv) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) (τ : Fin 3)
    (hL1 : sR iv t * ‖QL 4 iv.L ∘L (RKhalf 4 (J0F iv + t) τ ∘L Vop 4 (J0F iv + t) ∘L Khalf 4 (J0F iv + t) ∘L PH 4) ∘L
      PL 4 iv.L‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q))
    (hL2 : sR iv t * ‖QL 4 iv.L ∘L (RKhalf 4 (J0F iv + t) τ ∘L Vop 4 (J0F iv + t) ∘L Khalf 4 (J0F iv + t)) ∘L
      QL 4 iv.L ∘L PH 4‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :
    ∀ p ≤ II + 1, ‖MIt iv s q0 t p • RKhalf 4 (J0F iv + t) τ (chainVec 4 (J0F iv + t) p) -
        s4hRc iv (J0F iv + t) τ (xIt iv s q0 t p)‖ ≤ (RdLrawOf iv s : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ := by
  obtain ⟨h5c, h5t, h5l, hdk, htr, -, -, -, -, -, -⟩ := hpt
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hllo : (0 : ℤ) < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lamS iv t := lt_of_lt_of_le hlo0 h5l
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hμ0 : 0 < lamS iv t := pos_of_mul_pos_right hsl hsR0
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμ0
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hb : ∀ i < II + 2, ‖S0op 4 (J0F iv + t) (xIt iv s q0 t i) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))‖ ≤
      (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 ≤ (bxOf iv s i : ℝ) := fun i hi =>
    trunc_hb h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i hi) (hbeta i hi) ht hnear hs0
  have hE := trunc_E0 h0 hC2 hF htc (s := s) hq0 ht hnear hu0b
  have hlT := lamT_le_rho hJ hs0 h5c h5t h5l htl ht0
  have hrec := trunc_recN (S0op 4 (J0F iv + t)) (PL 4 iv.L) (phiS iv t) (lamT := ‖S0op 4 (J0F iv + t)‖)
    (lamS := lamS iv t) (ρ := (rhoOf iv : ℝ) / 2 ^ Q)
    (fun i => qFn s.2.1[i + 1]! t * sR iv t) (fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))
    (xIt iv s q0 t) (fun i => (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t) (II + 1) hμ0 (norm_nonneg _)
    hlT (fun y => ContinuousLinearMap.le_opNorm _ y)
    (fun i hi => by obtain ⟨qj, hq, -, f2, -⟩ := hok i hi; show 0 < qFn s.2.1[i + 1]! t * sR iv t; rw [f2]
                    exact mul_pos (qpoly_pos hq ht) hs0)
    (fun i _ => MIt_succ_smul s q0 hJ i)
    (fun i _ => embS_phiIt_succ hC s q0 i hJ)
    (fun i _ => phiS_comp iv hJ _ (PL_embS hst _))
    hE.1
    (fun i hi => (hb i (by omega)).1)
  -- the constants
  have hρ1 := rho_ge_one htl ht0
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have := mul_nonneg hρ0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  have hQb := Qb_nonneg hC htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv ht)
  have hbxa : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonneg hC2 s j
  obtain ⟨hrm, -⟩ := s4h_rates hC htc ht
  have hrm0 : (0 : ℝ) ≤ (rmaxOf iv : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) (hrm 0 (Nat.zero_le _))
  have hrQm : (rmaxOf iv : ℝ) / 2 ^ Q ≤ (rQmOf iv : ℝ) / 2 ^ Q := by
    apply div_le_div_of_nonneg_right _ hQ0.le
    unfold rQmOf
    exact_mod_cast le_max_left _ _
  have hrq0 : (0 : ℝ) ≤ (rQmOf iv : ℝ) / 2 ^ Q := le_trans hrm0 hrQm
  have hcQs0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  have hta0 : (0 : ℝ) ≤ (tausOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hK := s4h_rTf_ge hllo
  have hrTf0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) := by
    have h1 : 0 ≤ (rQmOf iv : ℝ) / 2 ^ Q * (1 + ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) /
        ((lloOf iv 0 : ℝ) / 2 ^ Q)) := mul_nonneg hrq0 (by have := div_nonneg (add_nonneg hcQs0 hta0) hlo0.le; linarith)
    have h2 := mul_nonneg (le_trans h1 hK) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  obtain ⟨hRdL, hRdL0⟩ := s4h_RdL_ge iv s hllo hu0b hr0 hρ1 hQb hebs (fun j _ => hbxa j) hrTf0
  have hrmj : ∀ j : Fin (nSt iv), |rate 4 (stE iv j τ) (J0F iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q :=
    fun j => hrm _ (stE_le iv j.isLt τ)
  have hT : ∀ y ∈ Hinv 4, ‖Top 4 (J0F iv + t) y‖ ≤ ‖S0op 4 (J0F iv + t)‖ * ‖y‖ := by
    intro y hy
    have e : S0op 4 (J0F iv + t) y = Top 4 (J0F iv + t) y := by
      show Top 4 (J0F iv + t) (PH 4 y) = _
      rw [PH_of_mem _ hy]
    rw [← e]
    exact ContinuousLinearMap.le_opNorm _ _
  -- the start value E0 against Qb ebs/u0b
  have hX0 : (fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 =
      MIt iv s q0 t 0 • bvec 4 (J0F iv + t) := by simp only [pow_zero]; rfl
  have hE0le : ‖(fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 - xIt iv s q0 t 0‖ /
      ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
    rw [hX0]
    exact hE.2
  have hE0nn : 0 ≤ ‖(fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 - xIt iv s q0 t 0‖ /
      ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ := div_nonneg (norm_nonneg _) hE.1.le
  have hE0' : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := le_trans hE0nn hE0le
  have hcnn : ∀ j, 0 ≤ (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t := fun j =>
    div_nonneg (div_nonneg (div_nonneg (hbxa j) hQ0.le) hs0.le) hμ0.le
  have hcc : ∀ j, (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t ≤ (bxOf iv s j : ℝ) / lloOf iv 0 := by
    intro j
    calc (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t = (bxOf iv s j : ℝ) / 2 ^ Q / (sR iv t * lamS iv t) := by
          rw [div_div]
      _ ≤ (bxOf iv s j : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (hbxa j) hQ0.le) hlo0 h5l
      _ = (bxOf iv s j : ℝ) / lloOf iv 0 := by field_simp
  have hc2nn : ∀ j, 0 ≤ (bxOf iv s j : ℝ) / lloOf iv 0 := fun j => div_nonneg (hbxa j) hl'.le
  intro p hp
  rcases p with _ | i
  · exact le_trans (s4h_RD0 h0 hC2 hF htc hq0 ht hnear hu0b τ)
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
      rw [show xIt iv s q0 t (i + 1) = _ from embS_phiIt_succ hC s q0 i hJ, real_inner_smul_right,
        phiS_comp iv hJ _ (PL_embS hst _)]
      rfl
    have hDH : MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) - xIt iv s q0 t i ∈ Hinv 4 :=
      (Hinv 4).sub_mem ((Hinv 4).smul_mem _ (topPow_mem hJ i)) (embS_mem_Hinv _ _)
    have ha := s4h_RT_norm hC hJ τ hsR0 hrm0 hrmj hT hL1 hL2 _ hDH
    have hbb := s4h_hbR h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i (by omega)) (hbeta i (by omega)) ht hnear hs0 τ
    -- the recursion value against the closed form
    have hEtr := truncE_le hρ0 le_rfl hE0nn hE0le hcnn hcc i
    have hEmono := truncE_mono hρ1 hE0' hc2nn (i := i + 1) (II + 2) (by omega)
    have hstep : (rhoOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
          (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) i + (bxOf iv s i : ℝ) / lloOf iv 0 =
        truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
          (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (i + 1) := rfl
    have hco : 0 ≤ (rmaxOf iv : ℝ) / 2 ^ Q * (sR iv t * ‖S0op 4 (J0F iv + t)‖) +
        ((rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) + (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :=
      add_nonneg (mul_nonneg hrm0 (mul_nonneg hsR0 (norm_nonneg _))) (add_nonneg (mul_nonneg hrq0 hcQs0) (mul_nonneg hrq0 hta0))
    have hEi0 : 0 ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q)
        (‖(fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 - xIt iv s q0 t 0‖ /
          ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ) (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t) i :=
      truncE_nonneg hρ0 hE0nn hcnn i
    have halg := s4h_step_alg (r := (rQmOf iv : ℝ) / 2 ^ Q) (rm := (rmaxOf iv : ℝ) / 2 ^ Q)
      (K := (rTfOf iv : ℝ) / 2 ^ Q) (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (A := (cQsOf iv : ℝ) / 2 ^ Q)
      (B := (tausOf iv : ℝ) / 2 ^ Q) (ℓ := (lloOf iv 0 : ℝ) / 2 ^ Q) (sl := sR iv t * lamS iv t)
      (sn := sR iv t * ‖S0op 4 (J0F iv + t)‖) (bq := (bxOf iv s i : ℝ) / 2 ^ Q) (bl := (bxOf iv s i : ℝ) / lloOf iv 0)
      hrq0 hrQm (mul_nonneg hsR0 (norm_nonneg _))
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hlT hsR0) hcQs0 hta0 hlo0 h5l hρ1 hK hEi0
      (by field_simp) (hc2nn i)
    have hK0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) / 2 ^ Q := div_nonneg hrTf0 hQ0.le
    have hKE : (rTfOf iv : ℝ) / 2 ^ Q * ((rhoOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q)
          (‖(fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 - xIt iv s q0 t 0‖ /
            ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ) (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t) i +
          (bxOf iv s i : ℝ) / lloOf iv 0) ≤ (RdLrawOf iv s : ℝ) / 2 ^ Q := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hK0) hRdL
      rw [← hstep] at hEmono
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hEtr hρ0) le_rfl) hEmono
    rw [s4h_RD_eq hC s q0 hJ τ i, norm_smul, Real.norm_eq_abs, abs_of_pos hm, hu1]
    have hmain := s4h_comb hqF hsR0 ha hbb hDi hco hui.le halg
    calc qFn s.2.1[i + 1]! t * sR iv t * ‖RKhalf 4 (J0F iv + t) τ (Vop 4 (J0F iv + t) (Khalf 4 (J0F iv + t)
          (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) - xIt iv s q0 t i))) +
          QL 4 iv.L (RKhalf 4 (J0F iv + t) τ (Vop 4 (J0F iv + t) (Khalf 4 (J0F iv + t) (xIt iv s q0 t i))))‖
        ≤ qFn s.2.1[i + 1]! t * sR iv t * (‖RKhalf 4 (J0F iv + t) τ (Vop 4 (J0F iv + t) (Khalf 4 (J0F iv + t)
          (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) - xIt iv s q0 t i)))‖ +
          ‖QL 4 iv.L (RKhalf 4 (J0F iv + t) τ (Vop 4 (J0F iv + t) (Khalf 4 (J0F iv + t) (xIt iv s q0 t i))))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hm.le
      _ ≤ _ := hmain
      _ ≤ (RdLrawOf iv s : ℝ) / 2 ^ Q *
          (qFn s.2.1[i + 1]! t * sR iv t * (lamS iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ)) :=
          mul_le_mul_of_nonneg_right hKE (mul_nonneg hm.le (mul_nonneg hμ0.le hui.le))

end G2Num.Cert5c

#check @G2Num.Cert5c.s4h_Rtail
