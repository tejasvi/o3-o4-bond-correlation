/-
G2S4a.S10HzR3N3 (kernel-only; generated from G2S4a.S10HzR3 with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2S4a.S10HzR3 used by S10. Hand blocks
scripts/n3s10hand/S10HzR3N3__<name>.lean replace generated blocks; model-free declarations are used from G2S4a.S10HzR3.
-/
import G2S4a.S10HzR2N3F

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the norm bookkeeping of one step (abstract reals) -/
theorem s4h_combN3F {q sR na nb nD ui E co r bq K ρ bl lS : ℝ} (hq : 0 ≤ q) (hsR : 0 ≤ sR)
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
theorem s4h_RtailN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (hu0b : 0 < u0bOfF iv) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0) (τ : Fin 3)
    (hL1 : sR iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0F iv + t) τ ∘L Vop 3 (J0F iv + t) ∘L Khalf 3 (J0F iv + t) ∘L PH 3) ∘L
      PL 3 iv.L‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q))
    (hL2 : sR iv t * ‖QL 3 iv.L ∘L (RKhalf 3 (J0F iv + t) τ ∘L Vop 3 (J0F iv + t) ∘L Khalf 3 (J0F iv + t)) ∘L
      QL 3 iv.L ∘L PH 3‖ ≤ (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :
    ∀ p ≤ II + 1, ‖MIt iv s q0 t p • RKhalf 3 (J0F iv + t) τ (chainVec 3 (J0F iv + t) p) -
        s4hRcN3F iv (J0F iv + t) τ (xItN3 iv s q0 t p)‖ ≤ (RdLrawOfF iv s : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t p⟫_ℝ := by
  obtain ⟨h5c, h5t, h5l, hdk, htr, -, -, -, -, -, -⟩ := hpt
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hllo : (0 : ℤ) < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lamSN3 iv t := lt_of_lt_of_le hlo0 h5l
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hμ0 : 0 < lamSN3 iv t := pos_of_mul_pos_right hsl hsR0
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hv1 := vhatL_unitN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hS1 : ‖phiS0N3 iv t‖ = 1 := dPhi0_unitN3 _ (compS_goodN3 iv hJ) hμ0
  have hnear := phiS_nearN3 hv1 hS1 hdk htr0
  have hb : ∀ i < II + 2, ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t i) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))‖ ≤
      (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧ 0 ≤ (bxOf iv s i : ℝ) := fun i hi =>
    trunc_hbN3 h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i hi) (hbeta i hi) ht hnear hs0
  have hE := trunc_E0N3F h0 hC2 hF htc (s := s) hq0 ht hnear hu0b
  have hlT := lamT_le_rhoN3 hJ hs0 h5c h5t h5l htl ht0
  have hrec := trunc_recNN3 (S0op 3 (J0F iv + t)) (PL 3 iv.L) (phiSN3 iv t) (lamT := ‖S0op 3 (J0F iv + t)‖)
    (lamSN3 := lamSN3 iv t) (ρ := (rhoOf iv : ℝ) / 2 ^ Q)
    (fun i => qFn s.2.1[i + 1]! t * sR iv t) (fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))
    (xItN3 iv s q0 t) (fun i => (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t) (II + 1) hμ0 (norm_nonneg _)
    hlT (fun y => ContinuousLinearMap.le_opNorm _ y)
    (fun i hi => by obtain ⟨qj, hq, -, f2, -⟩ := hok i hi; show 0 < qFn s.2.1[i + 1]! t * sR iv t; rw [f2]
                    exact mul_pos (qpoly_pos hq ht) hs0)
    (fun i _ => MIt_succ_smulN3 s q0 hJ i)
    (fun i _ => embS_phiIt_succN3 hC s q0 i hJ)
    (fun i _ => phiS_compN3 iv hJ _ (PL_embSN3 hst _))
    hE.1
    (fun i hi => (hb i (by omega)).1)
  -- the constants
  have hρ1 := rho_ge_one htl ht0
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have := mul_nonneg hρ0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  have hQb := Qb_nonnegIR3 hC htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv ht)
  have hbxa : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonnegIR3 hC2 s j
  obtain ⟨hrm, -⟩ := s4h_ratesN3F hC htc ht
  have hrm0 : (0 : ℝ) ≤ (rmaxOf iv : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) (hrm 0 (Nat.zero_le _))
  have hrQm : (rmaxOf iv : ℝ) / 2 ^ Q ≤ (rQmOf iv : ℝ) / 2 ^ Q := by
    apply div_le_div_of_nonneg_right _ hQ0.le
    unfold rQmOf
    exact_mod_cast le_max_left _ _
  have hrq0 : (0 : ℝ) ≤ (rQmOf iv : ℝ) / 2 ^ Q := le_trans hrm0 hrQm
  have hcQs0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  have hta0 : (0 : ℝ) ≤ (tausOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hK := s4h_rTf_geN3F hllo
  have hrTf0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) := by
    have h1 : 0 ≤ (rQmOf iv : ℝ) / 2 ^ Q * (1 + ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) /
        ((lloOf iv 0 : ℝ) / 2 ^ Q)) := mul_nonneg hrq0 (by have := div_nonneg (add_nonneg hcQs0 hta0) hlo0.le; linarith)
    have h2 := mul_nonneg (le_trans h1 hK) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  obtain ⟨hRdL, hRdL0⟩ := s4h_RdL_geN3F iv s hllo hu0b hr0 hρ1 hQb hebs (fun j _ => hbxa j) hrTf0
  have hrmj : ∀ j : Fin (nSt iv), |rate 3 (stE iv j τ) (J0F iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q :=
    fun j => hrm _ (stE_le iv j.isLt τ)
  have hT : ∀ y ∈ Hinv 3, ‖Top 3 (J0F iv + t) y‖ ≤ ‖S0op 3 (J0F iv + t)‖ * ‖y‖ := by
    intro y hy
    have e : S0op 3 (J0F iv + t) y = Top 3 (J0F iv + t) y := by
      show Top 3 (J0F iv + t) (PH 3 y) = _
      rw [PH_of_mem _ hy]
    rw [← e]
    exact ContinuousLinearMap.le_opNorm _ _
  -- the start value E0 against Qb ebs/u0b
  have hX0 : (fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 =
      MIt iv s q0 t 0 • bvec 3 (J0F iv + t) := by simp only [pow_zero]; rfl
  have hE0le : ‖(fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 - xItN3 iv s q0 t 0‖ /
      ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := by
    rw [hX0]
    exact hE.2
  have hE0nn : 0 ≤ ‖(fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 - xItN3 iv s q0 t 0‖ /
      ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ := div_nonneg (norm_nonneg _) hE.1.le
  have hE0' : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := le_trans hE0nn hE0le
  have hcnn : ∀ j, 0 ≤ (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t := fun j =>
    div_nonneg (div_nonneg (div_nonneg (hbxa j) hQ0.le) hs0.le) hμ0.le
  have hcc : ∀ j, (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t ≤ (bxOf iv s j : ℝ) / lloOf iv 0 := by
    intro j
    calc (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t = (bxOf iv s j : ℝ) / 2 ^ Q / (sR iv t * lamSN3 iv t) := by
          rw [div_div]
      _ ≤ (bxOf iv s j : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (hbxa j) hQ0.le) hlo0 h5l
      _ = (bxOf iv s j : ℝ) / lloOf iv 0 := by field_simp
  have hc2nn : ∀ j, 0 ≤ (bxOf iv s j : ℝ) / lloOf iv 0 := fun j => div_nonneg (hbxa j) hl'.le
  intro p hp
  rcases p with _ | i
  · exact le_trans (s4h_RD0N3F h0 hC2 hF htc hq0 ht hnear hu0b τ)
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
    have hu1 : ⟪phiSN3 iv t, xItN3 iv s q0 t (i + 1)⟫_ℝ =
        qFn s.2.1[i + 1]! t * sR iv t * (lamSN3 iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ) := by
      rw [show xItN3 iv s q0 t (i + 1) = _ from embS_phiIt_succN3 hC s q0 i hJ, real_inner_smul_right,
        phiS_compN3 iv hJ _ (PL_embSN3 hst _)]
      rfl
    have hDH : MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) - xItN3 iv s q0 t i ∈ Hinv 3 :=
      (Hinv 3).sub_mem ((Hinv 3).smul_mem _ (topPow_memN3 hJ i)) (embS_mem_HinvN3 _ _)
    have ha := s4h_RT_normN3F hC hJ τ hsR0 hrm0 hrmj hT hL1 hL2 _ hDH
    have hbb := s4h_hbRN3F h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i (by omega)) (hbeta i (by omega)) ht hnear hs0 τ
    -- the recursion value against the closed form
    have hEtr := truncE_le hρ0 le_rfl hE0nn hE0le hcnn hcc i
    have hEmono := truncE_mono hρ1 hE0' hc2nn (i := i + 1) (II + 2) (by omega)
    have hstep : (rhoOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv))
          (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) i + (bxOf iv s i : ℝ) / lloOf iv 0 =
        truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv))
          (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (i + 1) := rfl
    have hco : 0 ≤ (rmaxOf iv : ℝ) / 2 ^ Q * (sR iv t * ‖S0op 3 (J0F iv + t)‖) +
        ((rQmOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) + (rQmOf iv : ℝ) / 2 ^ Q * ((tausOf iv : ℝ) / 2 ^ Q)) :=
      add_nonneg (mul_nonneg hrm0 (mul_nonneg hsR0 (norm_nonneg _))) (add_nonneg (mul_nonneg hrq0 hcQs0) (mul_nonneg hrq0 hta0))
    have hEi0 : 0 ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q)
        (‖(fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 - xItN3 iv s q0 t 0‖ /
          ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ) (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t) i :=
      truncE_nonneg hρ0 hE0nn hcnn i
    have halg := s4h_step_algN3F (r := (rQmOf iv : ℝ) / 2 ^ Q) (rm := (rmaxOf iv : ℝ) / 2 ^ Q)
      (K := (rTfOf iv : ℝ) / 2 ^ Q) (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (A := (cQsOf iv : ℝ) / 2 ^ Q)
      (B := (tausOf iv : ℝ) / 2 ^ Q) (ℓ := (lloOf iv 0 : ℝ) / 2 ^ Q) (sl := sR iv t * lamSN3 iv t)
      (sn := sR iv t * ‖S0op 3 (J0F iv + t)‖) (bq := (bxOf iv s i : ℝ) / 2 ^ Q) (bl := (bxOf iv s i : ℝ) / lloOf iv 0)
      hrq0 hrQm (mul_nonneg hsR0 (norm_nonneg _))
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hlT hsR0) hcQs0 hta0 hlo0 h5l hρ1 hK hEi0
      (by field_simp) (hc2nn i)
    have hK0 : (0 : ℝ) ≤ (rTfOf iv : ℝ) / 2 ^ Q := div_nonneg hrTf0 hQ0.le
    have hKE : (rTfOf iv : ℝ) / 2 ^ Q * ((rhoOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q)
          (‖(fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 - xItN3 iv s q0 t 0‖ /
            ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ) (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t) i +
          (bxOf iv s i : ℝ) / lloOf iv 0) ≤ (RdLrawOfF iv s : ℝ) / 2 ^ Q := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hK0) hRdL
      rw [← hstep] at hEmono
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hEtr hρ0) le_rfl) hEmono
    rw [s4h_RD_eqN3F hC s q0 hJ τ i, norm_smul, Real.norm_eq_abs, abs_of_pos hm, hu1]
    have hmain := s4h_combN3F hqF hsR0 ha hbb hDi hco hui.le halg
    calc qFn s.2.1[i + 1]! t * sR iv t * ‖RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t)
          (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) - xItN3 iv s q0 t i))) +
          QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t) (xItN3 iv s q0 t i))))‖
        ≤ qFn s.2.1[i + 1]! t * sR iv t * (‖RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t)
          (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) - xItN3 iv s q0 t i)))‖ +
          ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t) (xItN3 iv s q0 t i))))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hm.le
      _ ≤ _ := hmain
      _ ≤ (RdLrawOfF iv s : ℝ) / 2 ^ Q *
          (qFn s.2.1[i + 1]! t * sR iv t * (lamSN3 iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ)) :=
          mul_le_mul_of_nonneg_right hKE (mul_nonneg hm.le (mul_nonneg hμ0.le hui.le))

end G2Num.Cert5c
