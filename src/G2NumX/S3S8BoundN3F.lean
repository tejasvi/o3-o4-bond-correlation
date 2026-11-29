/-
G2NumX.S3S8BoundN3 (kernel-only; generated from G2NumX.S3S8BoundM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S8BoundM used by S10. Hand blocks
scripts/n3s10hand/S3S8BoundN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S8BoundM.
-/
import G2NumX.S3S8BoundM
import G2NumX.S3S8ModelN3F
import G2NumX.S3S8BoundN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace




theorem MIt_posN3F {iv : IvData} {s : ItSt} {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0)
    (hok : ∀ i < II + 1, StepOK iv s i) {t : ℝ} (ht : InI iv t) (hs0 : 0 < sR iv t) :
    ∀ i ≤ II + 1, 0 < MIt iv s q0 t i
  | 0, _ => mul_pos (qpoly_pos hq0 ht) (Real.exp_pos _)
  | i + 1, hi => by
    obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
    show 0 < qFn s.2.1[i + 1]! t * sR iv t * MIt iv s q0 t i
    rw [f2]
    exact mul_pos (mul_pos (qpoly_pos hq ht) hs0) (MIt_posN3F hq0 hok ht hs0 i (by omega))

/-- **the truncation bound** (S8): for i ≤ II + 1 the scaled true iterate M_i T^i b lies within (trel/2^Q) ⟨φS, x_i⟩ of the
embedded cut iterate x_i, with ⟨φS, x_i⟩ > 0 and M_i > 0 -/
theorem trel_boundN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (hu0b : 0 < u0bOfF iv) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t)
    (h5c : sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q)
    (h5t : sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q)
    (h5l : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamSN3 iv t)
    (hdk : ‖vhatL3 iv 0 t - ⟪phiS0N3 iv t, vhatL3 iv 0 t⟫_ℝ • phiS0N3 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q)
    (htr0 : 0 ≤ (thTrOf iv 0 : ℝ)) :
    ∃ q0, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0 ∧
      ∀ i ≤ II + 1, 0 < ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧ 0 < MIt iv s q0 t i ∧
        ‖MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) - xItN3 iv s q0 t i‖ ≤
          (trelOfF iv s : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := by
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  refine ⟨q0, hq0, ?_⟩
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hllo : (0 : ℤ) < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hlo0' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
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
  have hv1 := vhatL_unitN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hS1 : ‖phiS0N3 iv t‖ = 1 := dPhi0_unitN3 _ (compS_goodN3 iv hJ) hμ0
  have hnear := phiS_nearN3 hv1 hS1 hdk htr0
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  have hb : ∀ i < II + 2, ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t i) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))‖ ≤
      (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧ 0 ≤ (bxOf iv s i : ℝ) := fun i hi =>
    trunc_hbN3 h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i hi) (hbeta i hi) ht hnear hs0
  have hE := trunc_E0N3F h0 hC2 hF htc (s := s) hq0 ht hnear hu0b
  have hrec := trunc_recNN3 (S0op 3 (J0F iv + t)) (PL 3 iv.L) (phiSN3 iv t) (lamT := ‖S0op 3 (J0F iv + t)‖)
    (lamSN3 := lamSN3 iv t) (ρ := (rhoOf iv : ℝ) / 2 ^ Q)
    (fun i => qFn s.2.1[i + 1]! t * sR iv t) (fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))
    (xItN3 iv s q0 t) (fun i => (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t) (II + 1) hμ0 (norm_nonneg _)
    (lamT_le_rhoN3 hJ hs0 h5c h5t h5l htl ht0) (fun y => ContinuousLinearMap.le_opNorm _ y)
    (fun i hi => by obtain ⟨qj, hq, -, f2, -⟩ := hok i hi; show 0 < qFn s.2.1[i + 1]! t * sR iv t; rw [f2]
                    exact mul_pos (qpoly_pos hq ht) hs0)
    (fun i _ => MIt_succ_smulN3 s q0 hJ i)
    (fun i _ => embS_phiIt_succN3 hC s q0 i hJ)
    (fun i _ => phiS_compN3 iv hJ _ (PL_embSN3 hst _))
    hE.1
    (fun i hi => (hb i (by omega)).1)
  intro i hi
  obtain ⟨hui, hDi⟩ := hrec i hi
  refine ⟨hui, MIt_posN3F hq0 hok ht hs0 i hi, ?_⟩
  -- the bound sequence against trel
  have hρ1 := rho_ge_one htl ht0
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by have := mul_nonneg hρ0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  have hQb := Qb_nonnegIR3 hC htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv ht)
  have hu0b' : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
  have hE0' : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) :=
    div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le
  have hX0 : (fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 =
      MIt iv s q0 t 0 • bvec 3 (J0F iv + t) := by simp only [pow_zero]; rfl
  set E0 := ‖(fun i => MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) 0 - xItN3 iv s q0 t 0‖ /
    ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ with hE0def
  have hE0le : E0 ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := by rw [hE0def, hX0]; exact hE.2
  have hE0nn : 0 ≤ E0 := div_nonneg (norm_nonneg _) hE.1.le
  set c : ℕ → ℝ := fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t with hc
  set ct : ℕ → ℝ := fun j => if j < II + 1 then c j else 0 with hct
  set c2 : ℕ → ℝ := fun j => if j < II + 2 then (bxOf iv s j : ℝ) / lloOf iv 0 else 0 with hc2
  have hcle : ∀ j < II + 2, (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t ≤ (bxOf iv s j : ℝ) / lloOf iv 0 := by
    intro j hj
    have hbx := (hb j hj).2
    calc (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t = (bxOf iv s j : ℝ) / 2 ^ Q / (sR iv t * lamSN3 iv t) := by
          rw [div_div]
      _ ≤ (bxOf iv s j : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg hbx hQ0.le) hlo0 h5l
      _ = (bxOf iv s j : ℝ) / lloOf iv 0 := by field_simp
  have hctnn : ∀ j, 0 ≤ ct j := fun j => by
    simp only [hct, hc]
    split_ifs with h
    · exact div_nonneg (div_nonneg (div_nonneg (hb j (by omega)).2 hQ0.le) hs0.le) hμ0.le
    · exact le_rfl
  have hc2nn : ∀ j, 0 ≤ c2 j := fun j => by
    simp only [hc2]
    split_ifs with h
    · exact div_nonneg (hb j h).2 hlo0'.le
    · exact le_rfl
  have hctc2 : ∀ j, ct j ≤ c2 j := fun j => by
    simp only [hct, hc2, hc]
    split_ifs with h1 h2 h2
    · exact hcle j h2
    · omega
    · exact div_nonneg (hb j h2).2 hlo0'.le
    · exact le_rfl
  have h1 : truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t) i =
      truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 ct i :=
    truncE_congr i (fun j hj => by simp only [hct, hc, ite_eq_left (show j < II + 1 by omega)])
  have h2 := truncE_le hρ0 le_rfl hE0nn hE0le hctnn hctc2 i
  have h3 := truncE_mono hρ1 hE0' hc2nn (II + 2) (show i ≤ II + 2 by omega)
  have h4 : truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv)) c2 (II + 2) =
      truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv))
        (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 2) :=
    truncE_congr (II + 2) (fun j hj => by simp only [hc2, ite_eq_left hj])
  have h5 := trel_geF iv s hllo hu0b hr0 hQb hebs (fun j hj => (hb j hj).2)
  have htot : truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t) i ≤
      (trelOfF iv s : ℝ) / 2 ^ Q := by
    rw [h1]; exact le_trans h2 (le_trans h3 (le_of_eq h4 |>.trans h5))
  calc _ ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamSN3 iv t) i *
        ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := hDi
    _ ≤ (trelOfF iv s : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := mul_le_mul_of_nonneg_right htot hui.le

end G2Num.Cert5c
