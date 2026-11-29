/-
G2Num.S3S8Bound (S10 stage S8, part 4; core 5c, model 4): the leak bound of each iterate (‖Q_L S0 x_j‖ through
betaV and the core's bx_j) and the truncation bound: for i ≤ II + 1, M_i T^i b lies within (trel/2^Q) ⟨φS, x_i⟩ of
the embedded cut iterate x_i (UNIF_NOTES 9.15).
-/
import G2NumX.S3S8ModelM

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem stEnum_stOf (iv : IvData) (hm : iv.model = 4) : StEnum (stOf iv) (stE iv) := by
  intro j
  have ht : (stOf iv).t.size = nSt iv := labA_size iv hm 0
  have hh : (stOf iv).h.size = nSt iv := labA_size iv hm 1
  have hb : (stOf iv).b.size = nSt iv := labA_size iv hm 2
  refine ⟨by rw [ht]; exact j.isLt, by rw [hh]; exact j.isLt, by rw [hb]; exact j.isLt, ?_⟩
  funext τ
  fin_cases τ
  · exact (labA_get iv hm 0 j.isLt).symm
  · exact (labA_get iv hm 1 j.isLt).symm
  · exact (labA_get iv hm 2 j.isLt).symm

/-- **the leak of iterate i**: ‖Q_L S0 x_i‖ ≤ (bx_i/2^Q)/s · ⟨φS, x_i⟩ -/
theorem trunc_hb (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) (htc : (tcC iv).ok = true)
    (hgrid : iv.grid.signed = false) {s : ItSt} {q0 : TM} {i : ℕ}
    (hxi : VT.Encl (G2Num.L5.hQ iv) s.1[i]! (nSt iv) (phiIt iv s q0 i))
    (hcxl : 0 < cxlOf iv s i) (hbeta : beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax < SI.BIG)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hs0 : 0 < sR iv t) :
    ‖S0op 4 (J0F iv + t) (xIt iv s q0 t i) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))‖ ≤
      (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 ≤ (bxOf iv s i : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  set x := xIt iv s q0 t i with hx
  set xa := (vrange (ctxOf iv) s.1[i]!).absMax with hxa
  have hxaB : ∀ j : Fin (nSt iv), |⟪eS 4 (stE iv j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ) := by
    intro j
    rw [hx, xIt, inner_eS_embS hst]
    exact IVec.mem_absMax (mem_vrange hxi ht) j.isLt
  have hβ : ‖QL 4 iv.L (S0op 4 (J0F iv + t) x)‖ ≤ (beta (ctOf iv) xa : ℝ) / 2 ^ Q :=
    G2Num.L5.betaV_holds (fun L => hC.2.2.1 L) G2Num.Link.sixjSqR_nonneg_link G2Num.Link.sixjSqR_tri_link
      iv (cfOf iv) (stOf iv) (stE iv) (hyp4_of_hypC iv hC) htc hgrid hst (stEnum_stOf iv hC.1) (J0F iv + t)
      (ivl_of_abs iv (inI_abs iv hC ht)) x (embS_mem_Hinv _ _) (PL_embS hst _) xa hxaB hbeta
  rw [QL_apply] at hβ
  set β := beta (ctOf iv) xa with hβdef
  set lk := ‖S0op 4 (J0F iv + t) x - PL 4 iv.L (S0op 4 (J0F iv + t) x)‖ with hlk
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := by
    have := le_trans (norm_nonneg _) hβ
    have h2 := mul_nonneg this hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  -- the scaled leak below umul(β, sc)/2^Q
  have hsc := sR_le_sc hC2 ht
  have hU := s3eps_umul_ge β (scOf iv)
  have hleak : sR iv t * lk ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q := by
    calc sR iv t * lk ≤ sR iv t * ((β : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_left hβ hs0.le
      _ ≤ (scOf iv : ℝ) / 2 ^ Q * ((β : ℝ) / 2 ^ Q) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hβ0 hQ0.le)
          rw [le_div_iff₀ hQ0]; exact hsc
      _ = (β : ℝ) * (scOf iv : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hU hQ0.le
  have hU0 : (0 : ℝ) ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q := le_trans (mul_nonneg hs0.le (norm_nonneg _)) hleak
  -- cxl below ⟨φS, x⟩
  have hcx : (cxlOf iv s i : ℝ) / 2 ^ Q ≤ ⟪phiS iv t, x⟫_ℝ := cxl_le h0 hC2 hF hxi ht (phiS iv t) hnear
  have hcxr : (0 : ℝ) < (cxlOf iv s i : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hcxl) hQ0
  -- bx
  have hc' : TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!) -
      umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[i]!) > 0 := hcxl
  have hbx : bxOf iv s i = (SI.pt (umul β (scOf iv)) / SI.pt (cxlOf iv s i)).hi := by
    unfold bxOf
    dsimp only
    rw [ite_eq_left hc']
    rfl
  have hbxge : (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (bxOf iv s i : ℝ) := by
    rw [hbx]
    exact (SI.mem_div (SI.mem_pt (umul β (scOf iv))) (SI.mem_pt (cxlOf iv s i))
      (Or.inl (show (0 : ℤ) < (SI.pt (cxlOf iv s i)).lo from hcxl))).2
  have hbxq : (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) ≤ (bxOf iv s i : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ0]; exact hbxge
  have hr0 : (0 : ℝ) ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) := div_nonneg hU0 hcxr.le
  refine ⟨?_, ?_⟩
  · have hu := lt_of_lt_of_le hcxr hcx
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
    calc lk * sR iv t = sR iv t * lk := by ring
      _ ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q := hleak
      _ = (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) * ((cxlOf iv s i : ℝ) / 2 ^ Q) := by
          field_simp
      _ ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) * ⟪phiS iv t, x⟫_ℝ :=
          mul_le_mul_of_nonneg_left hcx hr0
      _ ≤ (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiS iv t, x⟫_ℝ := mul_le_mul_of_nonneg_right hbxq hu.le
  · have := le_trans hr0 hbxq
    have h2 := mul_nonneg this hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2

theorem topPow_mem {J : ℝ} (hJ : 0 < J) : ∀ i : ℕ, (Top 4 J ^ i) (bvec 4 J) ∈ Hinv 4
  | 0 => by rw [pow_zero]; exact bvec_mem (by norm_num) hJ
  | i + 1 => by rw [pow_apply_succ]; exact Top_mem (by norm_num) hJ _ (topPow_mem hJ i)

theorem MIt_succ_smul {iv : IvData} (s : ItSt) (q0 : TM) {t : ℝ} (hJ : 0 < J0F iv + t) (i : ℕ) :
    MIt iv s q0 t (i + 1) • (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)) =
      (qFn s.2.1[i + 1]! t * sR iv t) • S0op 4 (J0F iv + t) (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) := by
  have hmem := topPow_mem hJ i
  have e1 : S0op 4 (J0F iv + t) (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) =
      MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)) := by
    show Top 4 (J0F iv + t) (PH 4 (MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))) = _
    rw [map_smul, PH_of_mem _ hmem, map_smul, pow_apply_succ]
  rw [e1, smul_smul]
  rfl

theorem MIt_pos {iv : IvData} {s : ItSt} {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    (hok : ∀ i < II + 1, StepOK iv s i) {t : ℝ} (ht : InI iv t) (hs0 : 0 < sR iv t) :
    ∀ i ≤ II + 1, 0 < MIt iv s q0 t i
  | 0, _ => mul_pos (qpoly_pos hq0 ht) (Real.exp_pos _)
  | i + 1, hi => by
    obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
    show 0 < qFn s.2.1[i + 1]! t * sR iv t * MIt iv s q0 t i
    rw [f2]
    exact mul_pos (mul_pos (qpoly_pos hq ht) hs0) (MIt_pos hq0 hok ht hs0 i (by omega))

theorem Qb_nonneg {iv : IvData} (hC : HypC iv) (htc : (tcC iv).ok = true) : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := Qb_holds iv (cfOf iv) (hyp4_of_hypC iv hC) htc (J0F iv + 0)
    (ivl_of_abs iv (by rw [abs_zero]; unfold G2Num.Link5c.hF; positivity))
  have h2 := mul_nonneg (le_trans (norm_nonneg _) h) hQ0.le
  rwa [div_mul_cancel₀ _ hQ0.ne'] at h2

/-- **the truncation bound** (S8): for i ≤ II + 1 the scaled true iterate M_i T^i b lies within (trel/2^Q) ⟨φS, x_i⟩ of the
embedded cut iterate x_i, with ⟨φS, x_i⟩ > 0 and M_i > 0 -/
theorem trel_bound (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (hu0b : 0 < u0bOf iv) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t)
    (h5c : sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q)
    (h5t : sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q)
    (h5l : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamS iv t)
    (hdk : ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q)
    (htr0 : 0 ≤ (thTrOf iv 0 : ℝ)) :
    ∃ q0, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0 ∧
      ∀ i ≤ II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 < MIt iv s q0 t i ∧
        ‖MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) - xIt iv s q0 t i‖ ≤
          (trelOf iv s : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := by
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  refine ⟨q0, hq0, ?_⟩
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hllo : (0 : ℤ) < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hlo0' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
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
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμ0
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  have hb : ∀ i < II + 2, ‖S0op 4 (J0F iv + t) (xIt iv s q0 t i) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i))‖ ≤
      (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 ≤ (bxOf iv s i : ℝ) := fun i hi =>
    trunc_hb h0 hC2 hF htc hgrid (hφi i (by omega)) (hcxl i hi) (hbeta i hi) ht hnear hs0
  have hE := trunc_E0 h0 hC2 hF htc (s := s) hq0 ht hnear hu0b
  have hrec := trunc_recN (S0op 4 (J0F iv + t)) (PL 4 iv.L) (phiS iv t) (lamT := ‖S0op 4 (J0F iv + t)‖)
    (lamS := lamS iv t) (ρ := (rhoOf iv : ℝ) / 2 ^ Q)
    (fun i => qFn s.2.1[i + 1]! t * sR iv t) (fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))
    (xIt iv s q0 t) (fun i => (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t) (II + 1) hμ0 (norm_nonneg _)
    (lamT_le_rho hJ hs0 h5c h5t h5l htl ht0) (fun y => ContinuousLinearMap.le_opNorm _ y)
    (fun i hi => by obtain ⟨qj, hq, -, f2, -⟩ := hok i hi; show 0 < qFn s.2.1[i + 1]! t * sR iv t; rw [f2]
                    exact mul_pos (qpoly_pos hq ht) hs0)
    (fun i _ => MIt_succ_smul s q0 hJ i)
    (fun i _ => embS_phiIt_succ hC s q0 i hJ)
    (fun i _ => phiS_comp iv hJ _ (PL_embS hst _))
    hE.1
    (fun i hi => (hb i (by omega)).1)
  intro i hi
  obtain ⟨hui, hDi⟩ := hrec i hi
  refine ⟨hui, MIt_pos hq0 hok ht hs0 i hi, ?_⟩
  -- the bound sequence against trel
  have hρ1 := rho_ge_one htl ht0
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by have := mul_nonneg hρ0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  have hQb := Qb_nonneg hC htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv ht)
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hE0' : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) :=
    div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le
  have hX0 : (fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 =
      MIt iv s q0 t 0 • bvec 4 (J0F iv + t) := by simp only [pow_zero]; rfl
  set E0 := ‖(fun i => MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) 0 - xIt iv s q0 t 0‖ /
    ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ with hE0def
  have hE0le : E0 ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by rw [hE0def, hX0]; exact hE.2
  have hE0nn : 0 ≤ E0 := div_nonneg (norm_nonneg _) hE.1.le
  set c : ℕ → ℝ := fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t with hc
  set ct : ℕ → ℝ := fun j => if j < II + 1 then c j else 0 with hct
  set c2 : ℕ → ℝ := fun j => if j < II + 2 then (bxOf iv s j : ℝ) / lloOf iv 0 else 0 with hc2
  have hcle : ∀ j < II + 2, (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t ≤ (bxOf iv s j : ℝ) / lloOf iv 0 := by
    intro j hj
    have hbx := (hb j hj).2
    calc (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t = (bxOf iv s j : ℝ) / 2 ^ Q / (sR iv t * lamS iv t) := by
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
  have h1 : truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t) i =
      truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 ct i :=
    truncE_congr i (fun j hj => by simp only [hct, hc, ite_eq_left (show j < II + 1 by omega)])
  have h2 := truncE_le hρ0 le_rfl hE0nn hE0le hctnn hctc2 i
  have h3 := truncE_mono hρ1 hE0' hc2nn (II + 2) (show i ≤ II + 2 by omega)
  have h4 : truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) c2 (II + 2) =
      truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
        (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 2) :=
    truncE_congr (II + 2) (fun j hj => by simp only [hc2, ite_eq_left hj])
  have h5 := trel_ge iv s hllo hu0b hr0 hQb hebs (fun j hj => (hb j hj).2)
  have htot : truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t) i ≤
      (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [h1]; exact le_trans h2 (le_trans h3 (le_of_eq h4 |>.trans h5))
  calc _ ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun j => (bxOf iv s j : ℝ) / 2 ^ Q / sR iv t / lamS iv t) i *
        ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := hDi
    _ ≤ (trelOf iv s : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := mul_le_mul_of_nonneg_right htot hui.le

end G2Num.Cert5c
