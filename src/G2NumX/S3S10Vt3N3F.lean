/-
G2NumX.S3S10Vt3N3 (kernel-only; generated from G2NumX.S3S10Vt3M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt3M used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt3N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt3M.
-/
import G2NumX.S3S10Vt3M
import G2NumX.S3S10Vt2N3F
import G2NumX.S3S10Vt3N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem s3_vnN3F {iv : IvData} {s : ItSt} {data : Array CData} (h : vertNormOkF iv s data = true) :
    0 < (dAlOfF iv s data).lo ∧ 0 < amOfF iv s data ∧ 0 < aloOfF iv s data := by
  unfold vertNormOkF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩




/-- the iteration at t: the truncation bound and the contraction of the compression iterates towards φS -/
theorem s3_vsetupN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0) :
    (∀ i ≤ II + 1, 0 < ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧ 0 < MIt iv s q0 t i ∧
      ‖MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) - xItN3 iv s q0 t i‖ ≤
        (trelOfF iv s : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧
      ‖eT (phiSN3 iv t) (xItN3 iv s q0 t i)‖ ≤ (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q)) ∧
    0 ≤ dLam (compSN3 iv t) 1 / lamSN3 iv t ∧ dLam (compSN3 iv t) 1 / lamSN3 iv t ≤ 1 ∧
    ∀ k : ℕ, (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := by
  obtain ⟨h5c, h5t, h5l, hdk, htr, -, hl1, hl2, -, -, -⟩ := hpt
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, -, -, -, -, -⟩ := s3_tcoIR3F htco
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  obtain ⟨q0', hq0', hb⟩ := trel_boundN3F h0 hC2 hF htc hgrid hs hcxl hbeta hu0b htl ht0 ht h5c h5t h5l hdk htr0
  have e0 : q0 = q0' := by rw [hq0] at hq0'; exact Option.some.inj hq0'
  rw [← e0] at hb
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lam 3 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hsl0 : 0 < sR iv t * lamSN3 iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamSN3 iv t := pos_of_mul_pos_right hsl0 hsR0
  have hv1 := vhatL_unitN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hS1 : ‖phiS0N3 iv t‖ = 1 := dPhi0_unitN3 _ (compS_goodN3 iv hJ) hμS
  have hnear := phiS_nearN3 hv1 hS1 hdk htr0
  have hgS := compS_goodN3 iv hJ
  have hρ0 : 0 ≤ dLam (compSN3 iv t) 1 / lamSN3 iv t := div_nonneg (dLam_nonneg _ hgS 1) hμS.le
  have hρ1 : dLam (compSN3 iv t) 1 / lamSN3 iv t ≤ 1 := (div_le_one hμS).mpr (dLam_succ_le _ hgS 0)
  have hi1 : dLam (compSN3 iv t) 1 ≤ lam 3 (J0F iv + t) 2 :=
    dLam_compress_le (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (PL_idem hN iv.L) _ (S0op_good hN hJ) 1
  have hlhi : 0 ≤ lhiOf iv 1 :=
    s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 (le_trans (dLam_nonneg _ hgS 1) hi1)) hl2)
  have hρr : dLam (compSN3 iv t) 1 / lamSN3 iv t ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    calc dLam (compSN3 iv t) 1 / lamSN3 iv t = (sR iv t * dLam (compSN3 iv t) 1) / (sR iv t * lamSN3 iv t) :=
          (mul_div_mul_left _ _ hs0.ne').symm
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lamSN3 iv t) :=
          div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hi1 hsR0) hl2) hsl0.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi) hQ0.le) hlo0 h5l
      _ ≤ _ := s3_r21_ge hllo
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by
    have h := mul_nonneg (le_trans hρ0 hρr) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hrk : ∀ k : ℕ, (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hρ0 hρr k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hsg : sgnSN3 iv t * sgnSN3 iv t = 1 := by unfold sgnSN3; split_ifs <;> norm_num
  have hφS : phiSN3 iv t = sgnSN3 iv t • dPhi (compSN3 iv t) 0 := rfl
  have hcon : ∀ i ≤ II + 1, 0 < ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧
      ‖eT (phiSN3 iv t) (xItN3 iv s q0 t i)‖ ≤ (dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q) := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨h1, h2⟩ := s3_eps0_class0N3 h0 hC2 hF hd (hφi 0 (by omega)) ht (phiSN3 iv t) hnear
      exact ⟨h1, by rw [pow_zero, one_mul]; exact h2⟩
    | succ i ih =>
      obtain ⟨hu, he⟩ := ih (by omega)
      obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
      have hc : 0 < qFn s.2.1[i + 1]! t * sR iv t := mul_pos (by rw [f2]; exact qpoly_pos hq ht) hs0
      have e1 : xItN3 iv s q0 t (i + 1) = (qFn s.2.1[i + 1]! t * sR iv t) •
          PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i)) := embS_phiIt_succN3 hC s q0 i hJ
      have e2 : compSN3 iv t (xItN3 iv s q0 t i) = PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i)) := by
        show PL 3 iv.L (S0op 3 (J0F iv + t) (PL 3 iv.L (xItN3 iv s q0 t i))) = _
        rw [show PL 3 iv.L (xItN3 iv s q0 t i) = xItN3 iv s q0 t i from PL_embSN3 hst _]
      rw [hφS] at hu he ⊢
      rw [e1, ← e2]
      obtain ⟨h1, h2⟩ := s3_contractN3 hgS hμS hsg hc hu
      refine ⟨h1, le_trans h2 ?_⟩
      calc dLam (compSN3 iv t) 1 / dLam (compSN3 iv t) 0 * ‖eT (sgnSN3 iv t • dPhi (compSN3 iv t) 0) (xItN3 iv s q0 t i)‖ ≤
          dLam (compSN3 iv t) 1 / lamSN3 iv t * ((dLam (compSN3 iv t) 1 / lamSN3 iv t) ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q)) :=
          mul_le_mul_of_nonneg_left he hρ0
        _ = _ := by rw [pow_succ]; ring
  refine ⟨fun i hi => ?_, hρ0, hρ1, hrk⟩
  obtain ⟨hu, hM, hX⟩ := hb i hi
  exact ⟨hu, hM, hX, (hcon i hi).2⟩

end G2Num.Cert5c
