/-
G2NumX.S3S10IterN3 (kernel-only; generated from G2NumX.S3S10IterM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10IterM used by S10. Hand blocks
scripts/n3s10hand/S3S10IterN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10IterM.
-/
import G2NumX.S3S10IterM
import G2NumX.S3S10SignN3
import G2NumX.S3S10IterN3
import G2NumX.S3S8BoundN3F

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace


/-- **IterFacts3F** (stages 8 and 10) for an interval passing the verdict's stage-10 checks, from the S0 chain, the
pointwise S5 facts at k = 0, 1 (the Schur leaks cQs, τ, the compression's λ ≥ llo_0, λ_1 ≥ llo_0, λ_2 ≤ lhi_1), the S6
facts at l = 0 (D4's two sines, the cos-sine bound of v̂_0 at σφ_1) and the conditions of the leak bound (D6) -/
theorem s3_iterFactsN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    (hpt : ∀ t, InI iv t →
      sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamSN3 iv t ∧
      ‖vhatL3 iv 0 t - ⟪phiS0N3 iv t, vhatL3 iv 0 t⟫_ℝ • phiS0N3 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q ∧
      ‖phiS0N3 iv t - ⟪phi 3 (J0F iv + t) 1, phiS0N3 iv t⟫_ℝ • phi 3 (J0F iv + t) 1‖ ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q ∧
      ‖vhatL3 iv 0 t - sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ∧
      (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0F iv + t) 1 ∧
      sR iv t * lam 3 (J0F iv + t) 2 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q) :
    IterFacts3F iv s data0 := by
  intro t ht i
  obtain ⟨h5c, h5t, h5l, hdk, htr, hS6, hl1, hl2⟩ := hpt t ht
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, hkt, hk0, hve, hdene, -⟩ := s3_tcoIR3F htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  -- the angle data
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by unfold thetaOf; push_cast; linarith
  -- the truncation bound
  obtain ⟨q0, hq0, hb⟩ := trel_boundN3F h0 hC2 hF htc hgrid hs hcxl hbeta hu0b htl ht0 ht h5c h5t h5l hdk htr0
  obtain ⟨q0', hq0', -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  rw [hq0] at hq0'
  obtain rfl : q0 = q0' := Option.some.inj hq0'
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  -- the radii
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
  have hth : (0 : ℝ) ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q := div_nonneg htr0 hQ0.le
  have hdy0 := s3_dy_nonnegIR3F htrel hkt hk0
  -- λ_1, λ_2, r21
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
  have hla2 : 0 ≤ lam 3 (J0F iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 3 (J0F iv + t) 2 ≤ lam 3 (J0F iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21 : 0 ≤ r21Of iv := s3_r21_nonneg hllo hlhi
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast hr21
  have hr_le : lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    have e : lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 =
        (sR iv t * lam 3 (J0F iv + t) 2) / (sR iv t * lam 3 (J0F iv + t) 1) := (mul_div_mul_left _ _ hs0.ne').symm
    rw [e]
    calc (sR iv t * lam 3 (J0F iv + t) 2) / (sR iv t * lam 3 (J0F iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 3 (J0F iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hr0 : 0 ≤ lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hrr : ∀ k : ℕ, (lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hr0 hr_le k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hRr : (0 : ℝ) ≤ ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
    push_cast; rw [add_div]
    exact add_nonneg (le_trans (pow_nonneg hr0 _) (hrr _)) (le_trans (pow_nonneg hr0 _) (hrr _))
  -- ve, dene, ed
  have hef : eps0fOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOfF iv s data := rfl
  have hef' : eps0fOfF iv s data0 = eps0Of data0 + dyOfF iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hde : deneOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOfF iv s data * veOfF iv s data).lo := rfl
  have hde' : deneOfF iv s data0 = (veOfF iv s data0 * veOfF iv s data0).lo := congrFun (congrFun (congrFun hde iv) s) data0
  have hvf : veOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data) := rfl
  have hvf' : veOfF iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOfF iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hE0 : (0 : ℝ) ≤ (eps0fOfF iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOfF iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOfF iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  have hdene' : 0 < deneOfF iv s data0 := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  rw [hde'] at hdene
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hEd := s3_ed_geIR3F (iv := iv) (s := s) (data := data0) hdene'
  have hEf : (eps0fOfF iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyOfF iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  rw [hEf] at hEd
  obtain ⟨hTD, -, hdeep, hEd0⟩ := s3_arith hTr0 hKT hK1 hth hEp hYv hD hRr (by linarith) hDe1 hEd
  -- the vectors at t
  have hv1 := vhatL_unitN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hsl0 : 0 < sR iv t * lamSN3 iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamSN3 iv t := pos_of_mul_pos_right hsl0 hsR0
  have hS1 : ‖phiS0N3 iv t‖ = 1 := dPhi0_unitN3 _ (compS_goodN3 iv hJ) hμS
  have hnear := phiS_nearN3 hv1 hS1 hdk htr0
  have hφS1 : ‖phiSN3 iv t‖ = 1 := phiS_unitN3 iv hJ hμS
  have hσ : sigF3 iv 0 t * sigF3 iv 0 t = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hσa : |sigF3 iv 0 t| = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 3 (J0F iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hφT1 : ‖sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  have hS6' : ‖vhatL3 iv 0 t - sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := hS6
  have horient : 0 ≤ ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, phiSN3 iv t⟫_ℝ :=
    s3_orient hφT1 hφS1 hθh (div_nonneg hth0 hQ0.le) hS6' hnear
  have hsg : sgnSN3 iv t * sgnSN3 iv t = 1 := by unfold sgnSN3; split_ifs <;> norm_num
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
  -- step 0: the class (0,0) at φS and φT, κ0 and the normalized deviation
  have hx0e : xItN3 iv s q0 t 0 = embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 0) t) := rfl
  obtain ⟨-, heS⟩ := s3_eps0_class0N3 h0 hC2 hF hd (hφi 0 (by omega)) ht (phiSN3 iv t) hnear
  obtain ⟨-, heT⟩ := s3_eps0_class0N3 h0 hC2 hF hd (hφi 0 (by omega)) ht _ hS6'
  rw [← hx0e] at heS heT
  obtain ⟨hu0, hM0, hX0⟩ := hb 0 (by omega)
  have hT0 : (Top 3 (J0F iv + t) ^ 0) (bvec 3 (J0F iv + t)) = bvec 3 (J0F iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hX0
  obtain ⟨hk1, hk2⟩ := s3_kappa hφT1 hφS1 horient hsθ hu0 heS
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ ≤
      ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ :=
    le_trans (mul_le_mul_of_nonneg_right hK1 hu0.le) hk1
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYx : ‖xItN3 iv s q0 t 0‖ ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ := by
    have hpT : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hu0) hKu
    calc ‖xItN3 iv s q0 t 0‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ := hk2
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t 0⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hpT.le
  obtain ⟨hpos, hdev⟩ := s3_norm_dev hφT1 hu0 hTr0 (by linarith) hKu hX0 hYx
  have heX0 : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (MIt iv s q0 t 0 • bvec 3 (J0F iv + t))‖ ≤
      (eps0Of data0 : ℝ) / 2 ^ Q + (dyOfF iv s data0 : ℝ) / 2 ^ Q := by
    have h1 := norm_sub_norm_le (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (MIt iv s q0 t 0 • bvec 3 (J0F iv + t)))
      (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t 0))
    linarith [le_trans hdev hD]
  have hβpos : 0 < ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, bvec 3 (J0F iv + t)⟫_ℝ := by
    have h1 : 0 < ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ :=
      mul_pos (by linarith) hu0
    have h2 := lt_of_lt_of_le h1 hpos
    rw [real_inner_smul_right] at h2
    exact pos_of_mul_pos_right h2 hM0.le
  -- the two cases
  by_cases hi : i ≤ II + 1
  · have hmin : min i (II + 1) = i := min_eq_left hi
    obtain ⟨hui, hMi, hXi⟩ := hb i hi
    refine ⟨MIt iv s q0 t i, phiItN3 iv s q0 i, hMi, by rw [hmin]; exact hφi i hi, ?_⟩
    have hnx : ‖xItN3 iv s q0 t i‖ = ‖vecAt (nSt iv) (phiItN3 iv s q0 i) t‖ := norm_embSN3 hst _
    have hux : ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ≤ ‖xItN3 iv s q0 t i‖ := by
      have := real_inner_le_norm (phiSN3 iv t) (xItN3 iv s q0 t i); rwa [hφS1, one_mul] at this
    have hrad : (trelOfF iv s : ℝ) / 2 ^ Q ≤
        ((dyOfF iv s data0 + (if II + 1 ≤ i then edOfF iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q := by
      split_ifs
      · push_cast; rw [add_div]
        have : (0 : ℝ) ≤ (edOfF iv s data0 : ℝ) / 2 ^ Q := hEd0
        linarith
      · push_cast; rw [add_zero]; exact hTD
    calc ‖MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) -
          embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 i) t)‖ ≤ (trelOfF iv s : ℝ) / 2 ^ Q *
          ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := hXi
      _ ≤ (trelOfF iv s : ℝ) / 2 ^ Q * ‖xItN3 iv s q0 t i‖ := mul_le_mul_of_nonneg_left hux hTr0
      _ ≤ ((dyOfF iv s data0 + (if II + 1 ≤ i then edOfF iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q * ‖xItN3 iv s q0 t i‖ :=
          mul_le_mul_of_nonneg_right hrad (norm_nonneg _)
      _ = _ := by rw [hnx]
  · replace hi : II + 1 < i := by omega
    have hmin : min i (II + 1) = II + 1 := min_eq_right hi.le
    obtain ⟨hun, hMn, hXn⟩ := hb (II + 1) le_rfl
    have hux : ⟪phiSN3 iv t, xItN3 iv s q0 t (II + 1)⟫_ℝ ≤ ‖xItN3 iv s q0 t (II + 1)‖ := by
      have := real_inner_le_norm (phiSN3 iv t) (xItN3 iv s q0 t (II + 1)); rwa [hφS1, one_mul] at this
    have hXn' : ‖MIt iv s q0 t (II + 1) • (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t)) -
        xItN3 iv s q0 t (II + 1)‖ ≤ (trelOfF iv s : ℝ) / 2 ^ Q * ‖xItN3 iv s q0 t (II + 1)‖ :=
      le_trans hXn (mul_le_mul_of_nonneg_left hux hTr0)
    have hR : (lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1) ^ i +
        (lam 3 (J0F iv + t) 2 / lam 3 (J0F iv + t) 1) ^ (II + 1) ≤
          ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
      have h3 := pow_le_pow_of_le_one hr0 hr1 (show II + 2 ≤ i by omega)
      push_cast; rw [add_div]
      linarith [hrr (II + 1), hrr (II + 2)]
    obtain ⟨μ, hμ, hbd⟩ := s3_deepN3 hJ hσ hMn hM0 hXn' hβpos heX0 hR
    refine ⟨μ, phiItN3 iv s q0 (II + 1), hμ, by rw [hmin]; exact hφi (II + 1) le_rfl, ?_⟩
    have hnx : ‖xItN3 iv s q0 t (II + 1)‖ = ‖vecAt (nSt iv) (phiItN3 iv s q0 (II + 1)) t‖ := norm_embSN3 hst _
    calc ‖μ • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)) -
          embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 (II + 1)) t)‖ ≤
          ((1 + (trelOfF iv s : ℝ) / 2 ^ Q) * (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) *
            ((eps0Of data0 : ℝ) / 2 ^ Q + (dyOfF iv s data0 : ℝ) / 2 ^ Q) + (trelOfF iv s : ℝ) / 2 ^ Q) *
            ‖xItN3 iv s q0 t (II + 1)‖ := hbd
      _ ≤ ((dyOfF iv s data0 : ℝ) / 2 ^ Q + (edOfF iv s data0 : ℝ) / 2 ^ Q) * ‖xItN3 iv s q0 t (II + 1)‖ :=
          mul_le_mul_of_nonneg_right hdeep (norm_nonneg _)
      _ = _ := by rw [ite_eq_left (show II + 1 ≤ i by omega), hnx]; push_cast; rw [add_div]

end G2Num.Cert5c
