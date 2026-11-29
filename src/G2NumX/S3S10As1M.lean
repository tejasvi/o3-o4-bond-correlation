/-
G2Num.S3S10As1 (S10b assembly part 1; core 5c, model 4): the stage facts at t from the named stage statements (s3Pt
from stmt_S5_schur5, stmt_S6_angles5, stmt_S5_vertLeak), the parts of XOK and of the verdict the classes use, cxl > 0 from
scaleOk (a BIG bx_j gives trel ≥ 1 against 2 (κ0 - trel) > 1 and κ0 ≤ 1), and the eps bound of every class:
‖ε_L‖ = ‖eT(φ_1, T^k b)‖ ≤ min(neps, geo p) + dy (geo(II + 1) + dy at the last position), from the model's decay and the
normalized deviation dy at every position.
-/
import G2NumX.S3S10Dp2M
import G2NumX.CertStmts16

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- the parts of XOK the classes use: llo0 ≤ BIG, the unsigned grid, beta < BIG at the iterates -/
theorem s3_xok {iv : IvData} (hX : XOK iv) {s : ItSt} (hs : itOf iv = some s) :
    lloOf iv 0 ≤ SI.BIG ∧ iv.grid.signed = false ∧
      ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG := by
  unfold XOK extraOkOf scaleOkOf at hX
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hX
  obtain ⟨-, hsc, hbt, -, hg, -⟩ := hX
  refine ⟨hsc, by simpa using hg, fun j hj => ?_⟩
  unfold betaItOkOf at hbt
  rw [hs] at hbt
  exact of_decide_eq_true (List.all_eq_true.mp hbt j (List.mem_range'_1.mpr ⟨Nat.zero_le j, by omega⟩))

/-- the verdict's angle, vertical-normalization, deep-sign and order checks -/
theorem s3_verdict_more {iv : IvData} (hv : verdictOf iv = true) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) {etav av amv : Int}
    (hdf : deepFoldOf iv s data0 = some (etav, av, amv)) :
    angleOk iv = true ∧ vertNormOk iv s data0 = true ∧ 0 < av ∧ 0 < amv ∧ orderOkOf iv = true := by
  unfold verdictOf at hv
  simp only [hs, hd, hdf, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hv
  obtain ⟨-, -, -, -, -, -, hA, -, hvn, hav, hamv, hr⟩ := hv
  refine ⟨hA, hvn, hav, hamv, ?_⟩
  revert hr
  generalize pairLoopOf iv s (dataFOf iv s data0 etav av amv) = pl
  obtain ⟨wF0, wpp, wsame, m0, need⟩ := pl
  intro hr
  cases hc : c6Of iv s data0 (dataFOf iv s data0 etav av amv) etav av amv need with
  | none => simp [hc] at hr
  | some c6ok =>
    simp only [hc, Bool.and_eq_true, and_assoc] at hr
    exact hr.1

/-- **the stage facts at t** (s3Pt) from the named stage statements S5 (schur5), S6 (angles5) and D8 (vertLeak) -/
theorem s3_pt_of (h5 : stmt_S5_schur5) (h6 : stmt_S6_angles5) (hvL : stmt_S5_vertLeak) {iv : IvData} (hC2 : HypC2 iv)
    (hX : XOK iv) (hF : frameOk iv = true) (hG : gapsOk iv = true) (hT : truncOk iv = true) (hS1 : schurOk1 iv = true)
    (hS2 : schurOk2 iv = true) (hA : angleOk iv = true) (hO : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    s3Pt iv t := by
  obtain ⟨hlam, -, hpt⟩ := h5 iv hC2 hX hF hG hT hS1 hS2 hO
  obtain ⟨hc, hτ, hll⟩ := hpt t ht
  obtain ⟨-, hS6, -, -, hDK⟩ := h6 iv hC2 hX hF hG hT hS1 hS2 hA hO t ht
  obtain ⟨hdk, htr⟩ := hDK 0 (by norm_num)
  obtain ⟨hX1, hY1⟩ := hvL iv hC2 hX hF hG hT hS1 hS2 hO t ht
  have h0 := hlam 0 (by norm_num) t ht
  have h1 := hlam 1 (by norm_num) t ht
  exact ⟨hc, hτ, hll 0 (by norm_num), hdk, htr, hS6 0 (by norm_num), s3_lower_le_at h0 ht, s3_le_upper_at h1 ht,
    s3_le_upper_at h0 ht, hX1, hY1⟩

/-- **cxl > 0** at every iterate j < II + 2, from llo0 ≤ BIG (XOK) and the truncation check -/
theorem s3_cxl_pos {iv : IvData} (hC2 : HypC2 iv) (htc : (tcC iv).ok = true) {s : ItSt} {data0 : Array CData}
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    (hsc : lloOf iv 0 ≤ SI.BIG) (htr : 0 ≤ (thTrOf iv 0 : ℝ)) : ∀ j < II + 2, 0 < cxlOf iv s j := by
  intro j hj
  by_contra hneg
  obtain ⟨hu0b, hkt, -, -, -, -⟩ := s3_tco htco
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hbig : bxOf iv s j = SI.BIG := by
    have h' : ¬ (cxlOf iv s j > 0) := hneg
    unfold cxlOf at h'
    unfold bxOf
    simp only [h', ↓reduceIte]
  have hρ1 := rho_ge_one htl ht0
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hr : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have := mul_le_mul_of_nonneg_right hρ0 hQ0.le; rwa [zero_mul, div_mul_cancel₀ _ hQ0.ne'] at this
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (by positivity) (ekb_le_ebs iv (s3_inI_zero iv))
  have hbx : ∀ j < II + 2, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j _ => by exact_mod_cast s3_bx_nonneg hC2 s j
  have hge := trel_ge iv s hllo hu0b hr (Qb_nonneg hC2.1 htc) hebs hbx
  rw [truncE_closed] at hge
  have hterm : 1 ≤ ((rhoOf iv : ℝ) / 2 ^ Q) ^ (II + 2 - 1 - j) * ((bxOf iv s j : ℝ) / lloOf iv 0) := by
    rw [hbig]
    have h1 : 1 ≤ ((rhoOf iv : ℝ) / 2 ^ Q) ^ (II + 2 - 1 - j) := one_le_pow₀ hρ1
    have h2 : 1 ≤ (SI.BIG : ℝ) / lloOf iv 0 := by rw [le_div_iff₀ hl, one_mul]; exact_mod_cast hsc
    nlinarith
  have hsum := Finset.single_le_sum (f := fun j' => ((rhoOf iv : ℝ) / 2 ^ Q) ^ (II + 2 - 1 - j') *
      ((bxOf iv s j' : ℝ) / lloOf iv 0)) (s := Finset.range (II + 2))
    (fun j' hj' => mul_nonneg (pow_nonneg hρ0 _) (div_nonneg (hbx j' (Finset.mem_range.mp hj')) hl.le))
    (Finset.mem_range.mpr hj)
  have hE0 : 0 ≤ ((rhoOf iv : ℝ) / 2 ^ Q) ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) :=
    mul_nonneg (pow_nonneg hρ0 _) (div_nonneg (mul_nonneg (Qb_nonneg hC2.1 htc) hebs)
      (mul_nonneg hQ0.le (by exact_mod_cast hu0b.le)))
  have hk := s3_kap0_le iv data0
  have heps : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hk1 : (kap0Of iv data0 : ℝ) / 2 ^ Q ≤ 1 := by nlinarith [div_nonneg htr hQ0.le]
  have htr1 : 1 ≤ (trelOf iv s : ℝ) / 2 ^ Q := by linarith
  have h3 : ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s) : ℤ) : ℝ) := by exact_mod_cast hkt
  rw [SQ_cast] at h3; push_cast at h3
  rw [div_le_iff₀ hQ0] at hk1
  rw [le_div_iff₀ hQ0] at htr1
  linarith

/-- eT is unchanged by a sign of φ -/
theorem s3_eT_sig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ * σ = 1) (φ x : E) :
    ‖eT (σ • φ) x‖ = ‖eT φ x‖ := by
  have h : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h with rfl | rfl
  · rw [one_smul]
  · have e : eT ((-1 : ℝ) • φ) x = -eT φ x := by
      unfold eT; rw [neg_one_smul, inner_neg_left, inv_neg, neg_smul_neg, neg_smul]
    rw [e, norm_neg]

/-- **the normalized deviation at every position** (ψ = σ_0 φ_1): ⟨ψ, b⟩ > 0, ‖eT(ψ, b)‖ ≤ eps0 + dy, and for every
p ≤ II + 1, ‖eT(ψ, T^p b) - eT(ψ, x_p)‖ ≤ dy -/
theorem s3_epsPos (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) :
    (∀ k, ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ k) (bvec 4 (J0F iv + t)))‖ ≤
      (geoOf iv s data0 (min k (II + 1)) : ℝ) / 2 ^ Q) ∧
    ∀ p ≤ II + 1, ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ p) (bvec 4 (J0F iv + t))) -
      eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t p)‖ ≤ (dyOf iv s data0 : ℝ) / 2 ^ Q := by
  have hpt0 := hpt
  obtain ⟨-, -, h5l, hdk, htr, hS6, hl1, hl2, -, -, -⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tco htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, -⟩ := s3_vsetup h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by unfold thetaOf; push_cast; linarith
  have hθ' : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := div_nonneg hth0 hQ0.le
  have htrel := s3_trel_nonneg hC2 htc s htl ht0 hu0b
  have hTr0 : (0 : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOf iv s < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hla1 : 0 < lam 4 (J0F iv + t) 1 := lam1_pos hN hJ
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hsl0 : 0 < sR iv t * lamS iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamS iv t := pos_of_mul_pos_right hsl0 hsR0
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμS
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφS1 : ‖phiS iv t‖ = 1 := phiS_unit iv hJ hμS
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 4 (J0F iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hψ1 : ‖sigF iv 0 t • phi 4 (J0F iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  -- θ_0 < 1/2 (ve, dene)
  have hef : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOf iv s data := rfl
  have hef' : eps0fOf iv s data0 = eps0Of data0 + dyOf iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hvf : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl
  have hvf' : veOf iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hde : deneOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOf iv s data * veOf iv s data).lo := rfl
  have hde' : deneOf iv s data0 = (veOf iv s data0 * veOf iv s data0).lo := congrFun (congrFun (congrFun hde iv) s) data0
  have hE0 : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOf iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  rw [hde'] at hdene
  have hdene' : 0 < (veOf iv s data0 * veOf iv s data0).lo := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  obtain ⟨hθh, -, hDe1⟩ := s3_theta_gen hm hve hdene hth0 hE0
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  -- the orientation of φS and its sine against ψ
  have horient : 0 ≤ ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ := s3_orient hψ1 hφS1 hθh hθ' hS6 hnear
  have hsga : |sgnS iv t| = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsθ : ‖phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF iv 0 t * (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * sigF iv 0 t =
        sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ := by
      linear_combination (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * hσ
    have e : phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1) =
        sgnS iv t • (phiS0 iv t - ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ • phi 4 (J0F iv + t) 1) := by
      show sgnS iv t • phiS0 iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, sgnS iv t • phiS0 iv t⟫_ℝ •
        (sigF iv 0 t • phi 4 (J0F iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- every position p ≤ II + 1
  have hpos : ∀ p ≤ II + 1, 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1,
      MIt iv s q0 t p • (Top 4 (J0F iv + t) ^ p) (bvec 4 (J0F iv + t))⟫_ℝ ∧ 0 < MIt iv s q0 t p ∧
      ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ p) (bvec 4 (J0F iv + t))) -
        eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t p)‖ ≤ (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    intro p hp
    obtain ⟨hux, hMx, hXx, hex⟩ := hit p hp
    have hexE : ‖eT (phiS iv t) (xIt iv s q0 t p)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
      le_trans hex (mul_le_of_le_one_left (div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le)
        (pow_le_one₀ hρ0 hρ1))
    obtain ⟨hk1, hk2⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
    have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ ≤
        ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t p⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
    have hψx : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t p⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
    have hYx : ‖xIt iv s q0 t p‖ ≤
        (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t p⟫_ℝ := by
      calc ‖xIt iv s q0 t p‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ := hk2
        _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
              ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
        _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
              ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t p⟫_ℝ :=
            mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx.le
    obtain ⟨hps, hdev⟩ := s3_norm_dev hψ1 hux hTr0 (by linarith) hKu hXx hYx
    refine ⟨lt_of_lt_of_le (mul_pos (by linarith) hux) hps, hMx, ?_⟩
    rw [← s3_eT_smul _ _ hMx.ne']
    exact le_trans hdev hD
  obtain ⟨hp0, hM0, hd0⟩ := hpos 0 (Nat.zero_le _)
  have hT0 : (Top 4 (J0F iv + t) ^ 0) (bvec 4 (J0F iv + t)) = bvec 4 (J0F iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hp0 hd0
  obtain ⟨-, heT0⟩ := s3_eps0_class0 h0 hC2 hF hd (hφi 0 (by omega)) ht _ hS6
  refine ⟨fun k => ?_, fun p hp => (hpos p hp).2.2⟩
  have hβ : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, bvec 4 (J0F iv + t)⟫_ℝ := by
    rw [real_inner_smul_right] at hp0
    exact pos_of_mul_pos_right hp0 hM0.le
  have heb : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (bvec 4 (J0F iv + t))‖ ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := by
    have heT0' : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := heT0
    have h1 := norm_sub_norm_le (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (bvec 4 (J0F iv + t)))
      (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t 0))
    rw [hEf]; linarith
  -- the model's decay at rate λ_2/λ_1 ≤ r21 and the geo bound
  have hsl : 0 < sR iv t * lam 4 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := pos_of_mul_pos_left hsl hla1.le
  have hla2 : 0 ≤ lam 4 (J0F iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 4 (J0F iv + t) 2 ≤ lam 4 (J0F iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi1 : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast s3_r21_nonneg hllo hlhi1
  have hr0 : 0 ≤ lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hr_le : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    rw [← mul_div_mul_left _ _ hs0.ne']
    calc (sR iv t * lam 4 (J0F iv + t) 2) / (sR iv t * lam 4 (J0F iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 4 (J0F iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi1) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hm := (s3_model_eT hJ hσ hβ k).2
  have hk1 : (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ k ≤ (r21POf iv (min k (II + 1)) : ℝ) / 2 ^ Q := by
    have h1 := pow_le_pow_left₀ hr0 hr_le (min k (II + 1))
    have h2 := s3_r21P_ge iv hr21' (min k (II + 1))
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right (le_trans (pow_le_pow_of_le_one hr0 hr1 (min_le_left k (II + 1))) h1)
      hQ0.le) h2
  have hR : (0 : ℝ) ≤ (r21POf iv (min k (II + 1)) : ℝ) / 2 ^ Q := le_trans (pow_nonneg hr0 k) hk1
  have hE' : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
  rw [← hde'] at hdene' hDe1
  have hdene0 : (0 : ℝ) < (deneOf iv s data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdene') hQ0
  have hg := s3_geo_ge hdene' (min k (II + 1))
  have h4 := s3_geo4 hE' hR hdene0 hDe1
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  calc _ ≤ (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ k *
        ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (bvec 4 (J0F iv + t))‖ := hm
    _ ≤ (r21POf iv (min k (II + 1)) : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) :=
        mul_le_mul hk1 heb (norm_nonneg _) hR
    _ ≤ _ := by linarith [mul_nonneg hR hE', div_nonneg hthtr hQ0.le]

end G2Num.Cert5c
