/-
G2S4a.S10HzA (post-freeze; S10 handover from the authors, part 2, setup): the facts at every position
p ≤ II + 1 that the horizontal classes use: ⟨φS, x_p⟩ > 0, M_p > 0, ‖M_p T^p b - x_p‖ ≤ trel ⟨φS, x_p⟩ (S8), and against
ψ = σ_0 φ_1: κ0 ⟨φS, x_p⟩ ≤ ⟨ψ, x_p⟩ and ‖x_p‖ ≤ yv0 ⟨ψ, x_p⟩, with κ0 - trel > 1/2. The body of s4h_setup before the
per-position step is lines 138-217 of s3_epsPos (G2Num/S3S10As1 746a827c, the pin PIN_s3_S10As1_v1), extracted
unchanged by.
-/
import G2NumX.S3S10As1M

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- ★ the facts at every position p ≤ II + 1 used by the horizontal classes -/
theorem s4h_setup (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) :
    ‖sigF iv 0 t • phi 4 (J0F iv + t) 1‖ = 1 ∧
    1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q ∧ 0 ≤ (trelOf iv s : ℝ) / 2 ^ Q ∧
    ∀ p ≤ II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ ∧ 0 < MIt iv s q0 t p ∧
      ‖MIt iv s q0 t p • (Top 4 (J0F iv + t) ^ p) (bvec 4 (J0F iv + t)) - xIt iv s q0 t p‖ ≤
        (trelOf iv s : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ ∧
      (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t p⟫_ℝ ≤
        ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t p⟫_ℝ ∧
      ‖xIt iv s q0 t p‖ ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t p⟫_ℝ := by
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
  refine ⟨hψ1, hKT, hTr0, fun p hp => ?_⟩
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
  exact ⟨hux, hMx, hXx, hKu, hYx⟩

end G2Num.Cert5c

#check @G2Num.Cert5c.s4h_setup
