/- generated from G2SJ3.S8TrelS 938c7800 -/
/-
G2SJ3.S8TrelS (small-J S10 port, stage S8 part 6): the truncation bound of the small-J S8 in op mode. With the point
facts S8Pt at t (S5 in matrix form: s‖Q S0 P‖ ≤ cQs, s‖Q S0 Q‖ ≤ τ, llo_0 ≤ eigR(X~, 0), llo_3 ≤ eigR(X~, 3); S3: eigR(X~, 1) ≤
lhi_1; the S4 row epsV: s tailK ≤ epsVs; S6 in matrix form: the D4 sines of φS at l = 0), for i ≤ II + 1: ⟨φS, x_i⟩ > 0, M_i > 0,
‖M_i T^i b - x_i‖ ≤ (trel/2^Q) ⟨φS, x_i⟩ and ‖eT(φS, x_i)‖ ≤ rS^i eps0.
-/
import G2SJ.S8BoundS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

/-- the point facts of the op-mode S8 at t -/
def S8Pt (iv : IvData) (t : ℝ) : Prop :=
  sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
  (lloOf iv 0 : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) 0 ∧
  (lloOf iv 3 : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) 3 ∧
  eigR (Xtil iv .S t) 1 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q ∧
  sR iv t * tailK .S (J0S3 iv + t) iv.L ≤ (epsVsOf iv : ℝ) / 2 ^ Q ∧
  ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q ∧
  ‖phiS0 iv t - ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ • phi 3 (J0S3 iv + t) 1‖ ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q

theorem vhatL_unit {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) {t : ℝ}
    (ht : InI iv t) : ‖vhatL iv k t‖ = 1 := by
  have hst := s3_hst iv
  have hpos := frDen_pos hH hF hk ht
  unfold vhatL
  rw [norm_embSN3 hst, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, vhat, div_pow]
  rw [← Finset.sum_div, normR, Real.sq_sqrt hpos.le]
  have e : ∑ i, vFr iv k t i ^ 2 = dotR (vFr iv k t) (vFr iv k t) := by
    unfold dotR; exact Finset.sum_congr rfl fun i _ => sq (vFr iv k t i)
  rw [e, div_self hpos.ne', Real.sqrt_one]

theorem s3_nSt_pos {iv : IvData} {t : ℝ} (hl : 0 < eigR (Xtil iv .S t) 0) : 0 < nSt iv := by
  by_contra hc
  have e : eigR (Xtil iv .S t) 0 = 0 := by
    unfold eigR; rw [dif_neg (fun h => hc h.2)]
  rw [e] at hl; exact lt_irrefl 0 hl

/-- the contraction of the cut iterates towards φS: ⟨φS, x_i⟩ > 0 and ‖eT(φS, x_i)‖ ≤ rS^i eps0 -/
theorem s3_contract_it {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {s : ItSt} {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    (hx0 : s.1[0]! = vsmul (ctxOf iv) q0 (bvtOf iv)) (hok : ∀ i < iv.II + 1, StepOK iv s i)
    {data0 : Array CData} (hd : data0Of iv s = some data0) {t : ℝ} (ht : InI iv t) (hn : 0 < nSt iv)
    (hl : 0 < eigR (Xtil iv .S t) 0) (hs0 : 0 < sR iv t)
    (hnear : ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ∀ i ≤ iv.II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧
      ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ rS iv t ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q) := by
  have hJ := S0b.InI_pos3 iv hH ht
  have hφi := phiIt_encl hH hq0 hx0 hok
  have hr0 : 0 ≤ rS iv t := div_nonneg (s3_nu_nonneg iv hJ) hl.le
  intro i hi
  induction i with
  | zero =>
    obtain ⟨h1, h2⟩ := s3_eps0_class0 hH hF hd (hφi 0 (by omega)) ht (phiS iv t) hnear
    exact ⟨h1, by rw [pow_zero, one_mul]; exact h2⟩
  | succ i ih =>
    obtain ⟨hu, he⟩ := ih (by omega)
    obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
    have hm : 0 < qFn s.2.1[i + 1]! t * sR iv t := mul_pos (by rw [f2]; exact qpoly_pos hq ht) hs0
    have e1 : xIt iv s q0 t (i + 1) = (qFn s.2.1[i + 1]! t * sR iv t) •
        embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t)) :=
      embS_phiIt_succ iv s q0 i t
    rw [e1]
    obtain ⟨h1, h2⟩ := s3_contract_S hH hJ hn hl hs0 hm hu
    refine ⟨h1, le_trans h2 ?_⟩
    calc rS iv t * ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ rS iv t * (rS iv t ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q)) :=
          mul_le_mul_of_nonneg_left he hr0
      _ = rS iv t ^ (i + 1) * ((eps0Of data0 : ℝ) / 2 ^ Q) := by rw [pow_succ]; ring

/-- **the truncation bound** (small-J S8, op mode) -/
theorem trel_bound (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) (htc : truncOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    {s : ItSt} (hs : itOf iv = some s) {data0 : Array CData} (hd : data0Of iv s = some data0)
    (hu0b : 0 < u0bOf iv) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (hcR : 0 < cR iv)
    {t : ℝ} (ht : InI iv t) (hpt : S8Pt iv t) :
    ∃ q0, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0 ∧
      ∀ i ≤ iv.II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 < MIt iv s q0 t i ∧
        ‖MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) - xIt iv s q0 t i‖ ≤
          (trelOf iv s data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧
        ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ rS iv t ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q) := by
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  refine ⟨q0, hq0, ?_⟩
  obtain ⟨h5c, h5t, h5l, h5l3, hu1, htl5, hdk, htr⟩ := hpt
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
  intro i hi
  obtain ⟨hui, hDi⟩ := hrec i hi
  refine ⟨hui, MIt_pos hq0 hok ht hs0 i hi, ?_, (hcon i hi).2⟩
  -- the bound sequence against trel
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
  have h2 := truncE_le hρ0 le_rfl hE0nn hE0le (fun _ => hBl0) (fun _ => hBC) i
  have hC0 : 0 ≤ C := le_trans hBl0 hBC
  have h3 := truncE_mono hρ1 hE0' (fun _ => hC0) (iv.II + 2) (show i ≤ iv.II + 2 by omega)
  have h5 := trel_ge iv s data0 hllo hu0b hρ1 hQb hebs (add_nonneg he' hc') he0
  have htot : truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun _ => B / lamS iv t) i ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q :=
    le_trans h2 (le_trans h3 h5)
  calc _ ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q) E0 (fun _ => B / lamS iv t) i * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := hDi
    _ ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := mul_le_mul_of_nonneg_right htot hui.le

end G2Num.CertSJ3Y.S10
