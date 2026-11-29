/- generated from G2SJ3.Vt3S c3f492c9 -/
/- generated from S3S10Vt3.lean 748b7400; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10Vt3 (S10b, the vertical classes, part 3; core 5c, model 3): the fuzz of a vertical class below iv.II + 1.
Class (typ 3 or 4, position i + 1 ≤ iv.II + 1): L1 = x_{i+1} = q s P S0 x_i, LE = q s P T_k x_i (k = X, Y). With ψ = σ_0 φ_1,
y' = x_i/⟨ψ, x_i⟩ and Y' the same normalization of M_i T^i b, the cut pair is ⟨ψ, x_i⟩ q times (a, b) = (s P S0 y', s P T_k y')
and the model pair is a positive multiple of (A, B) = (s T Y', s T_k Y'); uT is invariant under joint scaling. The five-term
bound (S3S10Vt1.s3_five) with u ≥ alo (from the cut ratio at v̂_0, afr, and ‖x_i‖ ≤ yvf ⟨v̂_0, x_i⟩ by the contraction of the
compression iterates), ⟨ψ, A⟩ = s λ_1 ≥ alo - d1 = am, ‖A - a‖ ≤ d1, ‖B - b‖ ≤ dE (the vertical leak, CertStmts14), ‖a‖, ‖b‖ ≤
lhi0 yv0 and |⟨ψ, b⟩| ≤ Tqa yv0 gives nfzv; s3_dvv gives the deviation pair dvv (UNIF 9.15-9.17).
-/
import G2NumX.Vt2S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- the pointwise facts at t used by the vertical classes: the eight of s3_iterFacts, λ_1's upper end (S5) and the vertical
leak (CertStmts14) -/
def s3Pt (iv : IvData) (t : ℝ) : Prop :=
  S8Pt iv t ∧
  ‖vhatL iv 0 t - sigF iv 0 t • phi 3 (J0S3 iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ∧
  (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lam 3 (J0S3 iv + t) 1 ∧
  sR iv t * lam 3 (J0S3 iv + t) 2 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q ∧
  sR iv t * lam 3 (J0S3 iv + t) 1 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 3 iv.L ∘L (TX 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 3 iv.L ∘L (TY 3 (J0S3 iv + t) ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * tailK .TX (J0S3 iv + t) iv.L ≤ (dTXsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * tailK .TY (J0S3 iv + t) iv.L ≤ (dTXsOf iv : ℝ) / 2 ^ Q

theorem s3_vn {iv : IvData} {s : ItSt} {data : Array CData} (h : vertNormOk iv s data = true) :
    0 < (dAlOf iv s data).lo ∧ 0 < amOf iv s data ∧ 0 < (s10Of iv s data).alo := by
  unfold vertNormOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem s3_uT_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ a b : E) {c : ℝ} (hc : c ≠ 0) :
    uT φ (c • a) (c • b) = uT φ a b := by
  rw [s3_uT_eq, s3_uT_eq, real_inner_smul_right, real_inner_smul_right, smul_smul, smul_smul]
  by_cases ha : ⟪φ, a⟫_ℝ = 0
  · rw [ha]; simp
  · congr 1
    · congr 1; field_simp
    · congr 1; field_simp

theorem s3_PL_norm_le (L : ℕ) (z : Lp ℝ 2 (mu3 3)) : ‖PL 3 L z‖ ≤ ‖z‖ := by
  have h1 : ‖PL 3 L z‖ ^ 2 ≤ ‖z‖ * ‖PL 3 L z‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_map_sa _ (PL_isSelfAdjoint L), PL_PL]
    exact real_inner_le_norm _ _
  by_cases h0 : ‖PL 3 L z‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖PL 3 L z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem s3_vecAt_smul (n : ℕ) (c : ℝ → ℝ) (f : ℝ → ℕ → ℝ) (t : ℝ) :
    vecAt n (fun t j => c t * f t j) t = c t • vecAt n f t := by
  ext j; simp [vecAt]

/-- the core's ratio nst[i+1] at t is at most ⟨v̂_0, y⟩ / ⟨v̂_0, x⟩ (y the cut X~_S x) -/
theorem s3_nst_le {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {s : ItSt} {i : ℕ}
    (h2 : StepOK2 iv s i) {φ : ℝ → ℕ → ℝ} (hφ : VTEncl ((s0Of iv).hq) s.1[i]! (nSt iv) φ) {t : ℝ} (ht : InI iv t) :
    (TM.lower (ctxOf iv) s.2.2.1[i + 1]! : ℝ) ≤ ⟪vhatL iv 0 t, embS3 (stE iv) (vecAt (nSt iv) (fun t j =>
        if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * φ t k.val else 0) t)⟫_ℝ /
      ⟪vhatL iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ * 2 ^ Q := by
  obtain ⟨hnz, hnst⟩ := h2
  have hres := T3.S0_vtmv_full iv hH kinds4 s.1[i]! φ hφ 0 (by decide)
  have hres' : VTEncl ((s0Of iv).hq) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!) (nSt iv)
      (fun t j => if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * φ t k.val else 0) := hres
  have hphi := phi0_encl hH hF
  have hden := encl_vdot hphi hφ
  have hpd := encl_vdot hphi hres'
  have hinv := TM.encl_inv (hQ_nonneg iv) hden (rangeNZ_spec hnz)
  have hm := TM.lower_le (TM.encl_mul hpd hinv) ht
  rw [hnst]
  refine le_trans hm (le_of_eq ?_)
  beta_reduce
  congr 1
  rw [s3_inner_vhat_vec, s3_inner_vhat_vec]
  have e : ∀ g : ℝ → ℕ → ℝ, ∑ j ∈ Finset.range (nSt iv),
      1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j * g t j =
      (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * g t j) / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) := by
    intro g
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e φ, e (fun t j => if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * φ t k.val else 0)]
  exact (div_eq_mul_one_div _ _).symm

theorem s3_vhat0_vec (iv : IvData) (t : ℝ) :
    vhatL iv 0 t = embS3 (stE iv) (vecAt (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j) t) := by
  unfold vhatL
  congr 1
  ext j
  show vFr iv 0 t j / normR (vFr iv 0 t) = 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j.val
  rw [show normR (vFr iv 0 t) = Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) from rfl, div_eq_mul_one_div, mul_comm]
  rfl

/-- the iteration at t (op mode): the truncation bound, the contraction of the cut iterates towards φS (ratio rS), and rS^k ≤ r21^k -/
theorem s3_vsetup (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s) {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) :
    (∀ i ≤ iv.II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 < MIt iv s q0 t i ∧
      ‖MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) - xIt iv s q0 t i‖ ≤
        (trelOf iv s data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧
      ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ rS iv t ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q)) ∧
    0 ≤ rS iv t ∧ rS iv t ≤ 1 ∧ ∀ k : ℕ, rS iv t ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hu0b, -, -, -, -, -⟩ := s3_tco htco
  obtain ⟨q0', hq0', hb⟩ := trel_bound h4 hH hF htc hgp hs1 hord hs hd hu0b htl ht0 hcR ht hpt.1
  have e0 : q0 = q0' := by rw [hq0] at hq0'; exact Option.some.inj hq0'
  rw [← e0] at hb
  obtain ⟨h5c, h5t, h5l, h5l3, hu1, htl5, hdk, htr⟩ := hpt.1
  have hJ := S0b.InI_pos3 iv hH ht
  have he : 0 ≤ epsVsOf iv := IR.s3_epsVs_nonneg h4 hH htc hcR
  have hel := s3_eps_le_lhi1 hH hF hgp hs1 he
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hν := s3_nu_le hH hs1 hord h5l3 hu1 htl5 hel
  obtain ⟨hr0, hr1, hr21⟩ := s3_rS_props hJ hlo0 h5l hν
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by
    have := mul_nonneg (le_trans hr0 hr21) hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  refine ⟨hb, hr0, hr1, fun k => ?_⟩
  have h1 := pow_le_pow_left₀ hr0 hr21 k
  have h2 := s3_r21P_ge iv hr21' k
  rw [le_div_iff₀ hQ0]
  exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2

end G2Num.CertSJ3Y.S10
