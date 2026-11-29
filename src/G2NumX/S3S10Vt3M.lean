/-
G2Num.S3S10Vt3 (S10b, the vertical classes, part 3; core 5c, model 4): the fuzz of a vertical class below II + 1.
Class (typ 3 or 4, position i + 1 ≤ II + 1): L1 = x_{i+1} = q s P S0 x_i, LE = q s P T_k x_i (k = X, Y). With ψ = σ_0 φ_1,
y' = x_i/⟨ψ, x_i⟩ and Y' the same normalization of M_i T^i b, the cut pair is ⟨ψ, x_i⟩ q times (a, b) = (s P S0 y', s P T_k y')
and the model pair is a positive multiple of (A, B) = (s T Y', s T_k Y'); uT is invariant under joint scaling. The five-term
bound (S3S10Vt1.s3_five) with u ≥ alo (from the cut ratio at v̂_0, afr, and ‖x_i‖ ≤ yvf ⟨v̂_0, x_i⟩ by the contraction of the
compression iterates), ⟨ψ, A⟩ = s λ_1 ≥ alo - d1 = am, ‖A - a‖ ≤ d1, ‖B - b‖ ≤ dE (the vertical leak, CertStmts14), ‖a‖, ‖b‖ ≤
lhi0 yv0 and |⟨ψ, b⟩| ≤ Tqa yv0 gives nfzv; s3_dvv gives the deviation pair dvv (UNIF 9.15-9.17).
-/
import G2NumX.S3S10Vt2M

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- the pointwise facts at t used by the vertical classes: the eight of s3_iterFacts, λ_1's upper end (S5) and the vertical
leak (CertStmts14) -/
def s3Pt (iv : IvData) (t : ℝ) : Prop :=
  sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
  (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamS iv t ∧
  ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q ∧
  ‖phiS0 iv t - ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ • phi 4 (J0F iv + t) 1‖ ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q ∧
  ‖vhatL iv 0 t - sigF iv 0 t • phi 4 (J0F iv + t) 1‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ∧
  (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lam 4 (J0F iv + t) 1 ∧
  sR iv t * lam 4 (J0F iv + t) 2 ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q ∧
  sR iv t * lam 4 (J0F iv + t) 1 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 4 iv.L ∘L (TX 4 (J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
  sR iv t * ‖QL 4 iv.L ∘L (TY 4 (J0F iv + t) ∘L PH 4) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q

theorem s3_vn {iv : IvData} {s : ItSt} {data : Array CData} (h : vertNormOk iv s data = true) :
    0 < (dAlOf iv s data).lo ∧ 0 < amOf iv s data ∧ 0 < aloOf iv s data := by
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

theorem s3_PL_norm_le (L : ℕ) (z : Lp ℝ 2 (mu3 4)) : ‖PL 4 L z‖ ≤ ‖z‖ := by
  have h1 : ‖PL 4 L z‖ ^ 2 ≤ ‖z‖ * ‖PL 4 L z‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_map_sa _ (PL_isSelfAdjoint L), PL_PL]
    exact real_inner_le_norm _ _
  by_cases h0 : ‖PL 4 L z‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖PL 4 L z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem s3_vecAt_smul (n : ℕ) (c : ℝ → ℝ) (f : ℝ → ℕ → ℝ) (t : ℝ) :
    vecAt n (fun t j => c t * f t j) t = c t • vecAt n f t := by
  ext j; simp [vecAt]

/-- the core's ratio nst[i+1] at t is at most ⟨v̂_0, y⟩ / ⟨v̂_0, x⟩ (y the cut X~_S x) -/
theorem s3_nst_le (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {s : ItSt} {i : ℕ}
    (h2 : StepOK2 iv s i) {φ : ℝ → ℕ → ℝ} (hφ : VT.Encl (G2Num.L5.hQ iv) s.1[i]! (nSt iv) φ) {t : ℝ} (ht : InI iv t) :
    (TM.lower (ctxOf iv) s.2.2.1[i + 1]! : ℝ) ≤ ⟪vhatL iv 0 t, embS 4 (stE iv) (vecAt (nSt iv) (fun t j =>
        if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * φ t k.val else 0) t)⟫_ℝ /
      ⟪vhatL iv 0 t, embS 4 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ * 2 ^ Q := by
  obtain ⟨hnz, hnst⟩ := h2
  obtain ⟨hC, hL, hc⟩ := hC2
  have hres := h0 iv hC hL hc kinds4 s.1[i]! φ hφ 0 (by decide)
  have hres' : VT.Encl (G2Num.L5.hQ iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!) (nSt iv)
      (fun t j => if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * φ t k.val else 0) := hres
  have hphi := phi0_encl h0 ⟨hC, hL, hc⟩ hF
  have hden := encl_vdot hphi hφ
  have hpd := encl_vdot hphi hres'
  have hinv := TM.encl_inv (hF_nonneg iv) hden (rangeNZ_spec hnz)
  have hm := TM.lower_le (TM.encl_mul hpd hinv) ht
  rw [hnst]
  refine le_trans hm (le_of_eq ?_)
  beta_reduce
  congr 1
  rw [s3_inner_vhat_vec, s3_inner_vhat_vec]
  have e : ∀ g : ℝ → ℕ → ℝ, ∑ j ∈ Finset.range (nSt iv),
      1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j * g t j =
      (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * g t j) / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) := by
    intro g
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e φ, e (fun t j => if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * φ t k.val else 0)]
  exact (div_eq_mul_one_div _ _).symm

theorem s3_vhat0_vec (iv : IvData) (t : ℝ) :
    vhatL iv 0 t = embS 4 (stE iv) (vecAt (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j) t) := by
  unfold vhatL
  congr 1
  ext j
  show vFr iv 0 t j / normR (vFr iv 0 t) = 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j.val
  rw [show normR (vFr iv 0 t) = Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) from rfl, div_eq_mul_one_div, mul_comm]
  rfl

/-- the iteration at t: the truncation bound and the contraction of the compression iterates towards φS -/
theorem s3_vsetup (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) :
    (∀ i ≤ II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧ 0 < MIt iv s q0 t i ∧
      ‖MIt iv s q0 t i • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) - xIt iv s q0 t i‖ ≤
        (trelOf iv s : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧
      ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ (dLam (compS iv t) 1 / lamS iv t) ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q)) ∧
    0 ≤ dLam (compS iv t) 1 / lamS iv t ∧ dLam (compS iv t) 1 / lamS iv t ≤ 1 ∧
    ∀ k : ℕ, (dLam (compS iv t) 1 / lamS iv t) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := by
  obtain ⟨h5c, h5t, h5l, hdk, htr, -, hl1, hl2, -, -, -⟩ := hpt
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, -, -, -, -, -⟩ := s3_tco htco
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  obtain ⟨q0', hq0', hb⟩ := trel_bound h0 hC2 hF htc hgrid hs hcxl hbeta hu0b htl ht0 ht h5c h5t h5l hdk htr0
  have e0 : q0 = q0' := by rw [hq0] at hq0'; exact Option.some.inj hq0'
  rw [← e0] at hb
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lam 4 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hsl0 : 0 < sR iv t * lamS iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamS iv t := pos_of_mul_pos_right hsl0 hsR0
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμS
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hgS := compS_good iv hJ
  have hρ0 : 0 ≤ dLam (compS iv t) 1 / lamS iv t := div_nonneg (dLam_nonneg _ hgS 1) hμS.le
  have hρ1 : dLam (compS iv t) 1 / lamS iv t ≤ 1 := (div_le_one hμS).mpr (dLam_succ_le _ hgS 0)
  have hi1 : dLam (compS iv t) 1 ≤ lam 4 (J0F iv + t) 2 :=
    dLam_compress_le (PL 4 iv.L) (PL_isSelfAdjoint iv.L) (PL_idem hN iv.L) _ (S0op_good hN hJ) 1
  have hlhi : 0 ≤ lhiOf iv 1 :=
    s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 (le_trans (dLam_nonneg _ hgS 1) hi1)) hl2)
  have hρr : dLam (compS iv t) 1 / lamS iv t ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    calc dLam (compS iv t) 1 / lamS iv t = (sR iv t * dLam (compS iv t) 1) / (sR iv t * lamS iv t) :=
          (mul_div_mul_left _ _ hs0.ne').symm
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lamS iv t) :=
          div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hi1 hsR0) hl2) hsl0.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi) hQ0.le) hlo0 h5l
      _ ≤ _ := s3_r21_ge hllo
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by
    have h := mul_nonneg (le_trans hρ0 hρr) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hrk : ∀ k : ℕ, (dLam (compS iv t) 1 / lamS iv t) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hρ0 hρr k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hsg : sgnS iv t * sgnS iv t = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hφS : phiS iv t = sgnS iv t • dPhi (compS iv t) 0 := rfl
  have hcon : ∀ i ≤ II + 1, 0 < ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ∧
      ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ (dLam (compS iv t) 1 / lamS iv t) ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q) := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨h1, h2⟩ := s3_eps0_class0 h0 hC2 hF hd (hφi 0 (by omega)) ht (phiS iv t) hnear
      exact ⟨h1, by rw [pow_zero, one_mul]; exact h2⟩
    | succ i ih =>
      obtain ⟨hu, he⟩ := ih (by omega)
      obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
      have hc : 0 < qFn s.2.1[i + 1]! t * sR iv t := mul_pos (by rw [f2]; exact qpoly_pos hq ht) hs0
      have e1 : xIt iv s q0 t (i + 1) = (qFn s.2.1[i + 1]! t * sR iv t) •
          PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i)) := embS_phiIt_succ hC s q0 i hJ
      have e2 : compS iv t (xIt iv s q0 t i) = PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t i)) := by
        show PL 4 iv.L (S0op 4 (J0F iv + t) (PL 4 iv.L (xIt iv s q0 t i))) = _
        rw [show PL 4 iv.L (xIt iv s q0 t i) = xIt iv s q0 t i from PL_embS hst _]
      rw [hφS] at hu he ⊢
      rw [e1, ← e2]
      obtain ⟨h1, h2⟩ := s3_contract hgS hμS hsg hc hu
      refine ⟨h1, le_trans h2 ?_⟩
      calc dLam (compS iv t) 1 / dLam (compS iv t) 0 * ‖eT (sgnS iv t • dPhi (compS iv t) 0) (xIt iv s q0 t i)‖ ≤
          dLam (compS iv t) 1 / lamS iv t * ((dLam (compS iv t) 1 / lamS iv t) ^ i * ((eps0Of data0 : ℝ) / 2 ^ Q)) :=
          mul_le_mul_of_nonneg_left he hρ0
        _ = _ := by rw [pow_succ]; ring
  refine ⟨fun i hi => ?_, hρ0, hρ1, hrk⟩
  obtain ⟨hu, hM, hX⟩ := hb i hi
  exact ⟨hu, hM, hX, (hcon i hi).2⟩

end G2Num.Cert5c
