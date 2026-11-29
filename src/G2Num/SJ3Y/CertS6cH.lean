/- patched from CertS6cH.lean df895b45 with (4 replacements) -/
/- generated from G2Num.SJ4.CertS6cH 71a9a8b1 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS6cH (S6 of the small-J cert chain, N = 4, route (A), part 3): the truncation half of the
single-mode angles and the angle forms. For l < 4, s = c₊⁵ e^{-κ t}, φ = phi (l+1) = dPhi S0 l with eigenvalue λ and
φS = phiS iv l t (the l-th unit eigenvector of X~ in L²):
- ‖Q φ‖ ≤ ‖Q S P‖/(λ - ‖Q S Q‖) (GenLA5 eigvec_compl_bound) ≤ cQs/(llo_l - τ_s) by S5;
- with y the coordinates of P φ and X~ = s A, A = MOp4 (Lv = L): ‖(A - M4) y‖ ≤ ε_v ‖y‖ (Link4's quadratic-form bound as a norm
  bound) and ‖(M4 - λ) y‖ = ‖P S Q φ‖ ≤ ‖Q S P‖ ‖Q φ‖ (compress_residual_eq, norm_PSQ_eq), so ‖X~ y - s λ y‖ ≤ epsVs/2^Q +
  cQs/2^Q · cQs/(llo_l - τ_s);
- Davis-Kahan in coordinates with shift s λ: every other eigenvalue of X~ is at least gap_l/2^Q from s λ by GapCond_SJ (lamT_j
  holds eig_j(X~) and s λ_j; eig_j ≤ lam5 ≤ lam5full beyond index 4);
- ‖φS - ⟨φ, φS⟩ φ‖ = ‖φ - ⟨φS, φ⟩ φS‖ ≤ ‖Q φ‖ + ‖P φ - ⟨φS, P φ⟩ φS‖ ≤ thTr_l/2^Q;
- the sine form of θ_l (sin_triangle through φS) and the sign form (norm_sub_sgn_smul_le).
-/
import G2Num.SJ3Y.CertS6bH
import G2SJ.BridgeR3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### unit vectors and the eigenvalues held by lamT -/

theorem vE_pos (h1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) : 0 < ‖P3.vE iv l t‖ := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  obtain ⟨hden, -⟩ := IR.s3_gaps hgp
  have hnv : (denloOf iv l : ℝ) / 2 ^ Q ≤ ‖P3.vE iv l t‖ ^ 2 := by
    rw [P3.normsq_vE, div_le_iff₀ hQp, P3.denlo_eq iv hl]
    exact TM.lower_le (h1 iv hH hfr l hl).1 ht
  have hdR : (0 : ℝ) < (denloOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hden l hl) hQp
  have h0 := hdR.trans_le hnv
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at h0; norm_num at h0)

theorem norm_vhatL (h1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) : ‖vhatL iv l t‖ = 1 := by
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hv := vE_pos h1 hH hfr hgp ht hl
  rw [show vhatL iv l t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv l t)) from rfl, norm_embS3 sixjR three0R (hH.2.1 iv.L) hst, vhat_eq,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']

theorem norm_phiS (h0b : stmt_S0_applyK) {iv : IvData} (hH : HypSJ iv) {t : ℝ} {l : ℕ} (hln : l < nSt iv) :
    ‖phiS iv l t‖ = 1 := by
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hT := xsym h0b hH t
  unfold phiS
  rw [norm_embS3 sixjR three0R (hH.2.1 iv.L) hst, eigvecR_eq hT hln]
  exact norm_eigenvectorBasis finrank_euclideanSpace_fin hT ⟨l, hln⟩

/-- lamT_k holds eig_k(X~) at t: |eig_k - ρ_k| ≤ kt_k ≤ radT_k/2^Q -/
theorem eig_memAt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) : TMMemAt (lamTOf iv k) t (eigR (Xtil iv .S t) k) := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcR := IR.s3_cR_pos h1 hH hfr hs1
  have he0 := IR.s3_epsVs_nonneg h4 hH htr hcR
  have heR : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he0) hQp.le
  have hρ := P3.rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht
  have hm : |eigR (Xtil iv .S t) k - rhoR iv k t| ≤ P5.ktR iv k :=
    (P3.s3_core h0b h1 h2 hH hfr hpt hgp (P3.sepOk_of_X hX) ht hρ k hk).1
  obtain ⟨hden, hgap⟩ := IR.s3_gaps hgp
  obtain ⟨-, hrl⟩ := IR.s3_schur1 hs1
  have hr : tausOf iv < (s5Of iv).rlo[k]! := hrl k hk
  have hrad := P5.radT_bound iv (hgap k hk) (hden k hk) hr
  have htr0 := P5.trR_nonneg hr
  rw [P5.lamT_eq iv hk]
  refine P5.memAt_ball (h1 iv hH hfr k hk).2.1 ht ?_
  rw [← le_div_iff₀ hQp]
  linarith

theorem lower_sub_le {iv : IvData} {f g : TM} {t x y : ℝ} (hf : TMMemAt f t x) (hg : TMMemAt g t y)
    (hI : InI iv t) : (TM.lower (ctxOf iv) (f - g) : ℝ) / 2 ^ Q ≤ x - y :=
  IR.s3_lower_le_at (P14.memAt_sub hf hg hI) hI

theorem lam5_le_full (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) :
    (lam5Of iv : ℝ) / 2 ^ Q ≤ (lam5fullOf iv : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcR := IR.s3_cR_pos h1 hH hfr hs1
  have he0 := IR.s3_epsVs_nonneg h4 hH htr hcR
  have hl5 := P5.schur1_lam5 hs1
  have hl := P5.l5_op (lam5Of iv) (s5Of iv).epsVs (s5Of iv).taus (s5Of iv).cQ2 _ (P5.cQ2_mem iv) hl5
  have hlt : (((s5Of iv).taus : ℤ) : ℝ) < (lam5Of iv : ℝ) := by exact_mod_cast hl5
  have hy : (0 : ℝ) ≤ ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) /
      (((lam5Of iv : ℝ) - ((s5Of iv).taus : ℝ)) / 2 ^ Q) :=
    div_nonneg (mul_self_nonneg _) (div_nonneg (by linarith) hQp.le)
  have heR : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he0) hQp.le
  have h' : (lam5Of iv : ℝ) / 2 ^ Q ≤ ((SI.pt (lam5Of iv) + SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 /
      (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi : ℝ) / 2 ^ Q := by linarith
  rw [P5.lam5full_eq, Int.cast_max]
  exact h'.trans (div_le_div_of_nonneg_right (le_max_left _ _) hQp.le)

/-- s λ_l ≥ llo_l/2^Q > τ_s/2^Q ≥ 0, so λ_l > 0 and φ_{l+1} is a unit vector -/
theorem lam_pos (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) :
    (lloOf iv l : ℝ) / 2 ^ Q ≤ P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) l ∧ (tausOf iv : ℝ) < (lloOf iv l : ℝ) ∧
      (0 : ℝ) ≤ (tausOf iv : ℝ) ∧ 0 < dLam (S0op 3 (J0S3 iv + t)) l := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < P5.sF iv t := P5.sF_pos hcR t
  have h5a := (P5.S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).1
  have hlo : (lloOf iv l : ℝ) / 2 ^ Q ≤ P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) l := by
    rw [P5.llo_get iv hl]
    exact IR.s3_lower_le_at (h5a l hl) ht
  obtain ⟨ht0, -⟩ := IR.s3_schur1 hs1
  have hl2 := IR.s3_schur2 hs2 l hl
  have hTL : ((tausOf iv : ℤ) : ℝ) < (lloOf iv l : ℝ) := by exact_mod_cast hl2
  have hT0 : (0 : ℝ) ≤ (tausOf iv : ℝ) := by exact_mod_cast ht0
  refine ⟨hlo, hTL, hT0, ?_⟩
  have h0 : 0 < P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) l := lt_of_lt_of_le (div_pos (by linarith) hQp) hlo
  exact (mul_pos_iff_of_pos_left hs).mp h0

theorem phi_eq (J : ℝ) (l : ℕ) : phi 3 J (l + 1) = dPhi (S0op 3 J) l := by
  unfold phi
  rw [Nat.add_sub_cancel]

theorem phi_unit (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) :
    ‖phi 3 (J0S3 iv + t) (l + 1)‖ = 1 := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH ht
  rw [phi_eq]
  exact dPhi_unit_of_pos _ (S0op_good (by norm_num) hJ) l
    (lam_pos h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl).2.2.2

/-- ★ the gap at λ (GapCond_SJ): every other eigenvalue of X~ is at least gap_l/2^Q from s λ_l -/
theorem gap_lam (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4)
    (hT : (Matrix.toEuclideanLin (Xtil iv .S t)).IsSymmetric) (j : Fin (nSt iv)) (hjl : (j : ℕ) ≠ l) :
    (gapOf iv l : ℝ) / 2 ^ Q ≤
      |hT.eigenvalues finrank_euclideanSpace_fin j - P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) l| := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  have hgc := (BRX.xok_parts hX).2
  obtain ⟨g1, g2, g3⟩ := hgc l hl
  have hlamT := (P5.S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).1
  have hanti := hT.eigenvalues_antitone finrank_euclideanSpace_fin
  have heig : ∀ k (hk : k < nSt iv), hT.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ = eigR (Xtil iv .S t) k :=
    fun k hk => (eigR_eq hT hk).symm
  rcases lt_or_gt_of_ne hjl with hjlt | hjgt
  · -- j < l: eig_j ≥ eig_{l-1} ≥ s λ_l + gap_l
    have hl0 : 0 < l := lt_of_le_of_lt (Nat.zero_le _) hjlt
    have hl1 : l - 1 < nSt iv := by omega
    have hm1 := eig_memAt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht (k := l - 1) (by omega)
    have hd := lower_sub_le hm1 (hlamT l hl) ht
    have hg1 : (gapOf iv l : ℝ) / 2 ^ Q ≤ (TM.lower (ctxOf iv) (lamTOf iv (l - 1) - lamTOf iv l) : ℝ) / 2 ^ Q :=
      div_le_div_of_nonneg_right (by exact_mod_cast g1 hl0) hQp.le
    have hmono : eigR (Xtil iv .S t) (l - 1) ≤ hT.eigenvalues finrank_euclideanSpace_fin j := by
      rw [← heig (l - 1) hl1]
      exact hanti (show j ≤ (⟨l - 1, hl1⟩ : Fin (nSt iv)) from Fin.mk_le_mk.mpr (by omega))
    have hle : (gapOf iv l : ℝ) / 2 ^ Q ≤
        hT.eigenvalues finrank_euclideanSpace_fin j - P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) l := by linarith
    exact hle.trans (le_abs_self _)
  · by_cases hl3 : l < 3
    · -- l < j: eig_j ≤ eig_{l+1} ≤ s λ_l - gap_l
      have hl1 : l + 1 < nSt iv := by omega
      have hm1 := eig_memAt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht (k := l + 1) (by omega)
      have hd := lower_sub_le (hlamT l hl) hm1 ht
      have hg2 : (gapOf iv l : ℝ) / 2 ^ Q ≤ (TM.lower (ctxOf iv) (lamTOf iv l - lamTOf iv (l + 1)) : ℝ) / 2 ^ Q :=
        div_le_div_of_nonneg_right (by exact_mod_cast g2 hl3) hQp.le
      have hmono : hT.eigenvalues finrank_euclideanSpace_fin j ≤ eigR (Xtil iv .S t) (l + 1) := by
        rw [← heig (l + 1) hl1]
        exact hanti (show (⟨l + 1, hl1⟩ : Fin (nSt iv)) ≤ j from Fin.mk_le_mk.mpr (by omega))
      have hle : (gapOf iv l : ℝ) / 2 ^ Q ≤
          P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) l - hT.eigenvalues finrank_euclideanSpace_fin j := by linarith
      rw [abs_sub_comm]
      exact hle.trans (le_abs_self _)
    · -- l = 3 < 4 ≤ j: eig_j ≤ eig_4 ≤ lam5 ≤ lam5full ≤ llo_3 - gap_3 ≤ s λ_3 - gap_3
      have hl3' : l = 3 := by omega
      subst hl3'
      have h4lt : 4 < nSt iv := by omega
      have hmono : hT.eigenvalues finrank_euclideanSpace_fin j ≤ eigR (Xtil iv .S t) 4 := by
        rw [← heig 4 h4lt]
        exact hanti (show (⟨4, h4lt⟩ : Fin (nSt iv)) ≤ j from Fin.mk_le_mk.mpr (by omega))
      have h5 := h2 iv hH hfr hpt t ht
      have h5f := lam5_le_full h1 h4 hH hfr htr hs1
      have hlo := (lam_pos h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht (l := 3) (by norm_num)).1
      have hg3 : (gapOf iv 3 : ℝ) / 2 ^ Q ≤ ((lloOf iv 3 : ℝ) - lam5fullOf iv) / 2 ^ Q :=
        div_le_div_of_nonneg_right (by exact_mod_cast g3 rfl) hQp.le
      rw [sub_div] at hg3
      have hle : (gapOf iv 3 : ℝ) / 2 ^ Q ≤
          P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3 - hT.eigenvalues finrank_euclideanSpace_fin j := by linarith
      rw [abs_sub_comm]
      exact hle.trans (le_abs_self _)

/-- the interval form of thTr: cQs/(llo - τ) + (epsVs + cQ2/(llo - τ))/gap -/
theorem tr_gen (C L T E g : ℤ) (c2 : SI) (y : ℝ) (hc2 : c2.Mem y) (hTL : T < L) (hg : 0 < g) :
    ((C : ℝ) / 2 ^ Q) / (((L : ℝ) - T) / 2 ^ Q) + ((E : ℝ) / 2 ^ Q + y / (((L : ℝ) - T) / 2 ^ Q)) / ((g : ℝ) / 2 ^ Q) ≤
      ((SI.pt C / (SI.pt L - SI.pt T) + SI.pt ((SI.pt E + c2 / (SI.pt L - SI.pt T)) / SI.pt g).hi).hi : ℝ) / 2 ^ Q := by
  have h4 := SI.mem_sub (SI.mem_pt L) (SI.mem_pt T)
  have hpos : (0 : ℤ) < (SI.pt L - SI.pt T).lo := by
    show (0 : ℤ) < L - T
    omega
  have h1 := SI.mem_div (SI.mem_pt C) h4 (Or.inl hpos)
  have h5 := SI.mem_div hc2 h4 (Or.inl hpos)
  have h7 := SI.mem_div (SI.mem_add (SI.mem_pt E) h5) (SI.mem_pt g) (Or.inl (show (0 : ℤ) < (SI.pt g).lo from hg))
  have h8 : ((E : ℝ) / 2 ^ Q + y / (((L : ℝ) - T) / 2 ^ Q)) / ((g : ℝ) / 2 ^ Q) ≤
      (((SI.pt E + c2 / (SI.pt L - SI.pt T)) / SI.pt g).hi : ℝ) / 2 ^ Q := by
    have h := P5.divQ_le_of_mem h7
    rw [← sub_div] at h
    exact h
  have h10 := SI.mem_add h1 (SI.mem_pt ((SI.pt E + c2 / (SI.pt L - SI.pt T)) / SI.pt g).hi)
  have h11 : ((C : ℝ) / 2 ^ Q) / (((L : ℝ) - T) / 2 ^ Q) +
      (((SI.pt E + c2 / (SI.pt L - SI.pt T)) / SI.pt g).hi : ℝ) / 2 ^ Q ≤
      ((SI.pt C / (SI.pt L - SI.pt T) + SI.pt ((SI.pt E + c2 / (SI.pt L - SI.pt T)) / SI.pt g).hi).hi : ℝ) / 2 ^ Q := by
    have h := P5.divQ_le_of_mem h10
    rw [← sub_div] at h
    exact h
  linarith

/-! ### the truncation half -/

/-- ★ the truncation half: ‖φS - ⟨φ_{l+1}, φS⟩ φ_{l+1}‖ ≤ thTr_l/2^Q with φS = phiS iv l t (route A) -/
theorem tr_pt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) :
    ‖phiS iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), phiS iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thTrOf iv l : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH ht
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < P5.sF iv t := P5.sF_pos hcR t
  have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  have hln : l < nSt iv := lt_of_lt_of_le hl h4n
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hb := orthonormal_eS3_enum sixjR three0R (hH.2.1 iv.L) hst
  have hR := hH.2.1 iv.L
  have hT := xsym h0b hH t
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  obtain ⟨-, -, h5c, h5d, -⟩ := P5.S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht
  obtain ⟨hlo, hTL, hT0, hlpos⟩ := lam_pos h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl
  obtain ⟨hden, hgap⟩ := IR.s3_gaps hgp
  have hl2 := IR.s3_schur2 hs2 l hl
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hφS1 := norm_phiS h0b hH (t := t) hln
  rw [phi_eq]
  have hφ := apply_dPhi (S0op 3 (J0S3 iv + t)) hG l
  have hφ1 : ‖dPhi (S0op 3 (J0S3 iv + t)) l‖ = 1 := dPhi_unit_of_pos _ hG l hlpos
  have hφH : dPhi (S0op 3 (J0S3 iv + t)) l ∈ Hinv 3 := dPhi_mem (by norm_num) hJ l
  obtain ⟨φ, hφe⟩ : ∃ φ, φ = dPhi (S0op 3 (J0S3 iv + t)) l := ⟨_, rfl⟩
  obtain ⟨lv, hlv⟩ : ∃ lv, lv = dLam (S0op 3 (J0S3 iv + t)) l := ⟨_, rfl⟩
  rw [← hφe]
  rw [← hφe, ← hlv] at hφ
  rw [← hlv] at hlo hlpos
  rw [← hφe] at hφ1 hφH
  have hLT : (0 : ℝ) < ((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q := div_pos (by linarith) hQp
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := (mul_nonneg hs.le (norm_nonneg _)).trans h5c
  -- (i) the Q-part
  have hτlt : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ < lv := by
    have h1' : P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ < P5.sF iv t * lv := by
      have : (tausOf iv : ℝ) / 2 ^ Q < (lloOf iv l : ℝ) / 2 ^ Q := div_lt_div_of_pos_right hTL hQp
      linarith
    exact lt_of_mul_lt_mul_left h1' hs.le
  have hQφ0 := eigvec_compl_bound (S0op 3 (J0S3 iv + t)) (PL 3 iv.L) hG.2.1 hPsa hPP φ lv
    ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ hφ (le_refl _) hτlt
  have hQSPφ : ‖(((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) φ‖ ≤
      ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ := by
    have h := ContinuousLinearMap.le_opNorm
      (((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) φ
    rw [hφ1, mul_one] at h
    exact h
  have hQφ : ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ ≤
      ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ / (lv - ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) :=
    hQφ0.trans (div_le_div_of_nonneg_right hQSPφ (sub_pos.mpr hτlt).le)
  have hQb : ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ ≤
      ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q) := by
    refine hQφ.trans ?_
    have e : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ /
        (lv - ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) =
        (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) /
          (P5.sF iv t * lv - P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) := by
      rw [← mul_sub, mul_div_mul_left _ _ hs.ne']
    rw [e]
    have hden2 : ((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q ≤
        P5.sF iv t * lv - P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ := by
      rw [sub_div]
      linarith
    calc (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) /
          (P5.sF iv t * lv - P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖)
        ≤ ((cQsOf iv : ℝ) / 2 ^ Q) /
          (P5.sF iv t * lv - P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) :=
          div_le_div_of_nonneg_right h5c (hLT.le.trans hden2)
      _ ≤ ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q) :=
          div_le_div_of_nonneg_left hcQ0 hLT hden2
  -- (ii) the coordinates of P φ
  have hPH : PH 3 (PL 3 iv.L φ) = PL 3 iv.L φ := by
    rw [PL_comm_PH, PH_of_mem _ hφH]
  have hPφH : PL 3 iv.L φ ∈ Hinv 3 := by
    rw [← hPH]
    exact PH_mem _
  have hPPφ : PL 3 iv.L (PL 3 iv.L φ) = PL 3 iv.L φ := proj_idem _ hPP φ
  obtain ⟨y, hy⟩ : ∃ y, y = coordS3 (stE iv) (PL 3 iv.L φ) := ⟨_, rfl⟩
  have hemb : embS3 (stE iv) y = PL 3 iv.L φ := by
    rw [hy]
    exact embS3_coordS3 sixjR three0R hR hst _ hPφH hPPφ
  have hy1 : ‖y‖ ≤ 1 := by
    rw [← norm_embS3 sixjR three0R (hH.2.1 iv.L) hst y, hemb, ← hφ1]
    exact norm_proj_le _ hPsa hPP φ
  -- (iii) the M4 residual: ‖(M4 - λ) y‖ = ‖P S Q φ‖ ≤ ‖Q S P‖ ‖Q φ‖
  have hM4e : embS3 (stE iv) (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y - lv • y) =
      -((PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) φ) := by
    have hcr := compress_residual_eq (S0op 3 (J0S3 iv + t)) (PL 3 iv.L) hPP φ lv hφ
    have hlin : embS3 (stE iv) (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y - lv • y) =
        embS3 (stE iv) (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y) -
          lv • embS3 (stE iv) y := by
      show embL (fun i => eS3 (stE iv i)) (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y - lv • y) =
        embL (fun i => eS3 (stE iv i)) (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y) -
          lv • embL (fun i => eS3 (stE iv i)) y
      rw [map_sub, map_smul]
    rw [hlin, ← PL_S0_embS3 sixjR three0R hR hJ hst y, hemb, ← hcr]
    simp only [ContinuousLinearMap.comp_apply, hPPφ]
  have hQQ : ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)
      (((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ) =
      ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, hPPφ, sub_self, sub_zero]
  have hM4r : ‖Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y - lv • y‖ ≤
      ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
        ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ := by
    rw [← norm_embS3 sixjR three0R (hH.2.1 iv.L) hst, hM4e, norm_neg]
    have e2 : (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) φ =
        (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L))
          (((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ) := by
      simp only [ContinuousLinearMap.comp_apply, hQQ]
    rw [e2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_PSQ_eq (PL 3 iv.L) (S0op 3 (J0S3 iv + t)) hPsa hG.2.1]
    exact le_refl _
  -- (iv) the vertical truncation in coordinates: ‖(A - M4) y‖ ≤ ε_v ‖y‖
  obtain ⟨A, hA⟩ : ∃ A, A = MOp3 sixjR three0R (J0S3 iv + t) iv.L iv.L (fun a => kConc 3 a (J0S3 iv + t))
      (fun a => kConc 3 a (J0S3 iv + t)) (stE iv) := ⟨_, rfl⟩
  have hXA : Xtil iv .S t = P5.sF iv t • A := by
    rw [hA]
    rfl
  have hsymA : ∀ i j, A i j = A j i := fun i j => by
    have h := (h0b iv hH).1 t i j
    rw [hXA] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hs.ne' h
  have hHA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact hsymA j i
  have hTA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHA
  have hM := M3_isSymmetric sixjR three0R hR hJ hst
  have hBs : (Matrix.toEuclideanLin A - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv))).IsSymmetric := by
    intro a c
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hTA a c, hM a c]
  have he0 : 0 ≤ P14.tailK .S (J0S3 iv + t) iv.L := (norm_nonneg _).trans (P14.norm_kOp_sub_le hJ iv.L .S)
  have hq : ∀ z : EuclideanSpace ℝ (Fin (nSt iv)),
      |⟪z, (Matrix.toEuclideanLin A - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv))) z⟫_ℝ| ≤
        P14.tailK .S (J0S3 iv + t) iv.L * ‖z‖ ^ 2 := by
    intro z
    rw [LinearMap.sub_apply, inner_sub_right, real_inner_comm (Matrix.toEuclideanLin A z) z,
      real_inner_comm (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z) z, hA]
    exact abs_quad_M3v_sub_le sixjR three0R hR hJ (stE iv) hst iv.L z
  have hAM := norm_apply_le_of_quad hn hBs _ he0 hq y
  rw [LinearMap.sub_apply] at hAM
  -- (v) the residual of y in X~ with shift s λ
  have hTX : Matrix.toEuclideanLin (Xtil iv .S t) = P5.sF iv t • Matrix.toEuclideanLin A := by
    rw [hXA, map_smul]
  have hev := P5.tail_le_epsVs h4 hH htr hcR ht
  have heR : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := (mul_nonneg hs.le he0).trans hev
  have hresX : ‖Matrix.toEuclideanLin (Xtil iv .S t) y - (P5.sF iv t * lv) • y‖ ≤
      ((s5Of iv).epsVs : ℝ) / 2 ^ Q +
        (cQsOf iv : ℝ) / 2 ^ Q * (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q)) := by
    have e : Matrix.toEuclideanLin (Xtil iv .S t) y - (P5.sF iv t * lv) • y =
        P5.sF iv t • ((Matrix.toEuclideanLin A y - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y) +
          (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y - lv • y)) := by
      rw [hTX, LinearMap.smul_apply, sub_add_sub_cancel, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_of_nonneg hs.le]
    have h1' := (norm_add_le _ _).trans (add_le_add hAM hM4r)
    calc P5.sF iv t * ‖(Matrix.toEuclideanLin A y - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y) +
          (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y - lv • y)‖
        ≤ P5.sF iv t * (P14.tailK .S (J0S3 iv + t) iv.L * ‖y‖ +
          ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
            ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖) := mul_le_mul_of_nonneg_left h1' hs.le
      _ = (P5.sF iv t * P14.tailK .S (J0S3 iv + t) iv.L) * ‖y‖ +
          (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
            ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ := by ring
      _ ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q * 1 +
          (cQsOf iv : ℝ) / 2 ^ Q * (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q)) :=
          add_le_add (mul_le_mul hev hy1 (norm_nonneg _) heR) (mul_le_mul h5c hQb (norm_nonneg _) hcQ0)
      _ = _ := by ring
  -- (vi) Davis-Kahan in coordinates with shift s λ (GapCond_SJ)
  have hg : (0 : ℝ) < (gapOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hgap l hl) hQp
  have hgapl : ∀ j : Fin (nSt iv), j ≠ ⟨l, hln⟩ →
      (gapOf iv l : ℝ) / 2 ^ Q ≤ |hT.eigenvalues hn j - P5.sF iv t * lv| := fun j hj => by
    have h := gap_lam h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl hT j (fun h => hj (Fin.ext h))
    rw [← hlv] at h
    exact h
  have hDK := sin_basis_le hn hT ⟨l, hln⟩ y (P5.sF iv t * lv) _ hg hgapl
  -- (vii) the P-part in L²
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (nSt iv)), u = hT.eigenvectorBasis hn ⟨l, hln⟩ := ⟨_, rfl⟩
  rw [← hu] at hDK
  have hphi : phiS iv l t = embS3 (stE iv) u := by
    unfold phiS
    rw [eigvecR_eq hT hln, hu]
  have hin : ⟪phiS iv l t, PL 3 iv.L φ⟫_ℝ = ⟪u, y⟫_ℝ := by
    rw [hphi, ← hemb]
    exact inner_embE_embE hb u y
  have hBeq : ‖PL 3 iv.L φ - ⟪phiS iv l t, PL 3 iv.L φ⟫_ℝ • phiS iv l t‖ = ‖y - ⟪u, y⟫_ℝ • u‖ := by
    have hlin2 : embS3 (stE iv) (y - ⟪u, y⟫_ℝ • u) = embS3 (stE iv) y - ⟪u, y⟫_ℝ • embS3 (stE iv) u := by
      show embL (fun i => eS3 (stE iv i)) (y - ⟪u, y⟫_ℝ • u) =
        embL (fun i => eS3 (stE iv i)) y - ⟪u, y⟫_ℝ • embL (fun i => eS3 (stE iv i)) u
      rw [map_sub, map_smul]
    rw [hin, ← hemb, hphi, ← hlin2, norm_embS3 sixjR three0R (hH.2.1 iv.L) hst]
  -- (viii) φ - ⟨φS, φ⟩ φS = (P φ - ⟨φS, P φ⟩ φS) + Q φ
  have hPphi : PL 3 iv.L (phiS iv l t) = phiS iv l t := by
    rw [hphi]
    exact PL_embS3 sixjR three0R (hH.2.1 iv.L) hst u
  have hinP : ⟪phiS iv l t, φ⟫_ℝ = ⟪phiS iv l t, PL 3 iv.L φ⟫_ℝ := by
    rw [← sa_inner (PL 3 iv.L) hPsa (phiS iv l t) φ, hPphi]
  have hsplit : ‖φ - ⟪phiS iv l t, φ⟫_ℝ • phiS iv l t‖ ≤
      ‖PL 3 iv.L φ - ⟪phiS iv l t, PL 3 iv.L φ⟫_ℝ • phiS iv l t‖ +
        ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ := by
    have e : φ - ⟪phiS iv l t, φ⟫_ℝ • phiS iv l t =
        (PL 3 iv.L φ - ⟪phiS iv l t, PL 3 iv.L φ⟫_ℝ • phiS iv l t) +
          ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ := by
      rw [hinP, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      abel
    rw [e]
    exact norm_add_le _ _
  -- (ix) the interval side
  have hint : ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q) +
      (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
        (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q))) / ((gapOf iv l : ℝ) / 2 ^ Q) ≤
      (thTrOf iv l : ℝ) / 2 ^ Q := by
    have e : (cQsOf iv : ℝ) / 2 ^ Q * (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q)) =
        ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q) := by
      rw [mul_div_assoc]
    rw [e, thTr_get iv hl]
    exact tr_gen (s5Of iv).cQs (s5Of iv).llo[l]! (s5Of iv).taus (s5Of iv).epsVs (s3Of iv).gaps[l]! (s5Of iv).cQ2 _
      (P5.cQ2_mem iv) hl2 (hgap l hl)
  -- assembly
  calc ‖phiS iv l t - ⟪φ, phiS iv l t⟫_ℝ • φ‖ = ‖φ - ⟪phiS iv l t, φ⟫_ℝ • phiS iv l t‖ := sin_symm _ _ hφS1 hφ1
    _ ≤ ‖PL 3 iv.L φ - ⟪phiS iv l t, PL 3 iv.L φ⟫_ℝ • phiS iv l t‖ +
        ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ := hsplit
    _ = ‖y - ⟪u, y⟫_ℝ • u‖ + ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) φ‖ := by rw [hBeq]
    _ ≤ ‖Matrix.toEuclideanLin (Xtil iv .S t) y - (P5.sF iv t * lv) • y‖ / ((gapOf iv l : ℝ) / 2 ^ Q) +
        ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q) := add_le_add hDK hQb
    _ ≤ (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
          (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q))) / ((gapOf iv l : ℝ) / 2 ^ Q) +
        ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv l : ℝ) - tausOf iv) / 2 ^ Q) :=
        add_le_add (div_le_div_of_nonneg_right hresX hg.le) le_rfl
    _ ≤ (thTrOf iv l : ℝ) / 2 ^ Q := by linarith

/-! ### the single-mode conjuncts -/

/-- ★ S6, the single-mode conjuncts at one t (route A): the sign form, the sine form of θ_l, and the two halves with φS -/
theorem single_pt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    (∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) ∧
    (∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) ∧
    ∀ l < 4,
      ‖vhatL iv l t - ⟪phiS iv l t, vhatL iv l t⟫_ℝ • phiS iv l t‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q ∧
        ‖phiS iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), phiS iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
          (thTrOf iv l : ℝ) / 2 ^ Q := by
  have hth : ∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q := fun l hl => by
    have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
    have hx1 := norm_vhatL h1 hH hfr hgp ht hl
    have hy1 := norm_phiS h0b hH (t := t) (lt_of_lt_of_le hl h4n)
    have hz1 := phi_unit h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl
    have hdk := dk_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl
    have htr' := tr_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl
    have hsum : (thetaOf iv l : ℝ) / 2 ^ Q = (thDKOf iv l : ℝ) / 2 ^ Q + (thTrOf iv l : ℝ) / 2 ^ Q := by
      unfold thDKOf
      push_cast
      ring
    rw [hsum]
    exact (sin_triangle _ _ _ hx1 hy1 hz1).trans (add_le_add hdk htr')
  refine ⟨fun l hl => ?_, hth, fun l hl => ⟨dk_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl,
    tr_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl⟩⟩
  have hx1 := norm_vhatL h1 hH hfr hgp ht hl
  have hz1 := phi_unit h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht hl
  have hsg := norm_sub_sgn_smul_le (vhatL iv l t) (phi 3 (J0S3 iv + t) (l + 1)) hx1 hz1
  have e : sigF iv l t = if 0 ≤ ⟪vhatL iv l t, phi 3 (J0S3 iv + t) (l + 1)⟫_ℝ then (1 : ℝ) else -1 := rfl
  rw [e]
  exact hsg.trans (mul_le_mul_of_nonneg_left (hth l hl) (Real.sqrt_nonneg 2))

end G2Num.CertSJ3Y.P6

#print axioms G2Num.CertSJ3Y.P6.single_pt
