/- patched from CertS6fH.lean 48ac1c69 with (3 replacements) -/
/- generated from G2Num.SJ4.CertS6fH 480b39b4 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS6fH (S6 of the small-J cert chain, N = 4, route (A), part 6): the block conjunct and S6.
U = span(φ_2, φ_3, φ_4) is within (cQs/(llo_3 - τ_s) + (epsVs + cQs · cQs/(llo_3 - τ_s))/deltaB)/2^Q ≤ thBtr/2^Q of
V = span(phiS_1..3) (true_block), V is within thBDK/2^Q of the frame span W (frames_block), and subspace_gap_trans adds the
two; thB = thBDK + thBtr (stage 6). With the Gram deviation (CertS6aH) and the single-mode conjuncts (CertS6cH):
stmt_S6_angles4i, and closed by the proved S0b, S1, S2 and the S4 rows.
-/
import G2Num.SJ3Y.CertS6eH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- ★ the block conjunct of stmt_S6_angles4i at one t -/
theorem block_pt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) (hang : angleOk iv = true) {t : ℝ} (ht : InI iv t) :
    ∀ y ∈ Submodule.span ℝ (Set.range ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3, phi 3 (J0S3 iv + t) 4]),
      Metric.infDist y (Submodule.span ℝ (Set.range ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t]) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBOf iv : ℝ) / 2 ^ Q * ‖y‖ := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hU : ![phi 3 (J0S3 iv + t) 2, phi 3 (J0S3 iv + t) 3, phi 3 (J0S3 iv + t) 4] = phiB iv t := by
    funext a
    fin_cases a <;> rfl
  have hW : ![vhatL iv 1 t, vhatL iv 2 t, vhatL iv 3 t] = fun a : Fin 3 => vhatL iv (a.val + 1) t := by
    funext a
    fin_cases a <;> rfl
  rw [hU, hW]
  set V := Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) with hV
  set W := Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL iv (a.val + 1) t)) with hWd
  haveI hVfd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hVop : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  haveI hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have htb := true_block h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord hang ht
  have hfb := frames_block h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord hang ht
  have hab : ∀ y ∈ Submodule.span ℝ (Set.range (phiB iv t)), ‖y - V.starProjection y‖ ≤
      ((cQsOf iv : ℝ) / 2 ^ Q / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) +
        (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
          ((cQsOf iv : ℝ) / 2 ^ Q / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q)) *
        ‖y‖ := fun y hy => by
    rw [← infDist_eq_norm_sub_proj V y]
    exact htb y hy
  have hbc : ∀ z ∈ V, ‖z - W.starProjection z‖ ≤
      ((SI.pt (resBR (s3Of iv)) / (s6Of iv).s1ef / SI.pt (s6Of iv).deltaB).hi : ℝ) / 2 ^ Q * ‖z‖ := fun z hz => by
    rw [← infDist_eq_norm_sub_proj W z]
    exact hfb z hz
  -- thBDK ≥ 0: the frame half at the unit vector phiS_1
  have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  have hb0 : (0 : ℝ) ≤ ((SI.pt (resBR (s3Of iv)) / (s6Of iv).s1ef / SI.pt (s6Of iv).deltaB).hi : ℝ) / 2 ^ Q := by
    have hmem : phiS iv ((0 : Fin 3).val + 1) t ∈ V := Submodule.subset_span ⟨0, rfl⟩
    have h := hfb _ hmem
    rw [norm_phiS h0b hH (show (0 : Fin 3).val + 1 < nSt iv by simp; omega), mul_one] at h
    exact le_trans Metric.infDist_nonneg h
  -- thB = thBDK + thBtr
  obtain ⟨-, -, ethB⟩ := s6_block_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)
  obtain ⟨hdB, -⟩ := angle_ok hang
  have hl2 := IR.s3_schur2 hs2 3 (by norm_num)
  have htr2 : ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) +
      (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
        (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q) ≤
      ((SI.pt (s5Of iv).cQs / (SI.pt (s5Of iv).llo[3]! - SI.pt (s5Of iv).taus) +
        SI.pt ((SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).llo[3]! - SI.pt (s5Of iv).taus)) /
          SI.pt (s6Of iv).deltaB).hi).hi : ℝ) / 2 ^ Q := by
    have h := tr_gen (s5Of iv).cQs (s5Of iv).llo[3]! (s5Of iv).taus (s5Of iv).epsVs (s6Of iv).deltaB (s5Of iv).cQ2 _
      (P5.cQ2_mem iv) hl2 hdB
    rw [mul_div_assoc] at h
    simp only [Nat.cast_ofNat] at h ⊢
    exact h
  have hthB : (thBOf iv : ℝ) / 2 ^ Q =
      ((SI.pt (resBR (s3Of iv)) / (s6Of iv).s1ef / SI.pt (s6Of iv).deltaB).hi : ℝ) / 2 ^ Q +
        ((SI.pt (s5Of iv).cQs / (SI.pt (s5Of iv).llo[3]! - SI.pt (s5Of iv).taus) +
          SI.pt ((SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).llo[3]! - SI.pt (s5Of iv).taus)) /
            SI.pt (s6Of iv).deltaB).hi).hi : ℝ) / 2 ^ Q := by
    have e : thBOf iv = (SI.pt (resBR (s3Of iv)) / (s6Of iv).s1ef / SI.pt (s6Of iv).deltaB).hi +
        (SI.pt (s5Of iv).cQs / (SI.pt (s5Of iv).llo[3]! - SI.pt (s5Of iv).taus) +
          SI.pt ((SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).llo[3]! - SI.pt (s5Of iv).taus)) /
            SI.pt (s6Of iv).deltaB).hi).hi := ethB
    rw [e]
    push_cast
    ring
  intro y hy
  rw [infDist_eq_norm_sub_proj W y]
  refine le_trans (subspace_gap_trans _ V W hab hbc hb0 y hy) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simp only [Nat.cast_ofNat] at htr2 hthB ⊢
  linarith

/-- ★ **S6** (route A, stmt_S6_angles4i) for the small-J core c -/
theorem S6i_holds (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5) :
    stmt_S6_angles4i := by
  intro iv hH hX hfr hpt hgp htr hs1 hs2 hord han t ht
  obtain ⟨hsg, hth, hpair⟩ := single_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  exact ⟨gram_pt h1 hH hfr ht, hsg, block_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord han ht, hth, hpair⟩

/-- ★ **S6** (route A), closed: S0b, S1, S2 and the S4 rows are proved -/
theorem S6i_of (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S6_angles4i :=
  S6i_holds h0b h1 (CL3.S2_of h0b h0c h1) h4

end G2Num.CertSJ3Y.P6

#print axioms G2Num.CertSJ3Y.P6.S6i_of
