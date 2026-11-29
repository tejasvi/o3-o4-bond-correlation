/- patched from CertS5iH.lean d07d461b with (3 replacements) -/
/- generated from G2Num.SJ4.CertS5iH 242a1d8d (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS5iH (S5 of the small-J cert chain, N = 4, route (A)): stmt_S5_schur4i of G2SJ.Spec4i.
S5_main (CertS5H) gives every conjunct except the upper end eig_k(X~) ≤ lhi_k; lhi_pt adds it: eig_k(X~) ≤ ρ_k + kt_k (the
S3 Temple bound) ≤ ρ_k + radT_k/2^Q, and lamT_k = addball(frRho_k, radT_k) holds ρ_k + radT_k/2^Q at t, so it is at most
upper(lamT_k)/2^Q = lhi_k/2^Q. S5i_closed discharges the stage hypotheses by the closed S0b, S1, S2 and S4 rows.
-/
import G2Num.SJ3Y.CertS5H
import G2SJ.Spec3yi
import G2SJ.ClosedSJ3YdH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P5

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- the upper end: eig_k(X~) ≤ lhi_k/2^Q at every t of a certified interval (k < 4) -/
theorem lhi_pt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    eigR (Xtil iv .S t) k ≤ (((s5Of iv).lhi[k]! : ℤ) : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have he0 : 0 ≤ (s5Of iv).epsVs := IR.s3_epsVs_nonneg h4 hH htr hcR
  have heR : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he0) hQp.le
  have hρ := P3.rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht
  have hm := abs_le.mp ((P3.s3_core h0b h1 h2 hH hfr hpt hgp (P3.sepOk_of_X hX) ht hρ k hk).1)
  have hkt : eigR (Xtil iv .S t) k - rhoR iv k t ≤ ktR iv k := hm.2
  obtain ⟨hden, hgap⟩ := IR.s3_gaps hgp
  obtain ⟨-, hrl⟩ := IR.s3_schur1 hs1
  have hr : tausOf iv < (s5Of iv).rlo[k]! := hrl k hk
  have hrad := radT_bound iv (hgap k hk) (hden k hk) hr
  have htr0 := trR_nonneg hr
  have hr0 : 0 ≤ radT iv k := IR.s3_lamT_r_nonneg hgp hs1 he0 hk
  have hr0' : (0 : ℝ) ≤ (radT iv k : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hr0) hQp.le
  have hmem : TMMemAt (lamTOf iv k) t (rhoR iv k t + (radT iv k : ℝ) / 2 ^ Q) := by
    rw [lamT_eq iv hk]
    refine memAt_ball (h1 iv hH hfr k hk).2.1 ht ?_
    rw [show rhoR iv k t + (radT iv k : ℝ) / 2 ^ Q - rhoR iv k t = (radT iv k : ℝ) / 2 ^ Q by ring,
      abs_of_nonneg hr0', div_mul_cancel₀ _ hQp.ne']
  have hup := IR.s3_le_upper_at hmem ht
  have e : (s5Of iv).lhi[k]! = TM.upper (ctxOf iv) (lamTOf iv k) := (P14.llo_eq iv hk).2
  rw [e]
  linarith

/-- ★ **S5** (route A, stmt_S5_schur4i) for the small-J core c -/
theorem S5i_holds (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5) :
    stmt_S5_schur4i := by
  intro iv hH hX hfr hpt hgp htr hs1 _hs2 hord
  obtain ⟨hA, hB, hC⟩ := S5_main h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord
  refine ⟨hA, hB, fun t ht => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hC t ht
  exact ⟨c1, c2, fun k hk => ⟨c3 k hk, lhi_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht hk⟩⟩

/-- ★ **S5** (route A), closed: S0b, S1, S2 and the S4 rows are proved -/
theorem S5i_of (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) :
    stmt_S5_schur4i :=
  S5i_holds h0b h1 (CL3.S2_of h0b h0c h1) h4

end G2Num.CertSJ3Y.P5

#print axioms G2Num.CertSJ3Y.P5.S5i_of
