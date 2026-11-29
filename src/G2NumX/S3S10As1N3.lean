/-
G2NumX.S3S10As1N3 (kernel-only; generated from G2NumX.S3S10As1M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10As1M used by S10. Hand blocks
scripts/n3s10hand/S3S10As1N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10As1M.
-/
import G2NumX.S3S10As1M
import G2NumX.S3S10Dp2N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- **the stage facts at t** (s3PtN3) from the named stage statements S5 (schur5), S6 (angles5) and D8 (vertLeak) -/
theorem s3_pt_ofN3 (h5 : stmt_S5_schur5_3) (h6 : stmt_S6_angles5_3) (hvL : stmt_S5_vertLeak_3) {iv : IvData} (hC2 : HypC2_3 iv)
    (hX : XOK iv) (hF : frameOk iv = true) (hG : gapsOk iv = true) (hT : truncOk iv = true) (hS1 : schurOk1 iv = true)
    (hS2 : schurOk2 iv = true) (hA : angleOk iv = true) (hO : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    s3PtN3 iv t := by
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
theorem s3_cxl_posN3 {iv : IvData} (hC2 : HypC2_3 iv) (htc : (tcC iv).ok = true) {s : ItSt} {data0 : Array CData}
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
  have hbx : ∀ j < II + 2, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j _ => by exact_mod_cast s3_bx_nonnegIR3 hC2 s j
  have hge := trel_ge iv s hllo hu0b hr (Qb_nonnegIR3 hC2.1 htc) hebs hbx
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
    mul_nonneg (pow_nonneg hρ0 _) (div_nonneg (mul_nonneg (Qb_nonnegIR3 hC2.1 htc) hebs)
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

end G2Num.Cert5c
