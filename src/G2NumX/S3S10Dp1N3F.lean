/-
G2NumX.S3S10Dp1N3 (kernel-only; generated from G2NumX.S3S10Dp1M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Dp1M used by S10. Hand blocks
scripts/n3s10hand/S3S10Dp1N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Dp1M.
-/
import G2NumX.S3S10Dp1M
import G2NumX.S3S10Vt4bN3F
import G2NumX.S3S10Dp1N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s3_deepOf_specN3F {iv : IvData} {s : ItSt} {data : Array CData} {arep a am' η : Int}
    (h : deepOfF iv s data arep = some (a, am', η)) :
    0 < (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOfF iv s data))).lo ∧
    a = ((SI.pt arep - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOfF iv s data))) /
      (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOfF iv s data)))).lo - umul (lhiOf iv 0) (dyOfF iv s data) ∧
    am' = a - umul (lhiOf iv 0) (edvOfF iv s data) ∧ 0 < am' ∧ 0 < a ∧
    η = (SI.pt (lhiOf iv 0) * SI.pt (edvOfF iv s data) / SI.pt am' *
      SI.pt (SI.one + SI.pt (yvOfF iv s data) * SI.pt (lhiOf iv 0) / SI.pt am' +
        SI.pt (lhiOf iv 0) * (SI.pt (yvOfF iv s data) + SI.pt (edvOfF iv s data)) / SI.pt am' +
        SI.pt (yvOfF iv s data) * SI.pt (lhiOf iv 0) / SI.pt am' +
        SI.pt (yvOfF iv s data) * SI.pt (yvOfF iv s data) * SI.pt (lhiOf iv 0) * SI.pt (lhiOf iv 0) *
          (SI.smulN 2 (SI.pt a) + SI.pt (lhiOf iv 0) * SI.pt (edvOfF iv s data)) / SI.pt a / SI.pt a / SI.pt am').hi).hi := by
  unfold deepOfF at h
  simp only at h
  split_ifs at h with hc1 hc2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨?_, rfl, rfl, ?_, ?_, rfl⟩
  · by_contra hn; exact hc1 (by simp [hn])
  · by_contra hn; exact hc2 (by simp [not_lt.mp hn])
  · by_contra hn; exact hc2 (by simp [not_lt.mp hn])

theorem s3_deepFoldN3F {iv : IvData} {s : ItSt} {data : Array CData} {etav av amv : Int}
    (h : deepFoldOfF iv s data = some (etav, av, amv)) {d : CData} (hd : d ∈ data.toList) {r : Int}
    (hr : d.arep = some r) :
    ∃ a am' η, deepOfF iv s data r = some (a, am', η) ∧ η ≤ etav ∧ av ≤ a ∧ amv ≤ am' := by
  unfold deepFoldOfF at h
  generalize deepOfF iv s data = F at h ⊢
  refine (s3_foldlM_gen (P := fun acc d => ∀ r, d.arep = some r → ∃ a am' η, F r = some (a, am', η) ∧
    η ≤ acc.1 ∧ acc.2.1 ≤ a ∧ acc.2.2 ≤ am') (fun acc d acc' h1 => s3_fold_step F acc acc' d h1) ?_ _ _ _ h).2.2.2 d hd r hr
  intro acc acc' d hP h1 h2 h3 r hr
  obtain ⟨a, am', η, hdo, k1, k2, k3⟩ := hP r hr
  exact ⟨a, am', η, hdo, le_trans k1 h1, le_trans h2 k2, le_trans h3 k3⟩


theorem s3_edv_geN3F {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < deneOfF iv s data) :
    2 * (1 + (eps0fOfF iv s data : ℝ) / 2 ^ Q) * (((r21POf iv II + r21POf iv (II + 1) : ℤ) : ℝ) / 2 ^ Q) *
      ((eps0fOfF iv s data : ℝ) / 2 ^ Q) / ((deneOfF iv s data : ℝ) / 2 ^ Q) ≤ (edvOfF iv s data : ℝ) / 2 ^ Q := by
  have he : edvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) *
      SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data)).hi := rfl
  have he' : edvOfF iv s data = (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) *
      SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data)).hi :=
    congrFun (congrFun (congrFun he iv) s) data
  rw [he']
  exact s3_ed_gen _ _ _ hd

theorem s3_yv_eqN3F (iv : IvData) (s : ItSt) (data : Array CData) :
    (yvOfF iv s data : ℝ) / 2 ^ Q = 1 + (geoOfF iv s data II : ℝ) / 2 ^ Q + (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  unfold yvOfF; push_cast; rw [add_div, add_div, SQ_cast, div_self hQ0.ne']

theorem s3_bx_trelN3F {iv : IvData} (hC2 : HypC2_3 iv) (htc : (tcC iv).ok = true) (s : ItSt)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (hu0b : 0 < u0bOfF iv) :
    (bxOf iv s II : ℝ) / lloOf iv 0 ≤ (trelOfF iv s : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hρ1 := rho_ge_one htl ht0
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q by linarith) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hQb := Qb_nonnegIR3 hC2.1 htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (s3_inI_zero iv))
  have hbx : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonnegIR3 hC2 s j
  have h := trel_geF iv s hllo hu0b hr0 hQb hebs (fun j _ => hbx j)
  have hu0b' : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hE0 : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) :=
    div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le
  have hc : ∀ j, (0 : ℝ) ≤ (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) j := fun j => div_nonneg (hbx j) hl'.le
  have hm := truncE_mono hρ1 hE0 hc (II + 2) (show II + 1 ≤ II + 2 by omega)
  have hE := truncE_nonneg (div_nonneg hr0 hQ0.le) hE0 hc II
  have hstep : (bxOf iv s II : ℝ) / lloOf iv 0 ≤ truncE ((rhoOf iv : ℝ) / 2 ^ Q)
      (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv)) (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 1) := by
    show _ ≤ (rhoOf iv : ℝ) / 2 ^ Q * truncE _ _ _ II + (bxOf iv s II : ℝ) / lloOf iv 0
    have := mul_nonneg (div_nonneg hr0 hQ0.le) hE
    linarith
  linarith

end G2Num.Cert5c
