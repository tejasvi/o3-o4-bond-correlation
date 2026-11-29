/-
G2NumX.S3S10As2N3 (kernel-only; generated from G2NumX.S3S10As2M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10As2M used by S10. Hand blocks
scripts/n3s10hand/S3S10As2N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10As2M.
-/
import G2NumX.S3S10As2M
import G2NumX.S3S10As1N3F
import G2NumX.S3S10As2N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- **the eps bound of a class**: ‖eT(φ_1, T^k b)‖ ≤ min(neps, geo p) + dy for k = p < II + 1 (class from L1 = s.1[p]),
geo(II + 1) + dy for every k ≥ II + 1 at p = II + 1 -/
theorem s3_nepsN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t) {typ p : ℕ} {LE : VT} {d0 : CData}
    (hcd : classDataOf iv s (typ, p, s.1[p]!, LE) = some d0) {k : ℕ}
    (hk : (p < II + 1 ∧ k = p) ∨ (p = II + 1 ∧ II + 1 ≤ k)) :
    ‖eT (phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ k) (bvec 3 (J0F iv + t)))‖ ≤
      (((if p = II + 1 then geoOfF iv s data0 (II + 1) else min d0.neps (geoOfF iv s data0 p)) + dyOfF iv s data0 : ℤ) : ℝ) /
        2 ^ Q := by
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  obtain ⟨hg, hdev⟩ := s3_epsPosN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hσ : sigF3 iv 0 t * sigF3 iv 0 t = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  obtain ⟨hu0b, hkt, hk0, -, -, -⟩ := s3_tcoIR3F htco
  have hdy : (0 : ℝ) ≤ (dyOfF iv s data0 : ℝ) / 2 ^ Q :=
    div_nonneg (by exact_mod_cast s3_dy_nonnegIR3F (s3_trel_nonnegIR3F hC2 htc s htl ht0 hu0b) hkt hk0) hQ0.le
  rw [← s3_eT_sig hσ]
  rcases hk with ⟨hp, rfl⟩ | ⟨rfl, hk⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Int.cast_add, Int.cast_min, add_div, ← min_div_div_right hQ0.le]
    have hgk := hg k
    rw [min_eq_left (by omega)] at hgk
    have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok k (by omega)
    obtain ⟨-, hE⟩ := class_epsN3 h0 hC2 hF hcd hφi ht _ (hpt.2.2.2.2.2.1)
    have h1 := norm_sub_norm_le (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ k) (bvec 3 (J0F iv + t))))
      (eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t k))
    have hE' : ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t k)‖ ≤ (d0.neps : ℝ) / 2 ^ Q := hE
    have h2 := hdev k (by omega)
    have := le_min (show ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ k) (bvec 3 (J0F iv + t)))‖ -
      (dyOfF iv s data0 : ℝ) / 2 ^ Q ≤ (d0.neps : ℝ) / 2 ^ Q by linarith)
      (show ‖eT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ k) (bvec 3 (J0F iv + t)))‖ -
      (dyOfF iv s data0 : ℝ) / 2 ^ Q ≤ (geoOfF iv s data0 k : ℝ) / 2 ^ Q by linarith)
    linarith
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Int.cast_add, add_div]
    have hgk := hg k
    rw [min_eq_right hk] at hgk
    linarith



end G2Num.Cert5c
