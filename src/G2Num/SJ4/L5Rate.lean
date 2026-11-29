/- generated (mode n2s4c) from L5Rate.lean 880867b1 -/
/-
G2Num.SJ4.L5Rate (kernel-only; L5.1 for core 5c, model 4, third part): the calculus of the rate r_l = k_l'/k_l for N = 4, in the closed
forms that besselTab evaluates. u = k_{l+1}/k_l (increasing: G2S2 kConc_ratio_strictMonoOn), w = u/J (decreasing: w' < 0 is the
Turán inequality k_l k_{l+2} < k_{l+1}², from the three-term recurrence and the Wronskian of level l + 1, G2S2 wronskF_pos), the
Riccati derivative u' = 1 - (2l+3) w - u², w' = (1 - (2l+4) w - u²)/J, u'' = -(2l+3) w' - 2u u', w'' = (u'' - 2w')/J,
u''' = -(2l+3) w'' - 2u'² - 2u u'', and r = l/J + u (G2S2 kConc_logDeriv_eq), r' = -l/J² + u', r'' = 2l/J³ + u'', r''' = -6l/J⁴ + u'''.
-/
import G2S2.Ratio
import G2S4a.ZonalSum

noncomputable section
open Real Set Filter

namespace G2Num.CertSJ4.L5

open G2Kernel G2S4a

/-- u = k_{l+1}/k_l -/
def uF (l : ℕ) (J : ℝ) : ℝ := kConc 4 (l + 1) J / kConc 4 l J
/-- w = u/J -/
def wF (l : ℕ) (J : ℝ) : ℝ := uF l J / J
/-- u' -/
def U1F (l : ℕ) (J : ℝ) : ℝ := 1 - (2 * (l : ℝ) + 3) * wF l J - uF l J * uF l J
/-- w' -/
def W1F (l : ℕ) (J : ℝ) : ℝ := (1 - (2 * (l : ℝ) + 4) * wF l J - uF l J * uF l J) * J⁻¹
/-- u'' -/
def U2F (l : ℕ) (J : ℝ) : ℝ := -((2 * (l : ℝ) + 3) * W1F l J) - 2 * uF l J * U1F l J
/-- w'' -/
def W2F (l : ℕ) (J : ℝ) : ℝ := (U2F l J - 2 * W1F l J) * J⁻¹
/-- u''' -/
def U3F (l : ℕ) (J : ℝ) : ℝ := -((2 * (l : ℝ) + 3) * W2F l J) - 2 * U1F l J * U1F l J - 2 * uF l J * U2F l J

theorem hasDerivAt_kConc4 (l : ℕ) (J : ℝ) : HasDerivAt (kConc 4 l) (deriv (kConc 4 l) J) J := by
  rw [kConc_eq_kSer]; exact (differentiable_kSer (by norm_num) l 0 J).hasDerivAt

theorem hasDerivAt_uF (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (uF l) (U1F l J) J := by
  have hk := kConc_pos (N := 4) (by norm_num) l hJ
  have h : HasDerivAt (uF l) ((deriv (kConc 4 (l + 1)) J * kConc 4 l J - kConc 4 (l + 1) J * deriv (kConc 4 l) J) /
      kConc 4 l J ^ 2) J := (hasDerivAt_kConc4 (l + 1) J).div (hasDerivAt_kConc4 l J) hk.ne'
  refine h.congr_deriv ?_
  have d1 := kConc_deriv_mul 4 (by norm_num) l J
  have d2 := kConc_succ_deriv_mul 4 (by norm_num) l J
  push_cast at d2
  have e0 : deriv (kConc 4 l) J = ((l : ℝ) * kConc 4 l J + J * kConc 4 (l + 1) J) / J := by
    field_simp; linarith [d1]
  have e1 : deriv (kConc 4 (l + 1)) J = (J * kConc 4 l J - ((l : ℝ) + 3) * kConc 4 (l + 1) J) / J := by
    field_simp; linarith [d2]
  rw [e0, e1]
  unfold U1F wF uF
  first | (field_simp; ring) | field_simp | ring

theorem hasDerivAt_wF (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (wF l) (W1F l J) J := by
  have h : HasDerivAt (wF l) ((U1F l J * J - uF l J * 1) / J ^ 2) J := (hasDerivAt_uF l hJ).div (hasDerivAt_id' J) hJ.ne'
  refine h.congr_deriv ?_
  unfold W1F U1F wF
  first | (field_simp; ring) | field_simp | ring

theorem hasDerivAt_U1F (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (U1F l) (U2F l J) J := by
  have hu := hasDerivAt_uF l hJ
  have hw := hasDerivAt_wF l hJ
  have h : HasDerivAt (U1F l) (0 - (2 * (l : ℝ) + 3) * W1F l J - (U1F l J * uF l J + uF l J * U1F l J)) J :=
    ((hasDerivAt_const J (1 : ℝ)).sub (hw.const_mul (2 * (l : ℝ) + 3))).sub (hu.mul hu)
  refine h.congr_deriv ?_
  unfold U2F; ring

theorem hasDerivAt_W1F (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (W1F l) (W2F l J) J := by
  have hu := hasDerivAt_uF l hJ
  have hw := hasDerivAt_wF l hJ
  have hA : HasDerivAt (fun y => 1 - (2 * (l : ℝ) + 4) * wF l y - uF l y * uF l y)
      (0 - (2 * (l : ℝ) + 4) * W1F l J - (U1F l J * uF l J + uF l J * U1F l J)) J :=
    ((hasDerivAt_const J (1 : ℝ)).sub (hw.const_mul (2 * (l : ℝ) + 4))).sub (hu.mul hu)
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(J ^ 2)⁻¹) J := hasDerivAt_inv hJ.ne'
  have h : HasDerivAt (W1F l) ((0 - (2 * (l : ℝ) + 4) * W1F l J - (U1F l J * uF l J + uF l J * U1F l J)) * J⁻¹ +
      (1 - (2 * (l : ℝ) + 4) * wF l J - uF l J * uF l J) * (-(J ^ 2)⁻¹)) J := hA.mul hinv
  refine h.congr_deriv ?_
  unfold W2F U2F W1F U1F wF
  first | (field_simp; ring) | field_simp | ring

theorem hasDerivAt_U2F (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (U2F l) (U3F l J) J := by
  have hu := hasDerivAt_uF l hJ
  have hU1 := hasDerivAt_U1F l hJ
  have hW1 := hasDerivAt_W1F l hJ
  have h : HasDerivAt (U2F l) (-((2 * (l : ℝ) + 3) * W2F l J) - (2 * U1F l J * U1F l J + 2 * uF l J * U2F l J)) J :=
    (hW1.const_mul (2 * (l : ℝ) + 3)).neg.sub ((hu.const_mul 2).mul hU1)
  refine h.congr_deriv ?_
  unfold U3F; ring

/-! ### the rate and its derivatives -/

theorem rate_eq (l : ℕ) {J : ℝ} (hJ : 0 < J) : rate 4 l J = (l : ℝ) * J⁻¹ + uF l J := by
  unfold rate uF
  rw [kConc_logDeriv_eq 4 (by norm_num) l hJ]
  ring

theorem hasDerivAt_rate (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (rate 4 l) (-((l : ℝ) * J⁻¹ * J⁻¹) + U1F l J) J := by
  have h1 := ((hasDerivAt_inv hJ.ne').const_mul (l : ℝ)).add (hasDerivAt_uF l hJ)
  have h2 := h1.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hJ) (fun y hy => rate_eq l (mem_Ioi.mp hy)))
  refine h2.congr_deriv ?_
  first | (field_simp; ring) | field_simp | ring

theorem deriv_rate (l : ℕ) {J : ℝ} (hJ : 0 < J) : deriv (rate 4 l) J = -((l : ℝ) * J⁻¹ * J⁻¹) + U1F l J :=
  (hasDerivAt_rate l hJ).deriv

theorem hasDerivAt_rate1 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (rate 4 l)) (2 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ + U2F l J) J := by
  have hi := hasDerivAt_inv hJ.ne'
  have h1 := (((hi.const_mul (l : ℝ)).mul hi).neg).add (hasDerivAt_U1F l hJ)
  have h2 := h1.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hJ) (fun y hy => deriv_rate l (mem_Ioi.mp hy)))
  refine h2.congr_deriv ?_
  first | (field_simp; ring) | field_simp | ring

theorem deriv_rate1 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    deriv (deriv (rate 4 l)) J = 2 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ + U2F l J :=
  (hasDerivAt_rate1 l hJ).deriv

theorem hasDerivAt_rate2 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (deriv (rate 4 l))) (-(6 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ * J⁻¹) + U3F l J) J := by
  have hi := hasDerivAt_inv hJ.ne'
  have h1 := ((((hi.const_mul (2 * (l : ℝ))).mul hi).mul hi)).add (hasDerivAt_U2F l hJ)
  have h2 := h1.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hJ) (fun y hy => deriv_rate1 l (mem_Ioi.mp hy)))
  refine h2.congr_deriv ?_
  simp only [Pi.mul_apply]
  first | (field_simp; ring) | field_simp | ring

theorem deriv_rate2 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    deriv (deriv (deriv (rate 4 l))) J = -(6 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ * J⁻¹) + U3F l J :=
  (hasDerivAt_rate2 l hJ).deriv

/-! ### monotonicity of u and w -/

theorem uF_strictMonoOn (l : ℕ) : StrictMonoOn (uF l) (Ioi 0) := kConc_ratio_strictMonoOn 4 (by norm_num) l

/-- the Turán inequality k_l k_{l+2} < k_{l+1}² (N = 4) -/
theorem turan4 (l : ℕ) {J : ℝ} (hJ : 0 < J) : kConc 4 l J * kConc 4 (l + 2) J < kConc 4 (l + 1) J ^ 2 := by
  have hW : 0 < J ^ 3 * (kConc 4 (l + 1) J * kConc 4 (l + 1) J - kConc 4 (l + 2) J * kConc 4 (l + 2) J) -
      (2 * ((l + 1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + 1) * J ^ 2 * kConc 4 (l + 1) J * kConc 4 (l + 2) J := wronskF_pos 2 (l + 1) hJ
  push_cast at hW
  have h3 := kConc_three_term 4 (by norm_num) l J
  push_cast at h3
  have hk1 := kConc_pos (N := 4) (by norm_num) (l + 1) hJ
  have hk2 := kConc_pos (N := 4) (by norm_num) (l + 2) hJ
  set a := kConc 4 l J
  set b := kConc 4 (l + 1) J
  set c := kConc 4 (l + 2) J
  have e1 : 0 < J * (b * b - c * c) - (2 * (l : ℝ) + 5) * b * c := by
    have e : J ^ 3 * (b * b - c * c) - (2 * ((l : ℝ) + 1) + 2 + 1) * J ^ 2 * b * c =
        J ^ 2 * (J * (b * b - c * c) - (2 * (l : ℝ) + 5) * b * c) := by ring
    rw [e] at hW
    exact pos_of_mul_pos_right hW (by positivity)
  have e2 : J * (b ^ 2 - a * c) = J * (b * b - c * c) - (2 * (l : ℝ) + 4) * b * c := by
    linear_combination (-c) * h3
  have e3 : 0 < J * (b ^ 2 - a * c) := by rw [e2]; nlinarith [mul_pos hk1 hk2]
  have := pos_of_mul_pos_right e3 hJ.le
  linarith

theorem W1F_neg (l : ℕ) {J : ℝ} (hJ : 0 < J) : W1F l J < 0 := by
  have ht := turan4 l hJ
  have h3 := kConc_three_term 4 (by norm_num) l J
  push_cast at h3
  have hk0 := kConc_pos (N := 4) (by norm_num) l hJ
  unfold W1F wF uF
  set a := kConc 4 l J
  set b := kConc 4 (l + 1) J
  set c := kConc 4 (l + 2) J
  have e1 : 1 - (2 * (l : ℝ) + 4) * (b / a / J) - b / a * (b / a) =
      (J * a ^ 2 - (2 * (l : ℝ) + 4) * a * b - J * b ^ 2) / (J * a ^ 2) := by
    first | (field_simp; ring) | field_simp | ring
  have e2 : J * a ^ 2 - (2 * (l : ℝ) + 4) * a * b - J * b ^ 2 = J * (a * c - b ^ 2) := by
    linear_combination a * h3
  rw [e1, e2]
  apply mul_neg_of_neg_of_pos
  · apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  · positivity

theorem wF_strictAntiOn (l : ℕ) : StrictAntiOn (wF l) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_wF l (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    rw [(hasDerivAt_wF l hx).deriv]
    exact W1F_neg l hx

end G2Num.CertSJ4.L5
