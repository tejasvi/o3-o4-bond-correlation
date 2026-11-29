/-
G2NumX.N3Rate (L5.1 for core 5c, model 3, second part): `bessel_r3_holds : stmt_bessel_r3` and
`bessel_J0_3_holds : stmt_bessel_J0_3`. The calculus of the rate r_l = k_l'/k_l for N = 3 in the closed forms that besselTab
evaluates for model 3: u = k_{l+1}/k_l (increasing), w = u/J (decreasing: the Turán inequality k_l k_{l+2} < k_{l+1}² from the
three-term recurrence and the Wronskian of level l + 1, G2S2 wronskF_pos 1), u' = 1 - (2l+2) w - u², w' = (1 - (2l+3) w - u²)/J,
u'' = -(2l+2) w' - 2u u', w'' = (u'' - 2w')/J, u''' = -(2l+2) w'' - 2u'² - 2u u'', r = l/J + u and its derivatives. Model 3 data
are k_l themselves, so the endpoint ratios enclose u directly. Template: L5Rate / L5BesselR / L5BesselJ0 (model 4).
-/
import G2Num.L5BesselR
import G2NumX.N3Bessel

set_option autoImplicit false

noncomputable section
open Real Set Filter

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-! ### the rate calculus for N = 3 -/

/-- u = k_{l+1}/k_l (N = 3) -/
def uF3 (l : ℕ) (J : ℝ) : ℝ := kConc 3 (l + 1) J / kConc 3 l J
/-- w = u/J -/
def wF3 (l : ℕ) (J : ℝ) : ℝ := uF3 l J / J
/-- u' -/
def U1F3 (l : ℕ) (J : ℝ) : ℝ := 1 - (2 * (l : ℝ) + 2) * wF3 l J - uF3 l J * uF3 l J
/-- w' -/
def W1F3 (l : ℕ) (J : ℝ) : ℝ := (1 - (2 * (l : ℝ) + 3) * wF3 l J - uF3 l J * uF3 l J) * J⁻¹
/-- u'' -/
def U2F3 (l : ℕ) (J : ℝ) : ℝ := -((2 * (l : ℝ) + 2) * W1F3 l J) - 2 * uF3 l J * U1F3 l J
/-- w'' -/
def W2F3 (l : ℕ) (J : ℝ) : ℝ := (U2F3 l J - 2 * W1F3 l J) * J⁻¹
/-- u''' -/
def U3F3 (l : ℕ) (J : ℝ) : ℝ := -((2 * (l : ℝ) + 2) * W2F3 l J) - 2 * U1F3 l J * U1F3 l J - 2 * uF3 l J * U2F3 l J

theorem hasDerivAt_kConc3 (l : ℕ) (J : ℝ) : HasDerivAt (kConc 3 l) (deriv (kConc 3 l) J) J := by
  rw [kConc_eq_kSer]; exact (differentiable_kSer (by norm_num) l 0 J).hasDerivAt

theorem hasDerivAt_uF3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (uF3 l) (U1F3 l J) J := by
  have hk := kConc_pos (N := 3) (by norm_num) l hJ
  have h : HasDerivAt (uF3 l) ((deriv (kConc 3 (l + 1)) J * kConc 3 l J - kConc 3 (l + 1) J * deriv (kConc 3 l) J) /
      kConc 3 l J ^ 2) J := (hasDerivAt_kConc3 (l + 1) J).div (hasDerivAt_kConc3 l J) hk.ne'
  refine h.congr_deriv ?_
  have d1 := kConc_deriv_mul 3 (by norm_num) l J
  have d2 := kConc_succ_deriv_mul 3 (by norm_num) l J
  push_cast at d2
  have e0 : deriv (kConc 3 l) J = ((l : ℝ) * kConc 3 l J + J * kConc 3 (l + 1) J) / J := by
    field_simp; linarith [d1]
  have e1 : deriv (kConc 3 (l + 1)) J = (J * kConc 3 l J - ((l : ℝ) + 2) * kConc 3 (l + 1) J) / J := by
    field_simp; linarith [d2]
  rw [e0, e1]
  unfold U1F3 wF3 uF3
  field_simp
  ring

theorem hasDerivAt_wF3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (wF3 l) (W1F3 l J) J := by
  have h : HasDerivAt (wF3 l) ((U1F3 l J * J - uF3 l J * 1) / J ^ 2) J :=
    (hasDerivAt_uF3 l hJ).div (hasDerivAt_id' J) hJ.ne'
  refine h.congr_deriv ?_
  unfold W1F3 U1F3 wF3
  field_simp
  ring

theorem hasDerivAt_U1F3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (U1F3 l) (U2F3 l J) J := by
  have hu := hasDerivAt_uF3 l hJ
  have hw := hasDerivAt_wF3 l hJ
  have h : HasDerivAt (U1F3 l) (0 - (2 * (l : ℝ) + 2) * W1F3 l J - (U1F3 l J * uF3 l J + uF3 l J * U1F3 l J)) J :=
    ((hasDerivAt_const J (1 : ℝ)).sub (hw.const_mul (2 * (l : ℝ) + 2))).sub (hu.mul hu)
  refine h.congr_deriv ?_
  unfold U2F3; ring

theorem hasDerivAt_W1F3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (W1F3 l) (W2F3 l J) J := by
  have hu := hasDerivAt_uF3 l hJ
  have hw := hasDerivAt_wF3 l hJ
  have hA : HasDerivAt (fun y => 1 - (2 * (l : ℝ) + 3) * wF3 l y - uF3 l y * uF3 l y)
      (0 - (2 * (l : ℝ) + 3) * W1F3 l J - (U1F3 l J * uF3 l J + uF3 l J * U1F3 l J)) J :=
    ((hasDerivAt_const J (1 : ℝ)).sub (hw.const_mul (2 * (l : ℝ) + 3))).sub (hu.mul hu)
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(J ^ 2)⁻¹) J := hasDerivAt_inv hJ.ne'
  have h : HasDerivAt (W1F3 l) ((0 - (2 * (l : ℝ) + 3) * W1F3 l J - (U1F3 l J * uF3 l J + uF3 l J * U1F3 l J)) * J⁻¹ +
      (1 - (2 * (l : ℝ) + 3) * wF3 l J - uF3 l J * uF3 l J) * (-(J ^ 2)⁻¹)) J := hA.mul hinv
  refine h.congr_deriv ?_
  unfold W2F3 U2F3 W1F3 U1F3 wF3
  field_simp
  ring

theorem hasDerivAt_U2F3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (U2F3 l) (U3F3 l J) J := by
  have hu := hasDerivAt_uF3 l hJ
  have hU1 := hasDerivAt_U1F3 l hJ
  have hW1 := hasDerivAt_W1F3 l hJ
  have h : HasDerivAt (U2F3 l) (-((2 * (l : ℝ) + 2) * W2F3 l J) - (2 * U1F3 l J * U1F3 l J + 2 * uF3 l J * U2F3 l J)) J :=
    (hW1.const_mul (2 * (l : ℝ) + 2)).neg.sub ((hu.const_mul 2).mul hU1)
  refine h.congr_deriv ?_
  unfold U3F3; ring

theorem rate3_eq (l : ℕ) {J : ℝ} (hJ : 0 < J) : rate 3 l J = (l : ℝ) * J⁻¹ + uF3 l J := by
  unfold rate uF3
  rw [kConc_logDeriv_eq 3 (by norm_num) l hJ]
  ring

theorem hasDerivAt_rate3 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (rate 3 l) (-((l : ℝ) * J⁻¹ * J⁻¹) + U1F3 l J) J := by
  have h1 := ((hasDerivAt_inv hJ.ne').const_mul (l : ℝ)).add (hasDerivAt_uF3 l hJ)
  have h2 := h1.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hJ) (fun y hy => rate3_eq l (mem_Ioi.mp hy)))
  refine h2.congr_deriv ?_
  field_simp

theorem deriv_rate3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : deriv (rate 3 l) J = -((l : ℝ) * J⁻¹ * J⁻¹) + U1F3 l J :=
  (hasDerivAt_rate3 l hJ).deriv

theorem hasDerivAt_rate3_1 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (rate 3 l)) (2 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ + U2F3 l J) J := by
  have hi := hasDerivAt_inv hJ.ne'
  have h1 := (((hi.const_mul (l : ℝ)).mul hi).neg).add (hasDerivAt_U1F3 l hJ)
  have h2 := h1.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hJ) (fun y hy => deriv_rate3 l (mem_Ioi.mp hy)))
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem deriv_rate3_1 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    deriv (deriv (rate 3 l)) J = 2 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ + U2F3 l J :=
  (hasDerivAt_rate3_1 l hJ).deriv

theorem hasDerivAt_rate3_2 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (deriv (rate 3 l))) (-(6 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ * J⁻¹) + U3F3 l J) J := by
  have hi := hasDerivAt_inv hJ.ne'
  have h1 := ((((hi.const_mul (2 * (l : ℝ))).mul hi).mul hi)).add (hasDerivAt_U2F3 l hJ)
  have h2 := h1.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hJ) (fun y hy => deriv_rate3_1 l (mem_Ioi.mp hy)))
  refine h2.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem deriv_rate3_2 (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    deriv (deriv (deriv (rate 3 l))) J = -(6 * (l : ℝ) * J⁻¹ * J⁻¹ * J⁻¹ * J⁻¹) + U3F3 l J :=
  (hasDerivAt_rate3_2 l hJ).deriv

theorem uF3_strictMonoOn (l : ℕ) : StrictMonoOn (uF3 l) (Ioi 0) := kConc_ratio_strictMonoOn 3 (by norm_num) l

/-- the Turán inequality k_l k_{l+2} < k_{l+1}² (N = 3) -/
theorem turan3 (l : ℕ) {J : ℝ} (hJ : 0 < J) : kConc 3 l J * kConc 3 (l + 2) J < kConc 3 (l + 1) J ^ 2 := by
  have hW : 0 < J ^ 2 * (kConc 3 (l + 1) J * kConc 3 (l + 1) J - kConc 3 (l + 2) J * kConc 3 (l + 2) J) -
      (2 * ((l + 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) * J ^ 1 * kConc 3 (l + 1) J * kConc 3 (l + 2) J := wronskF_pos 1 (l + 1) hJ
  push_cast at hW
  have h3 := kConc_three_term 3 (by norm_num) l J
  push_cast at h3
  have hk1 := kConc_pos (N := 3) (by norm_num) (l + 1) hJ
  have hk2 := kConc_pos (N := 3) (by norm_num) (l + 2) hJ
  set a := kConc 3 l J
  set b := kConc 3 (l + 1) J
  set c := kConc 3 (l + 2) J
  have e0 : 0 < J * (J * (b * b - c * c) - (2 * (l : ℝ) + 4) * b * c) := by linarith [hW]
  have e1 : 0 < J * (b * b - c * c) - (2 * (l : ℝ) + 4) * b * c := pos_of_mul_pos_right e0 hJ.le
  have e2 : J * (b ^ 2 - a * c) = J * (b * b - c * c) - (2 * (l : ℝ) + 3) * b * c := by
    linear_combination (-c) * h3
  have e3 : 0 < J * (b ^ 2 - a * c) := by rw [e2]; nlinarith [mul_pos hk1 hk2]
  have := pos_of_mul_pos_right e3 hJ.le
  linarith

theorem W1F3_neg (l : ℕ) {J : ℝ} (hJ : 0 < J) : W1F3 l J < 0 := by
  have ht := turan3 l hJ
  have h3 := kConc_three_term 3 (by norm_num) l J
  push_cast at h3
  have hk0 := kConc_pos (N := 3) (by norm_num) l hJ
  unfold W1F3 wF3 uF3
  set a := kConc 3 l J
  set b := kConc 3 (l + 1) J
  set c := kConc 3 (l + 2) J
  have e1 : 1 - (2 * (l : ℝ) + 3) * (b / a / J) - b / a * (b / a) =
      (J * a ^ 2 - (2 * (l : ℝ) + 3) * a * b - J * b ^ 2) / (J * a ^ 2) := by
    field_simp
  have e2 : J * a ^ 2 - (2 * (l : ℝ) + 3) * a * b - J * b ^ 2 = J * (a * c - b ^ 2) := by
    linear_combination a * h3
  rw [e1, e2]
  apply mul_neg_of_neg_of_pos
  · apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  · positivity

theorem wF3_strictAntiOn (l : ℕ) : StrictAntiOn (wF3 l) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_wF3 l (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    rw [(hasDerivAt_wF3 l hx).deriv]
    exact W1F3_neg l hx

/-! ### enclosures, model 3 -/

/-- the ratio of two model-3 pairs encloses u_l(J) = k_{l+1}(J)/k_l(J) -/
theorem mem_u3_of_pairs {d : PackedData} {J : ℝ} (l : ℕ) (hE : G2Num.Link.PairsEncl 3 (unpackI d) J)
    (hidx : 2 * (l + 1) + 1 < (unpackI d).size) (hJ : 0 < J) :
    ((pairsSI d)[l + 1]! / (pairsSI d)[l]!).Mem (uF3 l J) := by
  have h2 := mem_k3_of_pair (l + 1) hE hidx
  have h1 := mem_k3_of_pair l hE (by omega)
  have hk0 := kConc_pos (N := 3) (by norm_num) l hJ
  have hk1 := kConc_pos (N := 3) (by norm_num) (l + 1) hJ
  have hq : |kConc 3 (l + 1) J / kConc 3 l J| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q := by
    have hu1 : kConc 3 (l + 1) J / kConc 3 l J < 1 := (div_lt_one hk0).mpr (kConc_succ_lt 3 (by norm_num) l hJ)
    rw [abs_of_pos (div_pos hk1 hk0)]
    have hq1 : (1 : ℝ) ≤ 2 ^ Q := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 hq1) hq1
    linarith
  exact SI.mem_div_gen h2 h1 hq

/-- an enclosure of u_l(J) divided by the point J encloses w_l(J) (N = 3) -/
theorem mem_w3_of_u {U : SI} {jQ : ℤ} {J : ℝ} {l : ℕ} (hU : U.Mem (uF3 l J)) (hjQ : (jQ : ℝ) = J * 2 ^ Q)
    (hjpos : 0 < jQ) : (U / SI.pt jQ).Mem (wF3 l J) := by
  have hJm : (SI.pt jQ).Mem J := by
    have := SI.mem_pt jQ
    have e : (jQ : ℝ) / 2 ^ Q = J := by rw [hjQ]; field_simp
    rwa [e] at this
  exact SI.mem_div hU hJm (Or.inl (by show 0 < jQ; exact hjpos))

/-- the rate columns at label l over [jlo, jhi] (model 3) -/
theorem bt_rate_mem3 {jlo jhi : ℤ} {Il Ih : Array SI} {Jl Jh J : ℝ} (l : ℕ)
    (hjl : (jlo : ℝ) = Jl * 2 ^ Q) (hjh : (jhi : ℝ) = Jh * 2 ^ Q) (hJl : 0 < Jl) (hjlo : 0 < jlo) (hjhi : 0 < jhi)
    (hJ1 : Jl ≤ J) (hJ2 : J ≤ Jh)
    (hUl : (Il[l + 1]! / Il[l]!).Mem (uF3 l Jl)) (hUh : (Ih[l + 1]! / Ih[l]!).Mem (uF3 l Jh)) :
    (btR 3 jlo jhi Il Ih l).Mem (rate 3 l J) ∧ (btR1 3 jlo jhi Il Ih l).Mem (deriv (rate 3 l) J) ∧
      (btR2 3 jlo jhi Il Ih l).Mem (deriv (deriv (rate 3 l)) J) ∧
      (btR3 3 jlo jhi Il Ih l).Mem (deriv (deriv (deriv (rate 3 l))) J) := by
  have hJ : 0 < J := lt_of_lt_of_le hJl hJ1
  have hJh : 0 < Jh := lt_of_lt_of_le hJ hJ2
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hx : (btX jlo jhi).Mem J⁻¹ := by
    have hm : (⟨jlo, jhi⟩ : SI).Mem J := by
      constructor
      · show (jlo : ℝ) ≤ J * 2 ^ Q
        rw [hjl]; exact mul_le_mul_of_nonneg_right hJ1 h2Q.le
      · show J * 2 ^ Q ≤ (jhi : ℝ)
        rw [hjh]; exact mul_le_mul_of_nonneg_right hJ2 h2Q.le
    have := SI.mem_inv hm (Or.inl (by show 0 < jlo; exact hjlo))
    rw [one_div] at this
    exact this
  have hnu : btNu 3 l = l := rfl
  have hU : (btU 3 Il Ih l).Mem (uF3 l J) := by
    unfold btU; rw [hnu]
    exact mem_hull_between hUl hUh ((uF3_strictMonoOn l).monotoneOn (Set.mem_Ioi.mpr hJl) (Set.mem_Ioi.mpr hJ) hJ1)
      ((uF3_strictMonoOn l).monotoneOn (Set.mem_Ioi.mpr hJ) (Set.mem_Ioi.mpr hJh) hJ2)
  have hW : (btW 3 jlo jhi Il Ih l).Mem (wF3 l J) := by
    unfold btW; rw [hnu]
    exact mem_hull_between' (mem_w3_of_u hUl hjl hjlo) (mem_w3_of_u hUh hjh hjhi)
      ((wF3_strictAntiOn l).antitoneOn (Set.mem_Ioi.mpr hJ) (Set.mem_Ioi.mpr hJh) hJ2)
      ((wF3_strictAntiOn l).antitoneOn (Set.mem_Ioi.mpr hJl) (Set.mem_Ioi.mpr hJ) hJ1)
  have hc1 : (btC1 3 l).Mem (2 * (l : ℝ) + 2) := by
    have e : (2 * (l : ℝ) + 2) = (((2 * l + 2 : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [e]; exact SI.mem_ofInt _
  have hc2 : (btC2 3 l).Mem (2 * (l : ℝ) + 3) := by
    have e : (2 * (l : ℝ) + 3) = (((2 * l + 3 : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [e]; exact SI.mem_ofInt _
  have hli : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by
    have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
  have hU1 : (btU1 3 jlo jhi Il Ih l).Mem (U1F3 l J) := by
    unfold btU1 U1F3
    exact SI.mem_sub (SI.mem_sub mem_one_SI (SI.mem_mul hc1 hW)) (SI.mem_mul hU hU)
  have hW1 : (btW1 3 jlo jhi Il Ih l).Mem (W1F3 l J) := by
    unfold btW1 W1F3
    exact SI.mem_mul (SI.mem_sub (SI.mem_sub mem_one_SI (SI.mem_mul hc2 hW)) (SI.mem_mul hU hU)) hx
  have hU2 : (btU2 3 jlo jhi Il Ih l).Mem (U2F3 l J) := by
    unfold btU2 U2F3
    exact SI.mem_sub (SI.mem_neg (SI.mem_mul hc1 hW1)) (SI.mem_mul (SI.mem_mul mem_two_SI hU) hU1)
  have hW2 : (btW2 3 jlo jhi Il Ih l).Mem (W2F3 l J) := by
    unfold btW2 W2F3
    exact SI.mem_mul (SI.mem_sub hU2 (SI.mem_mul mem_two_SI hW1)) hx
  have hU3 : (btU3 3 jlo jhi Il Ih l).Mem (U3F3 l J) := by
    unfold btU3 U3F3
    exact SI.mem_sub (SI.mem_sub (SI.mem_neg (SI.mem_mul hc1 hW2)) (SI.mem_mul (SI.mem_mul mem_two_SI hU1) hU1))
      (SI.mem_mul (SI.mem_mul mem_two_SI hU) hU2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold btR; rw [rate3_eq l hJ]
    exact SI.mem_add (SI.mem_mul hli hx) hU
  · unfold btR1; rw [deriv_rate3 l hJ]
    exact SI.mem_add (SI.mem_neg (SI.mem_mul (SI.mem_mul hli hx) hx)) hU1
  · unfold btR2; rw [deriv_rate3_1 l hJ]
    exact SI.mem_add (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul mem_two_SI hli) hx) hx) hx) hU2
  · unfold btR3; rw [deriv_rate3_2 l hJ]
    exact SI.mem_add (SI.mem_neg (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul mem_six_SI hli) hx) hx) hx) hx))
      hU3

/-! ### L5.1, model 3: the rate columns over the interval and the table at J0 -/

theorem bessel_r3_holds : stmt_bessel_r3 := by
  intro iv cf hH l hl J hJ
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, hlo, hhi, _⟩, _, _, hpos, hcf⟩ := hH
  have hAE : cf.AE = iv.L + 59 := by unfold Cfg.AE; omega
  rw [ite_eq_left hmod] at hsz
  obtain ⟨hszl, hszi, _⟩ := hsz
  rw [hmod] at hlo hhi
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  obtain ⟨hJl, hJh⟩ := endpoints_pos he hhe hpos
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have hcols := besselTab_eq iv.model (J0Q iv - hQ iv) (J0Q iv + hQ iv) (pairsSI iv.iLo) (pairsSI iv.iHi) cf.AE
  have hl' : l < cf.AE + 1 := by omega
  unfold BIof
  rw [hcols]
  dsimp only
  rw [getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', hmod]
  have hUl := mem_u3_of_pairs l hlo (by omega) hJl
  have hUh := mem_u3_of_pairs l hhi (by omega) hJh
  exact bt_rate_mem3 l (jlo := J0Q iv - hQ iv) (jhi := J0Q iv + hQ iv) (by push_cast; rw [hcl, hch]; ring)
    (by push_cast; rw [hcl, hch]; ring) hJl hpos (by omega) hJ.1 hJ.2 hUl hUh

theorem bessel_J0_3_holds : stmt_bessel_J0_3 := by
  intro iv cf hH l hl
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, _, _, hmid⟩, _, _, hpos, hcf⟩ := hH
  have hLV : cf.LV = 2 * iv.L := by unfold Cfg.LV; omega
  rw [ite_eq_left hmod] at hsz
  obtain ⟨_, _, hszm⟩ := hsz
  rw [hmod] at hmid
  have hcl := J0Q_cast iv he
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hj0 : 0 < J0Q iv := by omega
  have hJ0 : 0 < G2Num.Link5c.J0F iv := by
    have hq : (0 : ℝ) < ((J0Q iv : ℤ) : ℝ) := by exact_mod_cast hj0
    rw [hcl] at hq
    nlinarith
  have hcols := besselTab_eq iv.model (J0Q iv) (J0Q iv) (pairsSI iv.iMid) (pairsSI iv.iMid) cf.LV
  have hl' : l < cf.LV + 1 := by omega
  unfold B0of
  rw [hcols]
  dsimp only
  rw [getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl',
    getElem!_map_range' _ hl', hmod]
  have h33 : ((3 : ℕ) == 3) = true := rfl
  have hA := mem_k3_of_pair l hmid (by omega)
  have hK : (btK 3 (J0Q iv) (J0Q iv) (pairsSI iv.iMid) (pairsSI iv.iMid) l).Mem (kConc 3 l (G2Num.Link5c.J0F iv)) := by
    simp only [btK, h33, ↓reduceIte]
    exact SI.mem_hull_left _ hA
  have hU := mem_u3_of_pairs l hmid (by omega) hJ0
  obtain ⟨r0, r1, r2, _⟩ := bt_rate_mem3 l (jlo := J0Q iv) (jhi := J0Q iv) hcl hcl hJ0 hj0 hj0 le_rfl le_rfl hU hU
  refine ⟨hK, ?_, r0, r1, r2⟩
  simp only [btWc, h33, ↓reduceIte]
  exact hK

end G2Num.L5
