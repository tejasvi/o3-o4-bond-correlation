/- generated from G2SJ3.S10HzRS db497888 -/
/- generated from S10HzR.lean c40400a9; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzRS, S10HzR ported to the small-J world, op mode): the rate diagonal s4hRc
of row τ on the cut states; P_L R_τ K^{1/2} w = s4hRc (K^{1/2} w) on H; the rate bounds r_max (stage 7, RateM) and r_Q (the S4
row rQ); s ‖RT y‖ ≤ (r_max s λ + c1 + c2) ‖y‖ on H (H2-SJ both branches, RT = R_τ K^{1/2} V K^{1/2}); the op-mode leak of an
iterate s (‖Q_L RT x‖ + ‖s4hRc((T - K^V) x)‖) ≤ r_Qm (cQs + epsVs) ‖x‖ (H2-SJ on P_L and the rate-weighted vertical tail,
K^V = kOpV .S J L the vertically cut kind of the cut step); and the start ‖M_0 R_τ K^{1/2} V 1 - s4hRc x_0‖ ≤ RQb ebs/(2^Q u0b)
⟨φS, x_0⟩ (the S4 row RQb, the staged boundary vector).
-/
import G2NumX.S10HzAS3yM
import G2NumX.CertS5RS3yM
import G2SJ.RateM3y



set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- hand block (N = 3): P_L, K^{1/2} and R_τ K^{1/2} on the signed basis eS3 s = (-1)^((s 0 + s 1 + s 2)/2) • eS 3 s, from
PL_eS, Khalf_eS and RKhalf_eS on eS 3 s (at N = 4 the module uses those on eS 4 s directly) -/
theorem PL_eS3h {L : ℕ} {s : Fin 3 → ℕ} (hs : s ∈ box L) : PL 3 L (eS3 s) = eS3 s := by
  unfold eS3; rw [map_smul, PL_eS (by norm_num) hs]

theorem Khalf_eS3h {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) : Khalf 3 J (eS3 s) = Real.sqrt (kS 3 J s) • eS3 s := by
  unfold eS3; rw [map_smul, Khalf_eS (by norm_num) hJ s, smul_comm]

theorem RKhalf_eS3h {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (s : Fin 3 → ℕ) :
    RKhalf 3 J τ (eS3 s) = (rate 3 (s τ) J * Real.sqrt (kS 3 J s)) • eS3 s := by
  unfold eS3; rw [map_smul, RKhalf_eS (by norm_num) hJ τ s, smul_comm]


/-- the rate diagonal of row τ on the cut states: Σ_j r_{(st_j)_τ} ⟨e_j, y⟩ e_j -/
def s4hRc (iv : IvData) (J : ℝ) (τ : Fin 3) (y : Lp ℝ 2 (mu3 3)) : Lp ℝ 2 (mu3 3) :=
  ∑ j : Fin (nSt iv), (rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ) • eS3 (stE iv j)

theorem s4h_umul (a b : ℤ) : (a : ℝ) * (b : ℝ) / 2 ^ Q ≤ (umul a b : ℝ) := by
  have h := le_cdQ (a * b)
  push_cast at h
  exact h

theorem s4h_Rc_embS {iv : IvData} (hst : IsEnum iv.L (stE iv)) (J : ℝ) (τ : Fin 3)
    (v : EuclideanSpace ℝ (Fin (nSt iv))) :
    s4hRc iv J τ (embS3 (stE iv) v) =
      embS3 (stE iv) (WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) J * v j)) := by
  unfold s4hRc
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_eS_embSN3 hst v j]

theorem s4h_Rc_sub (iv : IvData) (J : ℝ) (τ : Fin 3) (y z : Lp ℝ 2 (mu3 3)) :
    s4hRc iv J τ (y - z) = s4hRc iv J τ y - s4hRc iv J τ z := by
  unfold s4hRc
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right, mul_sub, sub_smul]

theorem s4h_Rc_smul (iv : IvData) (J : ℝ) (τ : Fin 3) (c : ℝ) (y : Lp ℝ 2 (mu3 3)) :
    s4hRc iv J τ (c • y) = c • s4hRc iv J τ y := by
  unfold s4hRc
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, smul_smul]
  congr 1
  ring

theorem s4h_Rc_PL {iv : IvData} (hst : IsEnum iv.L (stE iv)) (J : ℝ) (τ : Fin 3) (y : Lp ℝ 2 (mu3 3)) :
    s4hRc iv J τ (PL 3 iv.L y) = s4hRc iv J τ y := by
  unfold s4hRc
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sa_inner _ (PL_isSelfAdjoint iv.L), PL_eS3h (Finset.mem_filter.mp (mem_enum hst j)).1]

theorem s4h_norm_Rc {iv : IvData} (hst : IsEnum iv.L (stE iv)) {J R : ℝ} {τ : Fin 3} (hR0 : 0 ≤ R)
    (hR : ∀ j, |rate 3 (stE iv j τ) J| ≤ R) (y : Lp ℝ 2 (mu3 3)) : ‖s4hRc iv J τ y‖ ≤ R * ‖y‖ := by
  have e : s4hRc iv J τ y =
      embS3 (stE iv) (WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ)) := rfl
  rw [e, norm_embSN3 hst, EuclideanSpace.norm_eq]
  have hb := (orthonormal_eS_enumN3 hst).sum_inner_products_le (s := Finset.univ) (x := y)
  have h1 : ∀ j : Fin (nSt iv), ‖(WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ) :
      EuclideanSpace ℝ (Fin (nSt iv))) j‖ ^ 2 ≤ R ^ 2 * ‖⟪eS3 (stE iv j), y⟫_ℝ‖ ^ 2 := by
    intro j
    show ‖rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow, Real.norm_eq_abs (rate 3 _ J)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hR j) 2) (sq_nonneg _)
  have h2 : ∑ j, ‖(WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ) :
      EuclideanSpace ℝ (Fin (nSt iv))) j‖ ^ 2 ≤ (R * ‖y‖) ^ 2 := by
    calc _ ≤ ∑ j, R ^ 2 * ‖⟪eS3 (stE iv j), y⟫_ℝ‖ ^ 2 := Finset.sum_le_sum fun j _ => h1 j
      _ = R ^ 2 * ∑ j, ‖⟪eS3 (stE iv j), y⟫_ℝ‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ R ^ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = (R * ‖y‖) ^ 2 := by ring
  calc Real.sqrt (∑ j, ‖(WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ) :
        EuclideanSpace ℝ (Fin (nSt iv))) j‖ ^ 2) ≤ Real.sqrt ((R * ‖y‖) ^ 2) := Real.sqrt_le_sqrt h2
    _ = R * ‖y‖ := Real.sqrt_sq (mul_nonneg hR0 (norm_nonneg _))

/-- ⟨e_s, R_τ K^{1/2} w⟩ = r_{s_τ} ⟨e_s, K^{1/2} w⟩ -/
theorem s4h_inner_RK {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (s : Fin 3 → ℕ) (w : Lp ℝ 2 (mu3 3)) :
    ⟪eS3 s, RKhalf 3 J τ w⟫_ℝ = rate 3 (s τ) J * ⟪eS3 s, Khalf 3 J w⟫_ℝ := by
  rw [← sa_inner _ (RKhalf_isSelfAdjoint (by norm_num) hJ τ), RKhalf_eS3h hJ τ s,
    ← sa_inner _ (Khalf_isSelfAdjoint (by norm_num) hJ), Khalf_eS3h hJ s, real_inner_smul_left,
    real_inner_smul_left]
  ring

/-- P_L R_τ K^{1/2} w = s4hRc (K^{1/2} w) on H -/
theorem s4h_PL_RK {iv : IvData} (hC : HypSJ iv) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (w : Lp ℝ 2 (mu3 3))
    (hw : w ∈ Hinv 3) : PL 3 iv.L (RKhalf 3 J τ w) = s4hRc iv J τ (Khalf 3 J w) := by
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  rw [exp_enum3 G2Num.Link.sixjR G2Num.Link.three0R (hC.2.1 iv.L) hst _ (RKhalf_mem (by norm_num) hJ τ w hw)]
  unfold s4hRc
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s4h_inner_RK hJ]

/-- the rate bounds of betaR and H2 at t: r_max = rmaxOf/2^Q on the labels ≤ L and r_Q = rQ/2^Q above -/
theorem s3_rmaxOf_fn : rmaxOf = fun iv => (s7Of iv).rmax := rfl

theorem s4h_rates (h4 : stmt_S4_L5) {iv : IvData} (hC : HypSJ iv) (htc : truncOk iv = true) {t : ℝ} (ht : InI iv t) :
    (∀ l, l ≤ iv.L → |rate 3 l (J0S3 iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q) ∧
    (∀ l, iv.L + 1 ≤ l → |rate 3 l (J0S3 iv + t)| * Real.sqrt (kConc 3 l (J0S3 iv + t)) ≤
      ((tcOf iv).rQ : ℝ) / 2 ^ Q * Real.sqrt (kConc 3 (iv.L + 1) (J0S3 iv + t))) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := S0b.InI_pos3 iv hC ht
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [le_div_iff₀ hQ0, congrFun s3_rmaxOf_fn iv]
    exact M.S10.rmax_ge_S iv hC hl ht
  · have h := h4.2.2.2.2.2.2.2.2.2.2.2 iv _ (P5.hypS_of hC) (P5.tc_ok htc) _ (P5.ivl_of hC ht) l hl
    rw [← P14.tcOf_eq] at h
    have hk0 : 0 < kConc 3 (iv.L + 1) (J0S3 iv + t) := kConc_pos (by norm_num) _ hJ
    have hs0 : 0 < Real.sqrt (kConc 3 (iv.L + 1) (J0S3 iv + t)) := Real.sqrt_pos.mpr hk0
    rw [abs_of_pos (G2Num.L5.rate3_pos l hJ)]
    rw [Real.sqrt_div' _ hk0.le] at h
    have e : rate 3 l (J0S3 iv + t) * Real.sqrt (kConc 3 l (J0S3 iv + t)) =
        rate 3 l (J0S3 iv + t) * (Real.sqrt (kConc 3 l (J0S3 iv + t)) / Real.sqrt (kConc 3 (iv.L + 1) (J0S3 iv + t))) *
          Real.sqrt (kConc 3 (iv.L + 1) (J0S3 iv + t)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hs0.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right h hs0.le

/-- ★ s ‖R_τ K^{1/2} V K^{1/2} y‖ ≤ (r s λ + c1 + c2) ‖y‖ on H, from the two leaks of H2 -/
theorem s4h_RT_norm {iv : IvData} (hC : HypSJ iv) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) {sv rm l1 c1 c2 : ℝ}
    (hsv : 0 ≤ sv) (hrm0 : 0 ≤ rm) (hrm : ∀ j, |rate 3 (stE iv j τ) J| ≤ rm)
    (hT : ∀ y ∈ Hinv 3, ‖Top 3 J y‖ ≤ l1 * ‖y‖)
    (h1 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ ≤ c1)
    (h2 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖ ≤ c2)
    (y : Lp ℝ 2 (mu3 3)) (hy : y ∈ Hinv 3) :
    sv * ‖RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))‖ ≤ (rm * (sv * l1) + (c1 + c2)) * ‖y‖ := by
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hPy : PL 3 iv.L y ∈ Hinv 3 := PL_mem iv.L y hy
  have e1 : PL 3 iv.L y + QL 3 iv.L y = y := by rw [QL_apply]; abel
  have hvH : Vop 3 J (Khalf 3 J y) ∈ Hinv 3 := Vop_mem J _ (Khalf_mem (by norm_num) hJ y hy)
  have hP : ‖PL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ ≤ rm * (l1 * ‖y‖) := by
    rw [s4h_PL_RK hC hJ τ _ hvH]
    exact le_trans (s4h_norm_Rc hst hrm0 hrm _) (mul_le_mul_of_nonneg_left (hT y hy) hrm0)
  have hA : (QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L) y =
      QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J (PL 3 iv.L y)))) := by
    simp only [ContinuousLinearMap.comp_apply, PH_of_mem _ hPy]
  have hB : (QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3) y =
      QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J (QL 3 iv.L y)))) := by
    simp only [ContinuousLinearMap.comp_apply, PH_of_mem _ hy]
  have hw2 : RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)) =
      RKhalf 3 J τ (Vop 3 J (Khalf 3 J (PL 3 iv.L y))) + RKhalf 3 J τ (Vop 3 J (Khalf 3 J (QL 3 iv.L y))) := by
    rw [← map_add, ← map_add, ← map_add, e1]
  have hQ : ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ ≤
      ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ * ‖y‖ +
        ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖ * ‖y‖ := by
    rw [hw2, map_add, ← hA, ← hB]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
  have hn : ‖RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))‖ ≤ ‖PL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ +
      ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ := by
    have e2 : RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)) = PL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))) +
        QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))) := by rw [QL_apply]; abel
    calc ‖RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))‖ = ‖PL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))) +
          QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ := by rw [← e2]
      _ ≤ _ := norm_add_le _ _
  have hy0 := norm_nonneg y
  calc sv * ‖RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))‖
      ≤ sv * (rm * (l1 * ‖y‖) + (‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ * ‖y‖ +
          ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (hn.trans (add_le_add hP hQ)) hsv
    _ = rm * (sv * l1) * ‖y‖ + ((sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖) * ‖y‖ +
          (sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖) * ‖y‖) := by ring
    _ ≤ rm * (sv * l1) * ‖y‖ + (c1 * ‖y‖ + c2 * ‖y‖) :=
        add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right h1 hy0) (mul_le_mul_of_nonneg_right h2 hy0))
    _ = (rm * (sv * l1) + (c1 + c2)) * ‖y‖ := by ring

/-- ★ the op-mode leak of a cut vector x (x = P_L x on H): s (‖Q_L RT x‖ + ‖s4hRc((T - K^V) x)‖) ≤ r_Qm (cQs + epsVs) ‖x‖, from
H2-SJ on P_L, |r| ≤ r_max ≤ r_Qm on the cut states, ‖T - K^V‖ ≤ tailK_S and s tailK_S ≤ epsVs -/
theorem s4h_leakR {iv : IvData} (hC : HypSJ iv) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) {sv rm rq cq ev : ℝ}
    (hsv : 0 ≤ sv) (hrm0 : 0 ≤ rm) (hrm : ∀ j, |rate 3 (stE iv j τ) J| ≤ rm) (hrmq : rm ≤ rq)
    (h1 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ ≤ rq * cq)
    (hev : sv * tailK .S J iv.L ≤ ev) (x : Lp ℝ 2 (mu3 3)) (hxH : x ∈ Hinv 3) (hxP : PL 3 iv.L x = x) :
    sv * (‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ +
      ‖s4hRc iv J τ ((Top 3 J - kOpV .S J iv.L) x)‖) ≤ rq * (cq + ev) * ‖x‖ := by
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hx0 := norm_nonneg x
  have hA : (QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L) x =
      QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x))) := by
    simp only [ContinuousLinearMap.comp_apply, hxP, PH_of_mem _ hxH]
  have k1 : sv * ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ ≤ rq * cq * ‖x‖ := by
    rw [← hA]
    calc sv * ‖(QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L) x‖
        ≤ sv * (‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hsv
      _ = (sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖) * ‖x‖ := by ring
      _ ≤ rq * cq * ‖x‖ := mul_le_mul_of_nonneg_right h1 hx0
  have k2 : sv * ‖s4hRc iv J τ ((Top 3 J - kOpV .S J iv.L) x)‖ ≤ rq * ev * ‖x‖ := by
    have hT : ‖(Top 3 J - kOpV .S J iv.L) x‖ ≤ tailK .S J iv.L * ‖x‖ :=
      ((Top 3 J - kOpV .S J iv.L).le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_kOp_sub_le hJ iv.L .S) hx0)
    have hev0 : 0 ≤ ev := le_trans (mul_nonneg hsv (s3_tailK_nonneg hJ iv.L)) hev
    calc sv * ‖s4hRc iv J τ ((Top 3 J - kOpV .S J iv.L) x)‖ ≤ sv * (rm * (tailK .S J iv.L * ‖x‖)) :=
          mul_le_mul_of_nonneg_left ((s4h_norm_Rc hst hrm0 hrm _).trans (mul_le_mul_of_nonneg_left hT hrm0)) hsv
      _ = rm * (sv * tailK .S J iv.L) * ‖x‖ := by ring
      _ ≤ rq * ev * ‖x‖ := mul_le_mul_of_nonneg_right (mul_le_mul hrmq hev (mul_nonneg hsv (s3_tailK_nonneg hJ iv.L))
          (le_trans hrm0 hrmq)) hx0
  rw [mul_add]
  linarith [k1, k2]

/-- ★ the start: ‖M_0 R_τ K^{1/2} V 1 - s4hRc x_0‖ ≤ RQb ebs/(2^Q u0b) ⟨φS, x_0⟩ (trunc_E0 with RQb_holds) -/
theorem s4h_RD0 (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hcR : 0 < cR iv) {s : ItSt} {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hu0b : 0 < u0bOf iv) (τ : Fin 3) :
    ‖MIt iv s q0 t 0 • RKhalf 3 (J0S3 iv + t) τ (chainVec 3 (J0S3 iv + t) 0) -
        s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t 0)‖ ≤
      ((tcOf iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := S0b.InI_pos3 iv hH ht
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hx0 : xIt iv s q0 t 0 = (qFn q0 t * Real.exp (-(M.S10.kbR iv * t))) • PL 3 iv.L (bvec 3 (J0S3 iv + t)) :=
    embS_phiIt_zero hH s q0 hJ
  have hq := qpoly_pos hq0 ht
  have he := Real.exp_pos (-(M.S10.kbR iv * t))
  have hM : 0 < MIt iv s q0 t 0 := mul_pos hq he
  have hcx := cxl_le hH hF (M.S10.bvt_encl_S iv hH) ht (phiS iv t) hnear
  rw [embS_bFnS hH hJ, real_inner_smul_right] at hcx
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hlow : (u0bOf iv : ℝ) / 2 ^ Q ≤
      Real.exp (-(M.S10.kbR iv * t)) * ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ := hcx
  have hw0 : 0 < ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ := by
    have : 0 < Real.exp (-(M.S10.kbR iv * t)) * ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ :=
      lt_of_lt_of_le (div_pos hu0b' hQ0) hlow
    exact pos_of_mul_pos_right this he.le
  have hu : ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ = MIt iv s q0 t 0 * ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ := by
    rw [hx0, real_inner_smul_right]
    rfl
  -- the start difference is M_0 Q_L R_τ K^{1/2} V 1
  have hV1 : Vop 3 (J0S3 iv + t) (one 3) ∈ Hinv 3 := Vop_mem _ _ one_mem_Hinv
  have hPR : PL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3))) =
      s4hRc iv (J0S3 iv + t) τ (bvec 3 (J0S3 iv + t)) := s4h_PL_RK hH hJ τ _ hV1
  have hD : MIt iv s q0 t 0 • RKhalf 3 (J0S3 iv + t) τ (chainVec 3 (J0S3 iv + t) 0) -
      s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t 0) =
      MIt iv s q0 t 0 • QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3))) := by
    rw [hx0, s4h_Rc_smul, s4h_Rc_PL hst, ← hPR, QL_apply, smul_sub]
    rfl
  have hRQb := h4.2.2.2.2.2.2.2.2.2.2.1 iv _ (P5.hypS_of hH) (P5.tc_ok htc) _ (P5.ivl_of hH ht)
  rw [← P14.tcOf_eq] at hRQb
  have hRQbn : ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3)))‖ ≤ ((tcOf iv).RQb : ℝ) / 2 ^ Q := by
    refine le_trans ?_ hRQb
    rw [← Real.sqrt_sq (norm_nonneg (QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3)))))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun τ' : Fin 3 =>
      ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ' (Vop 3 (J0S3 iv + t) (one 3)))‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ τ))
  have hebs := ekb_le_ebs iv ht
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hM, hu]
  have hRQb0 : (0 : ℝ) ≤ ((tcOf iv).RQb : ℝ) / 2 ^ Q := le_trans (norm_nonneg _) hRQbn
  have hRQb0' : (0 : ℝ) ≤ ((tcOf iv).RQb : ℝ) := by
    have := mul_nonneg hRQb0 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  have hratio : ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3)))‖ /
      ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ ≤ ((tcOf iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
    calc ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3)))‖ /
          ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ ≤
          ((tcOf iv).RQb : ℝ) / 2 ^ Q / ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ :=
          div_le_div_of_nonneg_right hRQbn hw0.le
      _ ≤ ((tcOf iv).RQb : ℝ) / 2 ^ Q / ((u0bOf iv : ℝ) / 2 ^ Q / Real.exp (-(M.S10.kbR iv * t))) := by
          apply div_le_div_of_nonneg_left hRQb0 (div_pos (div_pos hu0b' hQ0) he)
          rw [div_le_iff₀ he]
          linarith
      _ = ((tcOf iv).RQb : ℝ) * (Real.exp (-(M.S10.kbR iv * t)) * 2 ^ Q) / (2 ^ Q * u0bOf iv) := by field_simp
      _ ≤ ((tcOf iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hebs hRQb0'
  have hMw := mul_pos hM hw0
  calc MIt iv s q0 t 0 * ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3)))‖
      = ‖QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (one 3)))‖ /
          ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ *
          (MIt iv s q0 t 0 * ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hw0.ne']
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hMw.le

end G2Num.CertSJ3Y.S10
