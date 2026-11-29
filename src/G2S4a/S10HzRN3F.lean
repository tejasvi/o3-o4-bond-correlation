/-
G2S4a.S10HzRN3 (kernel-only; generated from G2S4a.S10HzR with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2S4a.S10HzR used by S10. Hand blocks
scripts/n3s10hand/S10HzRN3__<name>.lean replace generated blocks; model-free declarations are used from G2S4a.S10HzR.
-/
import G2S4a.S10HzAN3F
import G2S4a.S10RateN3
import G2S4a.BetaR3N3
import G2NumX.N3RQbF
import G2NumX.N3QbF
import G2NumX.N3Trunc

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the rate diagonal of row τ on the cut states: Σ_j r_{(st_j)_τ} ⟨e_j, y⟩ e_j -/
def s4hRcN3F (iv : IvData) (J : ℝ) (τ : Fin 3) (y : Lp ℝ 2 (mu3 3)) : Lp ℝ 2 (mu3 3) :=
  ∑ j : Fin (nSt iv), (rate 3 (stE iv j τ) J * ⟪eS3 (stE iv j), y⟫_ℝ) • eS3 (stE iv j)

theorem s4h_umulN3F (a b : ℤ) : (a : ℝ) * (b : ℝ) / 2 ^ Q ≤ (umul a b : ℝ) := by
  have h := le_cdQ (a * b)
  push_cast at h
  exact h

theorem s4h_Rc_embSN3F {iv : IvData} (hst : IsEnum iv.L (stE iv)) (J : ℝ) (τ : Fin 3)
    (v : EuclideanSpace ℝ (Fin (nSt iv))) :
    s4hRcN3F iv J τ (embS3 (stE iv) v) =
      embS3 (stE iv) (WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) J * v j)) := by
  unfold s4hRcN3F
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_eS_embSN3 hst v j]

theorem s4h_Rc_subN3F (iv : IvData) (J : ℝ) (τ : Fin 3) (y z : Lp ℝ 2 (mu3 3)) :
    s4hRcN3F iv J τ (y - z) = s4hRcN3F iv J τ y - s4hRcN3F iv J τ z := by
  unfold s4hRcN3F
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right, mul_sub, sub_smul]

theorem s4h_Rc_smulN3F (iv : IvData) (J : ℝ) (τ : Fin 3) (c : ℝ) (y : Lp ℝ 2 (mu3 3)) :
    s4hRcN3F iv J τ (c • y) = c • s4hRcN3F iv J τ y := by
  unfold s4hRcN3F
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, smul_smul]
  congr 1
  ring

theorem s4h_Rc_PLN3F {iv : IvData} (hst : IsEnum iv.L (stE iv)) (J : ℝ) (τ : Fin 3) (y : Lp ℝ 2 (mu3 3)) :
    s4hRcN3F iv J τ (PL 3 iv.L y) = s4hRcN3F iv J τ y := by
  unfold s4hRcN3F
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sa_inner _ (PL_isSelfAdjoint iv.L), eS3, map_smul, PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst j)).1]

theorem s4h_norm_RcN3F {iv : IvData} (hst : IsEnum iv.L (stE iv)) {J R : ℝ} {τ : Fin 3} (hR0 : 0 ≤ R)
    (hR : ∀ j, |rate 3 (stE iv j τ) J| ≤ R) (y : Lp ℝ 2 (mu3 3)) : ‖s4hRcN3F iv J τ y‖ ≤ R * ‖y‖ := by
  have e : s4hRcN3F iv J τ y =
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
theorem s4h_inner_RKN3F {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (s : Fin 3 → ℕ) (w : Lp ℝ 2 (mu3 3)) :
    ⟪eS3 s, RKhalf 3 J τ w⟫_ℝ = rate 3 (s τ) J * ⟪eS3 s, Khalf 3 J w⟫_ℝ := by
  rw [eS3, real_inner_smul_left, real_inner_smul_left, ← sa_inner _ (RKhalf_isSelfAdjoint (by norm_num) hJ τ),
    RKhalf_eS (by norm_num) hJ τ s, ← sa_inner _ (Khalf_isSelfAdjoint (by norm_num) hJ), Khalf_eS (by norm_num) hJ s,
    real_inner_smul_left, real_inner_smul_left]
  ring

/-- P_L R_τ K^{1/2} w = s4hRcN3F (K^{1/2} w) on H -/
theorem s4h_PL_RKN3F {iv : IvData} (hC : HypC3 iv) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (w : Lp ℝ 2 (mu3 3))
    (hw : w ∈ Hinv 3) : PL 3 iv.L (RKhalf 3 J τ w) = s4hRcN3F iv J τ (Khalf 3 J w) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [exp_enum3 G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hst _ (RKhalf_mem (by norm_num) hJ τ w hw)]
  unfold s4hRcN3F
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s4h_inner_RKN3F hJ]

/-- the rate bounds of betaR and H2 at t: r_max = rmaxOf/2^Q on the labels ≤ L and r_Q = rQ/2^Q above -/
theorem s4h_ratesN3F {iv : IvData} (hC : HypC3 iv) (htc : (tcC iv).ok = true) {t : ℝ} (ht : InI iv t) :
    (∀ l, l ≤ iv.L → |rate 3 l (J0F iv + t)| ≤ (rmaxOf iv : ℝ) / 2 ^ Q) ∧
    (∀ l, iv.L + 1 ≤ l → |rate 3 l (J0F iv + t)| * Real.sqrt (kConc 3 l (J0F iv + t)) ≤
      ((tcC iv).rQ : ℝ) / 2 ^ Q * Real.sqrt (kConc 3 (iv.L + 1) (J0F iv + t))) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [le_div_iff₀ hQ0]
    exact rmax_geN3 iv hC hl ht
  · have h := rQ3_holds iv (cfOf iv) (hyp4_of_hypCN3 iv hC) htc (J0F iv + t) (ivl_of_abs iv (inI_absN3 iv hC ht)) l hl
    have hk0 : 0 < kConc 3 (iv.L + 1) (J0F iv + t) := kConc_pos (by norm_num) _ hJ
    have hs0 : 0 < Real.sqrt (kConc 3 (iv.L + 1) (J0F iv + t)) := Real.sqrt_pos.mpr hk0
    rw [abs_of_pos (rate3_pos l hJ)]
    rw [Real.sqrt_div' _ hk0.le] at h
    have e : rate 3 l (J0F iv + t) * Real.sqrt (kConc 3 l (J0F iv + t)) =
        rate 3 l (J0F iv + t) * (Real.sqrt (kConc 3 l (J0F iv + t)) / Real.sqrt (kConc 3 (iv.L + 1) (J0F iv + t))) *
          Real.sqrt (kConc 3 (iv.L + 1) (J0F iv + t)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hs0.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right h hs0.le

/-- ★ s ‖R_τ K^{1/2} V K^{1/2} y‖ ≤ (r s λ + c1 + c2) ‖y‖ on H, from the two leaks of H2 -/
theorem s4h_RT_normN3F {iv : IvData} (hC : HypC3 iv) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) {sv rm l1 c1 c2 : ℝ}
    (hsv : 0 ≤ sv) (hrm0 : 0 ≤ rm) (hrm : ∀ j, |rate 3 (stE iv j τ) J| ≤ rm)
    (hT : ∀ y ∈ Hinv 3, ‖Top 3 J y‖ ≤ l1 * ‖y‖)
    (h1 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ ≤ c1)
    (h2 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖ ≤ c2)
    (y : Lp ℝ 2 (mu3 3)) (hy : y ∈ Hinv 3) :
    sv * ‖RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))‖ ≤ (rm * (sv * l1) + (c1 + c2)) * ‖y‖ := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hPy : PL 3 iv.L y ∈ Hinv 3 := PL_mem iv.L y hy
  have e1 : PL 3 iv.L y + QL 3 iv.L y = y := by rw [QL_applyN3]; abel
  have hvH : Vop 3 J (Khalf 3 J y) ∈ Hinv 3 := Vop_mem J _ (Khalf_mem (by norm_num) hJ y hy)
  have hP : ‖PL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ ≤ rm * (l1 * ‖y‖) := by
    rw [s4h_PL_RKN3F hC hJ τ _ hvH]
    exact le_trans (s4h_norm_RcN3F hst hrm0 hrm _) (mul_le_mul_of_nonneg_left (hT y hy) hrm0)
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
        QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y))) := by rw [QL_applyN3]; abel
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

/-- ★ the rate-weighted leak of iterate i (trunc_hbN3 with betaR_holds) -/
theorem s4h_hbRN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} {q0 : TM} {i : ℕ}
    (hxi : VT.Encl (G2Num.L5.hQ iv) s.1[i]! (nSt iv) (phiItN3 iv s q0 i))
    (hcxl : 0 < cxlOf iv s i) (hbeta : beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax < SI.BIG)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL3 iv 0 t - phiSN3 iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hs0 : 0 < sR iv t) (τ : Fin 3) :
    sR iv t * ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t) (xItN3 iv s q0 t i))))‖ ≤
      (rQmOf iv : ℝ) / 2 ^ Q * ((bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hrm, hrq⟩ := s4h_ratesN3F hC htc ht
  have hxaB : ∀ j : Fin (nSt iv), |⟪eS3 (stE iv j), xItN3 iv s q0 t i⟫_ℝ| * 2 ^ P ≤
      ((vrange (ctxOf iv) s.1[i]!).absMax[j.val]! : ℝ) := by
    intro j
    rw [xItN3, inner_eS_embSN3 hst]
    exact IVec.mem_absMax (mem_vrange hxi ht) j.isLt
  have hxaB3 : ∀ j : Fin (nSt iv), |⟪eS 3 (stE iv j), xItN3 iv s q0 t i⟫_ℝ| * 2 ^ P ≤
      ((vrange (ctxOf iv) s.1[i]!).absMax[j.val]! : ℝ) := fun j => by rw [abs_inner_eS_eS3N3]; exact hxaB j
  have hβ := G2Num.L5R3.betaR3_holds (fun L => hC.2.2.1 L) G2S4a.Cert.three0R_link_admN3
    iv (cfOf iv) (stOf iv) (stE iv) (hyp4_of_hypCN3 iv hC) htc hgrid hst (stEnum_stOfN3 iv hC.1) (J0F iv + t)
    (ivl_of_abs iv (inI_absN3 iv hC ht)) τ _ _ hrm hrq (xItN3 iv s q0 t i) (embS_mem_HinvN3 _ _) (PL_embSN3 hst _)
    (vrange (ctxOf iv) s.1[i]!).absMax hxaB3 hbeta
  have hβV := G2Num.L5.betaV3_holds (fun L => hC.2.2.1 L) G2S4a.Cert.three0R_link_admN3
    iv (cfOf iv) (stOf iv) (stE iv) (hyp4_of_hypCN3 iv hC) htc hgrid hst (stEnum_stOfN3 iv hC.1) (J0F iv + t)
    (ivl_of_abs iv (inI_absN3 iv hC ht)) (xItN3 iv s q0 t i) (embS_mem_HinvN3 _ _) (PL_embSN3 hst _)
    (vrange (ctxOf iv) s.1[i]!).absMax hxaB3 hbeta
  have hmax : max ((rmaxOf iv : ℝ) / 2 ^ Q) (((tcC iv).rQ : ℝ) / 2 ^ Q) = (rQmOf iv : ℝ) / 2 ^ Q := by
    unfold rQmOf
    rw [Int.cast_max, max_div_div_right hQ0.le]
  have hβ0 : (0 : ℝ) ≤ (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) := by
    have h1 := le_trans (norm_nonneg _) hβV
    have h2 := mul_nonneg h1 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hsc := sR_le_scN3 hC2 ht
  have hU := s4h_umulN3F (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv)
  have hsβ : sR iv t * ((beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) / 2 ^ Q) ≤
      (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q := by
    calc sR iv t * ((beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) / 2 ^ Q)
        ≤ (scOf iv : ℝ) / 2 ^ Q * ((beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) / 2 ^ Q) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hβ0 hQ0.le)
          rw [le_div_iff₀ hQ0]
          exact hsc
      _ = (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) * (scOf iv : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hU hQ0.le
  have hU0 : (0 : ℝ) ≤ (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg hs0.le (div_nonneg hβ0 hQ0.le)) hsβ
  have hcx : (cxlOf iv s i : ℝ) / 2 ^ Q ≤ ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := cxl_leN3 h0 hC2 hF hxi ht (phiSN3 iv t) hnear
  have hcxr : (0 : ℝ) < (cxlOf iv s i : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hcxl) hQ0
  have hc' : TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!) -
      umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[i]!) > 0 := hcxl
  have hbx : bxOf iv s i = (SI.pt (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv)) /
      SI.pt (cxlOf iv s i)).hi := by
    unfold bxOf
    dsimp only
    rw [ite_eq_left hc']
    rfl
  have hbxge : (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q /
      ((cxlOf iv s i : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (bxOf iv s i : ℝ) := by
    rw [hbx]
    exact (SI.mem_div (SI.mem_pt _) (SI.mem_pt (cxlOf iv s i))
      (Or.inl (show (0 : ℤ) < (SI.pt (cxlOf iv s i)).lo from hcxl))).2
  have hbxq : (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q /
      ((cxlOf iv s i : ℝ) / 2 ^ Q) ≤ (bxOf iv s i : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ0]
    exact hbxge
  have hr0 : (0 : ℝ) ≤ (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q /
      ((cxlOf iv s i : ℝ) / 2 ^ Q) := div_nonneg hU0 hcxr.le
  have hu := lt_of_lt_of_le hcxr hcx
  have hkey : sR iv t * ((beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) / 2 ^ Q) ≤
      (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := by
    calc _ ≤ (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q := hsβ
      _ = (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q /
          ((cxlOf iv s i : ℝ) / 2 ^ Q) * ((cxlOf iv s i : ℝ) / 2 ^ Q) := (div_mul_cancel₀ _ hcxr.ne').symm
      _ ≤ (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax) (scOf iv) : ℝ) / 2 ^ Q /
          ((cxlOf iv s i : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ := mul_le_mul_of_nonneg_left hcx hr0
      _ ≤ _ := mul_le_mul_of_nonneg_right hbxq hu.le
  have hrq0 : (0 : ℝ) ≤ (rQmOf iv : ℝ) / 2 ^ Q := by
    rw [← hmax]
    exact le_trans (le_trans (abs_nonneg _) (hrm 0 (Nat.zero_le _))) (le_max_left _ _)
  rw [hmax] at hβ
  calc sR iv t * ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (Khalf 3 (J0F iv + t) (xItN3 iv s q0 t i))))‖
      ≤ sR iv t * ((rQmOf iv : ℝ) / 2 ^ Q * ((beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) / 2 ^ Q)) :=
        mul_le_mul_of_nonneg_left hβ hs0.le
    _ = (rQmOf iv : ℝ) / 2 ^ Q * (sR iv t * ((beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax : ℝ) / 2 ^ Q)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkey hrq0

/-- ★ the start: ‖M_0 R_τ K^{1/2} V 1 - s4hRcN3F x_0‖ ≤ RQb ebs/(2^Q u0b) ⟨φS, x_0⟩ (trunc_E0N3F with RQb3_holds) -/
theorem s4h_RD0N3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) {s : ItSt} {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL3 iv 0 t - phiSN3 iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hu0b : 0 < u0bOfF iv) (τ : Fin 3) :
    ‖MIt iv s q0 t 0 • RKhalf 3 (J0F iv + t) τ (chainVec 3 (J0F iv + t) 0) -
        s4hRcN3F iv (J0F iv + t) τ (xItN3 iv s q0 t 0)‖ ≤
      ((tcC iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) * ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hx0 : xItN3 iv s q0 t 0 = (qFn q0 t * Real.exp (-(kbR iv * t))) • PL 3 iv.L (bvec 3 (J0F iv + t)) :=
    embS_phiIt_zeroN3 hC s q0 hJ
  have hq := qpoly_pos hq0 ht
  have he := Real.exp_pos (-(kbR iv * t))
  have hM : 0 < MIt iv s q0 t 0 := mul_pos hq he
  have hcx := cxl_leN3 h0 hC2 hF (bvt_enclN3F iv hC) ht (phiSN3 iv t) hnear
  rw [embS_bFnN3 hC hJ, real_inner_smul_right] at hcx
  have hu0b' : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
  have hlow : (u0bOfF iv : ℝ) / 2 ^ Q ≤
      Real.exp (-(kbR iv * t)) * ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ := hcx
  have hw0 : 0 < ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ := by
    have : 0 < Real.exp (-(kbR iv * t)) * ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ :=
      lt_of_lt_of_le (div_pos hu0b' hQ0) hlow
    exact pos_of_mul_pos_right this he.le
  have hu : ⟪phiSN3 iv t, xItN3 iv s q0 t 0⟫_ℝ = MIt iv s q0 t 0 * ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ := by
    rw [hx0, real_inner_smul_right]
    rfl
  -- the start difference is M_0 Q_L R_τ K^{1/2} V 1
  have hV1 : Vop 3 (J0F iv + t) (one 3) ∈ Hinv 3 := Vop_mem _ _ one_mem_Hinv
  have hPR : PL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3))) =
      s4hRcN3F iv (J0F iv + t) τ (bvec 3 (J0F iv + t)) := s4h_PL_RKN3F hC hJ τ _ hV1
  have hD : MIt iv s q0 t 0 • RKhalf 3 (J0F iv + t) τ (chainVec 3 (J0F iv + t) 0) -
      s4hRcN3F iv (J0F iv + t) τ (xItN3 iv s q0 t 0) =
      MIt iv s q0 t 0 • QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3))) := by
    rw [hx0, s4h_Rc_smulN3F, s4h_Rc_PLN3F hst, ← hPR, QL_applyN3, smul_sub]
    rfl
  have hRQb := RQb3_holds iv (cfOf iv) (hyp4_of_hypCN3 iv hC) htc (J0F iv + t) (ivl_of_abs iv (inI_absN3 iv hC ht))
  have hRQbn : ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3)))‖ ≤ ((tcC iv).RQb : ℝ) / 2 ^ Q := by
    refine le_trans ?_ hRQb
    rw [← Real.sqrt_sq (norm_nonneg (QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3)))))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun τ' : Fin 3 =>
      ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ' (Vop 3 (J0F iv + t) (one 3)))‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ τ))
  have hebs := ekb_le_ebs iv ht
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hM, hu]
  have hRQb0 : (0 : ℝ) ≤ ((tcC iv).RQb : ℝ) / 2 ^ Q := le_trans (norm_nonneg _) hRQbn
  have hRQb0' : (0 : ℝ) ≤ ((tcC iv).RQb : ℝ) := by
    have := mul_nonneg hRQb0 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at this
  have hratio : ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3)))‖ /
      ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ ≤ ((tcC iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := by
    calc ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3)))‖ /
          ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ ≤
          ((tcC iv).RQb : ℝ) / 2 ^ Q / ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ :=
          div_le_div_of_nonneg_right hRQbn hw0.le
      _ ≤ ((tcC iv).RQb : ℝ) / 2 ^ Q / ((u0bOfF iv : ℝ) / 2 ^ Q / Real.exp (-(kbR iv * t))) := by
          apply div_le_div_of_nonneg_left hRQb0 (div_pos (div_pos hu0b' hQ0) he)
          rw [div_le_iff₀ he]
          linarith
      _ = ((tcC iv).RQb : ℝ) * (Real.exp (-(kbR iv * t)) * 2 ^ Q) / (2 ^ Q * u0bOfF iv) := by field_simp
      _ ≤ ((tcC iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hebs hRQb0'
  have hMw := mul_pos hM hw0
  calc MIt iv s q0 t 0 * ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3)))‖
      = ‖QL 3 iv.L (RKhalf 3 (J0F iv + t) τ (Vop 3 (J0F iv + t) (one 3)))‖ /
          ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ *
          (MIt iv s q0 t 0 * ⟪phiSN3 iv t, PL 3 iv.L (bvec 3 (J0F iv + t))⟫_ℝ) := by
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hw0.ne']
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hMw.le

end G2Num.Cert5c
