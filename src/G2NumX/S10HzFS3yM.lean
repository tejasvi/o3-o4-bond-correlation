/- generated from G2SJ3.S10HzFS 991ed9ca -/
/- generated from S10HzF.lean 8b43e57f; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzFS (S10HzF in the small-J world: the staged frame and rates in s4h_Rc_vhat; otherwise unchanged):
s4h_uT_core: with a common ψ-component α of A, a, ‖uT(ψ, A, B) - uT(ψ, a, b)‖ ≤ dB (1 + Y + dA) + Rb dA, and against any φ,
|⟨φ, Δ⟩| ≤ Rq dA (1 + G + Y) (from αΔ = (B - b) - (⟨ψ,B⟩/α)(A - a) - (⟨ψ,B - b⟩/α) a); s4h_Rvec: for an eigenvector
T φ = λ φ the rate weight R φ = λ⁻¹ R_τ K^{1/2} V K^{1/2} φ pairs as ⟨φ, R_τ K^{1/2} w⟩ = ⟨R φ, K^{1/2} w⟩ and P_L R φ = s4hRc φ;
s4h_QRT: s ‖Q_L RT y‖ ≤ (c1 + c2) ‖y‖ (H2); s4h_Rc_vhat: ‖s4hRc v̂_m‖ ≤ vnorm(vdm rt vln_m); s4h_Rq_ge: RqOf above each term.
-/
import G2NumX.S10HzR3S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- ★ the uT perturbation algebra with a common ψ-component -/
theorem s4h_uT_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ A a B b : E} {α dA dB Y Rb : ℝ}
    (hψ : ‖ψ‖ = 1) (hα : 0 < α) (hA : ⟪ψ, A⟫_ℝ = α) (ha : ⟪ψ, a⟫_ℝ = α) (hdA : ‖A - a‖ ≤ dA * α)
    (hdB : ‖B - b‖ ≤ dB * α) (hY : ‖a‖ ≤ Y * α) (hRb : |⟪ψ, b⟫_ℝ| ≤ Rb * α) :
    ‖uT ψ A B - uT ψ a b‖ ≤ dB * (1 + Y + dA) + Rb * dA ∧
    ∀ (φ : E) (G Rq : ℝ), |⟪φ, B - b⟫_ℝ| ≤ Rq * dA * α → |⟪ψ, B - b⟫_ℝ| ≤ Rq * dA * α → |⟪φ, A⟫_ℝ| ≤ G * α →
      |⟪ψ, b⟫_ℝ| ≤ Rq * Y * α → |⟪φ, A - a⟫_ℝ| ≤ dA * α →
      |⟪φ, uT ψ A B - uT ψ a b⟫_ℝ| ≤ Rq * dA * (1 + G + Y) := by
  have hid : uT ψ A B - uT ψ a b =
      α⁻¹ • ((B - b) - (⟪ψ, B⟫_ℝ / α) • (A - a) - (⟪ψ, B - b⟫_ℝ / α) • a) := by
    unfold uT
    rw [hA, ha, inner_sub_right, sub_div]
    simp only [smul_sub, sub_smul]
    abel
  have hiB : |⟪ψ, B - b⟫_ℝ| ≤ ‖B - b‖ := by
    have := abs_real_inner_le_norm ψ (B - b)
    rwa [hψ, one_mul] at this
  have hB : |⟪ψ, B⟫_ℝ| ≤ Rb * α + dB * α := by
    have e : ⟪ψ, B⟫_ℝ = ⟪ψ, b⟫_ℝ + ⟪ψ, B - b⟫_ℝ := by rw [inner_sub_right]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hRb (hiB.trans hdB))
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  have hdB0 : 0 ≤ dB := by
    have := le_trans (norm_nonneg _) hdB
    exact nonneg_of_mul_nonneg_left this hα
  have hRB0 : 0 ≤ Rb + dB := by
    have h := le_trans (abs_nonneg _) hB
    rw [← add_mul] at h
    exact nonneg_of_mul_nonneg_left h hα
  refine ⟨?_, fun φ G Rq h1 h2 h3 h4 h5 => ?_⟩
  · rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos hαi]
    have k1 : ‖(⟪ψ, B⟫_ℝ / α) • (A - a)‖ ≤ (Rb + dB) * (dA * α) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hα]
      refine mul_le_mul ?_ hdA (norm_nonneg _) hRB0
      rw [div_le_iff₀ hα]
      linarith
    have k2 : ‖(⟪ψ, B - b⟫_ℝ / α) • a‖ ≤ dB * (Y * α) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hα]
      refine mul_le_mul ?_ hY (norm_nonneg _) hdB0
      rw [div_le_iff₀ hα]
      exact hiB.trans hdB
    have hn : ‖(B - b) - (⟪ψ, B⟫_ℝ / α) • (A - a) - (⟪ψ, B - b⟫_ℝ / α) • a‖ ≤
        dB * α + (Rb + dB) * (dA * α) + dB * (Y * α) :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hdB k1)) k2)
    calc α⁻¹ * ‖(B - b) - (⟪ψ, B⟫_ℝ / α) • (A - a) - (⟪ψ, B - b⟫_ℝ / α) • a‖
        ≤ α⁻¹ * (dB * α + (Rb + dB) * (dA * α) + dB * (Y * α)) := mul_le_mul_of_nonneg_left hn hαi.le
      _ = dB * (1 + Y + dA) + Rb * dA := by field_simp; ring
  · have e1 : ⟪φ, uT ψ A B - uT ψ a b⟫_ℝ =
        α⁻¹ * (⟪φ, B - b⟫_ℝ - (⟪ψ, b⟫_ℝ * ⟪φ, A - a⟫_ℝ + ⟪ψ, B - b⟫_ℝ * ⟪φ, A⟫_ℝ) / α) := by
      rw [hid]
      simp only [inner_sub_right, real_inner_smul_right]
      field_simp
      ring
    rw [e1, abs_mul, abs_of_pos hαi]
    have k1 : |⟪ψ, b⟫_ℝ * ⟪φ, A - a⟫_ℝ| ≤ Rq * Y * α * (dA * α) := by
      rw [abs_mul]
      exact mul_le_mul h4 h5 (abs_nonneg _) (le_trans (abs_nonneg _) h4)
    have k2 : |⟪ψ, B - b⟫_ℝ * ⟪φ, A⟫_ℝ| ≤ Rq * dA * α * (G * α) := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) (le_trans (abs_nonneg _) h2)
    have k3 : |⟪φ, B - b⟫_ℝ - (⟪ψ, b⟫_ℝ * ⟪φ, A - a⟫_ℝ + ⟪ψ, B - b⟫_ℝ * ⟪φ, A⟫_ℝ) / α| ≤
        Rq * dA * α + (Rq * Y * α * (dA * α) + Rq * dA * α * (G * α)) / α := by
      refine (abs_sub _ _).trans (add_le_add h1 ?_)
      rw [abs_div, abs_of_pos hα]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add k1 k2)) hα.le
    calc α⁻¹ * |⟪φ, B - b⟫_ℝ - (⟪ψ, b⟫_ℝ * ⟪φ, A - a⟫_ℝ + ⟪ψ, B - b⟫_ℝ * ⟪φ, A⟫_ℝ) / α|
        ≤ α⁻¹ * (Rq * dA * α + (Rq * Y * α * (dA * α) + Rq * dA * α * (G * α)) / α) :=
          mul_le_mul_of_nonneg_left k3 hαi.le
      _ = Rq * dA * (1 + G + Y) := by field_simp; ring

/-- the rate weight of an eigenvector of T -/
theorem s4h_Rvec {iv : IvData} (hC : HypSJ iv) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) {φ : Lp ℝ 2 (mu3 3)} {lm : ℝ}
    (hφH : φ ∈ Hinv 3) (hl : 0 < lm) (hT : Top 3 J φ = lm • φ) :
    (∀ w, ⟪φ, RKhalf 3 J τ w⟫_ℝ = ⟪lm⁻¹ • RKhalf 3 J τ (Vop 3 J (Khalf 3 J φ)), Khalf 3 J w⟫_ℝ) ∧
    PL 3 iv.L (lm⁻¹ • RKhalf 3 J τ (Vop 3 J (Khalf 3 J φ))) = s4hRc iv J τ φ := by
  have hφ' : φ = lm⁻¹ • Top 3 J φ := by rw [hT, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  refine ⟨fun w => ?_, ?_⟩
  · conv_lhs => rw [hφ']
    rw [real_inner_smul_left, real_inner_smul_left]
    congr 1
    show ⟪Khalf 3 J (Vop 3 J (Khalf 3 J φ)), RKhalf 3 J τ w⟫_ℝ = ⟪RKhalf 3 J τ (Vop 3 J (Khalf 3 J φ)), Khalf 3 J w⟫_ℝ
    rw [sa_inner _ (Khalf_isSelfAdjoint (by norm_num) hJ), sa_inner _ (RKhalf_isSelfAdjoint (by norm_num) hJ τ)]
    have hc : Khalf 3 J (RKhalf 3 J τ w) = RKhalf 3 J τ (Khalf 3 J w) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, Khalf_comp_RKhalf (by norm_num) hJ,
        RKhalf_comp_Khalf (by norm_num) hJ]
    rw [hc]
  · rw [map_smul, s4h_PL_RK hC hJ τ _ (Vop_mem _ _ (Khalf_mem (by norm_num) hJ _ hφH)), ← s4h_Rc_smul]
    congr 1
    exact hφ'.symm

/-- s ‖Q_L RT y‖ ≤ (c1 + c2) ‖y‖ on H (H2) -/
theorem s4h_QRT {iv : IvData} {J : ℝ} (hJ : 0 < J) (τ : Fin 3) {sv c1 c2 : ℝ} (hsv : 0 ≤ sv)
    (h1 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ ≤ c1)
    (h2 : sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖ ≤ c2)
    (y : Lp ℝ 2 (mu3 3)) (hy : y ∈ Hinv 3) :
    sv * ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)))‖ ≤ (c1 + c2) * ‖y‖ := by
  have hPy : PL 3 iv.L y ∈ Hinv 3 := PL_mem iv.L y hy
  have e1 : PL 3 iv.L y + QL 3 iv.L y = y := by rw [QL_apply]; abel
  have hA : (QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L) y =
      QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J (PL 3 iv.L y)))) := by
    simp only [ContinuousLinearMap.comp_apply, PH_of_mem _ hPy]
  have hB : (QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3) y =
      QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J (QL 3 iv.L y)))) := by
    simp only [ContinuousLinearMap.comp_apply, PH_of_mem _ hy]
  have hw2 : RKhalf 3 J τ (Vop 3 J (Khalf 3 J y)) =
      RKhalf 3 J τ (Vop 3 J (Khalf 3 J (PL 3 iv.L y))) + RKhalf 3 J τ (Vop 3 J (Khalf 3 J (QL 3 iv.L y))) := by
    rw [← map_add, ← map_add, ← map_add, e1]
  rw [hw2, map_add, ← hA, ← hB]
  have hy0 := norm_nonneg y
  calc sv * ‖(QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L) y +
        (QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3) y‖
      ≤ sv * (‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖ * ‖y‖ +
          ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))) hsv
    _ = (sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J ∘L PH 3) ∘L PL 3 iv.L‖) * ‖y‖ +
          (sv * ‖QL 3 iv.L ∘L (RKhalf 3 J τ ∘L Vop 3 J ∘L Khalf 3 J) ∘L QL 3 iv.L ∘L PH 3‖) * ‖y‖ := by ring
    _ ≤ c1 * ‖y‖ + c2 * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_right h1 hy0) (mul_le_mul_of_nonneg_right h2 hy0)
    _ = (c1 + c2) * ‖y‖ := by ring

/-- the M-world label arrays on the staged cut states -/
theorem s3_labA_get {iv : IvData} (hH : HypSJ iv) (τ : Fin 3) (j : Fin (nSt iv)) : (M.S10.labA iv τ)[j.val]! = stE iv j τ := by
  rw [M.S10.labA_get iv (BS0.hypC_of3 iv hH).1 τ (by rw [← BS0.nSt_eqM]; exact j.isLt), S0b.stE_eq iv j]
  rfl

/-- ‖s4hRc v̂_m‖ ≤ vnorm(vdm rt_τ vln_m) (the staged frame enclosure) -/
theorem s4h_Rc_vhat {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) {m : ℕ}
    (hm : m < 4) {t : ℝ} (ht : InI iv t) (τ : Fin 3) :
    ‖s4hRc iv (J0S3 iv + t) τ (vhatL iv m t)‖ ≤
      (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[τ.val]! (vlnOf iv m)) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hvl := vln_encl iv hH hfr (k := m) hm (frDen_encl hH hfr hm)
  have hn := vnorm_ge (encl_vdm (M.S10.rt_encl_S iv hH τ) hvl) ht
  have e : (WithLp.toLp 2 (fun j => rate 3 (stE iv j τ) (J0S3 iv + t) * vhat iv m t j) :
      EuclideanSpace ℝ (Fin (nSt iv))) = WithLp.toLp 2 (fun j : Fin (nSt iv) =>
        (fun i => rate 3 (M.S10.labA iv τ)[i]! (J0S3 iv + t) *
          (1 / Real.sqrt (dotR (vFr iv m t) (vFr iv m t)) * P14.vFrN iv m t i)) j.val) := by
    congr 1
    funext j
    show rate 3 (stE iv j τ) (J0S3 iv + t) * vhat iv m t j = rate 3 (M.S10.labA iv τ)[j.val]! (J0S3 iv + t) *
      (1 / Real.sqrt (dotR (vFr iv m t) (vFr iv m t)) * P14.vFrN iv m t j.val)
    rw [s3_labA_get hH τ j]
    congr 1
    unfold vhat normR
    rw [div_eq_inv_mul, one_div]
    rfl
  have hnorm : ‖s4hRc iv (J0S3 iv + t) τ (vhatL iv m t)‖ = Real.sqrt (∑ i ∈ Finset.range (nSt iv),
      (rate 3 (M.S10.labA iv τ)[i]! (J0S3 iv + t) *
        (1 / Real.sqrt (dotR (vFr iv m t) (vFr iv m t)) * P14.vFrN iv m t i)) ^ 2) := by
    rw [show vhatL iv m t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv m t)) from rfl, s4h_Rc_embS hst, norm_embSN3 hst, e]
    exact norm_toLp_eq (nSt iv) (fun i => rate 3 (M.S10.labA iv τ)[i]! (J0S3 iv + t) *
      (1 / Real.sqrt (dotR (vFr iv m t) (vFr iv m t)) * P14.vFrN iv m t i))
  rw [le_div_iff₀ hQ0, hnorm]
  exact hn

theorem s4h_fold_ge (g : ℤ → ℕ → ℤ) (hg : ∀ a x, a ≤ g a x) : ∀ (L : List ℕ) (a : ℤ), a ≤ L.foldl g a
  | [], _ => le_rfl
  | x :: xs, a => le_trans (hg a x) (s4h_fold_ge g hg xs (g a x))

/-- RqOf lies above each of its terms -/
theorem s4h_Rq_ge (iv : IvData) {m : ℕ} (hm : m < 4) (τ : Fin 3) :
    vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[τ.val]! (vlnOf iv m)) + umul (umul (rmaxOf iv) sq2C) (thetaOf iv m) +
      (SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv m)).hi ≤ RqOf iv := by
  set F : ℕ → ℕ → ℤ := fun l tau => vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[tau]! (vlnOf iv l)) +
    umul (umul (rmaxOf iv) sq2C) (thetaOf iv l) +
      (SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv l)).hi with hF
  have hin : ∀ (a : ℤ) (l : ℕ), a ≤ (List.range' 0 3).foldl (fun a tau => max a (F l tau)) a :=
    fun a l => M.S10.le_foldl_max (F l) _ a
  have key : ∀ (L : List ℕ) (a : ℤ), m ∈ L →
      F m τ.val ≤ L.foldl (fun a l => (List.range' 0 3).foldl (fun a tau => max a (F l tau)) a) a := by
    intro L
    induction L with
    | nil => intro a h; exact absurd h (List.not_mem_nil)
    | cons x xs ih =>
      intro a h
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_trans (M.S10.mem_le_foldl_max (F m) (List.range' 0 3) a (List.mem_range'_1.mpr ⟨Nat.zero_le _, τ.isLt⟩))
          (s4h_fold_ge _ hin xs _)
      · exact ih _ h'
  exact key (List.range' 0 4) 0 (List.mem_range'_1.mpr ⟨Nat.zero_le _, hm⟩)

end G2Num.CertSJ3Y.S10
