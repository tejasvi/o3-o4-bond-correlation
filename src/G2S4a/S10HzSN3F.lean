/-
G2S4a.S10HzSN3 (kernel-only; generated from G2S4a.S10HzS with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2S4a.S10HzS used by S10. Hand blocks
scripts/n3s10hand/S10HzSN3__<name>.lean replace generated blocks; model-free declarations are used from G2S4a.S10HzS.
-/
import G2S4a.S10HzMN3F
import G2NumX.S3S10As3N3F

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s4h_Rc_symmN3F (iv : IvData) (J : ℝ) (τ : Fin 3) (y z : Lp ℝ 2 (mu3 3)) :
    ⟪y, s4hRcN3F iv J τ z⟫_ℝ = ⟪s4hRcN3F iv J τ y, z⟫_ℝ := by
  unfold s4hRcN3F
  rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (eS3 (stE iv j)) y]
  ring

theorem s4h_qqN3F (a b : ℤ) (x y : ℝ) (hx : x ≤ (a : ℝ) / 2 ^ Q) (hy0 : 0 ≤ y) (hy : y ≤ (b : ℝ) / 2 ^ Q) (hx0 : 0 ≤ x) :
    x * y ≤ (umul a b : ℝ) / 2 ^ Q :=
  le_trans (mul_le_mul hx hy hy0 (le_trans hx0 hx)) (s3_umul_ge a b)

/-- the core's horizontal radii above their real forms -/
theorem s4h_siN3F (iv : IvData) (s : ItSt) (data : Array CData) (hkt : trelOfF iv s < kap0Of iv data)
    (hdy : (0 : ℝ) ≤ dyOfF iv s data) (hRq : (0 : ℝ) ≤ RqOf iv) (hg : (0 : ℝ) ≤ geoOfF iv s data 0)
    (hy0 : (0 : ℝ) ≤ yv0Of iv data) (hRd : (0 : ℝ) ≤ RdYOfF iv s data) :
    ((RdLrawOfF iv s : ℝ) / 2 ^ Q + (rmaxOf iv : ℝ) / 2 ^ Q * ((yv0Of iv data : ℝ) / 2 ^ Q) * ((trelOfF iv s : ℝ) / 2 ^ Q)) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q) ≤ (RdYOfF iv s data : ℝ) / 2 ^ Q ∧
    (RdYOfF iv s data : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q + (dyOfF iv s data : ℝ) / 2 ^ Q) +
      (RqOf iv : ℝ) / 2 ^ Q * ((yv0Of iv data : ℝ) / 2 ^ Q) * ((dyOfF iv s data : ℝ) / 2 ^ Q) ≤ (nfzhOfF iv s data : ℝ) / 2 ^ Q ∧
    (RqOf iv : ℝ) / 2 ^ Q * ((dyOfF iv s data : ℝ) / 2 ^ Q) * (1 + (geoOfF iv s data 0 : ℝ) / 2 ^ Q + (yv0Of iv data : ℝ) / 2 ^ Q) ≤
      (umul (umul (dyOfF iv s data) (RqOf iv)) (SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have e1 : RdYOfF iv s data = ((SI.pt (RdLrawOfF iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOfF iv s)) /
      (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi := congrFun (congrFun (congrFun (show RdYOfF = fun iv s data =>
        ((SI.pt (RdLrawOfF iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOfF iv s)) /
          (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s))).hi from rfl) iv) s) data
  have e2 : nfzhOfF iv s data = umul (RdYOfF iv s data) (SQ + yv0Of iv data + dyOfF iv s data) +
      umul (umul (RqOf iv) (yv0Of iv data)) (dyOfF iv s data) := congrFun (congrFun (congrFun (show nfzhOfF = fun iv s data =>
        umul (RdYOfF iv s data) (SQ + yv0Of iv data + dyOfF iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOfF iv s data)
        from rfl) iv) s) data
  have hS : ∀ z : ℤ, (((SQ + z : ℤ) : ℝ)) / 2 ^ Q = 1 + (z : ℝ) / 2 ^ Q := fun z => by
    push_cast; rw [SQ_cast, add_div, div_self hQ0.ne']
  have hd' := div_nonneg hdy hQ0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact le_hi_of_mem (SI.mem_div (SI.mem_add (SI.mem_pt _) (SI.mem_mul (SI.mem_mul (SI.mem_pt _) (SI.mem_pt _))
      (SI.mem_pt _))) (SI.mem_sub (SI.mem_pt _) (SI.mem_pt _))
      (Or.inl (show (0 : ℤ) < kap0Of iv data - trelOfF iv s by omega)))
  · rw [e2, Int.cast_add, add_div]
    have k1 := s3_umul_ge (RdYOfF iv s data) (SQ + yv0Of iv data + dyOfF iv s data)
    have h3 : (((SQ + yv0Of iv data + dyOfF iv s data : ℤ) : ℝ)) / 2 ^ Q =
        1 + (yv0Of iv data : ℝ) / 2 ^ Q + (dyOfF iv s data : ℝ) / 2 ^ Q := by
      push_cast; rw [SQ_cast, add_div, add_div, div_self hQ0.ne']
    rw [h3] at k1
    have k2 := s4h_qqN3F _ _ _ _ (s3_umul_ge (RqOf iv) (yv0Of iv data)) hd' le_rfl
      (mul_nonneg (div_nonneg hRq hQ0.le) (div_nonneg hy0 hQ0.le))
    linarith
  · have h4 : (((SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data : ℤ) : ℝ)) / 2 ^ Q =
        1 + (geoOfF iv s data 0 : ℝ) / 2 ^ Q + (dyOfF iv s data : ℝ) / 2 ^ Q + (yv0Of iv data : ℝ) / 2 ^ Q := by
      push_cast; rw [SQ_cast, add_div, add_div, add_div, div_self hQ0.ne']
    have hy' : (0 : ℝ) ≤ ((SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data : ℤ) : ℝ) / 2 ^ Q := by
      rw [h4]
      have := div_nonneg hg hQ0.le
      have := div_nonneg hy0 hQ0.le
      linarith
    have k3 := s4h_qqN3F (umul (dyOfF iv s data) (RqOf iv)) (SQ + geoOfF iv s data 0 + dyOfF iv s data + yv0Of iv data) _ _
      (s3_umul_ge (dyOfF iv s data) (RqOf iv)) hy' le_rfl (mul_nonneg hd' (div_nonneg hRq hQ0.le))
    rw [h4] at k3
    have k4 : (RqOf iv : ℝ) / 2 ^ Q * ((dyOfF iv s data : ℝ) / 2 ^ Q) * ((dyOfF iv s data : ℝ) / 2 ^ Q) ≥ 0 :=
      mul_nonneg (mul_nonneg (div_nonneg hRq hQ0.le) hd') hd'
    nlinarith [k3, k4]

/-- the deep radii above their real forms (amv ≤ lhi0, av ≤ lhi0) -/
theorem s4h_si_deepN3F (iv : IvData) (s : ItSt) (data : Array CData) {av amv : ℤ} (hav : 0 < av) (hamv : 0 < amv)
    (havl : av ≤ lhiOf iv 0) (hamvl : amv ≤ lhiOf iv 0) (hyv : 0 ≤ yvOfF iv s data) (hrT : 0 ≤ rTfOf iv)
    (hedv : 0 ≤ edvOfF iv s data) (hed : 0 ≤ edOfF iv s data) (hyh : 0 ≤ yhOfF iv s data) :
    (rTfOf iv : ℝ) / 2 ^ Q * ((edvOfF iv s data : ℝ) / 2 ^ Q) ≤ (dRyOfF iv s data av amv : ℝ) / 2 ^ Q ∧
    (dRyOfF iv s data av amv : ℝ) / 2 ^ Q * (1 + (yhOfF iv s data : ℝ) / 2 ^ Q + (edOfF iv s data : ℝ) / 2 ^ Q) +
      (rTfOf iv : ℝ) / 2 ^ Q * ((yvOfF iv s data : ℝ) / 2 ^ Q) * ((edOfF iv s data : ℝ) / 2 ^ Q) ≤
      (etahOfF iv s data av amv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lhiOf iv 0 : ℝ) := by exact_mod_cast lt_of_lt_of_le hav havl
  have q := fun (z : ℤ) (h : 0 ≤ z) => div_nonneg (show (0 : ℝ) ≤ (z : ℝ) by exact_mod_cast h) hQ0.le
  have hr1 : ∀ w : ℤ, 0 < w → w ≤ lhiOf iv 0 → 1 ≤ ((lhiOf iv 0 : ℝ) / 2 ^ Q) / ((w : ℝ) / 2 ^ Q) := fun w h1 h2 => by
    rw [one_le_div (div_pos (by exact_mod_cast h1) hQ0)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hQ0.le
  have e3 : dRyOfF iv s data av amv = (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) *
      SI.pt (yvOfF iv s data) / SI.pt av) * SI.pt (edvOfF iv s data)).hi := congrFun (congrFun (congrFun (congrFun (congrFun
        (show dRyOfF = fun iv s data av amv => (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) *
          SI.pt (yvOfF iv s data) / SI.pt av) * SI.pt (edvOfF iv s data)).hi from rfl) iv) s) data) av) amv
  have h1 : (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) / ((amv : ℝ) / 2 ^ Q) * (1 + (lhiOf iv 0 : ℝ) / 2 ^ Q *
      ((yvOfF iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q)) * ((edvOfF iv s data : ℝ) / 2 ^ Q) ≤
      (dRyOfF iv s data av amv : ℝ) / 2 ^ Q := by
    rw [e3]
    exact le_hi_of_mem (SI.mem_mul (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_pt (rTfOf iv)) (SI.mem_pt (lhiOf iv 0)))
      (SI.mem_pt amv) (Or.inl hamv)) (SI.mem_add mem_one' (SI.mem_div (SI.mem_mul (SI.mem_pt (lhiOf iv 0))
        (SI.mem_pt (yvOfF iv s data))) (SI.mem_pt av) (Or.inl hav)))) (SI.mem_pt (edvOfF iv s data)))
  have hA := hr1 amv hamv hamvl
  have hB : 1 ≤ 1 + (lhiOf iv 0 : ℝ) / 2 ^ Q * ((yvOfF iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (div_nonneg hl.le hQ0.le) (q _ hyv)) (div_pos (by exact_mod_cast hav) hQ0).le)
  have hdR : (rTfOf iv : ℝ) / 2 ^ Q * ((edvOfF iv s data : ℝ) / 2 ^ Q) ≤ (dRyOfF iv s data av amv : ℝ) / 2 ^ Q := by
    refine le_trans ?_ h1
    rw [mul_div_assoc]
    have k := mul_le_mul hA hB zero_le_one (le_trans zero_le_one hA)
    rw [one_mul] at k
    exact le_trans (le_mul_of_one_le_left (mul_nonneg (q _ hrT) (q _ hedv)) k) (le_of_eq (by ring))
  refine ⟨hdR, ?_⟩
  have e4 : etahOfF iv s data av amv = umul (dRyOfF iv s data av amv) (SQ + yhOfF iv s data + edOfF iv s data) +
      (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av * SI.pt (edOfF iv s data)).hi :=
    congrFun (congrFun (congrFun (congrFun (congrFun (show etahOfF = fun iv s data av amv => umul (dRyOfF iv s data av amv)
      (SQ + yhOfF iv s data + edOfF iv s data) + (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av *
        SI.pt (edOfF iv s data)).hi from rfl) iv) s) data) av) amv
  have h2 : (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOfF iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
      ((edOfF iv s data : ℝ) / 2 ^ Q) ≤ ((SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data) / SI.pt av *
        SI.pt (edOfF iv s data)).hi : ℝ) / 2 ^ Q :=
    le_hi_of_mem (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_pt (rTfOf iv)) (SI.mem_pt (lhiOf iv 0)))
      (SI.mem_pt (yvOfF iv s data))) (SI.mem_pt av) (Or.inl hav)) (SI.mem_pt (edOfF iv s data)))
  have k1 := s3_umul_ge (dRyOfF iv s data av amv) (SQ + yhOfF iv s data + edOfF iv s data)
  rw [e4, Int.cast_add, add_div]
  have hS : (((SQ + yhOfF iv s data + edOfF iv s data : ℤ) : ℝ)) / 2 ^ Q = 1 + (yhOfF iv s data : ℝ) / 2 ^ Q +
      (edOfF iv s data : ℝ) / 2 ^ Q := by push_cast; rw [SQ_cast, add_div, add_div, div_self hQ0.ne']
  rw [hS] at k1
  have hC := hr1 av hav havl
  have k2 : (rTfOf iv : ℝ) / 2 ^ Q * ((yvOfF iv s data : ℝ) / 2 ^ Q) * ((edOfF iv s data : ℝ) / 2 ^ Q) ≤
      (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOfF iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
        ((edOfF iv s data : ℝ) / 2 ^ Q) := by
    have e5 : (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOfF iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
        ((edOfF iv s data : ℝ) / 2 ^ Q) = ((lhiOf iv 0 : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
          ((rTfOf iv : ℝ) / 2 ^ Q * ((yvOfF iv s data : ℝ) / 2 ^ Q) * ((edOfF iv s data : ℝ) / 2 ^ Q)) := by ring
    rw [e5]
    exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg (q _ hrT) (q _ hyv)) (q _ hed)) hC
  linarith [k1, k2, h2]

end G2Num.Cert5c
