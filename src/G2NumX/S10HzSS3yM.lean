/- generated from G2SJ3.S10HzSS 10810aaa -/
/- generated from S10HzS.lean b6fb5772; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzSS (S10HzS in the small-J world, trel and RdLraw with the class data; support): s4hRc is symmetric; the core's RdY, nfzh, tfzh, dRy
and etah above their real forms; the rate weight R of a frame eigenvector σ_m φ_{m+1} (pairing, P_L pairing, ‖R‖ ≤ Rq); and the
two deviations of a common multiple μ = ⟨ψ, x⟩/⟨ψ, T^p b⟩ (abstract).
-/
import G2NumX.S10HzFS3yM
import G2NumX.As3S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

theorem s4h_Rc_symm (iv : IvData) (J : ℝ) (τ : Fin 3) (y z : Lp ℝ 2 (mu3 3)) :
    ⟪y, s4hRc iv J τ z⟫_ℝ = ⟪s4hRc iv J τ y, z⟫_ℝ := by
  unfold s4hRc
  rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (eS3 (stE iv j)) y]
  ring

theorem s4h_qq (a b : ℤ) (x y : ℝ) (hx : x ≤ (a : ℝ) / 2 ^ Q) (hy0 : 0 ≤ y) (hy : y ≤ (b : ℝ) / 2 ^ Q) (hx0 : 0 ≤ x) :
    x * y ≤ (umul a b : ℝ) / 2 ^ Q :=
  le_trans (mul_le_mul hx hy hy0 (le_trans hx0 hx)) (s3_umul_ge2 a b)

/-- the core's horizontal radii above their real forms -/
theorem s4h_si (iv : IvData) (s : ItSt) (data : Array CData) (hkt : trelOf iv s data < kap0Of iv data)
    (hdy : (0 : ℝ) ≤ dyF iv s data) (hRq : (0 : ℝ) ≤ RqOf iv) (hg : (0 : ℝ) ≤ geoOf iv s data 0)
    (hy0 : (0 : ℝ) ≤ yv0Of iv data) (hRd : (0 : ℝ) ≤ RdYOf iv s data) :
    ((RdLrawOf iv s data : ℝ) / 2 ^ Q + (rmaxOf iv : ℝ) / 2 ^ Q * ((yv0Of iv data : ℝ) / 2 ^ Q) * ((trelOf iv s data : ℝ) / 2 ^ Q)) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s data : ℝ) / 2 ^ Q) ≤ (RdYOf iv s data : ℝ) / 2 ^ Q ∧
    (RdYOf iv s data : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q + (dyF iv s data : ℝ) / 2 ^ Q) +
      (RqOf iv : ℝ) / 2 ^ Q * ((yv0Of iv data : ℝ) / 2 ^ Q) * ((dyF iv s data : ℝ) / 2 ^ Q) ≤ (nfzhOf iv s data : ℝ) / 2 ^ Q ∧
    (RqOf iv : ℝ) / 2 ^ Q * ((dyF iv s data : ℝ) / 2 ^ Q) * (1 + (geoOf iv s data 0 : ℝ) / 2 ^ Q + (yv0Of iv data : ℝ) / 2 ^ Q) ≤
      (umul (umul (dyF iv s data) (RqOf iv)) (SQ + geoOf iv s data 0 + dyF iv s data + yv0Of iv data) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have e1 : RdYOf iv s data = ((SI.pt (RdLrawOf iv s data) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOf iv s data)) /
      (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s data))).hi := congrFun (congrFun (congrFun (show RdYOf = fun iv s data =>
        ((SI.pt (RdLrawOf iv s data) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOf iv s data)) /
          (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s data))).hi from rfl) iv) s) data
  have e2 : nfzhOf iv s data = umul (RdYOf iv s data) (SQ + yv0Of iv data + dyF iv s data) +
      umul (umul (RqOf iv) (yv0Of iv data)) (dyF iv s data) := congrFun (congrFun (congrFun (show nfzhOf = fun iv s data =>
        umul (RdYOf iv s data) (SQ + yv0Of iv data + dyF iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyF iv s data)
        from rfl) iv) s) data
  have hS : ∀ z : ℤ, (((SQ + z : ℤ) : ℝ)) / 2 ^ Q = 1 + (z : ℝ) / 2 ^ Q := fun z => by
    push_cast; rw [SQ_cast, add_div, div_self hQ0.ne']
  have hd' := div_nonneg hdy hQ0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact le_hi_of_mem (SI.mem_div (SI.mem_add (SI.mem_pt _) (SI.mem_mul (SI.mem_mul (SI.mem_pt _) (SI.mem_pt _))
      (SI.mem_pt _))) (SI.mem_sub (SI.mem_pt _) (SI.mem_pt _))
      (Or.inl (show (0 : ℤ) < kap0Of iv data - trelOf iv s data by omega)))
  · rw [e2, Int.cast_add, add_div]
    have k1 := s3_umul_ge2 (RdYOf iv s data) (SQ + yv0Of iv data + dyF iv s data)
    have h3 : (((SQ + yv0Of iv data + dyF iv s data : ℤ) : ℝ)) / 2 ^ Q =
        1 + (yv0Of iv data : ℝ) / 2 ^ Q + (dyF iv s data : ℝ) / 2 ^ Q := by
      push_cast; rw [SQ_cast, add_div, add_div, div_self hQ0.ne']
    rw [h3] at k1
    have k2 := s4h_qq _ _ _ _ (s3_umul_ge2 (RqOf iv) (yv0Of iv data)) hd' le_rfl
      (mul_nonneg (div_nonneg hRq hQ0.le) (div_nonneg hy0 hQ0.le))
    linarith
  · have h4 : (((SQ + geoOf iv s data 0 + dyF iv s data + yv0Of iv data : ℤ) : ℝ)) / 2 ^ Q =
        1 + (geoOf iv s data 0 : ℝ) / 2 ^ Q + (dyF iv s data : ℝ) / 2 ^ Q + (yv0Of iv data : ℝ) / 2 ^ Q := by
      push_cast; rw [SQ_cast, add_div, add_div, add_div, div_self hQ0.ne']
    have hy' : (0 : ℝ) ≤ ((SQ + geoOf iv s data 0 + dyF iv s data + yv0Of iv data : ℤ) : ℝ) / 2 ^ Q := by
      rw [h4]
      have := div_nonneg hg hQ0.le
      have := div_nonneg hy0 hQ0.le
      linarith
    have k3 := s4h_qq (umul (dyF iv s data) (RqOf iv)) (SQ + geoOf iv s data 0 + dyF iv s data + yv0Of iv data) _ _
      (s3_umul_ge2 (dyF iv s data) (RqOf iv)) hy' le_rfl (mul_nonneg hd' (div_nonneg hRq hQ0.le))
    rw [h4] at k3
    have k4 : (RqOf iv : ℝ) / 2 ^ Q * ((dyF iv s data : ℝ) / 2 ^ Q) * ((dyF iv s data : ℝ) / 2 ^ Q) ≥ 0 :=
      mul_nonneg (mul_nonneg (div_nonneg hRq hQ0.le) hd') hd'
    nlinarith [k3, k4]

/-- the deep radii above their real forms (amv ≤ lhi0, av ≤ lhi0) -/
theorem s4h_si_deep (iv : IvData) (s : ItSt) (data : Array CData) {av amv : ℤ} (hav : 0 < av) (hamv : 0 < amv)
    (havl : av ≤ lhiOf iv 0) (hamvl : amv ≤ lhiOf iv 0) (hyv : 0 ≤ yvOf iv s data) (hrT : 0 ≤ rTfOf iv)
    (hedv : 0 ≤ (s10Of iv s data).edv) (hed : 0 ≤ (s10Of iv s data).ed) (hyh : 0 ≤ yhOf iv s data) :
    (rTfOf iv : ℝ) / 2 ^ Q * (((s10Of iv s data).edv : ℝ) / 2 ^ Q) ≤ (dRyOf iv s data av amv : ℝ) / 2 ^ Q ∧
    (dRyOf iv s data av amv : ℝ) / 2 ^ Q * (1 + (yhOf iv s data : ℝ) / 2 ^ Q + ((s10Of iv s data).ed : ℝ) / 2 ^ Q) +
      (rTfOf iv : ℝ) / 2 ^ Q * ((yvOf iv s data : ℝ) / 2 ^ Q) * (((s10Of iv s data).ed : ℝ) / 2 ^ Q) ≤
      (etahOf iv s data av amv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lhiOf iv 0 : ℝ) := by exact_mod_cast lt_of_lt_of_le hav havl
  have q := fun (z : ℤ) (h : 0 ≤ z) => div_nonneg (show (0 : ℝ) ≤ (z : ℝ) by exact_mod_cast h) hQ0.le
  have hr1 : ∀ w : ℤ, 0 < w → w ≤ lhiOf iv 0 → 1 ≤ ((lhiOf iv 0 : ℝ) / 2 ^ Q) / ((w : ℝ) / 2 ^ Q) := fun w h1 h2 => by
    rw [one_le_div (div_pos (by exact_mod_cast h1) hQ0)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hQ0.le
  have e3 : dRyOf iv s data av amv = (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) *
      SI.pt (yvOf iv s data) / SI.pt av) * SI.pt ((s10Of iv s data).edv)).hi := congrFun (congrFun (congrFun (congrFun (congrFun
        (show dRyOf = fun iv s data av amv => (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) *
          SI.pt (yvOf iv s data) / SI.pt av) * SI.pt ((s10Of iv s data).edv)).hi from rfl) iv) s) data) av) amv
  have h1 : (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) / ((amv : ℝ) / 2 ^ Q) * (1 + (lhiOf iv 0 : ℝ) / 2 ^ Q *
      ((yvOf iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q)) * (((s10Of iv s data).edv : ℝ) / 2 ^ Q) ≤
      (dRyOf iv s data av amv : ℝ) / 2 ^ Q := by
    rw [e3]
    exact le_hi_of_mem (SI.mem_mul (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_pt (rTfOf iv)) (SI.mem_pt (lhiOf iv 0)))
      (SI.mem_pt amv) (Or.inl hamv)) (SI.mem_add mem_one' (SI.mem_div (SI.mem_mul (SI.mem_pt (lhiOf iv 0))
        (SI.mem_pt (yvOf iv s data))) (SI.mem_pt av) (Or.inl hav)))) (SI.mem_pt ((s10Of iv s data).edv)))
  have hA := hr1 amv hamv hamvl
  have hB : 1 ≤ 1 + (lhiOf iv 0 : ℝ) / 2 ^ Q * ((yvOf iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (div_nonneg hl.le hQ0.le) (q _ hyv)) (div_pos (by exact_mod_cast hav) hQ0).le)
  have hdR : (rTfOf iv : ℝ) / 2 ^ Q * (((s10Of iv s data).edv : ℝ) / 2 ^ Q) ≤ (dRyOf iv s data av amv : ℝ) / 2 ^ Q := by
    refine le_trans ?_ h1
    rw [mul_div_assoc]
    have k := mul_le_mul hA hB zero_le_one (le_trans zero_le_one hA)
    rw [one_mul] at k
    exact le_trans (le_mul_of_one_le_left (mul_nonneg (q _ hrT) (q _ hedv)) k) (le_of_eq (by ring))
  refine ⟨hdR, ?_⟩
  have e4 : etahOf iv s data av amv = umul (dRyOf iv s data av amv) (SQ + yhOf iv s data + (s10Of iv s data).ed) +
      (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av * SI.pt ((s10Of iv s data).ed)).hi :=
    congrFun (congrFun (congrFun (congrFun (congrFun (show etahOf = fun iv s data av amv => umul (dRyOf iv s data av amv)
      (SQ + yhOf iv s data + (s10Of iv s data).ed) + (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av *
        SI.pt ((s10Of iv s data).ed)).hi from rfl) iv) s) data) av) amv
  have h2 : (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
      (((s10Of iv s data).ed : ℝ) / 2 ^ Q) ≤ ((SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av *
        SI.pt ((s10Of iv s data).ed)).hi : ℝ) / 2 ^ Q :=
    le_hi_of_mem (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_pt (rTfOf iv)) (SI.mem_pt (lhiOf iv 0)))
      (SI.mem_pt (yvOf iv s data))) (SI.mem_pt av) (Or.inl hav)) (SI.mem_pt ((s10Of iv s data).ed)))
  have k1 := s3_umul_ge2 (dRyOf iv s data av amv) (SQ + yhOf iv s data + (s10Of iv s data).ed)
  rw [e4, Int.cast_add, add_div]
  have hS : (((SQ + yhOf iv s data + (s10Of iv s data).ed : ℤ) : ℝ)) / 2 ^ Q = 1 + (yhOf iv s data : ℝ) / 2 ^ Q +
      ((s10Of iv s data).ed : ℝ) / 2 ^ Q := by push_cast; rw [SQ_cast, add_div, add_div, div_self hQ0.ne']
  rw [hS] at k1
  have hC := hr1 av hav havl
  have k2 : (rTfOf iv : ℝ) / 2 ^ Q * ((yvOf iv s data : ℝ) / 2 ^ Q) * (((s10Of iv s data).ed : ℝ) / 2 ^ Q) ≤
      (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
        (((s10Of iv s data).ed : ℝ) / 2 ^ Q) := by
    have e5 : (rTfOf iv : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
        (((s10Of iv s data).ed : ℝ) / 2 ^ Q) = ((lhiOf iv 0 : ℝ) / 2 ^ Q) / ((av : ℝ) / 2 ^ Q) *
          ((rTfOf iv : ℝ) / 2 ^ Q * ((yvOf iv s data : ℝ) / 2 ^ Q) * (((s10Of iv s data).ed : ℝ) / 2 ^ Q)) := by ring
    rw [e5]
    exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg (q _ hrT) (q _ hyv)) (q _ hed)) hC
  linarith [k1, k2, h2]

end G2Num.CertSJ3Y.S10
