/- G2Num.SJ3N.L5Fam2_3 (generated from G2Num.L5Fam2_3; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.N3Rate
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c G2Num.CertSJ3N.M G2Num.CertS3c

def stmt_L52_deriv3 : Prop :=
  ∀ (J0 c kap t : ℝ) (l k : ℕ), 0 < J0 + t → k ≤ 3 →
    iteratedDeriv k (wPl3 J0 c kap l) t =
      wPl3 J0 c kap l t * pkR k (rate 3 l (J0 + t) - kap / 5) (deriv (rate 3 l) (J0 + t)) (deriv (deriv (rate 3 l)) (J0 + t)) ∧
    iteratedDeriv k (wIn3 J0 c kap l) t =
      wPl3 J0 c kap l t * insR k (rate 3 l (J0 + t) - kap / 5) (deriv (rate 3 l) (J0 + t)) (deriv (deriv (rate 3 l)) (J0 + t))
        (rate 3 l (J0 + t)) (deriv (rate 3 l) (J0 + t)) (deriv (deriv (rate 3 l)) (J0 + t))
        (deriv (deriv (deriv (rate 3 l))) (J0 + t))

def stmt_L52_ddiag3 : Prop :=
  ∀ (J0 c kap t : ℝ) (s : Fin 3 → ℕ) (k : ℕ), 0 < J0 + t → 0 < c → k ≤ 3 →
    iteratedDeriv k (dDiag3 J0 c kap s) t =
      dDiag3 J0 c kap s t * pkR k ((rate 3 (s 0) (J0 + t) + rate 3 (s 1) (J0 + t) + rate 3 (s 2) (J0 + t)) / 2 - 3 * kap / 10)
        ((deriv (rate 3 (s 0)) (J0 + t) + deriv (rate 3 (s 1)) (J0 + t) + deriv (rate 3 (s 2)) (J0 + t)) / 2)
        ((deriv (deriv (rate 3 (s 0))) (J0 + t) + deriv (deriv (rate 3 (s 1))) (J0 + t) +
          deriv (deriv (rate 3 (s 2))) (J0 + t)) / 2)

theorem deriv_kConc3_eq {l : ℕ} {J : ℝ} (hJ : 0 < J) : deriv (kConc 3 l) J = rate 3 l J * kConc 3 l J := by
  have hk := kConc_pos (N := 3) (by norm_num) l hJ
  unfold rate; field_simp

theorem hasDerivAt_k3 (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => kConc 3 l (J0 + t)) (kConc 3 l (J0 + y) * rate 3 l (J0 + y)) y := by
  have h := hasDerivAt_shift (hasDerivAt_kConc3 l (J0 + y))
  refine h.congr_deriv ?_
  rw [deriv_kConc3_eq hy]; ring

theorem hasDerivAt_wPl3 (J0 c kap : ℝ) (l : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (wPl3 J0 c kap l) (wPl3 J0 c kap l y * (rate 3 l (J0 + y) - kap / 5)) y := by
  have hE : HasDerivAt (fun t => Real.exp (-(kap / 5 * t))) (Real.exp (-(kap / 5 * y)) * (-(kap / 5))) y := by
    have := ((hasDerivAt_id y).const_mul (kap / 5)).neg.exp
    simpa using this
  have h := ((hasDerivAt_k3 l hy).const_mul c).mul hE
  unfold wPl3
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_rate3_shift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => rate 3 l (J0 + t)) (deriv (rate 3 l) (J0 + y)) y :=
  hasDerivAt_shift (hasDerivAt_rate3 l hy).differentiableAt.hasDerivAt

theorem hasDerivAt_rate3_1_shift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => deriv (rate 3 l) (J0 + t)) (deriv (deriv (rate 3 l)) (J0 + y)) y :=
  hasDerivAt_shift (hasDerivAt_rate3_1 l hy).differentiableAt.hasDerivAt

theorem hasDerivAt_rate3_2_shift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => deriv (deriv (rate 3 l)) (J0 + t)) (deriv (deriv (deriv (rate 3 l))) (J0 + y)) y :=
  hasDerivAt_shift (hasDerivAt_rate3_2 l hy).differentiableAt.hasDerivAt

theorem deriv3_holds : stmt_L52_deriv3 := by
  intro J0 c kap t l k ht hk
  have hU : IsOpen {y : ℝ | 0 < J0 + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hF : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt (wPl3 J0 c kap l) (wPl3 J0 c kap l y * (rate 3 l (J0 + y) - kap / 5)) y :=
    fun y hy => hasDerivAt_wPl3 J0 c kap l hy
  have hρ : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt (fun t => rate 3 l (J0 + t) - kap / 5) (deriv (rate 3 l) (J0 + y)) y :=
    fun y hy => ((hasDerivAt_rate3_shift l hy).sub_const (kap / 5))
  have hρ1 := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_rate3_1_shift l (J0 := J0) hy
  have hρ2 := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_rate3_2_shift l (J0 := J0) hy
  have hR := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_rate3_shift l (J0 := J0) hy
  refine ⟨iter_pk hU hF hρ hρ1 ht hk, ?_⟩
  have e : wIn3 J0 c kap l = fun y => wPl3 J0 c kap l y * rate 3 l (J0 + y) := by
    funext y; unfold wIn3 wPl3; ring
  rw [e]
  exact iter_ins hU hF hρ hρ1 hR hρ1 hρ2 ht hk

theorem k3_pos {J : ℝ} (hJ : 0 < J) (l : ℕ) : 0 < kConc 3 l J := kConc_pos (N := 3) (by norm_num) l hJ

theorem hasDerivAt_dDiag3 (J0 c kap : ℝ) (s : Fin 3 → ℕ) {y : ℝ} (hy : 0 < J0 + y) (hc : 0 < c) :
    HasDerivAt (dDiag3 J0 c kap s) (dDiag3 J0 c kap s y *
      ((rate 3 (s 0) (J0 + y) + rate 3 (s 1) (J0 + y) + rate 3 (s 2) (J0 + y)) / 2 - 3 * kap / 10)) y := by
  have w0 := k3_pos hy (s 0)
  have w1 := k3_pos hy (s 1)
  have w2 := k3_pos hy (s 2)
  have hP : HasDerivAt (fun t => c * kConc 3 (s 0) (J0 + t) * (c * kConc 3 (s 1) (J0 + t)) * (c * kConc 3 (s 2) (J0 + t)))
      (c * kConc 3 (s 0) (J0 + y) * (c * kConc 3 (s 1) (J0 + y)) * (c * kConc 3 (s 2) (J0 + y)) *
        (rate 3 (s 0) (J0 + y) + rate 3 (s 1) (J0 + y) + rate 3 (s 2) (J0 + y))) y :=
    ((((hasDerivAt_k3 (s 0) hy).const_mul c).mul ((hasDerivAt_k3 (s 1) hy).const_mul c)).mul
      ((hasDerivAt_k3 (s 2) hy).const_mul c)).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  have hP0 : 0 < c * kConc 3 (s 0) (J0 + y) * (c * kConc 3 (s 1) (J0 + y)) * (c * kConc 3 (s 2) (J0 + y)) := by positivity
  have hS := hP.sqrt hP0.ne'
  have hE : HasDerivAt (fun t => Real.exp (-(3 * kap / 10 * t))) (Real.exp (-(3 * kap / 10 * y)) * (-(3 * kap / 10))) y := by
    have := ((hasDerivAt_id y).const_mul (3 * kap / 10)).neg.exp
    simpa using this
  have h := hS.mul hE
  unfold dDiag3
  refine h.congr_deriv ?_
  exact dd_id (Real.sqrt_pos.mpr hP0) (Real.mul_self_sqrt hP0.le)

theorem ddiag3_holds : stmt_L52_ddiag3 := by
  intro J0 c kap t s k ht hc hk
  have hU : IsOpen {y : ℝ | 0 < J0 + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hF := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_dDiag3 J0 c kap s hy hc
  have hρ : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt
      (fun t => (rate 3 (s 0) (J0 + t) + rate 3 (s 1) (J0 + t) + rate 3 (s 2) (J0 + t)) / 2 - 3 * kap / 10)
      ((deriv (rate 3 (s 0)) (J0 + y) + deriv (rate 3 (s 1)) (J0 + y) + deriv (rate 3 (s 2)) (J0 + y)) / 2) y :=
    fun y hy => (((((hasDerivAt_rate3_shift (s 0) hy).add (hasDerivAt_rate3_shift (s 1) hy)).add
      (hasDerivAt_rate3_shift (s 2) hy)).div_const 2).sub_const (3 * kap / 10))
  have hρ1 : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt
      (fun t => (deriv (rate 3 (s 0)) (J0 + t) + deriv (rate 3 (s 1)) (J0 + t) + deriv (rate 3 (s 2)) (J0 + t)) / 2)
      ((deriv (deriv (rate 3 (s 0))) (J0 + y) + deriv (deriv (rate 3 (s 1))) (J0 + y) +
        deriv (deriv (rate 3 (s 2))) (J0 + y)) / 2) y :=
    fun y hy => ((((hasDerivAt_rate3_1_shift (s 0) hy).add (hasDerivAt_rate3_1_shift (s 1) hy)).add
      (hasDerivAt_rate3_1_shift (s 2) hy)).div_const 2)
  exact iter_pk hU hF hρ hρ1 ht hk

end G2Num.CertSJ3N.L5
