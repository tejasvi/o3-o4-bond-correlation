/- generated (mode n2s4c) from L5Fam2.lean 113c07f4 -/
/-
G2Num.SJ4.L5Fam2 (kernel-only; L5.2 for core 5c, part 2): `deriv_holds : stmt_L52_deriv` and `ddiag_holds : stmt_L52_ddiag`. A
function with F' = F ρ on an open set has F^{(k)} = F p_k(ρ, ρ', ρ'') for k ≤ 3 (iter_pk), and (F R)^{(k)} = F Σ_j C(k, j) p_j R^{(k-j)}
(iter_ins); the plain weight has ρ = r_l(J0 + t) - κ/5 (W' = W r), the diagonal ρ = (r_t + r_h + r_bb)/2 - 3κ/10.
-/
import G2Num.SJ4.L5StmtsF
import G2Num.SJ4.L5Rate

noncomputable section

namespace G2Num.CertSJ4.L5

open G2S4a G2Kernel G2Num.PilotS4c

theorem iteratedDeriv_le3 {f g1 g2 g3 : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h1 : ∀ y ∈ U, HasDerivAt f (g1 y) y) (h2 : ∀ y ∈ U, HasDerivAt g1 (g2 y) y) (h3 : ∀ y ∈ U, HasDerivAt g2 (g3 y) y)
    {t : ℝ} (ht : t ∈ U) : iteratedDeriv 1 f t = g1 t ∧ iteratedDeriv 2 f t = g2 t ∧ iteratedDeriv 3 f t = g3 t := by
  have e1 : ∀ y ∈ U, iteratedDeriv 1 f y = g1 y := fun y hy => by rw [iteratedDeriv_one]; exact (h1 y hy).deriv
  have e1' : ∀ y ∈ U, iteratedDeriv 1 f =ᶠ[nhds y] g1 := fun y hy =>
    Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => e1 z hz)
  have e2 : ∀ y ∈ U, iteratedDeriv 2 f y = g2 y := fun y hy => by
    rw [iteratedDeriv_succ, (e1' y hy).deriv_eq]; exact (h2 y hy).deriv
  have e2' : ∀ y ∈ U, iteratedDeriv 2 f =ᶠ[nhds y] g2 := fun y hy =>
    Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => e2 z hz)
  have e3 : iteratedDeriv 3 f t = g3 t := by
    rw [iteratedDeriv_succ, (e2' t ht).deriv_eq]; exact (h3 t ht).deriv
  exact ⟨e1 t ht, e2 t ht, e3⟩

/-- F' = F ρ ⟹ F^{(k)} = F p_k(ρ, ρ', ρ''), k ≤ 3 -/
theorem iter_pk {F ρ ρ1 ρ2 : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ∀ y ∈ U, HasDerivAt F (F y * ρ y) y)
    (hρ : ∀ y ∈ U, HasDerivAt ρ (ρ1 y) y) (hρ1 : ∀ y ∈ U, HasDerivAt ρ1 (ρ2 y) y) {t : ℝ} (ht : t ∈ U) {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k F t = F t * pkR k (ρ t) (ρ1 t) (ρ2 t) := by
  have h2 : ∀ y ∈ U, HasDerivAt (fun y => F y * ρ y) (F y * (ρ y * ρ y + ρ1 y)) y := fun y hy =>
    ((hF y hy).mul (hρ y hy)).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  have h3 : ∀ y ∈ U, HasDerivAt (fun y => F y * (ρ y * ρ y + ρ1 y))
      (F y * (ρ y * ρ y * ρ y + 3 * (ρ y * ρ1 y) + ρ2 y)) y := fun y hy =>
    ((hF y hy).mul (((hρ y hy).mul (hρ y hy)).add (hρ1 y hy))).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  obtain ⟨e1, e2, e3⟩ := iteratedDeriv_le3 hU hF h2 h3 ht
  interval_cases k
  · rw [iteratedDeriv_zero]; unfold pkR; ring
  · rw [e1]; rfl
  · rw [e2]; rfl
  · rw [e3]; rfl

theorem insR_eq0 (ρ ρ1 ρ2 r r1 r2 r3 : ℝ) : insR 0 ρ ρ1 ρ2 r r1 r2 r3 = r := by
  unfold insR; rw [Finset.sum_range_one]; simp only [pkR, rdR, Nat.choose_self, Nat.cast_one, Nat.sub_self]; ring

theorem insR_eq1 (ρ ρ1 ρ2 r r1 r2 r3 : ℝ) : insR 1 ρ ρ1 ρ2 r r1 r2 r3 = ρ * r + r1 := by
  unfold insR
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have c10 : Nat.choose 1 0 = 1 := by decide
  have c11 : Nat.choose 1 1 = 1 := by decide
  simp only [c10, c11, pkR, rdR, Nat.cast_one, Nat.sub_zero, Nat.sub_self]
  ring

theorem insR_eq2 (ρ ρ1 ρ2 r r1 r2 r3 : ℝ) :
    insR 2 ρ ρ1 ρ2 r r1 r2 r3 = (ρ * ρ + ρ1) * r + 2 * (ρ * r1) + r2 := by
  unfold insR
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have c20 : Nat.choose 2 0 = 1 := by decide
  have c21 : Nat.choose 2 1 = 2 := by decide
  have c22 : Nat.choose 2 2 = 1 := by decide
  have d1 : 2 - 1 = 1 := by decide
  simp only [c20, c21, c22, d1, pkR, rdR, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self]
  ring

theorem insR_eq3 (ρ ρ1 ρ2 r r1 r2 r3 : ℝ) :
    insR 3 ρ ρ1 ρ2 r r1 r2 r3 =
      (ρ * ρ * ρ + 3 * (ρ * ρ1) + ρ2) * r + 3 * ((ρ * ρ + ρ1) * r1) + 3 * (ρ * r2) + r3 := by
  unfold insR
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have c30 : Nat.choose 3 0 = 1 := by decide
  have c31 : Nat.choose 3 1 = 3 := by decide
  have c32 : Nat.choose 3 2 = 3 := by decide
  have c33 : Nat.choose 3 3 = 1 := by decide
  have d1 : 3 - 1 = 2 := by decide
  have d2 : 3 - 2 = 1 := by decide
  simp only [c30, c31, c32, c33, d1, d2, pkR, rdR, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self]
  ring

/-- F' = F ρ ⟹ (F R)^{(k)} = F Σ_j C(k, j) p_j R^{(k-j)}, k ≤ 3 -/
theorem iter_ins {F ρ ρ1 ρ2 R R1 R2 R3 : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ∀ y ∈ U, HasDerivAt F (F y * ρ y) y)
    (hρ : ∀ y ∈ U, HasDerivAt ρ (ρ1 y) y) (hρ1 : ∀ y ∈ U, HasDerivAt ρ1 (ρ2 y) y)
    (hR : ∀ y ∈ U, HasDerivAt R (R1 y) y) (hR1 : ∀ y ∈ U, HasDerivAt R1 (R2 y) y) (hR2 : ∀ y ∈ U, HasDerivAt R2 (R3 y) y)
    {t : ℝ} (ht : t ∈ U) {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k (fun y => F y * R y) t = F t * insR k (ρ t) (ρ1 t) (ρ2 t) (R t) (R1 t) (R2 t) (R3 t) := by
  have h1 : ∀ y ∈ U, HasDerivAt (fun y => F y * R y) (F y * (ρ y * R y + R1 y)) y := fun y hy =>
    ((hF y hy).mul (hR y hy)).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  have h2 : ∀ y ∈ U, HasDerivAt (fun y => F y * (ρ y * R y + R1 y))
      (F y * ((ρ y * ρ y + ρ1 y) * R y + 2 * (ρ y * R1 y) + R2 y)) y := fun y hy =>
    ((hF y hy).mul (((hρ y hy).mul (hR y hy)).add (hR1 y hy))).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  have h3 : ∀ y ∈ U, HasDerivAt (fun y => F y * ((ρ y * ρ y + ρ1 y) * R y + 2 * (ρ y * R1 y) + R2 y))
      (F y * ((ρ y * ρ y * ρ y + 3 * (ρ y * ρ1 y) + ρ2 y) * R y + 3 * ((ρ y * ρ y + ρ1 y) * R1 y) + 3 * (ρ y * R2 y) +
        R3 y)) y := fun y hy =>
    ((hF y hy).mul (((((hρ y hy).mul (hρ y hy)).add (hρ1 y hy)).mul (hR y hy)).add
      (((hρ y hy).mul (hR1 y hy)).const_mul 2) |>.add (hR2 y hy))).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  obtain ⟨e1, e2, e3⟩ := iteratedDeriv_le3 hU h1 h2 h3 ht
  interval_cases k
  · rw [iteratedDeriv_zero, insR_eq0]
  · rw [e1, insR_eq1]
  · rw [e2, insR_eq2]
  · rw [e3, insR_eq3]

/-! ### the plain and inserted weights -/

theorem hasDerivAt_shift {g : ℝ → ℝ} {g' J0 y : ℝ} (h : HasDerivAt g g' (J0 + y)) :
    HasDerivAt (fun t => g (J0 + t)) g' y := by
  have h2 : HasDerivAt (fun t : ℝ => J0 + t) 1 y := by simpa using (hasDerivAt_id y).const_add J0
  have h3 := h.comp y h2
  rw [mul_one] at h3
  exact h3

theorem deriv_kConc4_eq {l : ℕ} {J : ℝ} (hJ : 0 < J) : deriv (kConc 4 l) J = rate 4 l J * kConc 4 l J := by
  have hk := kConc_pos (N := 4) (by norm_num) l hJ
  unfold rate; field_simp

theorem hasDerivAt_W4 (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => W4 (J0 + t) l) (W4 (J0 + y) l * rate 4 l (J0 + y)) y := by
  have h := hasDerivAt_shift (hasDerivAt_kConc4 l (J0 + y))
  have h2 := h.const_mul ((l : ℝ) + 1)
  unfold W4
  refine h2.congr_deriv ?_
  rw [deriv_kConc4_eq hy]; ring

theorem hasDerivAt_wPl (J0 c kap : ℝ) (l : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (wPl J0 c kap l) (wPl J0 c kap l y * (rate 4 l (J0 + y) - kap / 5)) y := by
  have hE : HasDerivAt (fun t => Real.exp (-(kap / 5 * t))) (Real.exp (-(kap / 5 * y)) * (-(kap / 5))) y := by
    have := ((hasDerivAt_id y).const_mul (kap / 5)).neg.exp
    simpa using this
  have h := ((hasDerivAt_W4 l hy).const_mul c).mul hE
  unfold wPl
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_rate_shift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => rate 4 l (J0 + t)) (deriv (rate 4 l) (J0 + y)) y :=
  hasDerivAt_shift (hasDerivAt_rate l hy).differentiableAt.hasDerivAt

theorem hasDerivAt_rate1_shift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => deriv (rate 4 l) (J0 + t)) (deriv (deriv (rate 4 l)) (J0 + y)) y :=
  hasDerivAt_shift (hasDerivAt_rate1 l hy).differentiableAt.hasDerivAt

theorem hasDerivAt_rate2_shift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => deriv (deriv (rate 4 l)) (J0 + t)) (deriv (deriv (deriv (rate 4 l))) (J0 + y)) y :=
  hasDerivAt_shift (hasDerivAt_rate2 l hy).differentiableAt.hasDerivAt

theorem deriv_holds : stmt_L52_deriv := by
  intro J0 c kap t l k ht hk
  have hU : IsOpen {y : ℝ | 0 < J0 + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hF : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt (wPl J0 c kap l) (wPl J0 c kap l y * (rate 4 l (J0 + y) - kap / 5)) y :=
    fun y hy => hasDerivAt_wPl J0 c kap l hy
  have hρ : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt (fun t => rate 4 l (J0 + t) - kap / 5) (deriv (rate 4 l) (J0 + y)) y :=
    fun y hy => ((hasDerivAt_rate_shift l hy).sub_const (kap / 5))
  have hρ1 := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_rate1_shift l (J0 := J0) hy
  have hρ2 := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_rate2_shift l (J0 := J0) hy
  have hR := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_rate_shift l (J0 := J0) hy
  refine ⟨iter_pk hU hF hρ hρ1 ht hk, ?_⟩
  have e : wIn J0 c kap l = fun y => wPl J0 c kap l y * rate 4 l (J0 + y) := by
    funext y; unfold wIn wPl; ring
  rw [e]
  exact iter_ins hU hF hρ hρ1 hR hρ1 hρ2 ht hk

/-! ### the diagonal -/

theorem W4_pos {J : ℝ} (hJ : 0 < J) (l : ℕ) : 0 < W4 J l := by
  unfold W4; have := kConc_pos (N := 4) (by norm_num) l hJ; positivity

theorem dd_id {Pv S E a s : ℝ} (hs : 0 < s) (hss : s * s = Pv) :
    Pv * S / (2 * s) * E + s * (E * -a) = s * E * (S / 2 - a) := by
  subst hss
  field_simp
  ring

theorem hasDerivAt_dDiag (J0 c kap : ℝ) (s : Fin 3 → ℕ) {y : ℝ} (hy : 0 < J0 + y) (hc : 0 < c) :
    HasDerivAt (dDiag J0 c kap s) (dDiag J0 c kap s y *
      ((rate 4 (s 0) (J0 + y) + rate 4 (s 1) (J0 + y) + rate 4 (s 2) (J0 + y)) / 2 - 3 * kap / 10)) y := by
  have w0 := W4_pos hy (s 0)
  have w1 := W4_pos hy (s 1)
  have w2 := W4_pos hy (s 2)
  have hP : HasDerivAt (fun t => c * W4 (J0 + t) (s 0) * (c * W4 (J0 + t) (s 1)) * (c * W4 (J0 + t) (s 2)))
      (c * W4 (J0 + y) (s 0) * (c * W4 (J0 + y) (s 1)) * (c * W4 (J0 + y) (s 2)) *
        (rate 4 (s 0) (J0 + y) + rate 4 (s 1) (J0 + y) + rate 4 (s 2) (J0 + y))) y :=
    ((((hasDerivAt_W4 (s 0) hy).const_mul c).mul ((hasDerivAt_W4 (s 1) hy).const_mul c)).mul
      ((hasDerivAt_W4 (s 2) hy).const_mul c)).congr_deriv (by (try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]); ring)
  have hP0 : 0 < c * W4 (J0 + y) (s 0) * (c * W4 (J0 + y) (s 1)) * (c * W4 (J0 + y) (s 2)) := by positivity
  have hS := hP.sqrt hP0.ne'
  have hE : HasDerivAt (fun t => Real.exp (-(3 * kap / 10 * t))) (Real.exp (-(3 * kap / 10 * y)) * (-(3 * kap / 10))) y := by
    have := ((hasDerivAt_id y).const_mul (3 * kap / 10)).neg.exp
    simpa using this
  have h := hS.mul hE
  unfold dDiag
  refine h.congr_deriv ?_
  exact dd_id (Real.sqrt_pos.mpr hP0) (Real.mul_self_sqrt hP0.le)

theorem ddiag_holds : stmt_L52_ddiag := by
  intro J0 c kap t s k ht hc hk
  have hU : IsOpen {y : ℝ | 0 < J0 + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hF := fun y (hy : y ∈ {y : ℝ | 0 < J0 + y}) => hasDerivAt_dDiag J0 c kap s hy hc
  have hρ : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt
      (fun t => (rate 4 (s 0) (J0 + t) + rate 4 (s 1) (J0 + t) + rate 4 (s 2) (J0 + t)) / 2 - 3 * kap / 10)
      ((deriv (rate 4 (s 0)) (J0 + y) + deriv (rate 4 (s 1)) (J0 + y) + deriv (rate 4 (s 2)) (J0 + y)) / 2) y :=
    fun y hy => (((((hasDerivAt_rate_shift (s 0) hy).add (hasDerivAt_rate_shift (s 1) hy)).add
      (hasDerivAt_rate_shift (s 2) hy)).div_const 2).sub_const (3 * kap / 10))
  have hρ1 : ∀ y ∈ {y : ℝ | 0 < J0 + y}, HasDerivAt
      (fun t => (deriv (rate 4 (s 0)) (J0 + t) + deriv (rate 4 (s 1)) (J0 + t) + deriv (rate 4 (s 2)) (J0 + t)) / 2)
      ((deriv (deriv (rate 4 (s 0))) (J0 + y) + deriv (deriv (rate 4 (s 1))) (J0 + y) +
        deriv (deriv (rate 4 (s 2))) (J0 + y)) / 2) y :=
    fun y hy => ((((hasDerivAt_rate1_shift (s 0) hy).add (hasDerivAt_rate1_shift (s 1) hy)).add
      (hasDerivAt_rate1_shift (s 2) hy)).div_const 2)
  exact iter_pk hU hF hρ hρ1 ht hk

end G2Num.CertSJ4.L5
