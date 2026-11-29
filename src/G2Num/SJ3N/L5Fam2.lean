/- G2Num.SJ3N.L5Fam2 (generated from G2Num.L5Fam2; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5BesselJ0
import G2S4a.ZonalSum

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c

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

theorem hasDerivAt_shift {g : ℝ → ℝ} {g' J0 y : ℝ} (h : HasDerivAt g g' (J0 + y)) :
    HasDerivAt (fun t => g (J0 + t)) g' y := by
  have h2 : HasDerivAt (fun t : ℝ => J0 + t) 1 y := by simpa using (hasDerivAt_id y).const_add J0
  have h3 := h.comp y h2
  rw [mul_one] at h3
  exact h3

theorem dd_id {Pv S E a s : ℝ} (hs : 0 < s) (hss : s * s = Pv) :
    Pv * S / (2 * s) * E + s * (E * -a) = s * E * (S / 2 - a) := by
  subst hss
  field_simp
  ring

end G2Num.CertSJ3N.L5
