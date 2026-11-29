/-
G2Num.WeakE5AlignN4: (E5) of Lemma A.4 at N = 4, with the composition of appA/FIX_E5_h_v2.tex (6a25afeb). It supersedes `E5_bounds`
of G2Num.WeakE0E5N4 (9cc8a5be, kept unchanged), whose h-type constant 0.201 J used the old three terms (0.0163 J, 0.0036 J, 12.3 J³).
Three shifts, in units of J/16 (kernel-only real lemmas; the inputs are the constants of (E0)-(E3) and one named hypothesis):
- boundary shift sB = 16 ρ ‖Pε_L‖ / J ≤ 1.632 J² ≤ 0.0164 J, from (E1) ‖Pε_L‖ ≤ 0.102 J⁴ and ρ ≤ 1/J;
- model difference sM = 16 ((‖χ_l‖² + ‖w_l‖²) ‖Pũ‖ + d + ‖χ_l‖ ‖Qũ‖)/J ≤ 3.6 J⁴, from (E0) ‖χ_l‖ ≤ 0.415 J², ‖w_l‖ ≤ 12.3 J³,
  (E3) ‖Pũ‖ ≤ 0.181 J, (E2) ‖Qũ‖ ≤ 0.45 J³, and the NAMED HYPOTHESIS d ≤ 0.17 J⁷ (distance from Pũ to its model vector, Section A.8);
- rotation within the cluster sR = 16 ‖w_l‖ ‖Pũ‖ / J ≤ 35.7 J³ ≤ 0.0036 J.
With Lemma A.3(a), |δ_l| ≤ 0.26719 J (top, bottom types), |δ_l| ≤ 0.17902 J (h), δ2 - δ4 ≥ 0.52766 J, the stated constants hold:
0.2872 J ≤ 0.29 J, 0.1991 J ≤ 0.20 J (h), and δ2 - δ4 ≥ 0.4876 J ≥ 0.48 J.
-/
import Mathlib.Tactic

namespace G2Num.WeakE5AlignN4

theorem shift_boundary {J ρ e : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / J) (he0 : 0 ≤ e)
    (he : e ≤ 102 / 1000 * J ^ 4) :
    16 * ρ * e / J ≤ 1632 / 1000 * J ^ 2 ∧ 1632 / 1000 * J ^ 2 ≤ 164 / 10000 * J := by
  constructor
  · rw [div_le_iff₀ h0]
    have h2 : ρ * e ≤ (1 / J) * (102 / 1000 * J ^ 4) := mul_le_mul hρ he he0 (by positivity)
    have e1 : (1 / J) * (102 / 1000 * J ^ 4) = 102 / 1000 * J ^ 3 := by field_simp
    rw [e1] at h2
    nlinarith [h2]
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]

theorem shift_model {J x w u d q : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2)
    (hw0 : 0 ≤ w) (hw : w ≤ 123 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 181 / 1000 * J) (hd : d ≤ 17 / 100 * J ^ 7)
    (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3) :
    16 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J ≤ 36 / 10 * J ^ 4 := by
  rw [div_le_iff₀ h0]
  have hx2 : x ^ 2 ≤ (415 / 1000 * J ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hw2 : w ^ 2 ≤ (123 / 10 * J ^ 3) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  have hs : (x ^ 2 + w ^ 2) * u ≤ ((415 / 1000 * J ^ 2) ^ 2 + (123 / 10 * J ^ 3) ^ 2) * (181 / 1000 * J) :=
    mul_le_mul (add_le_add hx2 hw2) hu hu0 (by positivity)
  have hxq : x * q ≤ (415 / 1000 * J ^ 2) * (45 / 100 * J ^ 3) := mul_le_mul hx hq hq0 (by positivity)
  have e2 : ((415 / 1000 * J ^ 2) ^ 2 + (123 / 10 * J ^ 3) ^ 2) * (181 / 1000 * J) + 17 / 100 * J ^ 7 +
      (415 / 1000 * J ^ 2) * (45 / 100 * J ^ 3) =
      J ^ 5 * (415 ^ 2 * 181 / 10 ^ 9 + 415 * 45 / 10 ^ 5) + J ^ 5 * J ^ 2 * (123 ^ 2 * 181 / 10 ^ 5 + 17 / 100) := by ring
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ5 : 0 < J ^ 5 := by positivity
  have h7 : J ^ 5 * J ^ 2 ≤ J ^ 5 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ5.le
  have e3 : 36 / 10 * J ^ 4 * J = J ^ 5 * (36 / 10) := by ring
  rw [e3]
  nlinarith [hs, hxq, hd, h7, e2]

theorem shift_rotation {J w u : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hw : w ≤ 123 / 10 * J ^ 3) (hu0 : 0 ≤ u)
    (hu : u ≤ 181 / 1000 * J) : 16 * w * u / J ≤ 357 / 10 * J ^ 3 ∧ 357 / 10 * J ^ 3 ≤ 36 / 10000 * J := by
  constructor
  · rw [div_le_iff₀ h0]
    have h2 : w * u ≤ (123 / 10 * J ^ 3) * (181 / 1000 * J) := mul_le_mul hw hu hu0 (by positivity)
    have e : (123 / 10 * J ^ 3) * (181 / 1000 * J) = 123 * 181 / 10000 * J ^ 4 := by ring
    have e' : 357 / 10 * J ^ 3 * J = 357 / 10 * J ^ 4 := by ring
    rw [e] at h2; rw [e']
    nlinarith [h2, pow_nonneg h0.le 4]
  · have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hJ2 h0.le]

/-- (E5) with the stated constants, from the model values of Lemma A.3(a) and the three shifts -/
theorem E5_bounds_v2 {J δtb δh dd sB sM sR : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100)
    (hB : sB ≤ 164 / 10000 * J) (hM : sM ≤ 36 / 10 * J ^ 4) (hR : sR ≤ 36 / 10000 * J)
    (htb : |δtb| ≤ 26719 / 100000 * J) (hh : |δh| ≤ 17902 / 100000 * J) (hdd : 52766 / 100000 * J ≤ dd) :
    |δtb| + sB + sM + sR ≤ 2872 / 10000 * J ∧ (2872 / 10000 : ℝ) * J ≤ 29 / 100 * J ∧
    |δh| + sB + sM + sR ≤ 1991 / 10000 * J ∧ (1991 / 10000 : ℝ) * J ≤ 20 / 100 * J ∧
    4876 / 10000 * J ≤ dd - 2 * (sB + sM + sR) ∧ (48 / 100 : ℝ) * J ≤ 4876 / 10000 * J := by
  have hJ3 : J ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ h0.le h1 3
  have hJ4 : J ^ 4 ≤ J * (1 / 100) ^ 3 := by
    have e : J ^ 4 = J * J ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hJ3 h0.le
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- the composition from the raw quantities: the shifts of FIX_E5_h_v2 and (E5) -/
theorem E5_from_shifts {J ρ e x w u d q δtb δh dd : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / J) (he0 : 0 ≤ e) (he : e ≤ 102 / 1000 * J ^ 4)
    (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ 123 / 10 * J ^ 3)
    (hu0 : 0 ≤ u) (hu : u ≤ 181 / 1000 * J) (hd : d ≤ 17 / 100 * J ^ 7) (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3)
    (htb : |δtb| ≤ 26719 / 100000 * J) (hh : |δh| ≤ 17902 / 100000 * J) (hdd : 52766 / 100000 * J ≤ dd) :
    let sB := 16 * ρ * e / J
    let sM := 16 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J
    let sR := 16 * w * u / J
    |δtb| + sB + sM + sR ≤ 29 / 100 * J ∧ |δh| + sB + sM + sR ≤ 20 / 100 * J ∧ 48 / 100 * J ≤ dd - 2 * (sB + sM + sR) := by
  intro sB sM sR
  obtain ⟨hB1, hB2⟩ := shift_boundary h0 h1 hρ0 hρ he0 he
  have hM := shift_model h0 h1 hx0 hx hw0 hw hu0 hu hd hq0 hq
  obtain ⟨hR1, hR2⟩ := shift_rotation h0 h1 hw hu0 hu
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := E5_bounds_v2 h0 h1 (le_trans hB1 hB2) hM (le_trans hR1 hR2) htb hh hdd
  exact ⟨le_trans a1 a2, le_trans a3 a4, le_trans a6 a5⟩

end G2Num.WeakE5AlignN4
