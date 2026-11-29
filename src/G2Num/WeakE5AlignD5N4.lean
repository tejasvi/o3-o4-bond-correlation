/-
G2Num.WeakE5AlignD5N4: (E5) of Lemma A.4 at N = 4 with the glue hypothesis d ≤ 0.4 J⁵ on the distance d from Pũ to its model vector,
the clause of paper v3 ("for the three sums below any d ≤ 0.4J^5 suffices", G2_PAPER_v4_43p11_release.tex l.2898), as main asked on
2026-11-27. G2Num.WeakE5AlignN4 (2ab0964c, hypothesis d ≤ 0.17 J⁷, model term 3.6 J⁴) stays unchanged; its shift_boundary and
shift_rotation are reused. With d ≤ 0.4 J⁵ the model term (units of J/16) is at most 9.93 J⁴ ≤ 10 J⁴ ≤ 0.00001 J, and the three sums
still give 0.2872 J ≤ 0.29 J (top, bottom), 0.1991 J ≤ 0.20 J (h) and δ2 - δ4 ≥ 0.4876 J ≥ 0.48 J. Kernel-only real lemmas.
-/
import G2Num.WeakE5AlignN4

namespace G2Num.WeakE5AlignD5N4

/-- the model difference with d ≤ 0.4 J⁵ -/
theorem shift_model_d5 {J x w u d q : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2)
    (hw0 : 0 ≤ w) (hw : w ≤ 123 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 181 / 1000 * J) (hd : d ≤ 4 / 10 * J ^ 5)
    (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3) :
    16 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J ≤ 10 * J ^ 4 := by
  rw [div_le_iff₀ h0]
  have hx2 : x ^ 2 ≤ (415 / 1000 * J ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hw2 : w ^ 2 ≤ (123 / 10 * J ^ 3) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  have hs : (x ^ 2 + w ^ 2) * u ≤ ((415 / 1000 * J ^ 2) ^ 2 + (123 / 10 * J ^ 3) ^ 2) * (181 / 1000 * J) :=
    mul_le_mul (add_le_add hx2 hw2) hu hu0 (by positivity)
  have hxq : x * q ≤ (415 / 1000 * J ^ 2) * (45 / 100 * J ^ 3) := mul_le_mul hx hq hq0 (by positivity)
  have e2 : ((415 / 1000 * J ^ 2) ^ 2 + (123 / 10 * J ^ 3) ^ 2) * (181 / 1000 * J) + 4 / 10 * J ^ 5 +
      (415 / 1000 * J ^ 2) * (45 / 100 * J ^ 3) =
      J ^ 5 * (415 ^ 2 * 181 / 10 ^ 9 + 4 / 10 + 415 * 45 / 10 ^ 5) + J ^ 5 * J ^ 2 * (123 ^ 2 * 181 / 10 ^ 5) := by ring
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ5 : 0 < J ^ 5 := by positivity
  have h7 : J ^ 5 * J ^ 2 ≤ J ^ 5 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ5.le
  have e3 : 10 * J ^ 4 * J = J ^ 5 * 10 := by ring
  rw [e3]
  nlinarith [hs, hxq, hd, h7, e2]

/-- (E5) with the stated constants, from the model values of Lemma A.3(a) and the three shifts (model term ≤ 10 J⁴) -/
theorem E5_bounds_d5 {J δtb δh dd sB sM sR : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100)
    (hB : sB ≤ 164 / 10000 * J) (hM : sM ≤ 10 * J ^ 4) (hR : sR ≤ 36 / 10000 * J)
    (htb : |δtb| ≤ 26719 / 100000 * J) (hh : |δh| ≤ 17902 / 100000 * J) (hdd : 52766 / 100000 * J ≤ dd) :
    |δtb| + sB + sM + sR ≤ 2872 / 10000 * J ∧ (2872 / 10000 : ℝ) * J ≤ 29 / 100 * J ∧
    |δh| + sB + sM + sR ≤ 1991 / 10000 * J ∧ (1991 / 10000 : ℝ) * J ≤ 20 / 100 * J ∧
    4876 / 10000 * J ≤ dd - 2 * (sB + sM + sR) ∧ (48 / 100 : ℝ) * J ≤ 4876 / 10000 * J := by
  have hJ3 : J ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ h0.le h1 3
  have hJ4 : J ^ 4 ≤ J * (1 / 100) ^ 3 := by
    have e : J ^ 4 = J * J ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hJ3 h0.le
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- the composition from the raw quantities with the glue hypothesis d ≤ 0.4 J⁵ -/
theorem E5_from_shifts_d5 {J ρ e x w u d q δtb δh dd : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / J) (he0 : 0 ≤ e) (he : e ≤ 102 / 1000 * J ^ 4)
    (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ 123 / 10 * J ^ 3)
    (hu0 : 0 ≤ u) (hu : u ≤ 181 / 1000 * J) (hd : d ≤ 4 / 10 * J ^ 5) (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3)
    (htb : |δtb| ≤ 26719 / 100000 * J) (hh : |δh| ≤ 17902 / 100000 * J) (hdd : 52766 / 100000 * J ≤ dd) :
    let sB := 16 * ρ * e / J
    let sM := 16 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J
    let sR := 16 * w * u / J
    |δtb| + sB + sM + sR ≤ 29 / 100 * J ∧ |δh| + sB + sM + sR ≤ 20 / 100 * J ∧ 48 / 100 * J ≤ dd - 2 * (sB + sM + sR) := by
  intro sB sM sR
  obtain ⟨hB1, hB2⟩ := G2Num.WeakE5AlignN4.shift_boundary h0 h1 hρ0 hρ he0 he
  have hM := shift_model_d5 h0 h1 hx0 hx hw0 hw hu0 hu hd hq0 hq
  obtain ⟨hR1, hR2⟩ := G2Num.WeakE5AlignN4.shift_rotation h0 h1 hw hu0 hu
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := E5_bounds_d5 h0 h1 (le_trans hB1 hB2) hM (le_trans hR1 hR2) htb hh hdd
  exact ⟨le_trans a1 a2, le_trans a3 a4, le_trans a6 a5⟩

end G2Num.WeakE5AlignD5N4
