/-
G2S1.W2cA3VEN3 (W2c part 3, the N = 3 port of G2S1.W2cA3VE by with hand patches for the
√N, β_0, γ_0 and unit steps;: Lemma A.3 for the vertical types at N = 3: (a) from the boxes
d2a, d4a through d24_a_eq3, ua_box3, D110_eq3, D101_eq3; (b) a - bb, a - b, t0 - b from f0_abb, f0_ab, f0_t0b.
-/
import G2S1.W2cA3VDN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

set_option maxHeartbeats 2000000 in
/-- Lemma A.3(a), type a (vertical): δ_2/J ∈ [0.26313, 0.26579], δ_4/J ∈ [-0.26719, -0.26453] -/
theorem delta_a_box3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t zp zm : ℝ}
    (ht : t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)))
    (htfix : phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t)
    (hzp : zp ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)))
    (hzm : zm ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)))
    (he : Mw 3 J ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) =
      t • ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))) :
    36210 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪v4 (x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2)
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.sin (thZ3 J zp))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2),
      uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 1 ∧
    18 / (Real.sqrt 3 * J) * ⟪v4 (x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2)
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.sin (thZ3 J zp))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2),
      uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 1 ≤ 36633 / 100000 * J ∧
    -(36856 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪v4 (x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2)
        (-(1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.cos (thZ3 J zm)))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2),
      uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 1 ∧
    18 / (Real.sqrt 3 * J) * ⟪v4 (x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2)
        (-(1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.cos (thZ3 J zm)))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2),
      uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 1 ≤ -(36433 / 100000) * J := by
  have h := rg3 hJ hJ1
  have hJ0 : J ≠ 0 := hJ.ne'
  have hJ2 : 0 < J ^ 2 := by positivity
  -- the angles
  set e2 := epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
    (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp) with he2
  set e4 := epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
    (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm) with he4
  have hth2 : thZ3 J zp = π / 4 + e2 := rfl
  have hth4 : thZ3 J zm = π / 4 + e4 := rfl
  have he2b := eps_box3 hJ hJ1 hzp
  have he4b := eps_box3 hJ hJ1 hzm
  obtain ⟨s2l, s2u, c2l, c2u⟩ := sc_box3 hJ hJ1 he2b
  obtain ⟨s4l, s4u, c4l, c4u⟩ := sc_box3 hJ hJ1 he4b
  have hEH : (0 : ℝ) ≤ (106114260313 / 1000000000000 : ℝ) := by norm_num
  have ha2 : |e2| ≤ J * (106114260313 / 1000000000000) := by
    have hl := he2b.1; have hu := he2b.2
    rw [div_le_iff₀ hJ] at hu; rw [le_div_iff₀ hJ] at hl
    push_cast at hl hu
    rw [abs_le]; constructor <;> nlinarith
  have ha4 : |e4| ≤ J * (106114260313 / 1000000000000) := by
    have hl := he4b.1; have hu := he4b.2
    rw [div_le_iff₀ hJ] at hu; rw [le_div_iff₀ hJ] at hl
    push_cast at hl hu
    rw [abs_le]; constructor <;> nlinarith
  -- ψ_k(0) and ν_k
  set q2 := x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2) with hq2
  set q4 := x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2) with hq4
  set n2 := 1 / Real.sqrt (1 + x0P3 J zp ^ 2) with hn2
  set n4 := 1 / Real.sqrt (1 + x0M3 J zm ^ 2) with hn4
  have c1 := Real.cos_sq_add_sin_sq (thZ3 J zp)
  have c2 : Real.sin (thZ3 J zm) ^ 2 + (-Real.cos (thZ3 J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  have hp2 : |q2| ≤ 272188377807 / 1000000000000 * J ^ 2 := (h.psi0_nu hzp c1).1
  have hp4 : |q4| ≤ 272188377807 / 1000000000000 * J ^ 2 := (h.psi0_nu hzm c2).1
  have hnu2 : Real.sqrt (1 - q2 ^ 2) = n2 := sqrt_one_sub_div _
  have hnu4 : Real.sqrt (1 - q4 ^ 2) = n4 := sqrt_one_sub_div _
  have hp2' : |q2| ≤ ((272188377807 / 1000000000000 : ℚ) : ℝ) * J ^ 2 := by push_cast; linarith
  have hp4' : |q4| ≤ ((272188377807 / 1000000000000 : ℚ) : ℝ) * J ^ 2 := by push_cast; linarith
  obtain ⟨v2l, v2u⟩ := G2Num.WeakW2cN3.nuJ_range hJ hJ1 hp2'
  obtain ⟨v4l, v4u⟩ := G2Num.WeakW2cN3.nuJ_range hJ hJ1 hp4'
  rw [hnu2] at v2l v2u
  rw [hnu4] at v4l v4u
  -- the unknown-sign factors
  set t1 := 2 * (Real.cos e2 - Real.cos e4) / (J ^ 2 * (11260236241775126857969 / 1000000000000000000000000)) with ht1
  set t2 := (n2 - n4) * (Real.cos e2 - Real.sin e2) * Real.sqrt 2 / (2 * J ^ 4 * (74086513013206170129249 / 1000000000000000000000000)) with ht2
  set t3 := (q2 - q4) / (2 * J ^ 2 * (272188377807 / 1000000000000)) with ht3
  set t4 := (q2 + q4) / (2 * J ^ 2 * (272188377807 / 1000000000000)) with ht4
  have hc := cos_diff_le3 ha2 ha4
  have hEH2 : J ^ 2 * (106114260313 / 1000000000000) ^ 2 / 2 = J ^ 2 * (11260236241775126857969 / 1000000000000000000000000) / 2 := by
    norm_num
  rw [hEH2] at hc
  have ht1b : -1 ≤ t1 ∧ t1 ≤ 1 := by
    rw [ht1, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < J ^ 2 * (11260236241775126857969 / 1000000000000000000000000)),
      div_le_one (by positivity), abs_mul, abs_two]
    linarith
  have hnd : |n2 - n4| ≤ (272188377807 / 1000000000000 * J ^ 2) ^ 2 := by
    rw [← hnu2, ← hnu4]; exact nu_diff_le3 hp2 hp4 (by nlinarith)
  have hcs := cos_sub_sin_le3 e2
  have ht2b : -1 ≤ t2 ∧ t2 ≤ 1 := by
    rw [ht2, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * J ^ 4 * (74086513013206170129249 / 1000000000000000000000000)), div_le_one (by positivity),
      abs_mul, abs_mul, abs_of_pos sqrt2_pos]
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := sqrt2_sq
    have := mul_le_mul hnd hcs (abs_nonneg _) (by positivity)
    nlinarith [sqrt2_pos, abs_nonneg (n2 - n4), abs_nonneg (Real.cos e2 - Real.sin e2)]
  have ht3b : -1 ≤ t3 ∧ t3 ≤ 1 := by
    rw [ht3, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * J ^ 2 * (272188377807 / 1000000000000)), div_le_one (by positivity)]
    have := abs_sub q2 q4
    linarith
  have ht4b : -1 ≤ t4 ∧ t4 ≤ 1 := by
    rw [ht4, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * J ^ 2 * (272188377807 / 1000000000000)), div_le_one (by positivity)]
    have := abs_add_le q2 q4
    linarith
  set t7 := q2 / (J ^ 2 * (272188377807 / 1000000000000)) with ht7
  set t8 := q4 / (J ^ 2 * (272188377807 / 1000000000000)) with ht8
  have ht7b : -1 ≤ t7 ∧ t7 ≤ 1 := by
    rw [ht7, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < J ^ 2 * (272188377807 / 1000000000000)), div_le_one (by positivity)]
    linarith
  have ht8b : -1 ≤ t8 ∧ t8 ≤ 1 := by
    rw [ht8, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < J ^ 2 * (272188377807 / 1000000000000)), div_le_one (by positivity)]
    linarith
  -- μ_1 and the value lemmas
  set m := (t - 1) / J ^ 2 with hm
  obtain ⟨ml, mu⟩ := mu1_box3 hJ hJ1 ht htfix
  have hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (h.D_pos ht.1)).ne'
  have hρ : EnvOK3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m, Real.sin e2 / J, Real.sin e4 / J,
      (Real.cos e2 - 1) / J ^ 2, (Real.cos e4 - 1) / J ^ 2, (n2 - 1) / J ^ 2, (n4 - 1) / J ^ 2, t1, t2, t3, t4, 0, 0, t7, t8]
      J 0 m := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx : EnvX3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m, Real.sin e2 / J, Real.sin e4 / J,
      (Real.cos e2 - 1) / J ^ 2, (Real.cos e4 - 1) / J ^ 2, (n2 - 1) / J ^ 2, (n4 - 1) / J ^ 2, t1, t2, t3, t4, 0, 0, t7, t8]
      (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2) t1 t2 t3 t4 0 0 t7 t8 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmu0 : PyN3.mu1 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m, Real.sin e2 / J, Real.sin e4 / J,
      (Real.cos e2 - 1) / J ^ 2, (Real.cos e4 - 1) / J ^ 2, (n2 - 1) / J ^ 2, (n4 - 1) / J ^ 2, t1, t2, t3, t4, 0, 0, t7, t8] ≠ 0 := by
    rw [v3_mu1 hρ hJ hJ1]; positivity
  have hdet0 := v3_det hρ hJ hJ1 (t := t) rfl
  have ht1 : 1 ≤ t := by nlinarith [ht.1, h.d_lo, sq_nonneg J]
  have huA := ua_box3 hρ hJ hJ1 rfl hD ht1 he
  have hD110 := D110_eq3 hρ hJ hJ1 hmu0 (by rw [hdet0]; exact hD)
  have hD101 := D101_eq3 hρ hJ hJ1 hmu0 (by rw [hdet0]; exact hD)
  have key := d24_a_eq3 hJ hρ hx (v3_urho hρ hJ hJ1) (v3_Jrho hρ hJ hJ1) (v3_uN hρ hJ hJ1) (v3_N1 hρ hJ hJ1 rfl hD)
    (v3_ubeta hρ hJ hJ1 hmu0 (by rw [hdet0]; exact hD)) (v3_betaw hρ hJ hJ1 rfl hD) (v3_gamJ3 hρ hJ hJ1 rfl hD)
    (v3_beta0 hρ hJ hJ1) huA hD110 hD101
  have hm' : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ) := by push_cast; exact ⟨ml, mu⟩
  have hb2 := G2Num.WeakW2cN3.box_d2a (z := 0) (z' := 0) (t5 := 0) (t6 := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm' ⟨s2l, s2u⟩
    ⟨s4l, s4u⟩ ⟨c2l, c2u⟩ ⟨c4l, c4u⟩ ⟨v2l, v2u⟩ ⟨v4l, v4u⟩ ht1b ht2b ht3b ht4b ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ht7b ht8b
  have hb4 := G2Num.WeakW2cN3.box_d4a (z := 0) (z' := 0) (t5 := 0) (t6 := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm' ⟨s2l, s2u⟩
    ⟨s4l, s4u⟩ ⟨c2l, c2u⟩ ⟨c4l, c4u⟩ ⟨v2l, v2u⟩ ⟨v4l, v4u⟩ ht1b ht2b ht3b ht4b ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ht7b ht8b
  rw [PyN3.eval_d2a, key.1] at hb2
  rw [PyN3.eval_d4a, key.2] at hb4
  push_cast at hb2 hb4
  obtain ⟨b2l, b2u⟩ := hb2
  obtain ⟨b4l, b4u⟩ := hb4
  rw [le_div_iff₀ hJ] at b2l b4l
  rw [div_le_iff₀ hJ] at b2u b4u
  rw [hth2, hth4]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Lemma A.3(b) for the vertical pairs: a - bb, a - b, t0 - b -/
theorem f0_a_box3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t : ℝ}
    (ht : t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)))
    (htfix : phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t)
    (he : Mw 3 J ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) =
      t • ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))) :
    9994 / 10000 * (J ^ 4 / 243) ≤
      ⟪uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)),
        refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
          ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)))⟫_ℝ ∧
    9994 / 10000 * (J ^ 4 / 243) ≤
      ⟪uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)),
        refl4 (uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)))⟫_ℝ ∧
    9994 / 10000 * (J ^ 4 / 243) ≤
      ⟪cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) (bEnd 3 J),
        refl4 (uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)))⟫_ℝ := by
  have h := rg3 hJ hJ1
  have hJ4 : 0 < J ^ 4 := by positivity
  set m := (t - 1) / J ^ 2 with hm
  obtain ⟨ml, mu⟩ := mu1_box3 hJ hJ1 ht htfix
  have hm' : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ) := by push_cast; exact ⟨ml, mu⟩
  have hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (h.D_pos ht.1)).ne'
  have hρ : EnvOK3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m] J 0 m :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hk0 : 0 < momJ 3 0 J := by rw [momJ_zero_eq (by norm_num)]; exact kConc_pos (by norm_num) 0 hJ
  have hk1 : 0 < momJ 3 1 J := by rw [momJ_one_eq (by norm_num)]; exact kConc_pos (by norm_num) 1 hJ
  have hβ : 0 < x1T3 J t / Real.sqrt 2 := by
    have := (h.beta_bounds ht).1; have : 0 < Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) := by positivity
    unfold x1T3; linarith
  have hγ : 0 < x2T3 J t := by
    have := (h.gamma_bounds ht).1; have : 0 < Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) := by positivity
    unfold x2T3; linarith
  have hden : 1 + 2 * (x1T3 J t / Real.sqrt 2) * (Real.sqrt 3 * momJ 3 1 J ^ 2 / momJ 3 0 J ^ 2) +
      x2T3 J t * (Real.sqrt 3 * momJ 3 1 J ^ 3 / momJ 3 0 J ^ 3) ≠ 0 := by positivity
  have ht1 : 1 ≤ t := by nlinarith [ht.1, h.d_lo, sq_nonneg J]
  have huA := ua_box3 hρ hJ hJ1 rfl hD ht1 he
  have key := f0_a_eq3 hJ hρ (v3_Jrho hρ hJ hJ1) (v3_N1 hρ hJ hJ1 rfl hD) (v3_betaw hρ hJ hJ1 rfl hD)
    (v3_gamJ3 hρ hJ hJ1 rfl hD) (v3_betab hρ hJ hJ1) (v3_gamb hρ hJ hJ1) (v3_gam0 hρ hJ hJ1) hden huA
  have b1 := (G2Num.WeakW2cN3.box_f0_abb (z := 0) (z' := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hm').1
  have b2 := (G2Num.WeakW2cN3.box_f0_ab (z := 0) (z' := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hm').1
  have b3 := (G2Num.WeakW2cN3.box_f0_t0b (z := 0) (z' := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hm').1
  rw [PyN3.eval_f0_abb, key.1] at b1
  rw [PyN3.eval_f0_ab, key.2.1] at b2
  rw [PyN3.eval_f0_t0b, key.2.2] at b3
  have hc : (0 : ℝ) < (Real.sqrt 3 / 27) ^ 2 * J ^ 4 := by positivity
  rw [le_div_iff₀ hc] at b1 b2 b3
  have h243 : (Real.sqrt 3 / 27) ^ 2 * J ^ 4 = J ^ 4 / 243 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h243] at b1 b2 b3
  push_cast at b1 b2 b3
  rw [bEnd_eq3]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end G2S1W
