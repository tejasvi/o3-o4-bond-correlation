/-
G2S1.W2cA3PN3 (W2c part 3, the N = 3 port of G2S1.W2cA3P by with hand patches for the
√N, β_0, γ_0 and unit steps;: Lemma A.3(b) for the horizontal top-bottom pairs at N = 3: the
pairings ⟨ũ, ṽ⟩ of t - bb (deep), t0 - bb (one end), t0 - bb0 (both ends), with ṽ the reflection of the top vector, are
(γ_0² J⁴ times) boxes f0 (WeakN3), f0_t0bb, f0_t0bb0, each ≥ 0.9994.
-/
import G2S1.W2cA3TAN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

section vals3
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v3_betab : PyN3.betab_w ρ = Real.sqrt 3 * momJ 3 1 J ^ 2 / momJ 3 0 J ^ 2 / J ^ 2 := by
  have hk0 : momJ 3 0 J ≠ 0 := by rw [momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  rw [PyN3.betab_w, PyN3.sN, v3_k0 h hJ hJ1, v3_k1 h hJ hJ1]; simp only [PyN3.cq]; push_cast
  field_simp

theorem v3_gamb : PyN3.gamb_J3 ρ = Real.sqrt 3 * momJ 3 1 J ^ 3 / momJ 3 0 J ^ 3 / J ^ 3 := by
  have hk0 : momJ 3 0 J ≠ 0 := by rw [momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  rw [PyN3.gamb_J3, PyN3.sN, v3_k0 h hJ hJ1, v3_k1 h hJ hJ1]; simp only [PyN3.cq]; push_cast
  field_simp

theorem v3_gam0 : PyN3.gam0 ρ = Real.sqrt 3 / 27 := by
  rw [PyN3.gam0, PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, Nat.cast_one, div_one]; ring

end vals3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the horizontal top-bottom pairings are the boxes f0, f0_t0bb, f0_t0bb0 (times γ_0² J⁴, γ_0 = √3/27) -/
theorem f0_t_eq3 {ρ : List ℝ} {J z m β γ βb γb : ℝ} (hJ : 0 < J) (hρ : EnvOK3 ρ J z m)
    (hRho : PyN3.Jrho ρ = J * rhoE 3 J) (hN1 : PyN3.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hbeta : PyN3.betaw ρ = β / J ^ 2) (hg : PyN3.gamJ3 ρ = γ / J ^ 3) (hbb : PyN3.betab_w ρ = βb / J ^ 2)
    (hgb : PyN3.gamb_J3 ρ = γb / J ^ 3) (hg0 : PyN3.gam0 ρ = Real.sqrt 3 / 27) (hden : 1 + 2 * β * βb + γ * γb ≠ 0) :
    PyN3.bx_f0 ρ = ⟪cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
        ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β),
      refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
        ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β))⟫_ℝ / ((Real.sqrt 3 / 27) ^ 2 * J ^ 4) ∧
    PyN3.bx_f0_t0bb ρ = ⟪cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) (v4 1 βb γb βb),
      refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
        ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β))⟫_ℝ / ((Real.sqrt 3 / 27) ^ 2 * J ^ 4) ∧
    PyN3.bx_f0_t0bb0 ρ = ⟪cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) (v4 1 βb γb βb),
      refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) (v4 1 βb γb βb))⟫_ℝ /
        ((Real.sqrt 3 / 27) ^ 2 * J ^ 4) := by
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have hσ : (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2) =
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (β ^ 2 + γ ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hn0 : 0 < (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  have hrho : rhoE 3 J = PyN3.Jrho ρ / J := by rw [hRho]; field_simp
  have hn : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = PyN3.N1 ρ := hN1.symm
  have hN0 : PyN3.N1 ρ ≠ 0 := by rw [← hn]; exact hn0.ne'
  have hip : ⟪(1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β, v4 1 βb γb βb⟫_ℝ =
      (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) * (1 + 2 * β * βb + γ * γb) := by
    rw [v4_smul, inner_v4]; ring
  have hipD : ⟪(1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β, Dt (v4 1 βb γb βb)⟫_ℝ =
      (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) * (β * βb + γ * γb) := by
    rw [v4_smul, Dt_v4, inner_v4]; ring
  rw [(cvec_deep (rhoE 3 J) β γ).1, hσ, cvec, hip, hipD]
  simp only [v4_smul, Dt_v4, inner_v4, v4_sub, refl4_v4]
  rw [hn, hrho]
  have hin : (1 : ℝ) + 2 * J ^ 2 * J ^ 2 * (β / J ^ 2) * (βb / J ^ 2) + (J ^ 2) ^ 3 * (γ / J ^ 3) * (γb / J ^ 3) =
      1 + 2 * β * βb + γ * γb := by field_simp
  have hnum : β / J ^ 2 * (βb / J ^ 2) + J ^ 2 * (γ / J ^ 3) * (γb / J ^ 3) = (β * βb + γ * γb) / J ^ 4 := by
    field_simp
  have hNb : PyN3.Nb ρ = 1 / (PyN3.N1 ρ * (1 + 2 * β * βb + γ * γb)) := by
    rw [PyN3.Nb, hρ.e1, hbeta, hg, hbb, hgb]
    simp only [PyN3.cq, Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, div_one]
    rw [hin, one_mul, one_div]
  have hsb : PyN3.sb_w2 ρ = (β * βb + γ * γb) / (J ^ 4 * (1 + 2 * β * βb + γ * γb)) := by
    rw [PyN3.sb_w2, hρ.e1, hbeta, hg, hbb, hgb]
    simp only [PyN3.cq, Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, div_one]
    rw [hin, hnum]
    field_simp
  simp only [PyN3.bx_f0, PyN3.bx_f0_t0bb, PyN3.bx_f0_t0bb0, PyN3.VT_0, PyN3.VT_1, PyN3.VT_2, PyN3.VT_3, PyN3.VT0_0,
    PyN3.VT0_1, PyN3.VT0_2, PyN3.VT0_3, hNb, hsb, PyN3.sig_w2, PyN3.cq, hρ.e1, hg0, hbeta, hg, hbb, hgb]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring


theorem bEnd_eq3 (J : ℝ) : bEnd 3 J = v4 1 (Real.sqrt 3 * momJ 3 1 J ^ 2 / momJ 3 0 J ^ 2)
    (Real.sqrt 3 * momJ 3 1 J ^ 3 / momJ 3 0 J ^ 3) (Real.sqrt 3 * momJ 3 1 J ^ 2 / momJ 3 0 J ^ 2) := by
  rw [bEnd]; norm_num

/-- Lemma A.3(b) for the horizontal pairs: t - bb, t0 - bb, t0 - bb0 -/
theorem f0_t_box3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t : ℝ}
    (ht : t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)))
    (htfix : phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t) :
    9994 / 10000 * (J ^ 4 / 243) ≤
      ⟪cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
          ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)),
        refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
          ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)))⟫_ℝ ∧
    9994 / 10000 * (J ^ 4 / 243) ≤
      ⟪cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) (bEnd 3 J),
        refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
          ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)))⟫_ℝ ∧
    9994 / 10000 * (J ^ 4 / 243) ≤
      ⟪cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) (bEnd 3 J),
        refl4 (cvec (rhoE 3 J) Dt ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
            v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) (bEnd 3 J))⟫_ℝ := by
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
  have key := f0_t_eq3 hJ hρ (v3_Jrho hρ hJ hJ1) (v3_N1 hρ hJ hJ1 rfl hD) (v3_betaw hρ hJ hJ1 rfl hD)
    (v3_gamJ3 hρ hJ hJ1 rfl hD) (v3_betab hρ hJ hJ1) (v3_gamb hρ hJ hJ1) (v3_gam0 hρ hJ hJ1) hden
  have b1 := (G2Num.WeakN3.box_f0 (z := 0) (z' := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm').1
  have b2 := (G2Num.WeakW2cN3.box_f0_t0bb (z := 0) (z' := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hm').1
  have b3 := (G2Num.WeakW2cN3.box_f0_t0bb0 (z := 0) (z' := 0) hJ.le hJ1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hm').1
  rw [PyN3.eval_f0, key.1] at b1
  rw [PyN3.eval_f0_t0bb, key.2.1] at b2
  rw [PyN3.eval_f0_t0bb0, key.2.2] at b3
  have hc : (0 : ℝ) < (Real.sqrt 3 / 27) ^ 2 * J ^ 4 := by positivity
  rw [le_div_iff₀ hc] at b1 b2 b3
  have h243 : (Real.sqrt 3 / 27) ^ 2 * J ^ 4 = J ^ 4 / 243 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h243] at b1 b2 b3
  push_cast at b1 b2 b3
  rw [bEnd_eq3]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end G2S1W
