/-
G2S1.W2cA3TN3 (W2c part 3, the N = 3 port of G2S1.W2cA3T by with hand patches for the
√N, β_0, γ_0 and unit steps;: the β-γ block of the box formulas (betaw, gamJ3, N1, Jrho, the
u-expansions u_rho, u_N, u_beta) at the inputs of the eigen-data, in terms of ψ_1's parameters β = x1T3/√2, γ = x2T3, N_1 and ρ.
-/
import G2S1.W2cA3EnvN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

section vals2
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v3_aw' : PyN3.aw ρ = aE 3 J / J ^ 2 := by
  rw [v3_aw h hJ hJ1]; field_simp
theorem v3_bJ3' : PyN3.bJ3 ρ = bE 3 J / J ^ 3 := by
  rw [v3_bJ3 h hJ hJ1]; field_simp
theorem v3_k1w' : PyN3.k1w ρ = kapE 3 J / J ^ 2 := by
  rw [v3_k1w h hJ hJ1]; field_simp
theorem v3_omJ' : PyN3.omJ ρ = omE 3 J / J := by
  rw [v3_omJ h hJ hJ1]; field_simp

theorem v3_det {t : ℝ} (hm : m = (t - 1) / J ^ 2) :
    PyN3.det ρ = (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 := by
  have hmu : PyN3.mu1 ρ = t := by rw [v3_mu1 h hJ hJ1, hm]; field_simp; ring
  rw [PyN3.det, hmu, v3_k1_ h hJ hJ1, v3_hp h hJ hJ1, v3_h1 h hJ hJ1, v3_om h hJ hJ1]; ring

theorem v3_betaw {t : ℝ} (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0) :
    PyN3.betaw ρ = x1T3 J t / Real.sqrt 2 / J ^ 2 := by
  have hmu : PyN3.mu1 ρ = t := by rw [v3_mu1 h hJ hJ1, hm]; field_simp; ring
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  rw [PyN3.betaw, v3_det h hJ hJ1 hm, hmu, v3_k1_ h hJ hJ1, v3_h1 h hJ hJ1, v3_aw' h hJ hJ1, v3_k1w' h hJ hJ1,
    v3_omJ' h hJ hJ1, v3_bJ3' h hJ hJ1, h.e1, PyN3.s2, x1T3]
  simp only [PyN3.cq]; push_cast
  field_simp

theorem v3_gamJ3 {t : ℝ} (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0) :
    PyN3.gamJ3 ρ = x2T3 J t / J ^ 3 := by
  have hmu : PyN3.mu1 ρ = t := by rw [v3_mu1 h hJ hJ1, hm]; field_simp; ring
  rw [PyN3.gamJ3, v3_det h hJ hJ1 hm, hmu, v3_k1_ h hJ hJ1, v3_hp h hJ hJ1, v3_aw' h hJ hJ1, v3_k1w' h hJ hJ1,
    v3_omJ' h hJ hJ1, v3_bJ3' h hJ hJ1, h.e1, x2T3]
  field_simp
  ring

theorem v3_N1 {t : ℝ} (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0) :
    PyN3.N1 ρ = (1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [rpow_neg_half (by positivity), PyN3.N1, v3_betaw h hJ hJ1 hm hD, v3_gamJ3 h hJ hJ1 hm hD, h.e1, h.e0]
  have e1 : J ^ 2 * (x1T3 J t / Real.sqrt 2 / J ^ 2) = x1T3 J t / Real.sqrt 2 := by field_simp
  have e2 : J ^ 2 * J * (x2T3 J t / J ^ 3) = x2T3 J t := by field_simp
  rw [e1, e2]
  simp only [PyN3.cq]; norm_num [one_div]

theorem v3_Jrho : PyN3.Jrho ρ = J * rhoE 3 J := by
  rw [PyN3.Jrho, v3_m2 h hJ hJ1, h.e1, h.e3, v3_k0 h hJ hJ1, rhoE_eq (by norm_num) hJ, v3_k1 h hJ hJ1, h.e3]
  have hK : K1r 3 J ≠ 0 := by
    have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : momJ 3 0 J ≠ 0 := by rw [momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  field_simp

theorem v3_beta0 : PyN3.beta0 ρ = Real.sqrt 3 / 9 := by
  rw [PyN3.beta0, PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, Nat.cast_one, div_one]; ring

theorem v3_urho : PyN3.Jrho ρ = 1 + J ^ 2 * PyN3.u_rho ρ := by
  have hK : K1r 3 J ≠ 0 := by
    have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN3.k0 ρ ≠ 0 := by
    rw [v3_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hrem := K1r_rem (N := 3) (by norm_num) (J := J) (by nlinarith)
  rw [PyN3.Jrho, PyN3.u_rho, PyN3.m2, h.e1, h.e3, h.e4, h.e5]
  simp only [PyN3.cq]; push_cast
  field_simp
  rw [hrem]; push_cast; ring

theorem v3_uN : PyN3.N1 ρ = 1 + J ^ 2 * PyN3.u_N ρ := by
  have hn : PyN3.N1 ρ = (Real.sqrt (1 + 2 * (J ^ 2 * PyN3.betaw ρ) ^ 2 + (J ^ 2 * J * PyN3.gamJ3 ρ) ^ 2))⁻¹ := by
    rw [PyN3.N1, h.e1, h.e0]; simp only [PyN3.cq]; norm_num
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * (J ^ 2 * PyN3.betaw ρ) ^ 2 + (J ^ 2 * J * PyN3.gamJ3 ρ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  rw [show 1 + 2 * (J ^ 2 * PyN3.betaw ρ) ^ 2 + (J ^ 2 * J * PyN3.gamJ3 ρ) ^ 2 = 1 + x by rw [hx]; ring] at hn
  have hs : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  have hn0 : 0 < PyN3.N1 ρ := by rw [hn]; positivity
  have hsq : PyN3.N1 ρ ^ 2 * (1 + x) = 1 := by
    rw [hn, inv_pow, Real.sq_sqrt (by linarith)]; field_simp
  have h1n : 1 + PyN3.N1 ρ ≠ 0 := by linarith
  have hq : J ^ 2 * PyN3.u_N ρ = -(PyN3.N1 ρ ^ 2 * x) / (1 + PyN3.N1 ρ) := by
    rw [PyN3.u_N, h.e1, hx]; simp only [PyN3.cq]; push_cast
    field_simp
  rw [hq, show PyN3.N1 ρ ^ 2 * x = 1 - PyN3.N1 ρ ^ 2 by linarith [hsq]]
  field_simp
  ring

theorem v3_ubeta (hμ : PyN3.mu1 ρ ≠ 0) (hdet : PyN3.det ρ ≠ 0) :
    PyN3.betaw ρ = PyN3.beta0 ρ * (1 + J ^ 2 * PyN3.u_beta ρ) := by
  have hK : K1r 3 J ≠ 0 := by
    have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0p : 0 < PyN3.k0 ρ := by
    rw [v3_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact kConc_pos (by norm_num) 0 hJ
  have hk0 : PyN3.k0 ρ ≠ 0 := hk0p.ne'
  have hrem := K1r_rem (N := 3) (by norm_num) (J := J) (by nlinarith)
  have hK1rr : K1rr 3 J = (K1r 3 J - 1 / 3) / J ^ 2 := by rw [hrem]; field_simp; push_cast; ring
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have haw : PyN3.aw ρ = Real.sqrt 2 * Real.sqrt 3 * PyN3.k0 ρ ^ 3 * K1r 3 J ^ 2 := by
    rw [PyN3.aw, h.e3]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have haw0 : PyN3.aw ρ ≠ 0 := by
    rw [haw]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 3 hk0)) (pow_ne_zero 2 hK)
  have hD : PyN3.det ρ = (PyN3.mu1 ρ - PyN3.k1_ ρ * PyN3.hp ρ) * (PyN3.mu1 ρ - PyN3.k1_ ρ * PyN3.h1 ρ) -
      PyN3.k1_ ρ ^ 2 * PyN3.om ρ ^ 2 := by rw [PyN3.det]
  have hk1_ : PyN3.k1_ ρ = J ^ 2 * PyN3.k1w ρ := by rw [PyN3.k1_, h.e1]
  -- the Cramer step: k_0³/μ_1 - B~ = J² X1, B~ = betaw/(√N k1²)
  have hkey : PyN3.k0 ρ ^ 3 / PyN3.mu1 ρ - PyN3.betaw ρ / (Real.sqrt 3 * K1r 3 J ^ 2) = J ^ 2 * PyN3.X1 ρ := by
    rw [PyN3.betaw, PyN3.X1, h.e1, PyN3.s2]
    simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
    rw [haw]
    field_simp
    rw [hD, hk1_]
    ring
  have hX1 : PyN3.X1 ρ = (PyN3.k0 ρ ^ 3 / PyN3.mu1 ρ - PyN3.betaw ρ / (Real.sqrt 3 * K1r 3 J ^ 2)) / J ^ 2 := by
    rw [hkey]; field_simp
  have hsN : PyN3.sN ρ = Real.sqrt 3 := by rw [PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  have hmu : PyN3.mu1 ρ = 1 + J ^ 2 * m := by rw [PyN3.mu1, h.e1, h.e9]; simp only [PyN3.cq]; push_cast; ring
  have hk0' : PyN3.k0 ρ = 1 + J ^ 2 * K0r 3 J := by rw [PyN3.k0, h.e1, h.e2]; simp only [PyN3.cq]; push_cast; ring
  rw [PyN3.u_beta, PyN3.Bm1_w, hX1, hsN, v3_beta0 h hJ hJ1, h.e1, h.e2, h.e3, h.e4, h.e9, hK1rr]
  rw [hmu] at hμ ⊢
  rw [hk0']
  simp only [PyN3.cq]; push_cast
  field_simp
  ring

end vals2

end G2S1W
