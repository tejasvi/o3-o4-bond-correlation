/-
G2S1.W2cA3T (W2c part 2;: the β-γ block of the box formulas (betaw, gamJ3, N1, Jrho, the
u-expansions u_rho, u_N, u_beta) at the inputs of the eigen-data, in terms of ψ_1's parameters β = x1T/√2, γ = x2T, N_1 and ρ.
-/
import G2S1.W2cA3Env

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

section vals2
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK4 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v_aw' : PyN4.aw ρ = aE 4 J / J ^ 2 := by
  rw [v_aw h hJ hJ1]; field_simp
theorem v_bJ3' : PyN4.bJ3 ρ = bE 4 J / J ^ 3 := by
  rw [v_bJ3 h hJ hJ1]; field_simp
theorem v_k1w' : PyN4.k1w ρ = kapE 4 J / J ^ 2 := by
  rw [v_k1w h hJ hJ1]; field_simp
theorem v_omJ' : PyN4.omJ ρ = omE 4 J / J := by
  rw [v_omJ h hJ hJ1]; field_simp

theorem v_det {t : ℝ} (hm : m = (t - 1) / J ^ 2) :
    PyN4.det ρ = (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 := by
  have hmu : PyN4.mu1 ρ = t := by rw [v_mu1 h hJ hJ1, hm]; field_simp; ring
  rw [PyN4.det, hmu, v_k1_ h hJ hJ1, v_hp h hJ hJ1, v_h1 h hJ hJ1, v_om h hJ hJ1]; ring

theorem v_betaw {t : ℝ} (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 ≠ 0) :
    PyN4.betaw ρ = x1T J t / Real.sqrt 2 / J ^ 2 := by
  have hmu : PyN4.mu1 ρ = t := by rw [v_mu1 h hJ hJ1, hm]; field_simp; ring
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  rw [PyN4.betaw, v_det h hJ hJ1 hm, hmu, v_k1_ h hJ hJ1, v_h1 h hJ hJ1, v_aw' h hJ hJ1, v_k1w' h hJ hJ1,
    v_omJ' h hJ hJ1, v_bJ3' h hJ hJ1, h.e1, PyN4.s2, x1T]
  simp only [PyN4.cq]; push_cast
  field_simp

theorem v_gamJ3 {t : ℝ} (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 ≠ 0) :
    PyN4.gamJ3 ρ = x2T J t / J ^ 3 := by
  have hmu : PyN4.mu1 ρ = t := by rw [v_mu1 h hJ hJ1, hm]; field_simp; ring
  rw [PyN4.gamJ3, v_det h hJ hJ1 hm, hmu, v_k1_ h hJ hJ1, v_hp h hJ hJ1, v_aw' h hJ hJ1, v_k1w' h hJ hJ1,
    v_omJ' h hJ hJ1, v_bJ3' h hJ hJ1, h.e1, x2T]
  field_simp
  ring

theorem v_N1 {t : ℝ} (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 ≠ 0) :
    PyN4.N1 ρ = (1 + 2 * (x1T J t / Real.sqrt 2) ^ 2 + x2T J t ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [rpow_neg_half (by positivity), PyN4.N1, v_betaw h hJ hJ1 hm hD, v_gamJ3 h hJ hJ1 hm hD, h.e1, h.e0]
  have e1 : J ^ 2 * (x1T J t / Real.sqrt 2 / J ^ 2) = x1T J t / Real.sqrt 2 := by field_simp
  have e2 : J ^ 2 * J * (x2T J t / J ^ 3) = x2T J t := by field_simp
  rw [e1, e2]
  simp only [PyN4.cq]; norm_num [one_div]

theorem v_Jrho : PyN4.Jrho ρ = J * rhoE 4 J := by
  rw [PyN4.Jrho, v_m2 h hJ hJ1, h.e1, h.e3, v_k0 h hJ hJ1, rhoE_eq (by norm_num) hJ, v_k1 h hJ hJ1, h.e3]
  have hK : K1r 4 J ≠ 0 := by
    have := (G2Num.WeakN4.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : momJ 4 0 J ≠ 0 := by rw [momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  field_simp

theorem v_beta0 : PyN4.beta0 ρ = 1 / 8 := by
  rw [PyN4.beta0, PyN4.sN]; simp only [PyN4.cq]; push_cast; norm_num

theorem v_urho : PyN4.Jrho ρ = 1 + J ^ 2 * PyN4.u_rho ρ := by
  have hK : K1r 4 J ≠ 0 := by
    have := (G2Num.WeakN4.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN4.k0 ρ ≠ 0 := by
    rw [v_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hrem := K1r_rem (N := 4) (by norm_num) (J := J) (by nlinarith)
  rw [PyN4.Jrho, PyN4.u_rho, PyN4.m2, h.e1, h.e3, h.e4, h.e5]
  simp only [PyN4.cq]; push_cast
  field_simp
  rw [hrem]; push_cast; ring

theorem v_uN : PyN4.N1 ρ = 1 + J ^ 2 * PyN4.u_N ρ := by
  have hn : PyN4.N1 ρ = (Real.sqrt (1 + 2 * (J ^ 2 * PyN4.betaw ρ) ^ 2 + (J ^ 2 * J * PyN4.gamJ3 ρ) ^ 2))⁻¹ := by
    rw [PyN4.N1, h.e1, h.e0]; simp only [PyN4.cq]; norm_num
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * (J ^ 2 * PyN4.betaw ρ) ^ 2 + (J ^ 2 * J * PyN4.gamJ3 ρ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  rw [show 1 + 2 * (J ^ 2 * PyN4.betaw ρ) ^ 2 + (J ^ 2 * J * PyN4.gamJ3 ρ) ^ 2 = 1 + x by rw [hx]; ring] at hn
  have hs : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  have hn0 : 0 < PyN4.N1 ρ := by rw [hn]; positivity
  have hsq : PyN4.N1 ρ ^ 2 * (1 + x) = 1 := by
    rw [hn, inv_pow, Real.sq_sqrt (by linarith)]; field_simp
  have h1n : 1 + PyN4.N1 ρ ≠ 0 := by linarith
  have hq : J ^ 2 * PyN4.u_N ρ = -(PyN4.N1 ρ ^ 2 * x) / (1 + PyN4.N1 ρ) := by
    rw [PyN4.u_N, h.e1, hx]; simp only [PyN4.cq]; push_cast
    field_simp
  rw [hq, show PyN4.N1 ρ ^ 2 * x = 1 - PyN4.N1 ρ ^ 2 by linarith [hsq]]
  field_simp
  ring

theorem v_ubeta (hμ : PyN4.mu1 ρ ≠ 0) (hdet : PyN4.det ρ ≠ 0) :
    PyN4.betaw ρ = PyN4.beta0 ρ * (1 + J ^ 2 * PyN4.u_beta ρ) := by
  have hK : K1r 4 J ≠ 0 := by
    have := (G2Num.WeakN4.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0p : 0 < PyN4.k0 ρ := by
    rw [v_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact kConc_pos (by norm_num) 0 hJ
  have hk0 : PyN4.k0 ρ ≠ 0 := hk0p.ne'
  have hrem := K1r_rem (N := 4) (by norm_num) (J := J) (by nlinarith)
  have hK1rr : K1rr 4 J = (K1r 4 J - 1 / 4) / J ^ 2 := by rw [hrem]; field_simp; push_cast; ring
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have haw : PyN4.aw ρ = 2 * Real.sqrt 2 * PyN4.k0 ρ ^ 3 * K1r 4 J ^ 2 := by
    rw [PyN4.aw, h.e3]; simp only [PyN4.cq, Int.cast_ofNat, Nat.cast_one, div_one]; rw [sqrt8_eq]
  have haw0 : PyN4.aw ρ ≠ 0 := by
    rw [haw]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) (pow_ne_zero 3 hk0)) (pow_ne_zero 2 hK)
  have hD : PyN4.det ρ = (PyN4.mu1 ρ - PyN4.k1_ ρ * PyN4.hp ρ) * (PyN4.mu1 ρ - PyN4.k1_ ρ * PyN4.h1 ρ) -
      PyN4.k1_ ρ ^ 2 * PyN4.om ρ ^ 2 := by rw [PyN4.det]
  have hk1_ : PyN4.k1_ ρ = J ^ 2 * PyN4.k1w ρ := by rw [PyN4.k1_, h.e1]
  -- the Cramer step: k_0³/μ_1 - B~ = J² X1, B~ = betaw/(√N k1²)
  have hkey : PyN4.k0 ρ ^ 3 / PyN4.mu1 ρ - PyN4.betaw ρ / (2 * K1r 4 J ^ 2) = J ^ 2 * PyN4.X1 ρ := by
    rw [PyN4.betaw, PyN4.X1, h.e1, PyN4.s2]
    simp only [PyN4.cq]; push_cast; norm_num
    rw [haw]
    field_simp
    rw [hD, hk1_]
    ring
  have hX1 : PyN4.X1 ρ = (PyN4.k0 ρ ^ 3 / PyN4.mu1 ρ - PyN4.betaw ρ / (2 * K1r 4 J ^ 2)) / J ^ 2 := by
    rw [hkey]; field_simp
  have hsN : PyN4.sN ρ = 2 := by rw [PyN4.sN]; simp only [PyN4.cq]; push_cast; norm_num
  have hmu : PyN4.mu1 ρ = 1 + J ^ 2 * m := by rw [PyN4.mu1, h.e1, h.e9]; simp only [PyN4.cq]; push_cast; ring
  have hk0' : PyN4.k0 ρ = 1 + J ^ 2 * K0r 4 J := by rw [PyN4.k0, h.e1, h.e2]; simp only [PyN4.cq]; push_cast; ring
  rw [PyN4.u_beta, PyN4.Bm1_w, hX1, hsN, v_beta0 h hJ hJ1, h.e1, h.e2, h.e3, h.e4, h.e9, hK1rr]
  rw [hmu] at hμ ⊢
  rw [hk0']
  simp only [PyN4.cq]; push_cast
  field_simp
  ring

end vals2

end G2S1W
