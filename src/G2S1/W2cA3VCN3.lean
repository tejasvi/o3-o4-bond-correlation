/-
G2S1.W2cA3VCN3 (W2c part 3, the N = 3 port of G2S1.W2cA3VC by with hand patches for the
√N, β_0, γ_0 and unit steps;: the vertical deltas. The differences D110_Jw, D101_w2 of
enclosures.py are (ũ^(a) - ũ^(t)) in the e_110, e_101 components (through the Cramer steps X1, X2), and the box formulas
d2a = d2 + dd2, d4a = d4 + dd4 are the deltas δ_2/J, δ_4/J of the vertical type, with t7, t8 = ψ_k(0)/(J²PH).
-/
import G2S1.W2cA3VBN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

section vals5
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem D110_eq3 (hμ : PyN3.mu1 ρ ≠ 0) (hdet : PyN3.det ρ ≠ 0) :
    PyN3.D110_Jw ρ = (PyN3.ua110_J ρ - PyN3.Jrho ρ * PyN3.N1 ρ * PyN3.betaw ρ *
      (1 - J ^ 2 * J ^ 2 * PyN3.sig_w2 ρ)) / J ^ 2 := by
  have hK : nthR ρ 3 ≠ 0 := by
    rw [h.e3]; have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN3.k0 ρ ≠ 0 := by
    rw [v3_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsN : PyN3.sN ρ = Real.sqrt 3 := by rw [PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  simp only [PyN3.D110_Jw, PyN3.ua110_J, PyN3.Bt, PyN3.Jrho, hsN, v3_X1 h hJ hJ1 hμ hdet, h.e1, PyN3.cq]
  push_cast
  field_simp
  ring

theorem D101_eq3 (hμ : PyN3.mu1 ρ ≠ 0) (hdet : PyN3.det ρ ≠ 0) :
    PyN3.D101_w2 ρ = (PyN3.ua101_w ρ - PyN3.Jrho ρ * PyN3.N1 ρ * PyN3.gamJ3 ρ *
      (1 - J ^ 2 * J ^ 2 * PyN3.sig_w2 ρ)) / J ^ 2 := by
  have hK : nthR ρ 3 ≠ 0 := by
    rw [h.e3]; have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN3.k0 ρ ≠ 0 := by
    rw [v3_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsN : PyN3.sN ρ = Real.sqrt 3 := by rw [PyN3.sN]; simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  simp only [PyN3.D101_w2, PyN3.ua101_w, PyN3.Gt, PyN3.Jrho, hsN, v3_X2 h hJ hJ1 hμ hdet, h.e1, PyN3.cq]
  push_cast
  field_simp
  ring

end vals5


set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the t-type deltas of the four-state model are the box formulas d2, d4 (any t5..t8) -/
theorem d24_t_eq3' {ρ : List ℝ} {J m β γ e2 e4 n2 n4 q2 q4 t5 t6 t7 t8 : ℝ} (hJ : 0 < J) (hρ : EnvOK3 ρ J 0 m)
    (hx : EnvX3 ρ (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2)
      (2 * (Real.cos e2 - Real.cos e4) / (J ^ 2 * (11260236241775126857969 / 1000000000000000000000000)))
      ((n2 - n4) * (Real.cos e2 - Real.sin e2) * Real.sqrt 2 / (2 * J ^ 4 * (74086513013206170129249 / 1000000000000000000000000)))
      ((q2 - q4) / (2 * J ^ 2 * (272188377807 / 1000000000000))) ((q2 + q4) / (2 * J ^ 2 * (272188377807 / 1000000000000))) t5 t6 t7 t8)
    (hR : PyN3.Jrho ρ = 1 + J ^ 2 * PyN3.u_rho ρ) (hRho : PyN3.Jrho ρ = J * rhoE 3 J)
    (hn : PyN3.N1 ρ = 1 + J ^ 2 * PyN3.u_N ρ) (hN1 : PyN3.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hb : PyN3.betaw ρ = PyN3.beta0 ρ * (1 + J ^ 2 * PyN3.u_beta ρ)) (hbeta : PyN3.betaw ρ = β / J ^ 2)
    (hg : PyN3.gamJ3 ρ = γ / J ^ 3) (hb0 : PyN3.beta0 ρ = Real.sqrt 3 / 9) :
    PyN3.bx_d2 ρ = (18 / (Real.sqrt 3 * J) * ⟪v4 q2 (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2) (n2 * Real.sin (π / 4 + e2))
        (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2),
        cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
          ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ - 1) / J ∧
    PyN3.bx_d4 ρ = (18 / (Real.sqrt 3 * J) * ⟪v4 q4 (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2) (-(n4 * Real.cos (π / 4 + e4)))
        (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2),
        cvec (rhoE 3 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
          ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ - 1) / J := by
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hσ : (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2) =
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (β ^ 2 + γ ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hrho : rhoE 3 J = (1 + J ^ 2 * PyN3.u_rho ρ) / J := by rw [← hR, hRho]; field_simp
  have hN1' : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = 1 + J ^ 2 * PyN3.u_N ρ := by rw [← hN1, hn]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβ : β = J ^ 2 * (Real.sqrt 3 / 9 * (1 + J ^ 2 * PyN3.u_beta ρ)) := by
    rw [← hb0, ← hb, hbeta]; field_simp
  have hγ : γ = J ^ 3 * PyN3.gamJ3 ρ := by rw [hg]; field_simp
  rw [(cvec_deep (rhoE 3 J) β γ).1, hσ, hN1', hrho, v4_smul, inner_v4, inner_v4, mcos_div3 n2 e2, msin_div3 n4 e4,
    sin_pi43' e2, cos_pi43' e4]
  simp only [PyN3.bx_d2, PyN3.bx_d4, PyN3.bx_dpd, PyN3.bx_dmd, PyN3.inner2, PyN3.inner4, PyN3.x512, PyN3.x518,
    PyN3.x524, PyN3.x539, PyN3.x545, PyN3.x551, PyN3.u_cc2, PyN3.u_cc4, PyN3.u_sig, PyN3.Pp, PyN3.nu2, PyN3.nu4,
    PyN3.S_J, PyN3.cos2, PyN3.cos4, PyN3.gam_term, PyN3.pp_term, PyN3.pref0, PyN3.bp, PyN3.dcos_J, PyN3.term_b,
    PyN3.sinth2, PyN3.costh4, PyN3.term_g, PyN3.term_p, PyN3.sig_w2, PyN3.s2, PyN3.cq, hρ.e0, hρ.e1, hx.x10, hx.x11,
    hx.x12, hx.x13, hx.x14, hx.x15, hx.x16, hx.x17, hx.x18, hx.x19, hR, hn, hb, hb0]
  rw [hβ, hγ]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the vertical deltas of the four-state model are the box formulas d2a, d4a -/
theorem d24_a_eq3 {ρ : List ℝ} {J m β γ e2 e4 n2 n4 q2 q4 : ℝ} {uA : EuclideanSpace ℝ (Fin 4)} (hJ : 0 < J)
    (hρ : EnvOK3 ρ J 0 m)
    (hx : EnvX3 ρ (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2)
      (2 * (Real.cos e2 - Real.cos e4) / (J ^ 2 * (11260236241775126857969 / 1000000000000000000000000)))
      ((n2 - n4) * (Real.cos e2 - Real.sin e2) * Real.sqrt 2 / (2 * J ^ 4 * (74086513013206170129249 / 1000000000000000000000000)))
      ((q2 - q4) / (2 * J ^ 2 * (272188377807 / 1000000000000))) ((q2 + q4) / (2 * J ^ 2 * (272188377807 / 1000000000000))) 0 0
      (q2 / (J ^ 2 * (272188377807 / 1000000000000))) (q4 / (J ^ 2 * (272188377807 / 1000000000000))))
    (hR : PyN3.Jrho ρ = 1 + J ^ 2 * PyN3.u_rho ρ) (hRho : PyN3.Jrho ρ = J * rhoE 3 J)
    (hn : PyN3.N1 ρ = 1 + J ^ 2 * PyN3.u_N ρ) (hN1 : PyN3.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hb : PyN3.betaw ρ = PyN3.beta0 ρ * (1 + J ^ 2 * PyN3.u_beta ρ)) (hbeta : PyN3.betaw ρ = β / J ^ 2)
    (hg : PyN3.gamJ3 ρ = γ / J ^ 3) (hb0 : PyN3.beta0 ρ = Real.sqrt 3 / 9)
    (huA : uA = v4 (J ^ 3 * PyN3.ua0_J3 ρ) (J * PyN3.ua110_J ρ) (J ^ 2 * PyN3.ua101_w ρ) (J ^ 5 * PyN3.ua011_J5 ρ))
    (hD110 : PyN3.D110_Jw ρ = (PyN3.ua110_J ρ - PyN3.Jrho ρ * PyN3.N1 ρ * PyN3.betaw ρ *
      (1 - J ^ 2 * J ^ 2 * PyN3.sig_w2 ρ)) / J ^ 2)
    (hD101 : PyN3.D101_w2 ρ = (PyN3.ua101_w ρ - PyN3.Jrho ρ * PyN3.N1 ρ * PyN3.gamJ3 ρ *
      (1 - J ^ 2 * J ^ 2 * PyN3.sig_w2 ρ)) / J ^ 2) :
    PyN3.bx_d2a ρ = (18 / (Real.sqrt 3 * J) * ⟪v4 q2 (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2) (n2 * Real.sin (π / 4 + e2))
        (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2), uA⟫_ℝ - 1) / J ∧
    PyN3.bx_d4a ρ = (18 / (Real.sqrt 3 * J) * ⟪v4 q4 (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2) (-(n4 * Real.cos (π / 4 + e4)))
        (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2), uA⟫_ℝ - 1) / J := by
  have key := d24_t_eq3' hJ hρ hx hR hRho hn hN1 hb hbeta hg hb0
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hσ : (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2) =
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (β ^ 2 + γ ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hrho : rhoE 3 J = PyN3.Jrho ρ / J := by rw [hRho]; field_simp
  have hN1' : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = PyN3.N1 ρ := hN1.symm
  have hβ : β = J ^ 2 * PyN3.betaw ρ := by rw [hbeta]; field_simp
  have hγ : γ = J ^ 3 * PyN3.gamJ3 ρ := by rw [hg]; field_simp
  rw [PyN3.bx_d2a, PyN3.bx_d4a, key.1, key.2, huA, (cvec_deep (rhoE 3 J) β γ).1, hσ, hN1', hrho, v4_smul,
    inner_v4, inner_v4, inner_v4, inner_v4, mcos_div3 n2 e2, msin_div3 n4 e4, sin_pi43' e2, cos_pi43' e4]
  simp only [PyN3.dd2, PyN3.dd4, PyN3.D0_J3, PyN3.D011_J5, hD110, hD101, PyN3.cth2, PyN3.sth2, PyN3.cth4,
    PyN3.sth4, PyN3.nu2, PyN3.nu4, PyN3.cos2, PyN3.cos4, PyN3.s2, hb0, PyN3.sig_w2, PyN3.cq, hρ.e0, hρ.e1,
    hx.x10, hx.x11, hx.x12, hx.x13, hx.x14, hx.x15, hx.x22, hx.x23]
  rw [hβ, hγ]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring

end G2S1W
