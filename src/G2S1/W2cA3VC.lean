/-
G2S1.W2cA3VC (W2c part 2;: the vertical deltas. The differences D110_Jw, D101_w2 of
enclosures.py are (ũ^(a) - ũ^(t)) in the e_110, e_101 components (through the Cramer steps X1, X2), and the box formulas
d2a = d2 + dd2, d4a = d4 + dd4 are the deltas δ_2/J, δ_4/J of the vertical type, with t7, t8 = ψ_k(0)/(J²PH).
-/
import G2S1.W2cA3VB

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

section vals5
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK4 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem D110_eq (hμ : PyN4.mu1 ρ ≠ 0) (hdet : PyN4.det ρ ≠ 0) :
    PyN4.D110_Jw ρ = (PyN4.ua110_J ρ - PyN4.Jrho ρ * PyN4.N1 ρ * PyN4.betaw ρ *
      (1 - J ^ 2 * J ^ 2 * PyN4.sig_w2 ρ)) / J ^ 2 := by
  have hK : nthR ρ 3 ≠ 0 := by
    rw [h.e3]; have := (G2Num.WeakN4.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN4.k0 ρ ≠ 0 := by
    rw [v_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have hsN : PyN4.sN ρ = 2 := by rw [PyN4.sN]; simp only [PyN4.cq, Int.cast_ofNat, Nat.cast_one, div_one]; exact sqrt4_eq
  simp only [PyN4.D110_Jw, PyN4.ua110_J, PyN4.Bt, PyN4.Jrho, hsN, v_X1 h hJ hJ1 hμ hdet, h.e1, PyN4.cq]
  push_cast
  field_simp
  ring

theorem D101_eq (hμ : PyN4.mu1 ρ ≠ 0) (hdet : PyN4.det ρ ≠ 0) :
    PyN4.D101_w2 ρ = (PyN4.ua101_w ρ - PyN4.Jrho ρ * PyN4.N1 ρ * PyN4.gamJ3 ρ *
      (1 - J ^ 2 * J ^ 2 * PyN4.sig_w2 ρ)) / J ^ 2 := by
  have hK : nthR ρ 3 ≠ 0 := by
    rw [h.e3]; have := (G2Num.WeakN4.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : PyN4.k0 ρ ≠ 0 := by
    rw [v_k0 h hJ hJ1, momJ_zero_eq (by norm_num)]; exact (kConc_pos (by norm_num) 0 hJ).ne'
  have hJ0 : J ≠ 0 := hJ.ne'
  have hsN : PyN4.sN ρ = 2 := by rw [PyN4.sN]; simp only [PyN4.cq, Int.cast_ofNat, Nat.cast_one, div_one]; exact sqrt4_eq
  simp only [PyN4.D101_w2, PyN4.ua101_w, PyN4.Gt, PyN4.Jrho, hsN, v_X2 h hJ hJ1 hμ hdet, h.e1, PyN4.cq]
  push_cast
  field_simp
  ring

end vals5


set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the t-type deltas of the four-state model are the box formulas d2, d4 (any t5..t8) -/
theorem d24_t_eq' {ρ : List ℝ} {J m β γ e2 e4 n2 n4 q2 q4 t5 t6 t7 t8 : ℝ} (hJ : 0 < J) (hρ : EnvOK4 ρ J 0 m)
    (hx : EnvX4 ρ (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2)
      (2 * (Real.cos e2 - Real.cos e4) / (J ^ 2 * (122168370793154951329 / 15625000000000000000000)))
      ((n2 - n4) * (Real.cos e2 - Real.sin e2) * Real.sqrt 2 / (2 * J ^ 4 * (48841 / 1562500)))
      ((q2 - q4) / (2 * J ^ 2 * (221 / 1250))) ((q2 + q4) / (2 * J ^ 2 * (221 / 1250))) t5 t6 t7 t8)
    (hR : PyN4.Jrho ρ = 1 + J ^ 2 * PyN4.u_rho ρ) (hRho : PyN4.Jrho ρ = J * rhoE 4 J)
    (hn : PyN4.N1 ρ = 1 + J ^ 2 * PyN4.u_N ρ) (hN1 : PyN4.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hb : PyN4.betaw ρ = PyN4.beta0 ρ * (1 + J ^ 2 * PyN4.u_beta ρ)) (hbeta : PyN4.betaw ρ = β / J ^ 2)
    (hg : PyN4.gamJ3 ρ = γ / J ^ 3) (hb0 : PyN4.beta0 ρ = 1 / 8) :
    PyN4.bx_d2 ρ = (16 / J * ⟪v4 q2 (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2) (n2 * Real.sin (π / 4 + e2))
        (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2),
        cvec (rhoE 4 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
          ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ - 1) / J ∧
    PyN4.bx_d4 ρ = (16 / J * ⟪v4 q4 (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2) (-(n4 * Real.cos (π / 4 + e4)))
        (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2),
        cvec (rhoE 4 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
          ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ - 1) / J := by
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hσ : (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2) =
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (β ^ 2 + γ ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hrho : rhoE 4 J = (1 + J ^ 2 * PyN4.u_rho ρ) / J := by rw [← hR, hRho]; field_simp
  have hN1' : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = 1 + J ^ 2 * PyN4.u_N ρ := by rw [← hN1, hn]
  have hβ : β = J ^ 2 * (1 / 8 * (1 + J ^ 2 * PyN4.u_beta ρ)) := by
    rw [← hb0, ← hb, hbeta]; field_simp
  have hγ : γ = J ^ 3 * PyN4.gamJ3 ρ := by rw [hg]; field_simp
  rw [(cvec_deep (rhoE 4 J) β γ).1, hσ, hN1', hrho, v4_smul, inner_v4, inner_v4, mcos_div n2 e2, msin_div n4 e4,
    sin_pi4' e2, cos_pi4' e4]
  simp only [PyN4.bx_d2, PyN4.bx_d4, PyN4.bx_dpd, PyN4.bx_dmd, PyN4.inner2, PyN4.inner4, PyN4.x512, PyN4.x518,
    PyN4.x524, PyN4.x539, PyN4.x545, PyN4.x551, PyN4.u_cc2, PyN4.u_cc4, PyN4.u_sig, PyN4.Pp, PyN4.nu2, PyN4.nu4,
    PyN4.S_J, PyN4.cos2, PyN4.cos4, PyN4.gam_term, PyN4.pp_term, PyN4.pref0, PyN4.bp, PyN4.dcos_J, PyN4.term_b,
    PyN4.sinth2, PyN4.costh4, PyN4.term_g, PyN4.term_p, PyN4.sig_w2, PyN4.s2, PyN4.cq, hρ.e0, hρ.e1, hx.x10, hx.x11,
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
theorem d24_a_eq {ρ : List ℝ} {J m β γ e2 e4 n2 n4 q2 q4 : ℝ} {uA : EuclideanSpace ℝ (Fin 4)} (hJ : 0 < J)
    (hρ : EnvOK4 ρ J 0 m)
    (hx : EnvX4 ρ (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2)
      (2 * (Real.cos e2 - Real.cos e4) / (J ^ 2 * (122168370793154951329 / 15625000000000000000000)))
      ((n2 - n4) * (Real.cos e2 - Real.sin e2) * Real.sqrt 2 / (2 * J ^ 4 * (48841 / 1562500)))
      ((q2 - q4) / (2 * J ^ 2 * (221 / 1250))) ((q2 + q4) / (2 * J ^ 2 * (221 / 1250))) 0 0
      (q2 / (J ^ 2 * (221 / 1250))) (q4 / (J ^ 2 * (221 / 1250))))
    (hR : PyN4.Jrho ρ = 1 + J ^ 2 * PyN4.u_rho ρ) (hRho : PyN4.Jrho ρ = J * rhoE 4 J)
    (hn : PyN4.N1 ρ = 1 + J ^ 2 * PyN4.u_N ρ) (hN1 : PyN4.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hb : PyN4.betaw ρ = PyN4.beta0 ρ * (1 + J ^ 2 * PyN4.u_beta ρ)) (hbeta : PyN4.betaw ρ = β / J ^ 2)
    (hg : PyN4.gamJ3 ρ = γ / J ^ 3) (hb0 : PyN4.beta0 ρ = 1 / 8)
    (huA : uA = v4 (J ^ 3 * PyN4.ua0_J3 ρ) (J * PyN4.ua110_J ρ) (J ^ 2 * PyN4.ua101_w ρ) (J ^ 5 * PyN4.ua011_J5 ρ))
    (hD110 : PyN4.D110_Jw ρ = (PyN4.ua110_J ρ - PyN4.Jrho ρ * PyN4.N1 ρ * PyN4.betaw ρ *
      (1 - J ^ 2 * J ^ 2 * PyN4.sig_w2 ρ)) / J ^ 2)
    (hD101 : PyN4.D101_w2 ρ = (PyN4.ua101_w ρ - PyN4.Jrho ρ * PyN4.N1 ρ * PyN4.gamJ3 ρ *
      (1 - J ^ 2 * J ^ 2 * PyN4.sig_w2 ρ)) / J ^ 2) :
    PyN4.bx_d2a ρ = (16 / J * ⟪v4 q2 (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2) (n2 * Real.sin (π / 4 + e2))
        (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2), uA⟫_ℝ - 1) / J ∧
    PyN4.bx_d4a ρ = (16 / J * ⟪v4 q4 (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2) (-(n4 * Real.cos (π / 4 + e4)))
        (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2), uA⟫_ℝ - 1) / J := by
  have key := d24_t_eq' hJ hρ hx hR hRho hn hN1 hb hbeta hg hb0
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hσ : (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2) =
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (β ^ 2 + γ ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hrho : rhoE 4 J = PyN4.Jrho ρ / J := by rw [hRho]; field_simp
  have hN1' : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = PyN4.N1 ρ := hN1.symm
  have hβ : β = J ^ 2 * PyN4.betaw ρ := by rw [hbeta]; field_simp
  have hγ : γ = J ^ 3 * PyN4.gamJ3 ρ := by rw [hg]; field_simp
  rw [PyN4.bx_d2a, PyN4.bx_d4a, key.1, key.2, huA, (cvec_deep (rhoE 4 J) β γ).1, hσ, hN1', hrho, v4_smul,
    inner_v4, inner_v4, inner_v4, inner_v4, mcos_div n2 e2, msin_div n4 e4, sin_pi4' e2, cos_pi4' e4]
  simp only [PyN4.dd2, PyN4.dd4, PyN4.D0_J3, PyN4.D011_J5, hD110, hD101, PyN4.cth2, PyN4.sth2, PyN4.cth4,
    PyN4.sth4, PyN4.nu2, PyN4.nu4, PyN4.cos2, PyN4.cos4, PyN4.s2, hb0, PyN4.sig_w2, PyN4.cq, hρ.e0, hρ.e1,
    hx.x10, hx.x11, hx.x12, hx.x13, hx.x14, hx.x15, hx.x22, hx.x23]
  rw [hβ, hγ]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring

end G2S1W
