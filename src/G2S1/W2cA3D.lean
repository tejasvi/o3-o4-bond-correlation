/-
G2S1.W2cA3D (W2c part 2;: the t-type overlaps of Lemma A.3. The deltas
δ_k = 16⟨ψ_k, ũ^(t)⟩/J - 1 (k = 2, 4) of the four-state model are, divided by J, exactly box formulas d2, d4
(enclosures.py, Lemma 5.3) at the inputs sin ε_k/J, (cos ε_k - 1)/J², (ν_k - 1)/J² and the unknown-sign factors
t1 = (cos ε_2 - cos ε_4)/(J EH²/2), t2 = (ν_2 - ν_4)(cos ε_2 - sin ε_2)/(2J)/(J³PH²/√2), t3, t4 = (ψ_2(0) ∓ ψ_4(0))/(2J²PH).
-/
import G2S1.W2cA3T

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-- the fourteen further inputs of the delta boxes -/
structure EnvX4 (ρ : List ℝ) (S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ) : Prop where
  x10 : nthR ρ 10 = S2
  x11 : nthR ρ 11 = S4
  x12 : nthR ρ 12 = C2
  x13 : nthR ρ 13 = C4
  x14 : nthR ρ 14 = V2
  x15 : nthR ρ 15 = V4
  x16 : nthR ρ 16 = t1
  x17 : nthR ρ 17 = t2
  x18 : nthR ρ 18 = t3
  x19 : nthR ρ 19 = t4
  x20 : nthR ρ 20 = t5
  x21 : nthR ρ 21 = t6
  x22 : nthR ρ 22 = t7
  x23 : nthR ρ 23 = t8

theorem cos_pi4_add (e : ℝ) : Real.cos (π / 4 + e) = Real.sqrt 2 / 2 * (Real.cos e - Real.sin e) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
theorem sin_pi4_add (e : ℝ) : Real.sin (π / 4 + e) = Real.sqrt 2 / 2 * (Real.cos e + Real.sin e) := by
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

theorem sqrt2_half : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  have h := sqrt2_sq
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  field_simp
  linarith
theorem cos_pi4' (e : ℝ) : Real.cos (π / 4 + e) = (Real.cos e - Real.sin e) / Real.sqrt 2 := by
  rw [cos_pi4_add, sqrt2_half]; ring
theorem sin_pi4' (e : ℝ) : Real.sin (π / 4 + e) = (Real.cos e + Real.sin e) / Real.sqrt 2 := by
  rw [sin_pi4_add, sqrt2_half]; ring
theorem mcos_div (x e : ℝ) : x * Real.cos (π / 4 + e) / Real.sqrt 2 = x * (Real.cos e - Real.sin e) / 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  rw [cos_pi4_add]; field_simp
theorem msin_div (x e : ℝ) : x * Real.sin (π / 4 + e) / Real.sqrt 2 = x * (Real.cos e + Real.sin e) / 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  rw [sin_pi4_add]; field_simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the t-type deltas of the four-state model are the box formulas d2, d4 -/
theorem d24_t_eq {ρ : List ℝ} {J m β γ e2 e4 n2 n4 q2 q4 : ℝ} (hJ : 0 < J) (hρ : EnvOK4 ρ J 0 m)
    (hx : EnvX4 ρ (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2)
      (2 * (Real.cos e2 - Real.cos e4) / (J ^ 2 * (122168370793154951329 / 15625000000000000000000)))
      ((n2 - n4) * (Real.cos e2 - Real.sin e2) * Real.sqrt 2 / (2 * J ^ 4 * (48841 / 1562500)))
      ((q2 - q4) / (2 * J ^ 2 * (221 / 1250))) ((q2 + q4) / (2 * J ^ 2 * (221 / 1250))) 0 0 0 0)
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

end G2S1W
