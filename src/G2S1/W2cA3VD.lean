/-
G2S1.W2cA3VD (W2c part 2;: the vertical pairings of Lemma A.3(b) (a - bb, a - b, t0 - b)
are boxes f0_abb, f0_ab, f0_t0b (times γ_0² J⁴).
-/
import G2S1.W2cA3VC
import G2S1.W2cA3P

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem f0_a_eq {ρ : List ℝ} {J z m β γ βb γb : ℝ} {uA : EuclideanSpace ℝ (Fin 4)} (hJ : 0 < J) (hρ : EnvOK4 ρ J z m)
    (hRho : PyN4.Jrho ρ = J * rhoE 4 J) (hN1 : PyN4.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hbeta : PyN4.betaw ρ = β / J ^ 2) (hg : PyN4.gamJ3 ρ = γ / J ^ 3) (hbb : PyN4.betab_w ρ = βb / J ^ 2)
    (hgb : PyN4.gamb_J3 ρ = γb / J ^ 3) (hg0 : PyN4.gam0 ρ = 1 / 32) (hden : 1 + 2 * β * βb + γ * γb ≠ 0)
    (huA : uA = v4 (J ^ 3 * PyN4.ua0_J3 ρ) (J * PyN4.ua110_J ρ) (J ^ 2 * PyN4.ua101_w ρ) (J ^ 5 * PyN4.ua011_J5 ρ)) :
    PyN4.bx_f0_abb ρ = ⟪uA, refl4 (cvec (rhoE 4 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
        ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β))⟫_ℝ / ((1 / 32) ^ 2 * J ^ 4) ∧
    PyN4.bx_f0_ab ρ = ⟪uA, refl4 uA⟫_ℝ / ((1 / 32) ^ 2 * J ^ 4) ∧
    PyN4.bx_f0_t0b ρ = ⟪cvec (rhoE 4 J) Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) (v4 1 βb γb βb),
      refl4 uA⟫_ℝ / ((1 / 32) ^ 2 * J ^ 4) := by
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have hσ : (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2) =
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (β ^ 2 + γ ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hn0 : 0 < (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  have hrho : rhoE 4 J = PyN4.Jrho ρ / J := by rw [hRho]; field_simp
  have hn : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = PyN4.N1 ρ := hN1.symm
  have hN0 : PyN4.N1 ρ ≠ 0 := by rw [← hn]; exact hn0.ne'
  have hip : ⟪(1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β, v4 1 βb γb βb⟫_ℝ =
      (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) * (1 + 2 * β * βb + γ * γb) := by
    rw [v4_smul, inner_v4]; ring
  have hipD : ⟪(1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β, Dt (v4 1 βb γb βb)⟫_ℝ =
      (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) * (β * βb + γ * γb) := by
    rw [v4_smul, Dt_v4, inner_v4]; ring
  rw [(cvec_deep (rhoE 4 J) β γ).1, hσ, cvec, hip, hipD, huA]
  simp only [v4_smul, Dt_v4, inner_v4, v4_sub, refl4_v4]
  rw [hn, hrho]
  have hin : (1 : ℝ) + 2 * J ^ 2 * J ^ 2 * (β / J ^ 2) * (βb / J ^ 2) + (J ^ 2) ^ 3 * (γ / J ^ 3) * (γb / J ^ 3) =
      1 + 2 * β * βb + γ * γb := by field_simp
  have hnum : β / J ^ 2 * (βb / J ^ 2) + J ^ 2 * (γ / J ^ 3) * (γb / J ^ 3) = (β * βb + γ * γb) / J ^ 4 := by
    field_simp
  have hNb : PyN4.Nb ρ = 1 / (PyN4.N1 ρ * (1 + 2 * β * βb + γ * γb)) := by
    rw [PyN4.Nb, hρ.e1, hbeta, hg, hbb, hgb]
    simp only [PyN4.cq, Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, div_one]
    rw [hin, one_mul, one_div]
  have hsb : PyN4.sb_w2 ρ = (β * βb + γ * γb) / (J ^ 4 * (1 + 2 * β * βb + γ * γb)) := by
    rw [PyN4.sb_w2, hρ.e1, hbeta, hg, hbb, hgb]
    simp only [PyN4.cq, Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, div_one]
    rw [hin, hnum]
    field_simp
  simp only [PyN4.bx_f0_abb, PyN4.bx_f0_ab, PyN4.bx_f0_t0b, PyN4.VT_0, PyN4.VT_1, PyN4.VT_2, PyN4.VT_3, PyN4.VT0_0,
    PyN4.VT0_1, PyN4.VT0_2, PyN4.VT0_3, hNb, hsb, PyN4.sig_w2, PyN4.cq, hρ.e1, hg0, hbeta, hg, hbb, hgb]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring
  · field_simp <;> ring

end G2S1W
