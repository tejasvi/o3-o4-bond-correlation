/-
G2S1.W2cA3VB (W2c part 2;: the components of the vertical vector ũ^(a) = uaE of the four-state
model are formulas ua0_J3, ua110_J, ua101_w, ua011_J5 (enclosures.py l.151-163), scaled by J³, J, J², J⁵.
-/
import G2S1.W2cA3V

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ua_box {ρ : List ℝ} {J z m t : ℝ} (h : EnvOK4 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 ≠ 0) (ht1 : 1 ≤ t)
    (he : Mw 4 J ((1 + 2 * (x1T J t / Real.sqrt 2) ^ 2 + x2T J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T J t / Real.sqrt 2) (x2T J t) (x1T J t / Real.sqrt 2)) =
      t • ((1 + 2 * (x1T J t / Real.sqrt 2) ^ 2 + x2T J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T J t / Real.sqrt 2) (x2T J t) (x1T J t / Real.sqrt 2))) :
    uaE 4 J t ((1 + 2 * (x1T J t / Real.sqrt 2) ^ 2 + x2T J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T J t / Real.sqrt 2) (x2T J t) (x1T J t / Real.sqrt 2)) =
      v4 (J ^ 3 * PyN4.ua0_J3 ρ) (J * PyN4.ua110_J ρ) (J ^ 2 * PyN4.ua101_w ρ) (J ^ 5 * PyN4.ua011_J5 ρ) := by
  have hN := v_N1 h hJ hJ1 hm hD
  have hβ := v_betaw h hJ hJ1 hm hD
  have hγ := v_gamJ3 h hJ hJ1 hm hD
  have hJ0 : J ≠ 0 := hJ.ne'
  have hmu : PyN4.mu1 ρ = t := by rw [v_mu1 h hJ hJ1, hm]; field_simp; ring
  have ht0 : t ≠ 0 := by linarith
  have hdet : PyN4.det ρ ≠ 0 := by rw [v_det h hJ hJ1 hm]; exact hD
  have hμ0 : PyN4.mu1 ρ ≠ 0 := by rw [hmu]; exact ht0
  have hX1 := v_X1 h hJ hJ1 hμ0 hdet
  have hb' : x1T J t / Real.sqrt 2 = J ^ 2 * PyN4.betaw ρ := by rw [hβ]; field_simp
  have hg' : x2T J t = J ^ 3 * PyN4.gamJ3 ρ := by rw [hγ]; field_simp
  have hK : K1r 4 J ≠ 0 := by
    have := (G2Num.WeakN4.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : 1 + J ^ 2 * K0r 4 J ≠ 0 := by have := (G2Num.WeakN4.K0r_encl hJ.le hJ1).1; positivity
  have hs : 1 + 2 * (J ^ 2 * PyN4.betaw ρ) ^ 2 + (J ^ 3 * PyN4.gamJ3 ρ) ^ 2 ≠ 0 := by positivity
  have hm1 : 1 + J ^ 2 * m ≠ 0 := by
    have := hμ0; rw [PyN4.mu1, h.e1, h.e9] at this; simpa [PyN4.cq] using this
  rw [← hN] at he ⊢
  rw [uaE_v4 he ht0, MXw_v4 hJ, hb', hg', ← hmu, show momJ 4 0 J = PyN4.k0 ρ from (v_k0 h hJ hJ1).symm,
    v_k1 h hJ hJ1, show momJ 4 2 J = PyN4.m2 ρ from (v_m2 h hJ hJ1).symm, momJ43_ser hJ hJ1, ← h.e6,
    v_AJ h hJ hJ1, v_BJ h hJ hJ1, v_ApJ h hJ hJ1, v_BpJ h hJ hJ1]
  simp only [PyN4.ua0_J3, PyN4.ua110_J, PyN4.ua101_w, PyN4.ua011_J5, PyN4.T0r, PyN4.Rest_w, PyN4.C101, PyN4.caJ,
    PyN4.Y, PyN4.Rca_w, PyN4.Bt, PyN4.e_k05, PyN4.sN, PyN4.A_, PyN4.B_, PyN4.Apr, PyN4.Bpr, PyN4.Ar, PyN4.Br,
    PyN4.k0, PyN4.mu1, PyN4.m2, hX1, v_N1sq h hJ hJ1, h.e1, h.e2, h.e3, h.e5, h.e6, h.e9, v4_0, v4_1, v4_2, v4_3]
  simp only [PyN4.cq, Int.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, Int.cast_one, div_one]
  rw [sqrt4_eq]
  congr 1
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

end G2S1W
