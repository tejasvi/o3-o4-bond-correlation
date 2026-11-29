/-
G2S1.W2cA3VBN3 (W2c part 3, the N = 3 port of G2S1.W2cA3VB by with hand patches for the
√N, β_0, γ_0 and unit steps;: the components of the vertical vector ũ^(a) = uaE of the four-state
model are formulas ua0_J3, ua110_J, ua101_w, ua011_J5 (enclosures.py l.151-163), scaled by J³, J, J², J⁵.
-/
import G2S1.W2cA3VN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ua_box3 {ρ : List ℝ} {J z m t : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (hm : m = (t - 1) / J ^ 2)
    (hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0) (ht1 : 1 ≤ t)
    (he : Mw 3 J ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) =
      t • ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))) :
    uaE 3 J t ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
      v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2)) =
      v4 (J ^ 3 * PyN3.ua0_J3 ρ) (J * PyN3.ua110_J ρ) (J ^ 2 * PyN3.ua101_w ρ) (J ^ 5 * PyN3.ua011_J5 ρ) := by
  have hN := v3_N1 h hJ hJ1 hm hD
  have hβ := v3_betaw h hJ hJ1 hm hD
  have hγ := v3_gamJ3 h hJ hJ1 hm hD
  have hJ0 : J ≠ 0 := hJ.ne'
  have hmu : PyN3.mu1 ρ = t := by rw [v3_mu1 h hJ hJ1, hm]; field_simp; ring
  have ht0 : t ≠ 0 := by linarith
  have hdet : PyN3.det ρ ≠ 0 := by rw [v3_det h hJ hJ1 hm]; exact hD
  have hμ0 : PyN3.mu1 ρ ≠ 0 := by rw [hmu]; exact ht0
  have hX1 := v3_X1 h hJ hJ1 hμ0 hdet
  have hb' : x1T3 J t / Real.sqrt 2 = J ^ 2 * PyN3.betaw ρ := by rw [hβ]; field_simp
  have hg' : x2T3 J t = J ^ 3 * PyN3.gamJ3 ρ := by rw [hγ]; field_simp
  have hK : K1r 3 J ≠ 0 := by
    have := (G2Num.WeakN3.K1r_encl hJ.le hJ1).1; intro h0; rw [h0] at this; norm_num at this
  have hk0 : 1 + J ^ 2 * K0r 3 J ≠ 0 := by have := (G2Num.WeakN3.K0r_encl hJ.le hJ1).1; positivity
  have hs : 1 + 2 * (J ^ 2 * PyN3.betaw ρ) ^ 2 + (J ^ 3 * PyN3.gamJ3 ρ) ^ 2 ≠ 0 := by positivity
  have hm1 : 1 + J ^ 2 * m ≠ 0 := by
    have := hμ0; rw [PyN3.mu1, h.e1, h.e9] at this; simpa [PyN3.cq] using this
  rw [← hN] at he ⊢
  rw [uaE_v43 he ht0, MXw_v43 hJ, hb', hg', ← hmu, show momJ 3 0 J = PyN3.k0 ρ from (v3_k0 h hJ hJ1).symm,
    v3_k1 h hJ hJ1, show momJ 3 2 J = PyN3.m2 ρ from (v3_m2 h hJ hJ1).symm, momJ33_ser hJ hJ1, ← h.e6,
    v3_AJ h hJ hJ1, v3_BJ h hJ hJ1, v3_ApJ h hJ hJ1, v3_BpJ h hJ hJ1]
  simp only [PyN3.ua0_J3, PyN3.ua110_J, PyN3.ua101_w, PyN3.ua011_J5, PyN3.T0r, PyN3.Rest_w, PyN3.C101, PyN3.caJ,
    PyN3.Y, PyN3.Rca_w, PyN3.Bt, PyN3.e_k05, PyN3.sN, PyN3.A_, PyN3.B_, PyN3.Apr, PyN3.Bpr, PyN3.Ar, PyN3.Br,
    PyN3.k0, PyN3.mu1, PyN3.m2, hX1, v3_N1sq h hJ hJ1, h.e1, h.e2, h.e3, h.e5, h.e6, h.e9, v4_0, v4_1, v4_2, v4_3]
  simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, Int.cast_one, div_one]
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
