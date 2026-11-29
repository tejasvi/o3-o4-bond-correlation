/-
G2S1.W3E5g (W3d;: the N = 3 tools of (E5), as W3E5d for N = 4: ρ ≤ 1/J (B3), the arithmetic of
one coordinate in units of √3J/18 with WeakE2E5N3 shifts (the boundary shift kept as 6√3·0.215·D_m·J² so that the h
type can use ‖D_hψ_l‖ ≤ 0.708), δ_3 of a from T_{X,4}, and the facts of the comparisons.
-/
import G2S1.W3E5f
import G2Num.WeakW3N3
import G2Num.WeakE2E5N3

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

theorem rho_bounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : 99 / 100 / J ≤ rhoE 3 J ∧ rhoE 3 J ≤ 1 / J := by
  have hρ : EnvOK3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, 0] J 0 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := v3_Jrho hρ hJ hJ1
  have h2 := v3_urho hρ hJ hJ1
  have hb := G2Num.WeakW3N3.box_u_rho hJ.le hJ1
  rw [G2Num.WeakW3N3.eval_u_rho] at hb
  push_cast at hb
  have hu : PyN3.u_rho [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, 0] =
      (M2r 3 J - K1rr 3 J) / K1r 3 J - K1r 3 J / (1 + J ^ 2 * K0r 3 J) := by
    rw [PyN3.u_rho, PyN3.k0, hρ.e1, hρ.e2, hρ.e3, hρ.e4, hρ.e5]
    simp only [PyN3.cq]; push_cast; ring
  have hJρ : J * rhoE 3 J =
      1 + J ^ 2 * ((M2r 3 J - K1rr 3 J) / K1r 3 J - K1r 3 J / (1 + J ^ 2 * K0r 3 J)) := by
    rw [← h1, h2, hu]
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have l1 := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg J)
  have l2 := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg J)
  constructor
  · rw [div_le_iff₀ hJ]; nlinarith
  · rw [le_div_iff₀ hJ]; nlinarith

theorem e5_one3 {J a m S δ c : ℝ} (hJ : 0 < J) (h1 : |(a - m) / (Real.sqrt 3 * J / 18)| ≤ S)
    (h2 : |18 / (Real.sqrt 3 * J) * m - c| ≤ δ) : |a / (Real.sqrt 3 * J / 18) - c| ≤ S + δ := by
  have e : m / (Real.sqrt 3 * J / 18) = 18 / (Real.sqrt 3 * J) * m := by rw [div_div_eq_mul_div]; ring
  exact e5_combine (by positivity) h1 (by rw [e]; exact h2)

theorem e5_dd3 {J a2 a4 m2 m4 S : ℝ} (h1 : |(a2 - m2) / (Real.sqrt 3 * J / 18)| ≤ S)
    (h3 : |(a4 - m4) / (Real.sqrt 3 * J / 18)| ≤ S) :
    18 / (Real.sqrt 3 * J) * m2 - 18 / (Real.sqrt 3 * J) * m4 - 2 * S ≤
      a2 / (Real.sqrt 3 * J / 18) - a4 / (Real.sqrt 3 * J / 18) := by
  have e : ∀ a m : ℝ, (a - m) / (Real.sqrt 3 * J / 18) = a / (Real.sqrt 3 * J / 18) - 18 / (Real.sqrt 3 * J) * m :=
    fun a m => by rw [sub_div, div_div_eq_mul_div m]; ring
  rw [e] at h1 h3
  rw [abs_le] at h1 h3
  linarith [h1.1, h3.2]

/-! ### The arithmetic of one coordinate at N = 3 -/

theorem e5_scale_core_N3 {J ρ e x w u q Z B : ℝ} (d : ℝ) (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hx0 : 0 ≤ x)
    (hx : x ≤ 53 / 100 * J ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ 93 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 28 / 100 * J)
    (hd0 : 0 ≤ d) (hd : d ≤ 4 / 10 * J ^ 5) (hq0 : 0 ≤ q) (hq : q ≤ 35 / 100 * J ^ 3)
    (hB : 6 * Real.sqrt 3 * ρ * e / J ≤ B) (hZ : |Z| ≤ ρ * e + d + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) :
    |Z / (Real.sqrt 3 * J / 18)| ≤ B + 28 / 10000 * J + 7 * J ^ 4 := by
  have hM := G2Num.WeakE2E5N3.shift_model_N3 h0 h1 hx0 hx hw0 hw hu0 hu hd0 hd hq0 hq
  have hR := G2Num.WeakE2E5N3.shift_rotation_N3 h0 h1 hw0 hw hu0 hu
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hU : (0 : ℝ) < Real.sqrt 3 * J / 18 := by positivity
  rw [abs_div, abs_of_pos hU]
  have h18 : (18 : ℝ) = 6 * Real.sqrt 3 * Real.sqrt 3 := by
    rw [mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have e1 : (ρ * e + d + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) / (Real.sqrt 3 * J / 18) =
      6 * Real.sqrt 3 * ρ * e / J + 6 * Real.sqrt 3 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J +
        6 * Real.sqrt 3 * w * u / J := by
    rw [h18]; field_simp; ring
  calc |Z| / (Real.sqrt 3 * J / 18) ≤ (ρ * e + d + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) / (Real.sqrt 3 * J / 18) :=
        div_le_div_of_nonneg_right hZ hU.le
    _ = _ := e1
    _ ≤ _ := by linarith

set_option maxHeartbeats 600000 in
theorem e5_scale_hor_N3 {J ρ C D t e x w u q Z : ℝ} (Dm : ℝ) (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / J) (hC0 : 0 ≤ C) (hC : C ≤ J) (hD0 : 0 ≤ D) (hD : D ≤ Dm) (hDm : Dm ≤ 1) (ht0 : 0 ≤ t)
    (ht : t ≤ 85 / 1000 * J ^ 8) (he0 : 0 ≤ e) (he : e ≤ 215 / 1000 * J ^ 4) (hx0 : 0 ≤ x)
    (hx : x ≤ 53 / 100 * J ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ 93 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 28 / 100 * J)
    (hq0 : 0 ≤ q) (hq : q ≤ 35 / 100 * J ^ 3)
    (hZ : |Z| ≤ (C + ρ * D) * (t + e) + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) :
    |Z / (Real.sqrt 3 * J / 18)| ≤ 6 * Real.sqrt 3 * (215 / 1000) * Dm * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ7 : J ^ 7 ≤ J ^ 5 * (1 / 10000) := by
    have := mul_le_mul_of_nonneg_left hJ2 (pow_pos h0 5).le
    have e : J ^ 7 = J ^ 5 * J ^ 2 := by ring
    linarith
  have hJ9 : J ^ 9 ≤ J ^ 5 * (1 / 10000) := by
    have h4 : J ^ 4 ≤ 1 / 10000 := by nlinarith [pow_pos h0 2]
    have := mul_le_mul_of_nonneg_left h4 (pow_pos h0 5).le
    have e : J ^ 9 = J ^ 5 * J ^ 4 := by ring
    linarith
  have hDt : ρ * D * t ≤ 85 / 1000 * J ^ 7 := by
    have h := mul_le_mul (mul_le_mul hρ (hD.trans hDm) hD0 (by positivity)) ht ht0 (by positivity)
    have e : 1 / J * 1 * (85 / 1000 * J ^ 8) = 85 / 1000 * J ^ 7 := by field_simp
    linarith
  have hCt : C * (t + e) ≤ J * (85 / 1000 * J ^ 8 + 215 / 1000 * J ^ 4) :=
    mul_le_mul hC (add_le_add ht he) (add_nonneg ht0 he0) h0.le
  have hB : 6 * Real.sqrt 3 * ρ * (D * e) / J ≤ 6 * Real.sqrt 3 * (215 / 1000) * Dm * J ^ 2 := by
    have h := mul_le_mul hρ (mul_le_mul hD he he0 (by linarith)) (by positivity) (by positivity)
    have e1 : 1 / J * (Dm * (215 / 1000 * J ^ 4)) = 215 / 1000 * Dm * J ^ 3 := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e1] at h
    rw [div_le_iff₀ h0]
    have hs : 0 ≤ 6 * Real.sqrt 3 := by positivity
    have := mul_le_mul_of_nonneg_left h hs
    nlinarith
  refine e5_scale_core_N3 (C * (t + e) + ρ * D * t) h0 h1 hx0 hx hw0 hw hu0 hu (by positivity) ?_ hq0 hq hB
    (hZ.trans (le_of_eq (by ring)))
  have e : J * (85 / 1000 * J ^ 8 + 215 / 1000 * J ^ 4) = 85 / 1000 * J ^ 9 + 215 / 1000 * J ^ 5 := by ring
  have h5 := (pow_pos h0 5).le
  linarith

set_option maxHeartbeats 600000 in
theorem e5_scale_ver_N3 {J ρ KX Λ C M CX CT t e X1 x w u q Z : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100)
    (hρl : 99 / 100 / J ≤ ρ) (hρ : ρ ≤ 1 / J) (hKX0 : 0 ≤ KX) (hKX : KX ≤ 11 / 10) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 54 / 1000 * J ^ 8) (hC0 : 0 ≤ C) (hC : C ≤ 11 / 10) (hM0 : 0 ≤ M) (hM : M ≤ 1) (hCX0 : 0 ≤ CX)
    (hCX : CX ≤ J ^ 2) (hCT0 : 0 ≤ CT) (hCT : CT ≤ J ^ 2) (ht0 : 0 ≤ t) (ht : t ≤ 85 / 1000 * J ^ 8)
    (he0 : 0 ≤ e) (he : e ≤ 215 / 1000 * J ^ 4) (hX10 : 0 ≤ X1) (hX1 : X1 ≤ 174 / 1000 * J ^ 4)
    (hx0 : 0 ≤ x) (hx : x ≤ 53 / 100 * J ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ 93 / 10 * J ^ 3) (hu0 : 0 ≤ u)
    (hu : u ≤ 28 / 100 * J) (hq0 : 0 ≤ q) (hq : q ≤ 35 / 100 * J ^ 3)
    (hZ : |Z| ≤ (KX * Λ + ((KX + C * M) * (t + e) + (CX + C * CT) * (X1 + e))) +
      ((w ^ 2 + x ^ 2) * u + w * u + x * q)) :
    |Z / (Real.sqrt 3 * J / 18)| ≤ 6 * Real.sqrt 3 * (215 / 1000) * 1 * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hρ99 : 99 ≤ ρ := by
    have : 99 / 100 / J ≥ 99 := by rw [ge_iff_le, le_div_iff₀ h0]; nlinarith
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hKC0 : 0 ≤ KX + C * M := by positivity
  have hKC : KX + C * M ≤ 22 / 10 := by nlinarith [mul_le_mul hC hM hM0 (by norm_num : (0 : ℝ) ≤ 11 / 10)]
  have hJ8 : J ^ 8 ≤ J ^ 5 * (1 / 1000000) := by
    have h3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith [pow_pos h0 2]
    have := mul_le_mul_of_nonneg_left h3 (pow_pos h0 5).le
    have e : J ^ 8 = J ^ 5 * J ^ 3 := by ring
    linarith
  have hJ6 : J ^ 6 ≤ J ^ 5 * (1 / 100) := by
    have := mul_le_mul_of_nonneg_left h1 (pow_pos h0 5).le
    have e : J ^ 6 = J ^ 5 * J := by ring
    linarith
  have t1 : KX * Λ ≤ 11 / 10 * (54 / 1000 * J ^ 8) := mul_le_mul hKX hΛ hΛ0 (by norm_num)
  have t2 : (KX + C * M) * t ≤ 22 / 10 * (85 / 1000 * J ^ 8) := mul_le_mul hKC ht ht0 (by norm_num)
  have t3 : (CX + C * CT) * (X1 + e) ≤ (J ^ 2 + 11 / 10 * J ^ 2) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4) :=
    mul_le_mul (add_le_add hCX (mul_le_mul hC hCT hCT0 (by norm_num))) (add_le_add hX1 he) (add_nonneg hX10 he0)
      (by positivity)
  have e1 : ρ * ((KX + C * M) * e / ρ) = (KX + C * M) * e := by
    first | (field_simp; done) | (field_simp; ring)
  have hB : 6 * Real.sqrt 3 * ρ * ((KX + C * M) * e / ρ) / J ≤ 6 * Real.sqrt 3 * (215 / 1000) * 1 * J ^ 2 := by
    have h := mul_le_mul hKC he he0 (by norm_num)
    have hJ43 : 22 / 10 * (215 / 1000 * J ^ 4) ≤ 215 / 1000 * 1 * J ^ 2 * J := by
      have h3p : 0 ≤ J ^ 3 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h3p
      have e4 : J ^ 4 = J ^ 3 * J := by ring
      have e3 : J ^ 2 * J = J ^ 3 := by ring
      nlinarith
    rw [mul_assoc (6 * Real.sqrt 3), e1, div_le_iff₀ h0]
    have hs : 0 ≤ 6 * Real.sqrt 3 := by positivity
    calc 6 * Real.sqrt 3 * ((KX + C * M) * e) ≤ 6 * Real.sqrt 3 * (22 / 10 * (215 / 1000 * J ^ 4)) :=
          mul_le_mul_of_nonneg_left h hs
      _ ≤ 6 * Real.sqrt 3 * (215 / 1000 * 1 * J ^ 2 * J) := mul_le_mul_of_nonneg_left hJ43 hs
      _ = 6 * Real.sqrt 3 * (215 / 1000) * 1 * J ^ 2 * J := by ring
  refine e5_scale_core_N3 (KX * Λ + (KX + C * M) * t + (CX + C * CT) * (X1 + e)) h0 h1 hx0 hx hw0 hw hu0 hu
    (by positivity) ?_ hq0 hq hB (hZ.trans (le_of_eq (by rw [e1]; ring)))
  have e6 : (J ^ 2 + 11 / 10 * J ^ 2) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4) = 8169 / 10000 * J ^ 6 := by ring
  have h5 := (pow_pos h0 5).le
  linarith


/-! ### δ_3 of the vertical type a at N = 3, from T_{X,4} -/

theorem d3a_key_N3 {J t n β γ : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (he : Mw 3 J (n • v4 1 β γ β) = t • (n • v4 1 β γ β)) (ht0 : t ≠ 0) :
    18 / (Real.sqrt 3 * J) * ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), uaE 3 J t (n • v4 1 β γ β)⟫_ℝ =
      n / t * (18 * momJ 3 0 J ^ 2 * K1r 3 J * (momJ 3 0 J * momJ 3 2 J - J ^ 2 * K1r 3 J ^ 2) +
        54 / Real.sqrt 3 * J * K1r 3 J ^ 2 * momJ 3 0 J * (J * momJ 3 0 J * M3r 3 J * β -
          J * K1r 3 J * momJ 3 2 J * β + J ^ 2 * K1r 3 J * M3r 3 J * γ - momJ 3 2 J ^ 2 * γ)) / Real.sqrt 2 := by
  have hJ0 : J ≠ 0 := hJ.ne'
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have e1 := (momJ3_ser hJ hJ1).2.1
  have e3 := momJ33_ser hJ hJ1
  rw [uaE_v43 he ht0, MXw_v43 hJ, inner_v4]
  simp only [v4_0, v4_1, v4_2, v4_3]
  rw [e1, e3]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem d3a_arith3 {J t n β γ k0 K1 m2 M3 c : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (ht : 1 ≤ t) (ht' : t ≤ 1 + 8334 / 10000 * J ^ 2) (hn0 : 0 < n) (hn1 : n ≤ 1) (hn : 1 - J ^ 4 ≤ n)
    (hβ0 : 0 ≤ β) (hβ : β ≤ J ^ 2 / 5) (hγ0 : 0 ≤ γ) (hγ : γ ≤ J ^ 3 / 15)
    (hk0l : 1 ≤ k0) (hk0u : k0 ≤ 1 + J ^ 2 / 5) (hK1l : 1 / 3 ≤ K1) (hK1u : K1 ≤ 1 / 3 + J ^ 2 / 25)
    (hm2l : 1 / 3 ≤ m2) (hm2u : m2 ≤ 1 / 3 + J ^ 2 / 9) (hM3p : 0 ≤ M3) (hM3u : M3 ≤ 1 / 4) (hc0 : 0 ≤ c)
    (hc : c ≤ 32) :
    |n / t * (18 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) +
        c * J * K1 ^ 2 * k0 * (J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ - m2 ^ 2 * γ)) /
        Real.sqrt 2 - Real.sqrt 2| ≤ J / 20 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ4 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    have := mul_le_mul_of_nonneg_left hJ2 (sq_nonneg J)
    have e : J ^ 4 = J ^ 2 * J ^ 2 := by ring
    linarith
  have hJ2p : 0 ≤ J ^ 2 := sq_nonneg J
  have hJ4p : 0 ≤ J ^ 4 := by positivity
  have hK1p : 0 ≤ K1 := by linarith
  have hk0p : 0 ≤ k0 := by linarith
  have hm2p : 0 ≤ m2 := by linarith
  have hk02u : k0 ^ 2 ≤ 1 + J ^ 2 / 2 := by
    have h := mul_le_mul hk0u hk0u hk0p (by positivity)
    have e1 : k0 ^ 2 = k0 * k0 := by ring
    have e2 : (1 + J ^ 2 / 5) * (1 + J ^ 2 / 5) = 1 + 2 / 5 * J ^ 2 + J ^ 4 / 25 := by ring
    linarith
  have hk02l : 1 ≤ k0 ^ 2 := by
    have h := mul_le_mul hk0l hk0l (by norm_num) hk0p
    have e1 : k0 ^ 2 = k0 * k0 := by ring
    linarith
  have hkm : k0 * m2 ≤ 1 / 3 + J ^ 2 / 5 := by
    have h := mul_le_mul hk0u hm2u hm2p (by positivity)
    have e2 : (1 + J ^ 2 / 5) * (1 / 3 + J ^ 2 / 9) = 1 / 3 + (1 / 9 + 1 / 15) * J ^ 2 + J ^ 4 / 45 := by ring
    linarith
  have hkm' : 1 / 3 ≤ k0 * m2 := by
    have h := mul_le_mul hk0l hm2l (by norm_num) hk0p
    linarith
  have hK1sq : K1 ^ 2 ≤ 1 / 8 := by
    have h := mul_le_mul hK1u hK1u hK1p (by positivity)
    have e1 : K1 ^ 2 = K1 * K1 := by ring
    have e2 : (1 / 3 + J ^ 2 / 25) * (1 / 3 + J ^ 2 / 25) = 1 / 9 + 2 / 75 * J ^ 2 + J ^ 4 / 625 := by ring
    linarith
  have hK12 : J ^ 2 * K1 ^ 2 ≤ J ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_left hK1sq hJ2p
    linarith
  have hK12p : 0 ≤ J ^ 2 * K1 ^ 2 := by positivity
  have hF : k0 ^ 2 * K1 ≤ 1 / 3 + J ^ 2 / 4 := by
    have h := mul_le_mul hk02u hK1u hK1p (by positivity)
    have e2 : (1 + J ^ 2 / 2) * (1 / 3 + J ^ 2 / 25) = 1 / 3 + (1 / 6 + 1 / 25) * J ^ 2 + J ^ 4 / 50 := by ring
    linarith
  have hF' : 1 / 3 ≤ k0 ^ 2 * K1 := by
    have h := mul_le_mul hk02l hK1l (by norm_num) (by positivity)
    linarith
  have hD1l : 1 / 3 - J ^ 2 / 8 ≤ k0 * m2 - J ^ 2 * K1 ^ 2 := by linarith
  have hD1u : k0 * m2 - J ^ 2 * K1 ^ 2 ≤ 1 / 3 + J ^ 2 / 5 := by linarith
  have eP : 18 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) = 18 * (k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2)) := by ring
  have hPl : 2 - J ^ 2 ≤ 18 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) := by
    have h := mul_le_mul hF' hD1l (by linarith) (by positivity)
    have e2 : 1 / 3 * (1 / 3 - J ^ 2 / 8) = 1 / 9 - J ^ 2 / 24 := by ring
    linarith
  have hPu : 18 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) ≤ 2 + 3 * J ^ 2 := by
    have h := mul_le_mul hF hD1u (by linarith) (by positivity)
    have e2 : (1 / 3 + J ^ 2 / 4) * (1 / 3 + J ^ 2 / 5) = 1 / 9 + (1 / 12 + 1 / 15) * J ^ 2 + J ^ 4 / 20 := by ring
    linarith
  -- the β, γ part
  have hK1u' : K1 ≤ 34 / 100 := by linarith
  have hk0u' : k0 ≤ 101 / 100 := by linarith
  have hm2u' : m2 ≤ 34 / 100 := by linarith
  have p1 : J * k0 * M3 * β ≤ J * (101 / 100) * (1 / 4) * (J ^ 2 / 5) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk0u' hJ.le) hM3u hM3p (by positivity)) hβ hβ0
      (by positivity)
  have p2 : J * K1 * m2 * β ≤ J * (34 / 100) * (34 / 100) * (J ^ 2 / 5) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK1u' hJ.le) hm2u' hm2p (by positivity)) hβ hβ0
      (by positivity)
  have p3 : J ^ 2 * K1 * M3 * γ ≤ J ^ 2 * (34 / 100) * (1 / 4) * (J ^ 3 / 15) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK1u' hJ2p) hM3u hM3p (by positivity)) hγ hγ0
      (by positivity)
  have p4 : m2 ^ 2 * γ ≤ (34 / 100) ^ 2 * (J ^ 3 / 15) :=
    mul_le_mul (pow_le_pow_left₀ hm2p hm2u' 2) hγ hγ0 (by positivity)
  have q1 : 0 ≤ J * k0 * M3 * β := by positivity
  have q2 : 0 ≤ J * K1 * m2 * β := by positivity
  have q3 : 0 ≤ J ^ 2 * K1 * M3 * γ := by positivity
  have q4 : 0 ≤ m2 ^ 2 * γ := by positivity
  have hJ5 : J ^ 5 ≤ J ^ 3 * (1 / 10000) := by
    have := mul_le_mul_of_nonneg_left hJ2 (pow_pos hJ 3).le
    have e : J ^ 5 = J ^ 3 * J ^ 2 := by ring
    linarith
  have hJ3p : 0 ≤ J ^ 3 := by positivity
  have e1 : J * (101 / 100) * (1 / 4) * (J ^ 2 / 5) = 101 / 2000 * J ^ 3 := by ring
  have e2 : J * (34 / 100) * (34 / 100) * (J ^ 2 / 5) = 1156 / 50000 * J ^ 3 := by ring
  have e3 : J ^ 2 * (34 / 100) * (1 / 4) * (J ^ 3 / 15) = 34 / 6000 * J ^ 5 := by ring
  have e4 : (34 / 100 : ℝ) ^ 2 * (J ^ 3 / 15) = 1156 / 150000 * J ^ 3 := by ring
  have hB : |J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ - m2 ^ 2 * γ| ≤ J ^ 3 / 12 := by
    rw [abs_le]; constructor <;> linarith
  have hR0 : c * J * K1 ^ 2 * k0 ≤ 32 * J * (34 / 100) ^ 2 * (101 / 100) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc hJ.le) (pow_le_pow_left₀ hK1p hK1u' 2) (by positivity)
      (by positivity)) hk0u' hk0p (by positivity)
  have hR0p : 0 ≤ c * J * K1 ^ 2 * k0 := by positivity
  have hR : |c * J * K1 ^ 2 * k0 * (J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ - m2 ^ 2 * γ)| ≤
      J ^ 4 := by
    rw [abs_mul, abs_of_nonneg hR0p]
    have h := mul_le_mul hR0 hB (abs_nonneg _) (by positivity)
    have e : 32 * J * (34 / 100) ^ 2 * (101 / 100) * (J ^ 3 / 12) = 3736192 / 12000000 * J ^ 4 := by ring
    linarith
  rw [abs_le] at hR
  obtain ⟨hRl, hRu⟩ := hR
  have ht0 : 0 < t := by linarith
  have hnt1 : n / t ≤ 1 := by rw [div_le_one ht0]; linarith
  have hnt0 : 0 ≤ n / t := by positivity
  have hnt : 1 - J ^ 2 ≤ n / t := by
    rw [le_div_iff₀ ht0]
    have h1 : (1 - J ^ 2) * t ≤ (1 - J ^ 2) * (1 + 8334 / 10000 * J ^ 2) :=
      mul_le_mul_of_nonneg_left ht' (by linarith)
    have e : (1 - J ^ 2) * (1 + 8334 / 10000 * J ^ 2) = 1 - 1666 / 10000 * J ^ 2 - 8334 / 10000 * J ^ 4 := by ring
    linarith
  generalize hPdef : 18 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) = P at hPl hPu
  generalize hRdef : c * J * K1 ^ 2 * k0 * (J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ -
    m2 ^ 2 * γ) = R at hRl hRu
  have hPR0 : 0 ≤ P + R := by linarith
  have hmain : |n / t * (P + R) - 2| ≤ 4 * J ^ 2 := by
    rw [abs_le]; constructor
    · have h := mul_le_mul hnt (show 2 - J ^ 2 - J ^ 4 ≤ P + R by linarith) (by linarith) hnt0
      have e : (1 - J ^ 2) * (2 - J ^ 2 - J ^ 4) = 2 - 3 * J ^ 2 + J ^ 6 := by ring
      have h6 : 0 ≤ J ^ 6 := by positivity
      linarith
    · have h := mul_le_mul hnt1 (le_refl (P + R)) hPR0 (by norm_num)
      linarith
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : n / t * (P + R) / Real.sqrt 2 - Real.sqrt 2 = (n / t * (P + R) - 2) / Real.sqrt 2 := by
    rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0, hss]
  rw [e, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
  have h2l : 1414 / 1000 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : J / 20 * (1414 / 1000) ≤ J / 20 * Real.sqrt 2 := mul_le_mul_of_nonneg_left h2l (by positivity)
  have hJ2q : J ^ 2 ≤ J / 100 := by
    have h := mul_le_mul_of_nonneg_left hJ1 hJ.le
    have e : J ^ 2 = J * J := by ring
    linarith
  linarith

theorem d3a_N3 {J t n β γ : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (he : Mw 3 J (n • v4 1 β γ β) = t • (n • v4 1 β γ β)) (ht : 1 ≤ t)
    (ht' : t ≤ 1 + 8334 / 10000 * J ^ 2) (hn0 : 0 < n) (hn1 : n ≤ 1) (hn : 1 - J ^ 4 ≤ n) (hβ0 : 0 ≤ β)
    (hβ : β ≤ J ^ 2 / 5) (hγ0 : 0 ≤ γ) (hγ : γ ≤ J ^ 3 / 15) :
    |18 / (Real.sqrt 3 * J) * ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), uaE 3 J t (n • v4 1 β γ β)⟫_ℝ -
      Real.sqrt 2| ≤ J / 20 := by
  rw [d3a_key_N3 hJ hJ1 he (by linarith)]
  obtain ⟨e0, -, e2⟩ := momJ3_ser hJ hJ1
  obtain ⟨a0, a1⟩ := G2Num.WeakN3.K0r_encl hJ.le hJ1
  obtain ⟨b0, b1⟩ := G2Num.WeakN3.K1rr_encl hJ.le hJ1
  obtain ⟨c0, c1⟩ := G2Num.WeakN3.M2r_encl hJ.le hJ1
  obtain ⟨d0, d1⟩ := G2Num.WeakN3.M3r_encl hJ.le hJ1
  push_cast at a0 a1 b0 b1 c0 c1 d0 d1
  have hJ2 : 0 ≤ J ^ 2 := sq_nonneg J
  have hK1r : K1r 3 J = 1 / 3 + J ^ 2 * K1rr 3 J := by
    have h := G2Num.K1r_rem (N := 3) (by norm_num) (J := J) (by nlinarith)
    rw [h]; norm_num
  have hs3 : 17 / 10 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc : 54 / Real.sqrt 3 ≤ 32 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  refine d3a_arith3 hJ hJ1 ht ht' hn0 hn1 hn hβ0 hβ hγ0 hγ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) (by linarith)
    (by positivity) hc
  · rw [e0]; nlinarith
  · rw [e0]; nlinarith
  · rw [hK1r]; nlinarith
  · rw [hK1r]; nlinarith
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

end G2S1W
