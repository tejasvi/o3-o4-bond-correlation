/-
G2S1.W3E5d (W3d;: (E5) at N = 4. Each coordinate s_l â_l is compared with the deep model vector
of its type (mvec) in the direction ψ_{l-1} (W3E5c), and the error, in units of J/16, is the boundary shift 16ρ‖ε_L‖/J plus the
model and rotation terms of WeakE5AlignD5N4, with the centring and φ_1 terms in the slot d ≤ 0.4J⁵ (e5_scale_hor_N4,
e5_scale_ver_N4). The model values are Lemma A.3's, δ_3 of t and bb from the h value (d3_rel, d3t_num) and δ_3 of a directly
from T_{X,4} (d3a_N4); b is the flip of a.
-/
import G2S1.W3E5c
import G2Num.WeakW3N4
import G2Num.WeakE5AlignD5N4
import G2Num.WeakF0Chain

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-- the deep model vector of Lemma A.3 for each edge type -/
def mvec (N : ℕ) (J μ : ℝ) (ψ0 : EuclideanSpace ℝ (Fin 4)) : EType → EuclideanSpace ℝ (Fin 4)
  | .t => cvec (rhoE N J) Dt ψ0 ψ0
  | .h => cvec (rhoE N J) Dh ψ0 ψ0
  | .bb => cvec (rhoE N J) Dbb ψ0 ψ0
  | .a => uaE N J μ ψ0
  | .b => refl4 (uaE N J μ ψ0)

theorem par_k {N : ℕ} {J : ℝ} (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (hp2 : flipL N (phi N J 2) = phi N J 2) (hp3 : flipL N (phi N J 3) = -phi N J 3)
    (hp4 : flipL N (phi N J 4) = phi N J 4)
    (hr1 : refl4 (ψ 1) = ψ 1) (hr2 : refl4 (ψ 2) = -ψ 2) (hr3 : refl4 (ψ 3) = ψ 3) (k : Fin 4) (hk : k ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ flipL N (phi N J (k.val + 1)) = ε • phi N J (k.val + 1) ∧ refl4 (ψ k) = ε • ψ k := by
  fin_cases k
  · exact absurd rfl hk
  · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact hp2, by rw [one_smul]; exact hr1⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul]; exact hp3, by rw [neg_one_smul]; exact hr2⟩
  · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact hp4, by rw [one_smul]; exact hr3⟩

theorem e5_combine {a m u S δ c : ℝ} (hu : 0 < u) (h1 : |(a - m) / u| ≤ S) (h2 : |m / u - c| ≤ δ) :
    |a / u - c| ≤ S + δ := by
  have e : a / u - c = (a - m) / u + (m / u - c) := by field_simp; ring
  rw [e]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### ρ at N = 4 -/

theorem rho_bounds4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : 99 / 100 / J ≤ rhoE 4 J ∧ rhoE 4 J ≤ 1 / J := by
  have hρ : EnvOK4 [J, J ^ 2, K0r 4 J, K1r 4 J, K1rr 4 J, M2r 4 J, M3r 4 J, 0, 0, 0] J 0 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := v_Jrho hρ hJ hJ1
  have h2 := v_urho hρ hJ hJ1
  have hb := G2Num.WeakW3N4.box_u_rho hJ.le hJ1
  rw [G2Num.WeakW3N4.eval_u_rho] at hb
  push_cast at hb
  have hu : PyN4.u_rho [J, J ^ 2, K0r 4 J, K1r 4 J, K1rr 4 J, M2r 4 J, M3r 4 J, 0, 0, 0] =
      (M2r 4 J - K1rr 4 J) / K1r 4 J - K1r 4 J / (1 + J ^ 2 * K0r 4 J) := by
    rw [PyN4.u_rho, PyN4.k0, hρ.e1, hρ.e2, hρ.e3, hρ.e4, hρ.e5]
    simp only [PyN4.cq]; push_cast; ring
  have hJρ : J * rhoE 4 J =
      1 + J ^ 2 * ((M2r 4 J - K1rr 4 J) / K1r 4 J - K1r 4 J / (1 + J ^ 2 * K0r 4 J)) := by
    rw [← h1, h2, hu]
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have l1 := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg J)
  have l2 := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg J)
  constructor
  · rw [div_le_iff₀ hJ]; nlinarith
  · rw [le_div_iff₀ hJ]; nlinarith

/-! ### The arithmetic of one coordinate at N = 4 -/

theorem e5_scale_core_N4 {J ρ e x w u q Z : ℝ} (d : ℝ) (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / J) (he0 : 0 ≤ e) (he : e ≤ 102 / 1000 * J ^ 4) (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2)
    (hw0 : 0 ≤ w) (hw : w ≤ 123 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 181 / 1000 * J) (hd : d ≤ 4 / 10 * J ^ 5)
    (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3) (hZ : |Z| ≤ ρ * e + d + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) :
    |Z / (J / 16)| ≤ 164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J := by
  obtain ⟨hB1, hB2⟩ := G2Num.WeakE5AlignN4.shift_boundary h0 h1 hρ0 hρ he0 he
  have hM := G2Num.WeakE5AlignD5N4.shift_model_d5 h0 h1 hx0 hx hw0 hw hu0 hu hd hq0 hq
  obtain ⟨hR1, hR2⟩ := G2Num.WeakE5AlignN4.shift_rotation h0 h1 hw hu0 hu
  have hJ16 : (0 : ℝ) < J / 16 := by positivity
  rw [abs_div, abs_of_pos hJ16]
  have e1 : (ρ * e + d + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) / (J / 16) =
      16 * ρ * e / J + 16 * ((x ^ 2 + w ^ 2) * u + d + x * q) / J + 16 * w * u / J := by
    field_simp; ring
  calc |Z| / (J / 16) ≤ (ρ * e + d + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) / (J / 16) :=
        div_le_div_of_nonneg_right hZ hJ16.le
    _ = _ := e1
    _ ≤ _ := by linarith

theorem e5_scale_hor_N4 {J ρ C D t e x w u q Z : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / J)
    (hC0 : 0 ≤ C) (hC : C ≤ J) (hD0 : 0 ≤ D) (hD : D ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 28 / 1000 * J ^ 8)
    (he0 : 0 ≤ e) (he : e ≤ 102 / 1000 * J ^ 4) (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2) (hw0 : 0 ≤ w)
    (hw : w ≤ 123 / 10 * J ^ 3) (hu0 : 0 ≤ u) (hu : u ≤ 181 / 1000 * J) (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3)
    (hZ : |Z| ≤ (C + ρ * D) * (t + e) + ((w ^ 2 + x ^ 2) * u + w * u + x * q)) :
    |Z / (J / 16)| ≤ 164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J := by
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
  have hρt : ρ * t ≤ 28 / 1000 * J ^ 7 := by
    have h := mul_le_mul hρ ht ht0 (by positivity)
    have e : 1 / J * (28 / 1000 * J ^ 8) = 28 / 1000 * J ^ 7 := by field_simp
    linarith
  have hD' : ρ * D * (t + e) ≤ ρ * (t + e) := by
    have := mul_le_mul_of_nonneg_left hD hρ0
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg ht0 he0)
  have hCt : C * (t + e) ≤ J * (28 / 1000 * J ^ 8 + 102 / 1000 * J ^ 4) :=
    mul_le_mul hC (add_le_add ht he) (add_nonneg ht0 he0) h0.le
  refine e5_scale_core_N4 ((C + ρ * D) * (t + e) - ρ * e) h0 h1 hρ0 hρ he0 he hx0 hx hw0 hw hu0 hu ?_ hq0 hq
    (hZ.trans (le_of_eq (by ring)))
  have e : J * (28 / 1000 * J ^ 8 + 102 / 1000 * J ^ 4) = 28 / 1000 * J ^ 9 + 102 / 1000 * J ^ 5 := by ring
  nlinarith

theorem e5_scale_ver_N4 {J ρ KX Λ C M CX CT t e X1 x w u q Z : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100)
    (hρl : 99 / 100 / J ≤ ρ) (hρ : ρ ≤ 1 / J) (hKX0 : 0 ≤ KX) (hKX : KX ≤ 11 / 10) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 17 / 1000 * J ^ 8) (hC0 : 0 ≤ C) (hC : C ≤ 11 / 10) (hM0 : 0 ≤ M) (hM : M ≤ 1) (hCX0 : 0 ≤ CX)
    (hCX : CX ≤ J ^ 2) (hCT0 : 0 ≤ CT) (hCT : CT ≤ J ^ 2) (ht0 : 0 ≤ t) (ht : t ≤ 28 / 1000 * J ^ 8)
    (he0 : 0 ≤ e) (he : e ≤ 102 / 1000 * J ^ 4) (hX10 : 0 ≤ X1) (hX1 : X1 ≤ 103 / 1000 * J ^ 4)
    (hx0 : 0 ≤ x) (hx : x ≤ 415 / 1000 * J ^ 2) (hw0 : 0 ≤ w) (hw : w ≤ 123 / 10 * J ^ 3) (hu0 : 0 ≤ u)
    (hu : u ≤ 181 / 1000 * J) (hq0 : 0 ≤ q) (hq : q ≤ 45 / 100 * J ^ 3)
    (hZ : |Z| ≤ (KX * Λ + ((KX + C * M) * (t + e) + (CX + C * CT) * (X1 + e))) +
      ((w ^ 2 + x ^ 2) * u + w * u + x * q)) :
    |Z / (J / 16)| ≤ 164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hρ99 : 99 ≤ ρ := by
    have : 99 / 100 / J ≥ 99 := by rw [ge_iff_le, le_div_iff₀ h0]; nlinarith
    linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hKC : (KX + C * M) * e ≤ ρ * e := by
    have : KX + C * M ≤ ρ := by nlinarith [mul_le_mul hC hM hM0 (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact mul_le_mul_of_nonneg_right this he0
  have hJ8 : J ^ 8 ≤ J ^ 5 * (1 / 1000000) := by
    have h3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith [pow_pos h0 2]
    have := mul_le_mul_of_nonneg_left h3 (pow_pos h0 5).le
    have e : J ^ 8 = J ^ 5 * J ^ 3 := by ring
    linarith
  have hJ6 : J ^ 6 ≤ J ^ 5 * (1 / 100) := by
    have := mul_le_mul_of_nonneg_left h1 (pow_pos h0 5).le
    have e : J ^ 6 = J ^ 5 * J := by ring
    linarith
  have t1 : KX * Λ ≤ 11 / 10 * (17 / 1000 * J ^ 8) := mul_le_mul hKX hΛ hΛ0 (by norm_num)
  have t2 : (KX + C * M) * t ≤ (11 / 10 + 11 / 10 * 1) * (28 / 1000 * J ^ 8) :=
    mul_le_mul (add_le_add hKX (mul_le_mul hC hM hM0 (by norm_num))) ht ht0 (by norm_num)
  have t3 : (CX + C * CT) * (X1 + e) ≤ (J ^ 2 + 11 / 10 * J ^ 2) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4) :=
    mul_le_mul (add_le_add hCX (mul_le_mul hC hCT hCT0 (by norm_num))) (add_le_add hX1 he) (add_nonneg hX10 he0)
      (by positivity)
  refine e5_scale_core_N4 ((KX * Λ + ((KX + C * M) * (t + e) + (CX + C * CT) * (X1 + e))) - ρ * e) h0 h1 hρ0 hρ
    he0 he hx0 hx hw0 hw hu0 hu ?_ hq0 hq (hZ.trans (le_of_eq (by ring)))
  have e6 : (J ^ 2 + 11 / 10 * J ^ 2) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4) = 4305 / 10000 * J ^ 6 := by ring
  nlinarith

/-! ### δ_3 of the vertical type a at N = 4, from T_{X,4} -/

/-- (16/J)⟨ψ_3, ũ^(a)⟩ = (n/t)(P + R)/√2, the β- and γ-free part P of T_{X,4}'s rows 1 - 3 and the rest R -/
theorem d3a_key_N4 {J t n β γ : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (he : Mw 4 J (n • v4 1 β γ β) = t • (n • v4 1 β γ β)) (ht0 : t ≠ 0) :
    16 / J * ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), uaE 4 J t (n • v4 1 β γ β)⟫_ℝ =
      n / t * (32 * momJ 4 0 J ^ 2 * K1r 4 J * (momJ 4 0 J * momJ 4 2 J - J ^ 2 * K1r 4 J ^ 2) +
        64 * J * K1r 4 J ^ 2 * momJ 4 0 J * (J * momJ 4 0 J * M3r 4 J * β - J * K1r 4 J * momJ 4 2 J * β +
          J ^ 2 * K1r 4 J * M3r 4 J * γ - momJ 4 2 J ^ 2 * γ)) / Real.sqrt 2 := by
  have hJ0 : J ≠ 0 := hJ.ne'
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have e1 := (momJ4_ser hJ hJ1).2.1
  have e3 := momJ43_ser hJ hJ1
  rw [uaE_v4 he ht0, MXw_v4 hJ, inner_v4]
  simp only [v4_0, v4_1, v4_2, v4_3]
  rw [e1, e3]
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- the arithmetic of δ_3^a at N = 4: |(n/t)(P + R)/√2 - √2| ≤ J/20 -/
theorem d3a_arith4 {J t n β γ k0 K1 m2 M3 : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (ht : 1 ≤ t) (ht' : t ≤ 1 + 6253 / 10000 * J ^ 2) (hn0 : 0 < n) (hn1 : n ≤ 1) (hn : 1 - J ^ 4 ≤ n)
    (hβ0 : 0 ≤ β) (hβ : β ≤ J ^ 2 / 7) (hγ0 : 0 ≤ γ) (hγ : γ ≤ J ^ 3 / 30)
    (hk0l : 1 ≤ k0) (hk0u : k0 ≤ 1 + J ^ 2 / 7) (hK1l : 1 / 4 ≤ K1) (hK1u : K1 ≤ 1 / 4 + J ^ 2 / 40)
    (hm2l : 1 / 4 ≤ m2) (hm2u : m2 ≤ 1 / 4 + J ^ 2 / 15) (hM3p : 0 ≤ M3) (hM3u : M3 ≤ 1 / 7) :
    |n / t * (32 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) +
        64 * J * K1 ^ 2 * k0 * (J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ - m2 ^ 2 * γ)) /
        Real.sqrt 2 - Real.sqrt 2| ≤ J / 20 := by
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ2' : J ^ 2 ≤ J / 100 := by nlinarith
  have hJ4 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    have := mul_le_mul_of_nonneg_left hJ2 (sq_nonneg J)
    have e : J ^ 4 = J ^ 2 * J ^ 2 := by ring
    linarith
  have hJ2p : 0 ≤ J ^ 2 := sq_nonneg J
  have hJ4p : 0 ≤ J ^ 4 := by positivity
  have hK1p : 0 ≤ K1 := by linarith
  have hk0p : 0 ≤ k0 := by linarith
  have hm2p : 0 ≤ m2 := by linarith
  -- P = 32 (k0² K1)(k0 m2 - J² K1²)
  have hk02u : k0 ^ 2 ≤ 1 + J ^ 2 / 3 := by
    have h := mul_le_mul hk0u hk0u hk0p (by positivity)
    have e1 : k0 ^ 2 = k0 * k0 := by ring
    have e2 : (1 + J ^ 2 / 7) * (1 + J ^ 2 / 7) = 1 + 2 / 7 * J ^ 2 + J ^ 4 / 49 := by ring
    linarith
  have hk02l : 1 ≤ k0 ^ 2 := by
    have h := mul_le_mul hk0l hk0l (by norm_num) hk0p
    have e1 : k0 ^ 2 = k0 * k0 := by ring
    linarith
  have hkm : k0 * m2 ≤ 1 / 4 + J ^ 2 / 9 := by
    have h := mul_le_mul hk0u hm2u hm2p (by positivity)
    have e2 : (1 + J ^ 2 / 7) * (1 / 4 + J ^ 2 / 15) = 1 / 4 + (1 / 15 + 1 / 28) * J ^ 2 + J ^ 4 / 105 := by ring
    linarith
  have hkm' : 1 / 4 ≤ k0 * m2 := by
    have h := mul_le_mul hk0l hm2l (by norm_num) hk0p
    linarith
  have hK1sq : K1 ^ 2 ≤ 1 / 15 := by
    have h := mul_le_mul hK1u hK1u hK1p (by positivity)
    have e1 : K1 ^ 2 = K1 * K1 := by ring
    have e2 : (1 / 4 + J ^ 2 / 40) * (1 / 4 + J ^ 2 / 40) = 1 / 16 + J ^ 2 / 80 + J ^ 4 / 1600 := by ring
    linarith
  have hK12 : J ^ 2 * K1 ^ 2 ≤ J ^ 2 / 15 := by
    have h := mul_le_mul_of_nonneg_left hK1sq hJ2p
    linarith
  have hK12p : 0 ≤ J ^ 2 * K1 ^ 2 := by positivity
  have hF : k0 ^ 2 * K1 ≤ 1 / 4 + J ^ 2 / 9 := by
    have h := mul_le_mul hk02u hK1u hK1p (by positivity)
    have e2 : (1 + J ^ 2 / 3) * (1 / 4 + J ^ 2 / 40) = 1 / 4 + (1 / 12 + 1 / 40) * J ^ 2 + J ^ 4 / 120 := by ring
    linarith
  have hF' : 1 / 4 ≤ k0 ^ 2 * K1 := by
    have h := mul_le_mul hk02l hK1l (by norm_num) (by positivity)
    linarith
  have hD1l : 1 / 4 - J ^ 2 / 15 ≤ k0 * m2 - J ^ 2 * K1 ^ 2 := by linarith
  have hD1u : k0 * m2 - J ^ 2 * K1 ^ 2 ≤ 1 / 4 + J ^ 2 / 9 := by linarith
  have eP : 32 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) = 32 * (k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2)) := by ring
  have hPl : 2 - J ^ 2 ≤ 32 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) := by
    have h := mul_le_mul hF' hD1l (by linarith) (by positivity)
    have e2 : 1 / 4 * (1 / 4 - J ^ 2 / 15) = 1 / 16 - J ^ 2 / 60 := by ring
    linarith
  have hPu : 32 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) ≤ 2 + 2 * J ^ 2 := by
    have h := mul_le_mul hF hD1u (by linarith) (by positivity)
    have e2 : (1 / 4 + J ^ 2 / 9) * (1 / 4 + J ^ 2 / 9) = 1 / 16 + J ^ 2 / 18 + J ^ 4 / 81 := by ring
    linarith
  -- the β, γ part
  have hK1u' : K1 ≤ 26 / 100 := by linarith
  have hk0u' : k0 ≤ 101 / 100 := by linarith
  have hm2u' : m2 ≤ 26 / 100 := by linarith
  have p1 : J * k0 * M3 * β ≤ J * (101 / 100) * (1 / 7) * (J ^ 2 / 7) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hk0u' hJ.le) hM3u hM3p (by positivity)) hβ hβ0
      (by positivity)
  have p2 : J * K1 * m2 * β ≤ J * (26 / 100) * (26 / 100) * (J ^ 2 / 7) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK1u' hJ.le) hm2u' hm2p (by positivity)) hβ hβ0
      (by positivity)
  have p3 : J ^ 2 * K1 * M3 * γ ≤ J ^ 2 * (26 / 100) * (1 / 7) * (J ^ 3 / 30) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK1u' hJ2p) hM3u hM3p (by positivity)) hγ hγ0
      (by positivity)
  have p4 : m2 ^ 2 * γ ≤ (26 / 100) ^ 2 * (J ^ 3 / 30) :=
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
  have e1 : J * (101 / 100) * (1 / 7) * (J ^ 2 / 7) = 101 / 4900 * J ^ 3 := by ring
  have e2 : J * (26 / 100) * (26 / 100) * (J ^ 2 / 7) = 676 / 70000 * J ^ 3 := by ring
  have e3 : J ^ 2 * (26 / 100) * (1 / 7) * (J ^ 3 / 30) = 26 / 21000 * J ^ 5 := by ring
  have e4 : (26 / 100 : ℝ) ^ 2 * (J ^ 3 / 30) = 676 / 300000 * J ^ 3 := by ring
  have hB : |J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ - m2 ^ 2 * γ| ≤ J ^ 3 / 20 := by
    rw [abs_le]; constructor <;> linarith
  have hR0 : 64 * J * K1 ^ 2 * k0 ≤ 64 * J * (26 / 100) ^ 2 * (101 / 100) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK1p hK1u' 2) (by positivity)) hk0u' hk0p
      (by positivity)
  have hR0p : 0 ≤ 64 * J * K1 ^ 2 * k0 := by positivity
  have hR : |64 * J * K1 ^ 2 * k0 * (J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ - m2 ^ 2 * γ)| ≤
      J ^ 4 := by
    rw [abs_mul, abs_of_nonneg hR0p]
    have h := mul_le_mul hR0 hB (abs_nonneg _) (by positivity)
    have e : 64 * J * (26 / 100) ^ 2 * (101 / 100) * (J ^ 3 / 20) = 4369664 / 20000000 * J ^ 4 := by ring
    linarith
  rw [abs_le] at hR
  obtain ⟨hRl, hRu⟩ := hR
  -- n/t
  have ht0 : 0 < t := by linarith
  have hnt1 : n / t ≤ 1 := by rw [div_le_one ht0]; linarith
  have hnt0 : 0 ≤ n / t := by positivity
  have hnt : 1 - J ^ 2 ≤ n / t := by
    rw [le_div_iff₀ ht0]
    have h1 : (1 - J ^ 2) * t ≤ (1 - J ^ 2) * (1 + 6253 / 10000 * J ^ 2) :=
      mul_le_mul_of_nonneg_left ht' (by linarith)
    have e : (1 - J ^ 2) * (1 + 6253 / 10000 * J ^ 2) = 1 - 3747 / 10000 * J ^ 2 - 6253 / 10000 * J ^ 4 := by ring
    linarith
  generalize hPdef : 32 * k0 ^ 2 * K1 * (k0 * m2 - J ^ 2 * K1 ^ 2) = P at hPl hPu
  generalize hRdef : 64 * J * K1 ^ 2 * k0 * (J * k0 * M3 * β - J * K1 * m2 * β + J ^ 2 * K1 * M3 * γ -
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
  linarith

/-- **δ_3 of the type a at N = 4** -/
theorem d3a_N4 {J t n β γ : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (he : Mw 4 J (n • v4 1 β γ β) = t • (n • v4 1 β γ β)) (ht : 1 ≤ t)
    (ht' : t ≤ 1 + 6253 / 10000 * J ^ 2) (hn0 : 0 < n) (hn1 : n ≤ 1) (hn : 1 - J ^ 4 ≤ n) (hβ0 : 0 ≤ β)
    (hβ : β ≤ J ^ 2 / 7) (hγ0 : 0 ≤ γ) (hγ : γ ≤ J ^ 3 / 30) :
    |16 / J * ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), uaE 4 J t (n • v4 1 β γ β)⟫_ℝ - Real.sqrt 2| ≤ J / 20 := by
  rw [d3a_key_N4 hJ hJ1 he (by linarith)]
  obtain ⟨e0, -, e2⟩ := momJ4_ser hJ hJ1
  obtain ⟨a0, a1⟩ := G2Num.WeakN4.K0r_encl hJ.le hJ1
  obtain ⟨b0, b1⟩ := G2Num.WeakN4.K1rr_encl hJ.le hJ1
  obtain ⟨c0, c1⟩ := G2Num.WeakN4.M2r_encl hJ.le hJ1
  obtain ⟨d0, d1⟩ := G2Num.WeakN4.M3r_encl hJ.le hJ1
  push_cast at a0 a1 b0 b1 c0 c1 d0 d1
  have hJ2 : 0 ≤ J ^ 2 := sq_nonneg J
  have hK1r : K1r 4 J = 1 / 4 + J ^ 2 * K1rr 4 J := G2Num.K1r_rem (N := 4) (by norm_num) (by nlinarith)
  refine d3a_arith4 hJ hJ1 ht ht' hn0 hn1 hn hβ0 hβ hγ0 hγ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) (by linarith)
  · rw [e0]; nlinarith
  · rw [e0]; nlinarith
  · rw [hK1r]; nlinarith
  · rw [hK1r]; nlinarith
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith

/-! ### The facts of the comparisons at N = 4 -/

theorem hor_facts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) (i : ℕ) :
    0 < |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J i)⟫_ℝ| ∧
    |rate 4 0 J - ⟪G2S4a.phi1 4 J, RKhalf 4 J τ (chainVec 4 J i)⟫_ℝ /
      ⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J i)⟫_ℝ| ≤ J := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, hRφ⟩ := e2_facts4 hJ hJ1 τ
  obtain ⟨hP, hφ0⟩ := phi1_P_N4 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have c1' : ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hB0 := P1Ve0_N4 hJ hJ1
  obtain ⟨hu, hY, -⟩ := hor_chain_facts hN hJ hJ' i (9999 / 10000) (102 / 1000 * J ^ 4)
    (176801 / 1000000 * J ^ 2) (103 / 1000 * J ^ 4) (70714 / 100000 * J) hk21 hk10 hlam1 hφ1 (by norm_num) hb hE hP
    c1' hB0
  have hJ4q : J ^ 4 ≤ 1 / 100000000 := by
    have h2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
    have h := mul_le_mul h2 h2 (sq_nonneg J) (by norm_num)
    have e : J ^ 4 = J ^ 2 * J ^ 2 := by ring
    linarith
  have hE1 : 1 + 102 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hYm : max (Real.exp (2 * J) / (9999 / 10000)) (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) *
      (1 + 102 / 1000 * J ^ 4))) ≤ 103 / 100 := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · have := mul_le_mul he (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) (by positivity) (by norm_num)
      linarith
  have hY' := hY.trans (mul_le_mul_of_nonneg_right hYm (abs_nonneg _))
  refine ⟨hu, ?_⟩
  have hRφu : ‖RKhalf 4 J τ (G2S4a.phi1 4 J)‖ ≤ 26 / 100 * J := by
    refine hRφ.trans ?_
    have a2 : J * (103 / 1000 * J ^ 4) ≤ J * (103 / 1000 * (1 / 100000000)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hJ 2]) hJ.le
    nlinarith
  have hce : |⟪G2S4a.phi1 4 J, RKhalf 4 J τ (chainVec 4 J i)⟫_ℝ / ⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J i)⟫_ℝ| ≤
      26 / 100 * J * (103 / 100) := by
    rw [abs_div, div_le_iff₀ hu, ← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖RKhalf 4 J τ (G2S4a.phi1 4 J)‖ * ‖chainVec 4 J i‖ ≤
        26 / 100 * J * (103 / 100 * |⟪G2S4a.phi1 4 J, Khalf 4 J (chainVec 4 J i)⟫_ℝ|) :=
          mul_le_mul hRφu hY' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hr0 := rate_nonneg hN hJ 0
  have hr1 := J_rate_le hN hJ 0
  norm_num at hr1
  have hr : rate 4 0 J ≤ J / 4 := by nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hr0]
  linarith

theorem ver_facts4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (i : ℕ) :
    ⟪G2S4a.phi1 4 J, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ ≠ 0 ∧
    |⟪G2S4a.phi1 4 J, TX 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ /
      ⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| ≤ 11 / 10 ∧
    |⟪G2S4a.phi1 4 J, TY 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ /
      ⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| ≤ 11 / 10 := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ' : J ≤ 1 := by linarith
  obtain ⟨-, hk10, hk21, -, -⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, -⟩ := e2_facts4 hJ hJ1 0
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  obtain ⟨u', -, -, hu'0, hu'le, hTX⟩ := vert_setup hN hJ hJ' i (102 / 1000 * J ^ 4) hk21 hk10 hlam1 hφ1
    (lt_of_lt_of_le (by norm_num) hb) (hE i)
  have hbne : ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hb)
  have hh0 : ⟪G2S4a.phi1 4 J, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ ≠ 0 := by
    have h := u1_eq hN hJ EType.t i
    rw [show u1 4 J EType.t i = ⟪G2S4a.phi1 4 J, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ from rfl] at h
    rw [h]; exact mul_ne_zero (pow_ne_zero _ (lam1_pos hN hJ).ne') hbne
  have hT0 : 0 < |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| := lt_of_lt_of_le hu'0 hu'le
  have hJ4q : J ^ 4 ≤ 1 / 100000000 := by
    have h2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
    have h := mul_le_mul h2 h2 (sq_nonneg J) (by norm_num)
    have e : J ^ 4 = J ^ 2 * J ^ 2 := by ring
    linarith
  have hE1 : 1 + 102 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hk : Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) * (|u'| * (1 + 102 / 1000 * J ^ 4)))) ≤
      11 / 10 * |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| := by
    have h1 : Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) * (|u'| * (1 + 102 / 1000 * J ^ 4)))) =
        (Real.sqrt (kap0 4 J) * Real.exp (2 * J) * Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4)) * |u'| := by ring
    have h2 : Real.sqrt (kap0 4 J) * Real.exp (2 * J) * Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) ≤ 11 / 10 := by
      have := mul_le_mul (mul_le_mul (mul_le_mul hsk0 he (by positivity) (by norm_num)) hsk0 (by positivity)
        (by norm_num)) hE1 (by positivity) (by norm_num)
      linarith
    rw [h1]
    exact mul_le_mul h2 hu'le (abs_nonneg _) (by norm_num)
  have hc : ∀ z : Lp ℝ 2 (mu3 4), ‖z‖ ≤ ‖TX 4 J ((Top 4 J ^ i) (bvec 4 J))‖ →
      |⟪G2S4a.phi1 4 J, z⟫_ℝ / ⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| ≤ 11 / 10 := by
    intro z hz
    rw [abs_div, div_le_iff₀ hT0]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hφ1, one_mul]
    exact hz.trans (hTX.trans hk)
  refine ⟨hh0, hc _ le_rfl, hc _ (le_of_eq ?_)⟩
  rw [← flipL_norm (TY 4 J _), flipL_TY hN hJ, flipL_Tpow_b hN hJ]

end G2S1W
