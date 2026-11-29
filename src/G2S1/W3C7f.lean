/-
G2S1.W3C7f (W3e;: the lower bounds of the deep four-state same-column value:
D4 ≥ 0.00195 J⁴ at N = 4 (J⁴/512 = 0.001953 J⁴) and D4 ≥ 0.0082 J⁴ at N = 3 (2J⁴/243 = 0.008230 J⁴), from D4_alg with the
moments of mom4x/mom3x and the β, γ of Lemma A.3 (D4_arith4, D4_arith3, D4_N4, D4_N3).
-/
import G2S1.W3C7e

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

set_option maxHeartbeats 1000000 in
theorem D4_arith4 {J m0 m1 m2 m3 A B A' B' β γ : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (m0l : 1 ≤ m0) (m0u : m0 ≤ 10001 / 10000) (m1l : J / 4 ≤ m1) (m1u : m1 ≤ 2501 / 10000 * J)
    (m2l : 1 / 4 ≤ m2) (m2u : m2 ≤ 2501 / 10000) (m3l : 0 ≤ m3) (m3u : m3 ≤ 1251 / 10000 * J)
    (Al : 0 ≤ A) (Au : A ≤ 2501 / 10000) (Bl : 0 ≤ B) (Bu : B ≤ 1 / 10000) (A'l : 0 ≤ A') (A'u : A' ≤ J / 20)
    (B'l : 0 ≤ B') (B'u : B' ≤ J / 10) (βl : 0 ≤ β) (βu : β ≤ 1251 / 10000 * J ^ 2)
    (γl : J ^ 3 / 32 * (99986 / 100000) ≤ γ) (γu : γ ≤ 313 / 10000 * J ^ 3) :
    1951 / 1000000 * J ^ 4 ≤ qTf m0 m1 m2 A B 2 4 β γ * qXYf m0 m1 m2 m3 A' B' 2 4 β γ -
      qXf m0 m1 m2 m3 A B A' B' 2 4 β γ ^ 2 := by
  unfold qTf qXf qXYf
  have p0 : 0 < m0 := by linarith
  have p1 : 0 ≤ m1 := le_trans (by positivity) m1l
  have p2 : 0 ≤ m2 := by linarith
  have pγ : 0 ≤ γ := le_trans (by positivity) γl
  obtain ⟨h0, h1⟩ := D4_cancel m0 m1 m2 2 β γ
  refine le_trans ?_ (D4_alg h0 h1 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity))
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have k5 : J ^ 5 ≤ 1 / 10000 * J ^ 3 := jstep hJ hJ1 3
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k7 : J ^ 7 ≤ 1 / 10000 * J ^ 5 := jstep hJ hJ1 5
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have k9 : J ^ 9 ≤ 1 / 10000 * J ^ 7 := jstep hJ hJ1 7
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have k11 : J ^ 11 ≤ 1 / 10000 * J ^ 9 := jstep hJ hJ1 9
  have k12 : J ^ 12 ≤ 1 / 10000 * J ^ 10 := jstep hJ hJ1 10
  have k13 : J ^ 13 ≤ 1 / 10000 * J ^ 11 := jstep hJ hJ1 11
  have k14 : J ^ 14 ≤ 1 / 10000 * J ^ 12 := jstep hJ hJ1 12
  have k16 : J ^ 16 ≤ 1 / 10000 * J ^ 14 := jstep hJ hJ1 14
  have p3 : 0 < J ^ 3 := by positivity
  have p4 : 0 < J ^ 4 := by positivity
  have p7 : 0 < J ^ 7 := by positivity
  -- the main term
  have hd : 1 / 4 - (2501 / 10000 * J) ^ 2 ≤ m0 * m2 - m1 ^ 2 := by
    have a1 := mul_le_mul m0l m2l (by norm_num) p0.le
    have a2 := pow_le_pow_left₀ p1 m1u 2
    linarith
  have hd0 : 0 ≤ 1 / 4 - (2501 / 10000 * J) ^ 2 := by linarith
  have hsq := pow_le_pow_left₀ hd0 hd 2
  have hm5 : 1 ≤ m0 ^ 5 := one_le_pow₀ m0l
  have hM := mul_le_mul (mul_le_mul (mul_le_mul hm5 m1l (by positivity) (by positivity)) hsq (by positivity)
    (by positivity)) γl (by positivity) (by positivity)
  -- the negative part
  have hc0X : m0 ^ 3 * (m0 * m1) ≤ (10001 / 10000) ^ 3 * (10001 / 10000 * (2501 / 10000 * J)) := by gcongr
  have hLX : 2 * (m0 ^ 2 * m1) * (β * (2 * m0 * m2 + 2 * m1 ^ 2) + γ * (2 * m1 * m2)) ≤
      2 * ((10001 / 10000) ^ 2 * (2501 / 10000 * J)) * (1251 / 10000 * J ^ 2 * (2 * (10001 / 10000) * (2501 / 10000) +
        2 * (2501 / 10000 * J) ^ 2) + 313 / 10000 * J ^ 3 * (2 * (2501 / 10000 * J) * (2501 / 10000))) := by gcongr
  have hQX : m1 ^ 2 * m0 * (β ^ 2 * (4 * m0 * m3 + 4 * m1 * m2 + 2 * (4 * m1 * m2)) +
      γ ^ 2 * (4 * (4 * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (4 * m1 * m3 + 4 * m2 ^ 2)) ≤
      (2501 / 10000 * J) ^ 2 * (10001 / 10000) * ((1251 / 10000 * J ^ 2) ^ 2 * (4 * (10001 / 10000) * (1251 / 10000 * J) +
        4 * (2501 / 10000 * J) * (2501 / 10000) + 2 * (4 * (2501 / 10000 * J) * (2501 / 10000))) +
        (313 / 10000 * J ^ 3) ^ 2 * (4 * (4 * (2501 / 10000) * (J / 20) + J / 20 * (1 / 10000) +
          2501 / 10000 * (J / 10) + 1 / 10000 * (J / 10))) +
        2 * (1251 / 10000 * J ^ 2) * (313 / 10000 * J ^ 3) * (4 * (2501 / 10000 * J) * (1251 / 10000 * J) +
          4 * (2501 / 10000) ^ 2)) := by gcongr
  have c0X' : m0 ^ 3 * (m0 * m1) ≤ 2503 / 10000 * J := by linarith
  have LX' : 2 * (m0 ^ 2 * m1) * (β * (2 * m0 * m2 + 2 * m1 ^ 2) + γ * (2 * m1 * m2)) ≤ 314 / 10000 * J ^ 3 := by
    linarith
  have QX' : m1 ^ 2 * m0 * (β ^ 2 * (4 * m0 * m3 + 4 * m1 * m2 + 2 * (4 * m1 * m2)) +
      γ ^ 2 * (4 * (4 * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (4 * m1 * m3 + 4 * m2 ^ 2)) ≤
      2 / 1000 * J ^ 7 := by linarith
  have n1 : 0 ≤ m0 ^ 3 * (m0 * m1) := by positivity
  have n2 : 0 ≤ 2 * (m0 ^ 2 * m1) * (β * (2 * m0 * m2 + 2 * m1 ^ 2) + γ * (2 * m1 * m2)) := by positivity
  have n3 : 0 ≤ m1 ^ 2 * m0 * (β ^ 2 * (4 * m0 * m3 + 4 * m1 * m2 + 2 * (4 * m1 * m2)) +
      γ ^ 2 * (4 * (4 * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (4 * m1 * m3 + 4 * m2 ^ 2)) := by positivity
  have r1 := mul_le_mul c0X' QX' n3 (by positivity)
  have r2 := mul_le_mul LX' LX' n2 (by positivity)
  have r3 := mul_le_mul LX' QX' n3 (by positivity)
  have r4 := mul_le_mul QX' QX' n3 (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
theorem D4_arith3 {J m0 m1 m2 m3 A B A' B' β γ sN : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (hs0 : 0 ≤ sN) (hsu : sN ≤ 17321 / 10000)
    (m0l : 1 ≤ m0) (m0u : m0 ≤ 10001 / 10000) (m1l : J / 3 ≤ m1) (m1u : m1 ≤ 3334 / 10000 * J)
    (m2l : 1 / 3 ≤ m2) (m2u : m2 ≤ 3334 / 10000) (m3l : 0 ≤ m3) (m3u : m3 ≤ 2001 / 10000 * J)
    (Al : 0 ≤ A) (Au : A ≤ 3334 / 10000) (Bl : 0 ≤ B) (Bu : B ≤ 1 / 10000) (A'l : 0 ≤ A') (A'u : A' ≤ J / 14)
    (B'l : 0 ≤ B') (B'u : B' ≤ J / 7) (βl : 0 ≤ β) (βu : β ≤ 1925 / 10000 * J ^ 2)
    (γ0 : 0 ≤ γ) (hγs : J ^ 3 / 9 * (9998 / 10000) ≤ sN * γ) (γu : γ ≤ 6417 / 100000 * J ^ 3) :
    822 / 100000 * J ^ 4 ≤ qTf m0 m1 m2 A B sN 3 β γ * qXYf m0 m1 m2 m3 A' B' sN 3 β γ -
      qXf m0 m1 m2 m3 A B A' B' sN 3 β γ ^ 2 := by
  unfold qTf qXf qXYf
  have p0 : 0 < m0 := by linarith
  have p1 : 0 ≤ m1 := le_trans (by positivity) m1l
  have p2 : 0 ≤ m2 := by linarith
  have pγ : 0 ≤ γ := γ0
  obtain ⟨h0, h1⟩ := D4_cancel m0 m1 m2 sN β γ
  refine le_trans ?_ (D4_alg h0 h1 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity))
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have k5 : J ^ 5 ≤ 1 / 10000 * J ^ 3 := jstep hJ hJ1 3
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k7 : J ^ 7 ≤ 1 / 10000 * J ^ 5 := jstep hJ hJ1 5
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have k9 : J ^ 9 ≤ 1 / 10000 * J ^ 7 := jstep hJ hJ1 7
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have k11 : J ^ 11 ≤ 1 / 10000 * J ^ 9 := jstep hJ hJ1 9
  have k12 : J ^ 12 ≤ 1 / 10000 * J ^ 10 := jstep hJ hJ1 10
  have k13 : J ^ 13 ≤ 1 / 10000 * J ^ 11 := jstep hJ hJ1 11
  have k14 : J ^ 14 ≤ 1 / 10000 * J ^ 12 := jstep hJ hJ1 12
  have k16 : J ^ 16 ≤ 1 / 10000 * J ^ 14 := jstep hJ hJ1 14
  have p3 : 0 < J ^ 3 := by positivity
  have p4 : 0 < J ^ 4 := by positivity
  have p7 : 0 < J ^ 7 := by positivity
  -- the main term
  have hd : 1 / 3 - (3334 / 10000 * J) ^ 2 ≤ m0 * m2 - m1 ^ 2 := by
    have a1 := mul_le_mul m0l m2l (by norm_num) p0.le
    have a2 := pow_le_pow_left₀ p1 m1u 2
    linarith
  have hd0 : 0 ≤ 1 / 3 - (3334 / 10000 * J) ^ 2 := by linarith
  have hsq := pow_le_pow_left₀ hd0 hd 2
  have hm5 : 1 ≤ m0 ^ 5 := one_le_pow₀ m0l
  have hM := mul_le_mul (mul_le_mul (mul_le_mul hm5 m1l (by positivity) (by positivity)) hsq (by positivity)
    (by positivity)) hγs (by positivity) (by positivity)
  -- the negative part
  have hc0X : m0 ^ 3 * (m0 * m1) ≤ (10001 / 10000) ^ 3 * (10001 / 10000 * (3334 / 10000 * J)) := by gcongr
  have hLX : 2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m2 + sN * m1 ^ 2) + γ * (sN * m1 * m2)) ≤
      2 * ((10001 / 10000) ^ 2 * (3334 / 10000 * J)) * (1925 / 10000 * J ^ 2 * (17321 / 10000 * (10001 / 10000) *
        (3334 / 10000) + 17321 / 10000 * (3334 / 10000 * J) ^ 2) +
        6417 / 100000 * J ^ 3 * (17321 / 10000 * (3334 / 10000 * J) * (3334 / 10000))) := by gcongr
  have hQX : m1 ^ 2 * m0 * (β ^ 2 * (3 * m0 * m3 + 3 * m1 * m2 + 2 * (3 * m1 * m2)) +
      γ ^ 2 * (3 * (3 * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (3 * m1 * m3 + 3 * m2 ^ 2)) ≤
      (3334 / 10000 * J) ^ 2 * (10001 / 10000) * ((1925 / 10000 * J ^ 2) ^ 2 * (3 * (10001 / 10000) * (2001 / 10000 * J) +
        3 * (3334 / 10000 * J) * (3334 / 10000) + 2 * (3 * (3334 / 10000 * J) * (3334 / 10000))) +
        (6417 / 100000 * J ^ 3) ^ 2 * (3 * (3 * (3334 / 10000) * (J / 14) + J / 14 * (1 / 10000) +
          3334 / 10000 * (J / 7) + 1 / 10000 * (J / 7))) +
        2 * (1925 / 10000 * J ^ 2) * (6417 / 100000 * J ^ 3) * (3 * (3334 / 10000 * J) * (2001 / 10000 * J) +
          3 * (3334 / 10000) ^ 2)) := by gcongr
  have c0X' : m0 ^ 3 * (m0 * m1) ≤ 3336 / 10000 * J := by linarith
  have LX' : 2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m2 + sN * m1 ^ 2) + γ * (sN * m1 * m2)) ≤ 742 / 10000 * J ^ 3 := by
    linarith
  have QX' : m1 ^ 2 * m0 * (β ^ 2 * (3 * m0 * m3 + 3 * m1 * m2 + 2 * (3 * m1 * m2)) +
      γ ^ 2 * (3 * (3 * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (3 * m1 * m3 + 3 * m2 ^ 2)) ≤
      8 / 1000 * J ^ 7 := by linarith
  have n1 : 0 ≤ m0 ^ 3 * (m0 * m1) := by positivity
  have n2 : 0 ≤ 2 * (m0 ^ 2 * m1) * (β * (sN * m0 * m2 + sN * m1 ^ 2) + γ * (sN * m1 * m2)) := by positivity
  have n3 : 0 ≤ m1 ^ 2 * m0 * (β ^ 2 * (3 * m0 * m3 + 3 * m1 * m2 + 2 * (3 * m1 * m2)) +
      γ ^ 2 * (3 * (3 * A * A' + A' * B + A * B' + B * B')) + 2 * β * γ * (3 * m1 * m3 + 3 * m2 ^ 2)) := by positivity
  have r1 := mul_le_mul c0X' QX' n3 (by positivity)
  have r2 := mul_le_mul LX' LX' n2 (by positivity)
  have r3 := mul_le_mul LX' QX' n3 (by positivity)
  have r4 := mul_le_mul QX' QX' n3 (by positivity)
  linarith

end G2S1W
