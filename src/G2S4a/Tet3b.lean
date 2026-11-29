/-
G2S4a.Tet3b (Phase 3 stage D, §3, D6): T7. tet 3 = (-1)^(Σj) wt3 · conj Yint(2j) (Tet3a), Yint = Ycomb
on triads (Tet4c). At doubled labels with J2 the largest vertex sum the stage C chain gives C_v(d e c) Ycomb = (-1)^n P R
with P ≥ 0 and n even, so Ycomb = κ R with κ ≥ 0, and Ycomb_racah (Ycomb² = keRat² R²) forces κ = keRat. With
iotaMid = (-1)^g S (Mid3), three0Sq = Δ (g!/(P!Q!R!))² and the per-vertex and per-edge factorial identities this is T7
there; the Klein group (tet_flip12/13 at N = 3, sixjInt_flip12/13) moves the largest vertex sum to vertex 2; off the
triads or with an odd vertex sum both sides are 0.
-/
import G2S4a.Mid3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Ycomb at doubled labels -/

/-- the k-factor product over the edge product -/
def keRat (a b c d e f : ℕ) : ℚ :=
  (((kk1 a b c).factorial * (kk2 a b c).factorial * (kk3 a b c).factorial *
      (kk1 a e f).factorial * (kk2 a e f).factorial * (kk3 a e f).factorial * (kk1 d b f).factorial *
      (kk2 d b f).factorial * (kk3 d b f).factorial * (kk1 d e c).factorial * (kk2 d e c).factorial *
      (kk3 d e c).factorial : ℕ) : ℚ) / (((a + 1).factorial * (b + 1).factorial * (c + 1).factorial * (d + 1).factorial *
      (e + 1).factorial * (f + 1).factorial : ℕ) : ℚ)

theorem keRat_nonneg (a b c d e f : ℕ) : 0 ≤ keRat a b c d e f := by
  unfold keRat
  positivity

/-- the chain with all signs collected (J2 the largest vertex sum) -/
theorem Ycomb_signed_maxJ2 (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c)
    (hJ0 : jj a b c ≤ jj d b f) (hJ1 : jj a e f ≤ jj d b f) (hJ3 : jj d e c ≤ jj d b f) :
    Cvert d e c * Ycomb a b c d e f =
      (-1) ^ (d + kk1 d e c + kk1 a e f + kk2 d b f + d + (c + kk1 a e f) + jj d b f + kk2 d e c) *
      ((d.factorial : ℚ) / ((d + 1).factorial : ℚ) * ((e.factorial : ℚ) / ((e + 1).factorial : ℚ)) / ((c : ℚ) + 1) *
        ((((kk1 d b f).factorial * (kk2 a e f).factorial * (kk3 d b f).factorial * (kk3 d b f + f + 1).factorial : ℕ) : ℚ) /
          (((a + 1).factorial * (b + 1).factorial * (f + 1).factorial : ℕ) : ℚ)) *
        ((((kk1 a b c).factorial * (kk2 a b c).factorial * (kk3 a b c).factorial * (kk1 a e f).factorial *
          (kk3 a e f).factorial * (kk2 d b f).factorial : ℕ) : ℚ) /
            (((jj d e c + 1).factorial * (jj d b f + 1).factorial : ℕ) : ℚ))) *
      G2Num.SixJ.racahSum a b c d e f := by
  have hA := Ycomb_eq_TSum a b c d e f h0 h1 h2 h3
  rw [TSum_eq_KSum a b c d e f h0 h1 h2 h3, KSum_eq_racah a b c d e f h0 h1 h2 h3 hJ0 hJ1 hJ3] at hA
  have hs : ((-1 : ℚ) ^ kk2 d e c) * (-1) ^ kk2 d e c = 1 := by
    rw [← mul_pow]
    norm_num
  have h' : Cvert d e c * Ycomb a b c d e f =
      (-1) ^ kk2 d e c * (Cvert d e c * (-1) ^ kk2 d e c * Ycomb a b c d e f) := by
    linear_combination (-(Cvert d e c * Ycomb a b c d e f)) * hs
  rw [h', hA]
  unfold edgeW
  simp only [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, pow_zero, one_mul, mul_one, pow_add]
  push_cast
  ring

/-- ★ Ycomb at doubled labels, J2 the largest vertex sum -/
theorem Ycomb_double_maxJ2 (j1 j2 j3 j4 j5 j6 : ℕ)
    (h0 : G2Num.SixJ.triad (2 * j1) (2 * j2) (2 * j3)) (h1 : G2Num.SixJ.triad (2 * j1) (2 * j5) (2 * j6))
    (h2 : G2Num.SixJ.triad (2 * j4) (2 * j2) (2 * j6)) (h3 : G2Num.SixJ.triad (2 * j4) (2 * j5) (2 * j3))
    (hJ0 : jj (2 * j1) (2 * j2) (2 * j3) ≤ jj (2 * j4) (2 * j2) (2 * j6))
    (hJ1 : jj (2 * j1) (2 * j5) (2 * j6) ≤ jj (2 * j4) (2 * j2) (2 * j6))
    (hJ3 : jj (2 * j4) (2 * j5) (2 * j3) ≤ jj (2 * j4) (2 * j2) (2 * j6)) :
    Ycomb (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) =
      keRat (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) *
        G2Num.SixJ.racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) := by
  have hS := Ycomb_signed_maxJ2 _ _ _ _ _ _ h0 h1 h2 h3 hJ0 hJ1 hJ3
  have hpar : (2 * j4 + kk1 (2 * j4) (2 * j5) (2 * j3) + kk1 (2 * j1) (2 * j5) (2 * j6) + kk2 (2 * j4) (2 * j2) (2 * j6) +
      2 * j4 + (2 * j3 + kk1 (2 * j1) (2 * j5) (2 * j6)) + jj (2 * j4) (2 * j2) (2 * j6) + kk2 (2 * j4) (2 * j5) (2 * j3))
      % 2 = 0 := by
    obtain ⟨_, a1, a2, a3⟩ := h0
    obtain ⟨_, b1, b2, b3⟩ := h1
    obtain ⟨_, c1, c2, c3⟩ := h2
    obtain ⟨_, d1, d2, d3⟩ := h3
    unfold kk1 kk2 jj
    omega
  rw [neg_one_pow_eq_pow_mod_two, hpar, pow_zero, one_mul] at hS
  set Y := Ycomb (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) with hY
  set R := G2Num.SixJ.racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) with hR
  set Cv := Cvert (2 * j4) (2 * j5) (2 * j3) with hCv
  have hCv0 : 0 < Cv := by
    rw [hCv]
    unfold Cvert
    rw [if_pos h3]
    positivity
  obtain ⟨P, hP, hPdef⟩ : ∃ P : ℚ, 0 ≤ P ∧ Cv * Y = P * R := ⟨_, by positivity, hS⟩
  have hYk : Y = P / Cv * R := by
    field_simp
    linear_combination hPdef
  have hsq := Ycomb_racah _ _ _ _ _ _ h0 h1 h2 h3
  have hk : (keRat (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6)) ^ 2 * R ^ 2 = Y ^ 2 := by
    rw [hsq]
    rfl
  by_cases hR0 : R = 0
  · rw [hYk, hR0, mul_zero, mul_zero]
  · have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
    have hkk : (keRat (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6)) ^ 2 = (P / Cv) ^ 2 := by
      apply mul_right_cancel₀ hR2
      rw [hk, hYk]
      ring
    have hk0 : 0 ≤ P / Cv := div_nonneg hP hCv0.le
    have := (pow_left_inj₀ (keRat_nonneg _ _ _ _ _ _) hk0 (by norm_num : (2 : ℕ) ≠ 0)).mp hkk
    rw [hYk, this]

/-! ### Per-vertex and per-edge factorial identities -/

/-- |iotaMid| in closed form -/
def sAbs (x y z : ℕ) : ℚ :=
  (((2 * ((x + y + z) / 2 - x)).factorial * (2 * ((x + y + z) / 2 - y)).factorial *
    (2 * ((x + y + z) / 2 - z)).factorial * ((x + y + z) / 2).factorial : ℕ) : ℚ) /
  ((((x + y + z) / 2 - x).factorial * ((x + y + z) / 2 - y).factorial * ((x + y + z) / 2 - z).factorial *
    x.factorial * y.factorial * z.factorial : ℕ) : ℚ)

/-- √(three0Sq · Δ) in closed form -/
def tV (x y z : ℕ) : ℚ :=
  G2Num.SixJ.delta2 (2 * x) (2 * y) (2 * z) * (((x + y + z) / 2).factorial : ℚ) /
    ((((x + y + z) / 2 - x).factorial * ((x + y + z) / 2 - y).factorial * ((x + y + z) / 2 - z).factorial : ℕ) : ℚ)

theorem tV_nonneg (x y z : ℕ) : 0 ≤ tV x y z := by
  unfold tV
  have := G2Num.SixJ.delta2_nonneg (2 * x) (2 * y) (2 * z)
  positivity

theorem iotaMid_sAbs (x y z : ℕ) (t : x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y) (ev : (x + y + z) % 2 = 0) :
    (iotaMid x y z : ℚ) = (-1) ^ ((x + y + z) / 2) * sAbs x y z := by
  obtain ⟨g, hg⟩ : ∃ g, x + y + z = 2 * g := ⟨(x + y + z) / 2, by omega⟩
  rw [iotaMid_even x y z g hg (by omega) (by omega) (by omega)]
  have e : (x + y + z) / 2 = g := by omega
  unfold sAbs
  rw [e]
  ring

theorem vtx_main (x y z : ℕ) (t : x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y) (ev : (x + y + z) % 2 = 0) :
    Cvert (2 * x) (2 * y) (2 * z) * sAbs x y z *
      (((kk1 (2 * x) (2 * y) (2 * z)).factorial * (kk2 (2 * x) (2 * y) (2 * z)).factorial *
        (kk3 (2 * x) (2 * y) (2 * z)).factorial : ℕ) : ℚ) =
      (((2 * x).factorial : ℚ) / (x.factorial : ℚ)) * (((2 * y).factorial : ℚ) / (y.factorial : ℚ)) *
        (((2 * z).factorial : ℚ) / (z.factorial : ℚ)) * tV x y z := by
  obtain ⟨g, hg⟩ : ∃ g, x + y + z = 2 * g := ⟨(x + y + z) / 2, by omega⟩
  have htri : G2Num.SixJ.triad (2 * x) (2 * y) (2 * z) := ⟨by omega, by omega, by omega, by omega⟩
  unfold Cvert sAbs tV G2Num.SixJ.delta2 kk1 kk2 kk3
  rw [if_pos htri]
  simp only [show (x + y + z) / 2 = g by omega, show (2 * y + 2 * z - 2 * x) / 2 = 2 * (g - x) by omega,
    show (2 * x + 2 * z - 2 * y) / 2 = 2 * (g - y) by omega, show (2 * x + 2 * y - 2 * z) / 2 = 2 * (g - z) by omega,
    show (2 * x + 2 * y + 2 * z) / 2 = 2 * g by omega]
  have f : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by exact_mod_cast (Nat.factorial_pos n).ne'
  have := f (2 * (g - x)); have := f (2 * (g - y)); have := f (2 * (g - z)); have := f (2 * g + 1)
  have := f (g - x); have := f (g - y); have := f (g - z); have := f x; have := f y; have := f z
  push_cast
  field_simp

theorem vtx_sqrt (x y z : ℕ) (t : x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y) (ev : (x + y + z) % 2 = 0) :
    Real.sqrt (G2Num.SixJ.three0Sq x y z : ℝ) * Real.sqrt (G2Num.SixJ.delta2 (2 * x) (2 * y) (2 * z) : ℝ) =
      (tV x y z : ℝ) := by
  obtain ⟨g, hg⟩ : ∃ g, x + y + z = 2 * g := ⟨(x + y + z) / 2, by omega⟩
  have key : G2Num.SixJ.three0Sq x y z * G2Num.SixJ.delta2 (2 * x) (2 * y) (2 * z) = tV x y z ^ 2 := by
    unfold G2Num.SixJ.three0Sq tV G2Num.SixJ.delta2
    rw [if_pos ⟨ev, t.1, t.2.1, t.2.2⟩]
    simp only [show (x + y + z) / 2 = g by omega, show x + y + z - 2 * x = 2 * (g - x) by omega,
      show x + y + z - 2 * y = 2 * (g - y) by omega, show x + y + z - 2 * z = 2 * (g - z) by omega,
      show x + y + z + 1 = 2 * g + 1 by omega, show (2 * y + 2 * z - 2 * x) / 2 = 2 * (g - x) by omega,
      show (2 * x + 2 * z - 2 * y) / 2 = 2 * (g - y) by omega, show (2 * x + 2 * y - 2 * z) / 2 = 2 * (g - z) by omega,
      show (2 * x + 2 * y + 2 * z) / 2 = 2 * g by omega]
    have f : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by exact_mod_cast (Nat.factorial_pos n).ne'
    have := f (2 * g + 1); have := f (g - x); have := f (g - y); have := f (g - z)
    push_cast
    field_simp
  have h3 : (0 : ℝ) ≤ (G2Num.SixJ.three0Sq x y z : ℝ) := three0Sq_nonneg_real x y z
  rw [← Real.sqrt_mul h3, ← Rat.cast_mul, key, Rat.cast_pow, Real.sqrt_sq (by exact_mod_cast tV_nonneg x y z)]

theorem edge_one (j : ℕ) :
    (2 * (j : ℚ) + 1) = (((2 * j).choose j : ℕ) : ℚ) * ((2 * j + 1).factorial : ℚ) /
      (((2 * j).factorial : ℚ) / (j.factorial : ℚ)) ^ 2 := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  rw [show 2 * j - j = j by omega] at hc
  have f1 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have f2 : ((2 * j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hC : (((2 * j).choose j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show j ≤ 2 * j by omega)).ne'
  rw [Nat.factorial_succ, ← hc]
  push_cast
  field_simp

/-- the final algebra of T7 -/
theorem t7_alg (n1 n2 n3 n4 n5 n6 c1 c2 c3 c4 c5 c6 E1 E2 E3 E4 E5 E6 f1 f2 f3 f4 f5 f6
    V0 V1 V2 V3 k0 k1 k2 k3 T0 T1 T2 T3 : ℚ)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0) (hc5 : c5 ≠ 0) (hc6 : c6 ≠ 0)
    (hE1 : E1 ≠ 0) (hE2 : E2 ≠ 0) (hE3 : E3 ≠ 0) (hE4 : E4 ≠ 0) (hE5 : E5 ≠ 0) (hE6 : E6 ≠ 0)
    (hf1 : f1 ≠ 0) (hf2 : f2 ≠ 0) (hf3 : f3 ≠ 0) (hf4 : f4 ≠ 0) (hf5 : f5 ≠ 0) (hf6 : f6 ≠ 0)
    (hk0 : k0 ≠ 0) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (hk3 : k3 ≠ 0)
    (he1 : n1 = c1 * E1 / f1 ^ 2) (he2 : n2 = c2 * E2 / f2 ^ 2) (he3 : n3 = c3 * E3 / f3 ^ 2)
    (he4 : n4 = c4 * E4 / f4 ^ 2) (he5 : n5 = c5 * E5 / f5 ^ 2) (he6 : n6 = c6 * E6 / f6 ^ 2)
    (hv0 : V0 = f1 * f2 * f3 * T0 / k0) (hv1 : V1 = f1 * f5 * f6 * T1 / k1)
    (hv2 : V2 = f4 * f2 * f6 * T2 / k2) (hv3 : V3 = f4 * f5 * f3 * T3 / k3) :
    n1 * n2 * n3 * n4 * n5 * n6 / (c1 * c2 * c3 * c4 * c5 * c6) * (V0 * V1 * V2 * V3) *
      (k0 * k1 * k2 * k3 / (E1 * E2 * E3 * E4 * E5 * E6)) = T0 * T1 * T2 * T3 := by
  subst he1 he2 he3 he4 he5 he6 hv0 hv1 hv2 hv3
  field_simp

/-! ### T7 -/

/-- the right side of T7 -/
def rhs7 (j1 j2 j3 j4 j5 j6 : ℕ) : ℝ :=
  (-1) ^ (j1 + j2 + j3 + j4 + j5 + j6) * ((2 * (j1 : ℝ) + 1) * (2 * (j2 : ℝ) + 1) * (2 * (j3 : ℝ) + 1) *
    (2 * (j4 : ℝ) + 1) * (2 * (j5 : ℝ) + 1) * (2 * (j6 : ℝ) + 1)) *
    three0R j1 j2 j3 * three0R j1 j5 j6 * three0R j4 j2 j6 * three0R j4 j5 j3 * G2Num.SixJ.sixjInt j1 j2 j3 j4 j5 j6

/-- a vertex with integer spins that carries a nonzero 3j(000) -/
def vgood (x y z : ℕ) : Prop := (x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y) ∧ (x + y + z) % 2 = 0

theorem tet3_real (j1 j2 j3 j4 j5 j6 : ℕ)
    (h0 : G2Num.SixJ.triad (2 * j1) (2 * j2) (2 * j3)) (h1 : G2Num.SixJ.triad (2 * j1) (2 * j5) (2 * j6))
    (h2 : G2Num.SixJ.triad (2 * j4) (2 * j2) (2 * j6)) (h3 : G2Num.SixJ.triad (2 * j4) (2 * j5) (2 * j3)) :
    tet 3 j1 j2 j3 j4 j5 j6 = (-1) ^ (j1 + j2 + j3 + j4 + j5 + j6) * (wt3 j1 j2 j3 j4 j5 j6 : ℝ) *
      (Ycomb (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℝ) := by
  have hT := tet3_eq_Yint j1 j2 j3 j4 j5 j6
  rw [Yint_eq_Ycomb _ _ _ _ _ _ h0 h1 h2 h3, map_ratCast] at hT
  exact_mod_cast hT

theorem tet3_eq_maxJ2 (j1 j2 j3 j4 j5 j6 : ℕ) (g0 : vgood j1 j2 j3) (g1 : vgood j1 j5 j6) (g2 : vgood j4 j2 j6)
    (g3 : vgood j4 j5 j3) (m0 : j1 + j2 + j3 ≤ j4 + j2 + j6) (m1 : j1 + j5 + j6 ≤ j4 + j2 + j6)
    (m3 : j4 + j5 + j3 ≤ j4 + j2 + j6) :
    tet 3 j1 j2 j3 j4 j5 j6 = rhs7 j1 j2 j3 j4 j5 j6 := by
  obtain ⟨t0, e0⟩ := g0
  obtain ⟨t1, e1⟩ := g1
  obtain ⟨t2, e2⟩ := g2
  obtain ⟨t3, e3⟩ := g3
  have h0 : G2Num.SixJ.triad (2 * j1) (2 * j2) (2 * j3) := ⟨by omega, by omega, by omega, by omega⟩
  have h1 : G2Num.SixJ.triad (2 * j1) (2 * j5) (2 * j6) := ⟨by omega, by omega, by omega, by omega⟩
  have h2 : G2Num.SixJ.triad (2 * j4) (2 * j2) (2 * j6) := ⟨by omega, by omega, by omega, by omega⟩
  have h3 : G2Num.SixJ.triad (2 * j4) (2 * j5) (2 * j3) := ⟨by omega, by omega, by omega, by omega⟩
  have hJ0 : jj (2 * j1) (2 * j2) (2 * j3) ≤ jj (2 * j4) (2 * j2) (2 * j6) := by unfold jj; omega
  have hJ1 : jj (2 * j1) (2 * j5) (2 * j6) ≤ jj (2 * j4) (2 * j2) (2 * j6) := by unfold jj; omega
  have hJ3 : jj (2 * j4) (2 * j5) (2 * j3) ≤ jj (2 * j4) (2 * j2) (2 * j6) := by unfold jj; omega
  rw [tet3_real j1 j2 j3 j4 j5 j6 h0 h1 h2 h3, Ycomb_double_maxJ2 j1 j2 j3 j4 j5 j6 h0 h1 h2 h3 hJ0 hJ1 hJ3]
  have f : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by exact_mod_cast (Nat.factorial_pos n).ne'
  have cn : ∀ j : ℕ, (((2 * j).choose j : ℕ) : ℚ) ≠ 0 := fun j => by
    exact_mod_cast (Nat.choose_pos (show j ≤ 2 * j by omega)).ne'
  have fe : ∀ j : ℕ, ((2 * j).factorial : ℚ) / (j.factorial : ℚ) ≠ 0 := fun j => div_ne_zero (f _) (f _)
  have kp : ∀ x y z : ℕ, (((kk1 (2 * x) (2 * y) (2 * z)).factorial * (kk2 (2 * x) (2 * y) (2 * z)).factorial *
      (kk3 (2 * x) (2 * y) (2 * z)).factorial : ℕ) : ℚ) ≠ 0 := fun x y z => by positivity
  have ht7 := t7_alg (2 * (j1 : ℚ) + 1) (2 * (j2 : ℚ) + 1) (2 * (j3 : ℚ) + 1) (2 * (j4 : ℚ) + 1) (2 * (j5 : ℚ) + 1)
    (2 * (j6 : ℚ) + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Cvert (2 * j1) (2 * j2) (2 * j3) * sAbs j1 j2 j3) (Cvert (2 * j1) (2 * j5) (2 * j6) * sAbs j1 j5 j6)
    (Cvert (2 * j4) (2 * j2) (2 * j6) * sAbs j4 j2 j6) (Cvert (2 * j4) (2 * j5) (2 * j3) * sAbs j4 j5 j3)
    _ _ _ _ (tV j1 j2 j3) (tV j1 j5 j6) (tV j4 j2 j6) (tV j4 j5 j3)
    (cn j1) (cn j2) (cn j3) (cn j4) (cn j5) (cn j6) (f _) (f _) (f _) (f _) (f _) (f _)
    (fe j1) (fe j2) (fe j3) (fe j4) (fe j5) (fe j6) (kp j1 j2 j3) (kp j1 j5 j6) (kp j4 j2 j6) (kp j4 j5 j3)
    (edge_one j1) (edge_one j2) (edge_one j3) (edge_one j4) (edge_one j5) (edge_one j6)
    (eq_div_of_mul_eq (kp j1 j2 j3) (vtx_main j1 j2 j3 t0 e0))
    (eq_div_of_mul_eq (kp j1 j5 j6) (vtx_main j1 j5 j6 t1 e1))
    (eq_div_of_mul_eq (kp j4 j2 j6) (vtx_main j4 j2 j6 t2 e2))
    (eq_div_of_mul_eq (kp j4 j5 j3) (vtx_main j4 j5 j3 t3 e3))
  have ht7R := congrArg (fun q : ℚ => (q : ℝ)) ht7
  push_cast at ht7R
  have dn : ∀ a b c : ℕ, (0 : ℝ) ≤ (G2Num.SixJ.delta2 a b c : ℝ) := fun a b c => by
    exact_mod_cast G2Num.SixJ.delta2_nonneg a b c
  have hsq : Real.sqrt (G2Num.SixJ.three0Sq j1 j2 j3 : ℝ) * Real.sqrt (G2Num.SixJ.three0Sq j1 j5 j6 : ℝ) *
      Real.sqrt (G2Num.SixJ.three0Sq j4 j2 j6 : ℝ) * Real.sqrt (G2Num.SixJ.three0Sq j4 j5 j3 : ℝ) *
      Real.sqrt ((G2Num.SixJ.delta2 (2 * j1) (2 * j2) (2 * j3) : ℝ) * (G2Num.SixJ.delta2 (2 * j1) (2 * j5) (2 * j6) : ℝ) *
        (G2Num.SixJ.delta2 (2 * j4) (2 * j2) (2 * j6) : ℝ) * (G2Num.SixJ.delta2 (2 * j4) (2 * j5) (2 * j3) : ℝ)) =
      (tV j1 j2 j3 : ℝ) * (tV j1 j5 j6 : ℝ) * (tV j4 j2 j6 : ℝ) * (tV j4 j5 j3 : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (dn _ _ _) (dn _ _ _)) (dn _ _ _)),
      Real.sqrt_mul (mul_nonneg (dn _ _ _) (dn _ _ _)), Real.sqrt_mul (dn _ _ _),
      ← vtx_sqrt j1 j2 j3 t0 e0, ← vtx_sqrt j1 j5 j6 t1 e1, ← vtx_sqrt j4 j2 j6 t2 e2, ← vtx_sqrt j4 j5 j3 t3 e3]
    ring
  unfold rhs7 three0R G2Num.SixJ.sixjInt wt3 keRat
  rw [if_pos ⟨h0, h1, h2, h3⟩, iotaMid_sAbs j1 j2 j3 t0 e0, iotaMid_sAbs j1 j5 j6 t1 e1,
    iotaMid_sAbs j4 j2 j6 t2 e2, iotaMid_sAbs j4 j5 j3 t3 e3]
  push_cast
  linear_combination ((-1 : ℝ) ^ (j1 + j2 + j3 + j4 + j5 + j6) * ((-1) ^ ((j1 + j2 + j3) / 2) *
      (-1) ^ ((j1 + j5 + j6) / 2) * (-1) ^ ((j4 + j2 + j6) / 2) * (-1) ^ ((j4 + j5 + j3) / 2)) *
      (G2Num.SixJ.racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℝ) *
      ((2 * (j1 : ℝ) + 1) * (2 * (j2 : ℝ) + 1) * (2 * (j3 : ℝ) + 1) * (2 * (j4 : ℝ) + 1) * (2 * (j5 : ℝ) + 1) *
        (2 * (j6 : ℝ) + 1))) * (ht7R - hsq)

/-! ### Zero cases and the Klein group -/

theorem vtx_bad (x y z : ℕ) (h : ¬ vgood x y z) :
    Cvert (2 * x) (2 * y) (2 * z) * (iotaMid x y z : ℚ) = 0 ∧ G2Num.SixJ.three0Sq x y z = 0 := by
  constructor
  · by_cases ht : x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y
    · have hne : ¬ (x + y + z) % 2 = 0 := fun he => h ⟨ht, he⟩
      rw [iotaMid_odd x y z (by omega)]
      simp
    · have hn : ¬ G2Num.SixJ.triad (2 * x) (2 * y) (2 * z) := fun ⟨_, a, b, c⟩ => ht ⟨by omega, by omega, by omega⟩
      rw [Cvert_eq_zero hn, zero_mul]
  · unfold G2Num.SixJ.three0Sq
    rw [if_neg]
    rintro ⟨e, a, b, c⟩
    exact h ⟨⟨a, b, c⟩, e⟩

theorem three0R_bad (x y z : ℕ) (h : ¬ vgood x y z) : three0R x y z = 0 := by
  unfold three0R
  rw [(vtx_bad x y z h).2]
  simp

theorem tet3_zero (j1 j2 j3 j4 j5 j6 : ℕ)
    (h : ¬ (vgood j1 j2 j3 ∧ vgood j1 j5 j6 ∧ vgood j4 j2 j6 ∧ vgood j4 j5 j3)) : tet 3 j1 j2 j3 j4 j5 j6 = 0 := by
  have hw : wt3 j1 j2 j3 j4 j5 j6 = 0 := by
    unfold wt3
    by_cases a : vgood j1 j2 j3
    · by_cases b : vgood j1 j5 j6
      · by_cases c : vgood j4 j2 j6
        · have d : ¬ vgood j4 j5 j3 := fun d => h ⟨a, b, c, d⟩
          rw [(vtx_bad _ _ _ d).1]
          ring
        · rw [(vtx_bad _ _ _ c).1]
          ring
      · rw [(vtx_bad _ _ _ b).1]
        ring
    · rw [(vtx_bad _ _ _ a).1]
      ring
  have hT := tet3_eq_Yint j1 j2 j3 j4 j5 j6
  rw [hw] at hT
  simpa using hT

theorem rhs7_zero (j1 j2 j3 j4 j5 j6 : ℕ)
    (h : ¬ (vgood j1 j2 j3 ∧ vgood j1 j5 j6 ∧ vgood j4 j2 j6 ∧ vgood j4 j5 j3)) : rhs7 j1 j2 j3 j4 j5 j6 = 0 := by
  unfold rhs7
  by_cases a : vgood j1 j2 j3
  · by_cases b : vgood j1 j5 j6
    · by_cases c : vgood j4 j2 j6
      · have d : ¬ vgood j4 j5 j3 := fun d => h ⟨a, b, c, d⟩
        rw [three0R_bad _ _ _ d]
        ring
      · rw [three0R_bad _ _ _ c]
        ring
    · rw [three0R_bad _ _ _ b]
      ring
  · rw [three0R_bad _ _ _ a]
    ring

theorem rhs7_flip12 (j1 j2 j3 j4 j5 j6 : ℕ) : rhs7 j4 j5 j3 j1 j2 j6 = rhs7 j1 j2 j3 j4 j5 j6 := by
  unfold rhs7
  rw [G2Num.SixJ.sixjInt_flip12, show j4 + j5 + j3 + j1 + j2 + j6 = j1 + j2 + j3 + j4 + j5 + j6 by ring]
  ring

theorem rhs7_flip13 (j1 j2 j3 j4 j5 j6 : ℕ) : rhs7 j4 j2 j6 j1 j5 j3 = rhs7 j1 j2 j3 j4 j5 j6 := by
  unfold rhs7
  rw [G2Num.SixJ.sixjInt_flip13, show j4 + j2 + j6 + j1 + j5 + j3 = j1 + j2 + j3 + j4 + j5 + j6 by ring]
  ring

/-- ★ T7 -/
theorem tet3_eq (j1 j2 j3 j4 j5 j6 : ℕ) : tet 3 j1 j2 j3 j4 j5 j6 =
    (-1) ^ (j1 + j2 + j3 + j4 + j5 + j6) * ((2 * (j1 : ℝ) + 1) * (2 * (j2 : ℝ) + 1) * (2 * (j3 : ℝ) + 1) *
      (2 * (j4 : ℝ) + 1) * (2 * (j5 : ℝ) + 1) * (2 * (j6 : ℝ) + 1)) *
      three0R j1 j2 j3 * three0R j1 j5 j6 * three0R j4 j2 j6 * three0R j4 j5 j3 * G2Num.SixJ.sixjInt j1 j2 j3 j4 j5 j6 := by
  show tet 3 j1 j2 j3 j4 j5 j6 = rhs7 j1 j2 j3 j4 j5 j6
  by_cases hg : vgood j1 j2 j3 ∧ vgood j1 j5 j6 ∧ vgood j4 j2 j6 ∧ vgood j4 j5 j3
  · obtain ⟨g0, g1, g2, g3⟩ := hg
    rcases max4_cases (j1 + j2 + j3) (j1 + j5 + j6) (j4 + j2 + j6) (j4 + j5 + j3) with hm | hm | hm | hm
    · exact tet3_eq_maxJ2 j1 j2 j3 j4 j5 j6 g0 g1 g2 g3 hm.1 hm.2.1 hm.2.2
    · rw [← tet_flip12 3, ← rhs7_flip12]
      exact tet3_eq_maxJ2 j4 j5 j3 j1 j2 j6 g3 g2 g1 g0 hm.1 hm.2.1 hm.2.2
    · rw [← tet_flip13 3, ← rhs7_flip13]
      exact tet3_eq_maxJ2 j4 j2 j6 j1 j5 j3 g2 g3 g0 g1 hm.1 hm.2.1 hm.2.2
    · rw [← tet_flip12 3, ← tet_flip13 3, ← rhs7_flip12, ← rhs7_flip13]
      exact tet3_eq_maxJ2 j1 j5 j6 j4 j2 j3 g1 g0 g3 g2 hm.1 hm.2.1 hm.2.2
  · rw [tet3_zero j1 j2 j3 j4 j5 j6 hg, rhs7_zero j1 j2 j3 j4 j5 j6 hg]

end G2S4a
