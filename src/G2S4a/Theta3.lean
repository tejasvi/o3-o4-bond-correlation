/-
G2S4a.Theta3 (Phase 3 stage A, §4 T1, T2): Θ at N = 3 is Gaunt's integral,
Θ(t, h, b) = (2t+1)(2h+1)(2b+1) (t h b; 0 0 0)², with (t h b; 0 0 0)² = three0Sq. Route (plan O2): with
T(a,b,c) = ∫ Π_a Π_b Π_c(w·w') dω(w'), the three-term recurrence of Π (S1 zon_rec) applied to the third and to the first
factor gives α_c T(a,b,c+1) + β_c T(a,b,c-1) = α_a T(a+1,b,c) + β_a T(a-1,b,c), and T(a,b,0) = δ_ab (2a+1). The closed
form satisfies the same relations (three0Sq_rec, through the central-binomial form of three0Sq), so T is the closed form,
by induction on c. Hence hTheta3 three0R, and Θ ≠ 0 on admissible triples.
-/
import G2S4a.RecParts

noncomputable section
open MeasureTheory Filter Topology Set

namespace G2S4a

open G2Kernel

/-! ### The closed form through central binomials -/

/-- the central binomial coefficient on ℤ, 0 at negative arguments -/
def cbz (n : ℤ) : ℚ := if 0 ≤ n then (Nat.centralBinom n.toNat : ℚ) else 0

theorem cbz_natCast (n : ℕ) : cbz (n : ℤ) = (Nat.centralBinom n : ℚ) := by
  simp [cbz]

theorem cbz_of_neg {n : ℤ} (h : n < 0) : cbz n = 0 := by
  simp [cbz, not_le.mpr h]

/-- [n - 1] = n [n] / (2 (2n - 1)) for every integer n -/
theorem cbz_pred (n : ℤ) : cbz (n - 1) = (n : ℚ) * cbz n / (2 * (2 * (n : ℚ) - 1)) := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [cbz_of_neg (by omega), cbz_of_neg hn]
    simp
  · subst hn
    rw [cbz_of_neg (by norm_num)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have e1 : cbz ((m : ℤ) + 1 - 1) = (Nat.centralBinom m : ℚ) := by
      rw [show ((m : ℤ) + 1 - 1) = (m : ℤ) by ring, cbz_natCast]
    have e2 : cbz ((m : ℤ) + 1) = (Nat.centralBinom (m + 1) : ℚ) := by
      rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, cbz_natCast]
    rw [e1, e2]
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    have hd : (2 * (2 * ((m : ℚ) + 1) - 1)) ≠ 0 := ne_of_gt (by linarith)
    push_cast
    rw [eq_div_iff hd]
    have h' : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    linear_combination (-1 : ℚ) * h'

theorem centralBinom_cast (n : ℕ) :
    (Nat.centralBinom n : ℚ) = (Nat.factorial (2 * n) : ℚ) / ((Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)) := by
  rw [Nat.centralBinom, Nat.cast_choose ℚ (by omega : n ≤ 2 * n), show 2 * n - n = n by omega]

/-- P(g) = g!² / (2g+1)! -/
def Pg (g : ℕ) : ℚ := (Nat.factorial g : ℚ) ^ 2 / (Nat.factorial (2 * g + 1) : ℚ)

theorem Pg_pred {g : ℕ} (hg : 1 ≤ g) : Pg (g - 1) = Pg g * (2 * (2 * (g : ℚ) + 1)) / (g : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have e : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
  rw [Nat.add_sub_cancel, Pg, Pg, e, Nat.factorial_succ (2 * m + 1 + 1), Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ m]
  have h1 : (Nat.factorial m : ℚ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (2 * m + 1) : ℚ) ≠ 0 := by positivity
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have h3 : ((m : ℚ) + 1) ≠ 0 := ne_of_gt (by linarith)
  push_cast
  field_simp
  ring

/-- the closed form of (x y z; 0 0 0)² through central binomials, with x + y + z = 2g -/
theorem three0Sq_eq {x y z g : ℕ} (h : x + y + z = 2 * g) :
    (G2Num.SixJ.three0Sq x y z : ℚ) = Pg g * cbz ((g : ℤ) - x) * cbz ((g : ℤ) - y) * cbz ((g : ℤ) - z) := by
  unfold G2Num.SixJ.three0Sq
  by_cases ht : x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y
  · obtain ⟨hx, hy, hz⟩ := ht
    rw [if_pos ⟨by omega, hx, hy, hz⟩]
    have ex : ((g : ℤ) - x) = ((g - x : ℕ) : ℤ) := by omega
    have ey : ((g : ℤ) - y) = ((g - y : ℕ) : ℤ) := by omega
    have ez : ((g : ℤ) - z) = ((g - z : ℕ) : ℤ) := by omega
    rw [ex, ey, ez, cbz_natCast, cbz_natCast, cbz_natCast, centralBinom_cast, centralBinom_cast, centralBinom_cast,
      show x + y + z - 2 * x = 2 * (g - x) by omega, show x + y + z - 2 * y = 2 * (g - y) by omega,
      show x + y + z - 2 * z = 2 * (g - z) by omega, show (x + y + z) / 2 = g by omega,
      show x + y + z + 1 = 2 * g + 1 by omega, Pg]
    have h1 : (Nat.factorial (g - x) : ℚ) ≠ 0 := by positivity
    have h2 : (Nat.factorial (g - y) : ℚ) ≠ 0 := by positivity
    have h3 : (Nat.factorial (g - z) : ℚ) ≠ 0 := by positivity
    have h4 : (Nat.factorial (2 * g + 1) : ℚ) ≠ 0 := by positivity
    field_simp
    try ring
  · rw [if_neg (fun hc => ht ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩)]
    simp only [not_and_or, not_le] at ht
    rcases ht with hx | hy | hz
    · rw [cbz_of_neg (show (g : ℤ) - x < 0 by omega)]
      ring
    · rw [cbz_of_neg (show (g : ℤ) - y < 0 by omega)]
      ring
    · rw [cbz_of_neg (show (g : ℤ) - z < 0 by omega)]
      ring

/-- the coefficient identity behind three0Sq_rec, with atomic denominators p, q, r, t -/
theorem three0Sq_rec_alg (a b c g p q r t : ℚ) (hgq : g * 2 = a + b + c + 1) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ht : t ≠ 0) (ep : p = 2 * (2 * (g - a) - 1)) (eq' : q = 2 * (2 * (g - b) - 1)) (er : r = 2 * (2 * (g - c) - 1))
    (et : t = g) :
    (c + 1) * (2 * a + 1) * ((g - c) / r) + c * (2 * a + 1) * (2 * (2 * g + 1) / t) * ((g - a) / p) * ((g - b) / q) =
      (2 * c + 1) * ((a + 1) * ((g - a) / p) + a * (2 * (2 * g + 1) / t) * ((g - b) / q) * ((g - c) / r)) := by
  field_simp
  subst p q r t
  have ha : a = g * 2 - 1 - b - c := by linarith
  subst ha
  ring

theorem three0Sq_odd {x y z : ℕ} (h : (x + y + z) % 2 = 1) : G2Num.SixJ.three0Sq x y z = 0 := by
  unfold G2Num.SixJ.three0Sq
  rw [if_neg (fun hc => absurd hc.1 (by omega))]

/-- the recurrence of (a b c; 0 0 0)²:
(c+1)(2a+1) Q(a,b,c+1) + c(2a+1) Q(a,b,c-1) = (2c+1)((a+1) Q(a+1,b,c) + a Q(a-1,b,c)) -/
theorem three0Sq_rec (a b c : ℕ) :
    ((c : ℚ) + 1) * (2 * a + 1) * G2Num.SixJ.three0Sq a b (c + 1) + c * (2 * a + 1) * G2Num.SixJ.three0Sq a b (c - 1) =
      (2 * c + 1) * ((a + 1) * G2Num.SixJ.three0Sq (a + 1) b c + a * G2Num.SixJ.three0Sq (a - 1) b c) := by
  rcases Nat.even_or_odd (a + b + c) with he | ho
  · have he' : (a + b + c) % 2 = 0 := Nat.even_iff.mp he
    have h1 : G2Num.SixJ.three0Sq a b (c + 1) = 0 := three0Sq_odd (by omega)
    have h2 : G2Num.SixJ.three0Sq (a + 1) b c = 0 := three0Sq_odd (by omega)
    have h3 : (c : ℚ) * G2Num.SixJ.three0Sq a b (c - 1) = 0 := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · simp [hc]
      · rw [three0Sq_odd (by omega)]
        simp
    have h4 : (a : ℚ) * G2Num.SixJ.three0Sq (a - 1) b c = 0 := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [ha]
      · rw [three0Sq_odd (by omega)]
        simp
    rw [h1, h2]
    linear_combination (2 * (a : ℚ) + 1) * h3 - (2 * (c : ℚ) + 1) * h4
  · have ho' : (a + b + c) % 2 = 1 := Nat.odd_iff.mp ho
    obtain ⟨g, hg⟩ : ∃ g, a + b + c + 1 = 2 * g := ⟨(a + b + c + 1) / 2, by omega⟩
    have hg1 : 1 ≤ g := by omega
    have h3 : (c : ℚ) * G2Num.SixJ.three0Sq a b (c - 1) =
        c * (Pg (g - 1) * cbz ((g : ℤ) - a - 1) * cbz ((g : ℤ) - b - 1) * cbz ((g : ℤ) - c)) := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · simp [hc]
      · rw [three0Sq_eq (show a + b + (c - 1) = 2 * (g - 1) by omega)]
        rw [show ((g - 1 : ℕ) : ℤ) - a = (g : ℤ) - a - 1 by omega, show ((g - 1 : ℕ) : ℤ) - b = (g : ℤ) - b - 1 by omega,
          show ((g - 1 : ℕ) : ℤ) - ((c - 1 : ℕ) : ℤ) = (g : ℤ) - c by omega]
    have h4 : (a : ℚ) * G2Num.SixJ.three0Sq (a - 1) b c =
        a * (Pg (g - 1) * cbz ((g : ℤ) - a) * cbz ((g : ℤ) - b - 1) * cbz ((g : ℤ) - c - 1)) := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [ha]
      · rw [three0Sq_eq (show (a - 1) + b + c = 2 * (g - 1) by omega)]
        rw [show ((g - 1 : ℕ) : ℤ) - ((a - 1 : ℕ) : ℤ) = (g : ℤ) - a by omega,
          show ((g - 1 : ℕ) : ℤ) - b = (g : ℤ) - b - 1 by omega, show ((g - 1 : ℕ) : ℤ) - c = (g : ℤ) - c - 1 by omega]
    rw [three0Sq_eq (show a + b + (c + 1) = 2 * g by omega), three0Sq_eq (show a + 1 + b + c = 2 * g by omega),
      show ((c : ℚ) * (2 * a + 1) * G2Num.SixJ.three0Sq a b (c - 1)) =
        (2 * a + 1) * ((c : ℚ) * G2Num.SixJ.three0Sq a b (c - 1)) by ring, h3, h4,
      show ((g : ℤ) - ((c + 1 : ℕ) : ℤ)) = (g : ℤ) - c - 1 by push_cast; ring,
      show ((g : ℤ) - ((a + 1 : ℕ) : ℤ)) = (g : ℤ) - a - 1 by push_cast; ring,
      cbz_pred ((g : ℤ) - a), cbz_pred ((g : ℤ) - b), cbz_pred ((g : ℤ) - c), Pg_pred hg1]
    have hgq : (g : ℚ) * 2 = a + b + c + 1 := by exact_mod_cast (show g * 2 = a + b + c + 1 by omega)
    have dA : (2 * (2 * ((g : ℚ) - a) - 1)) ≠ 0 := by
      have : (2 * (2 * ((g : ℤ) - a) - 1)) ≠ 0 := by omega
      exact_mod_cast this
    have dB : (2 * (2 * ((g : ℚ) - b) - 1)) ≠ 0 := by
      have : (2 * (2 * ((g : ℤ) - b) - 1)) ≠ 0 := by omega
      exact_mod_cast this
    have dC : (2 * (2 * ((g : ℚ) - c) - 1)) ≠ 0 := by
      have : (2 * (2 * ((g : ℤ) - c) - 1)) ≠ 0 := by omega
      exact_mod_cast this
    have dg : (g : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ g := by exact_mod_cast hg1
      exact ne_of_gt (by linarith)
    push_cast
    have key := three0Sq_rec_alg (a : ℚ) b c g (2 * (2 * ((g : ℚ) - a) - 1)) (2 * (2 * ((g : ℚ) - b) - 1))
      (2 * (2 * ((g : ℚ) - c) - 1)) g hgq dA dB dC dg rfl rfl rfl rfl
    linear_combination (Pg g * cbz ((g : ℤ) - a) * cbz ((g : ℤ) - b) * cbz ((g : ℤ) - c)) * key

/-! ### The triple integral at N = 3 -/

/-- d_ℓ = 2ℓ + 1 at N = 3 -/
theorem dConc_three (l : ℕ) : dConc 3 l = 2 * (l : ℝ) + 1 := by
  induction l with
  | zero => rw [dConc_zero]; norm_num
  | succ a ih =>
    have h := dConc_R1 (N := 3) (by norm_num) a
    rw [ih] at h
    push_cast at h ⊢
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hpos : (0 : ℝ) < ((a : ℝ) + 1) * (2 * (a : ℝ) + 3 - 2) := by nlinarith
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (-1 : ℝ) * h

/-- T(a,b,c) = ∫ Π_a Π_b Π_c(w·w') dω(w') at N = 3, for a pole w -/
def T3w (w : Sph 3) (a b c : ℕ) : ℝ := ∫ w', zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w' ∂(omega 3)

theorem continuous_zprod3 (w : Sph 3) (a b c : ℕ) :
    Continuous fun w' : Sph 3 => zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w' :=
  ((continuous_zonal_right 3 a w).mul (continuous_zonal_right 3 b w)).mul (continuous_zonal_right 3 c w)

theorem T3w_zero (w : Sph 3) (a b : ℕ) : T3w w a b 0 = if a = b then 2 * (a : ℝ) + 1 else 0 := by
  have e : ∀ w' : Sph 3, zonal 3 a w w' * zonal 3 b w w' * zonal 3 0 w w' = zonal 3 a w w' * zonal 3 b w' w := by
    intro w'
    rw [zonal_eq_zon 3 0, zon_zero, mul_one, zonal_symm 3 b w w']
  rw [T3w]
  simp only [e]
  rw [zonal_proj (by norm_num) a b w w]
  split_ifs with h
  · rw [zonal_self (by norm_num), dConc_three]
  · rfl

/-- α_c T(a,b,c+1) + β_c T(a,b,c-1) = α_a T(a+1,b,c) + β_a T(a-1,b,c) -/
theorem T3w_rec (w : Sph 3) (a b c : ℕ) :
    alphaK 3 c * T3w w a b (c + 1) + betaK 3 c * T3w w a b (c - 1) =
      alphaK 3 a * T3w w (a + 1) b c + betaK 3 a * T3w w (a - 1) b c := by
  have hint : ∀ a b c : ℕ, Integrable (fun w' : Sph 3 => zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w') (omega 3) :=
    fun a b c => integrable_of_continuous_compact _ (continuous_zprod3 w a b c)
  have key1 : ∫ w', dot w w' * (zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w') ∂(omega 3) =
      alphaK 3 c * T3w w a b (c + 1) + betaK 3 c * T3w w a b (c - 1) := by
    have e : ∀ w' : Sph 3, dot w w' * (zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w') =
        alphaK 3 c * (zonal 3 a w w' * zonal 3 b w w' * zonal 3 (c + 1) w w') +
          betaK 3 c * (zonal 3 a w w' * zonal 3 b w w' * zonal 3 (c - 1) w w') := by
      intro w'
      have h := zon_rec (N := 3) (by norm_num) c (dot w w')
      simp only [zonal_eq_zon]
      linear_combination (zon 3 a (dot w w') * zon 3 b (dot w w')) * h
    simp only [e]
    rw [integral_add ((hint a b (c + 1)).const_mul _) ((hint a b (c - 1)).const_mul _), integral_const_mul,
      integral_const_mul]
    rfl
  have key2 : ∫ w', dot w w' * (zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w') ∂(omega 3) =
      alphaK 3 a * T3w w (a + 1) b c + betaK 3 a * T3w w (a - 1) b c := by
    have e : ∀ w' : Sph 3, dot w w' * (zonal 3 a w w' * zonal 3 b w w' * zonal 3 c w w') =
        alphaK 3 a * (zonal 3 (a + 1) w w' * zonal 3 b w w' * zonal 3 c w w') +
          betaK 3 a * (zonal 3 (a - 1) w w' * zonal 3 b w w' * zonal 3 c w w') := by
      intro w'
      have h := zon_rec (N := 3) (by norm_num) a (dot w w')
      simp only [zonal_eq_zon]
      linear_combination (zon 3 b (dot w w') * zon 3 c (dot w w')) * h
    simp only [e]
    rw [integral_add ((hint (a + 1) b c).const_mul _) ((hint (a - 1) b c).const_mul _), integral_const_mul,
      integral_const_mul]
    rfl
  rw [← key1, key2]

theorem betaK_three (c : ℕ) : betaK 3 c = (c : ℝ) / (2 * (c : ℝ) - 1) := by
  rcases c with _ | _ | e
  · simp [betaK]
  · norm_num [betaK]
  · show ((e : ℝ) + ((3 : ℕ) : ℝ) - 1) / (2 * (e : ℝ) + ((3 : ℕ) : ℝ)) = ((e + 1 + 1 : ℕ) : ℝ) / (2 * ((e + 1 + 1 : ℕ) : ℝ) - 1)
    push_cast
    congr 1 <;> ring

/-- the closed form (2a+1)(2b+1)(2c+1) three0Sq(a,b,c) -/
def F3 (a b c : ℕ) : ℝ :=
  (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1) * (G2Num.SixJ.three0Sq a b c : ℝ)

theorem F3_rec (a b c : ℕ) :
    alphaK 3 c * F3 a b (c + 1) + betaK 3 c * F3 a b (c - 1) =
      alphaK 3 a * F3 (a + 1) b c + betaK 3 a * F3 (a - 1) b c := by
  have hq' : ((c : ℝ) + 1) * (2 * a + 1) * (G2Num.SixJ.three0Sq a b (c + 1) : ℝ) +
      c * (2 * a + 1) * (G2Num.SixJ.three0Sq a b (c - 1) : ℝ) =
      (2 * c + 1) * ((a + 1) * (G2Num.SixJ.three0Sq (a + 1) b c : ℝ) + a * (G2Num.SixJ.three0Sq (a - 1) b c : ℝ)) := by
    exact_mod_cast three0Sq_rec a b c
  have hc : betaK 3 c * F3 a b (c - 1) =
      (c : ℝ) * (2 * a + 1) * (2 * b + 1) * (G2Num.SixJ.three0Sq a b (c - 1) : ℝ) := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      simp [betaK]
    · rw [betaK_three, F3]
      have e : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
      rw [e]
      have h1 : (1 : ℝ) ≤ c := by exact_mod_cast hpos
      have hd : (2 * (c : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
      rw [show 2 * ((c : ℝ) - 1) + 1 = 2 * (c : ℝ) - 1 by ring, div_mul_eq_mul_div, div_eq_iff hd]
      ring
  have ha : betaK 3 a * F3 (a - 1) b c =
      (a : ℝ) * (2 * b + 1) * (2 * c + 1) * (G2Num.SixJ.three0Sq (a - 1) b c : ℝ) := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      simp [betaK]
    · rw [betaK_three, F3]
      have e : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
      rw [e]
      have h1 : (1 : ℝ) ≤ a := by exact_mod_cast hpos
      have hd : (2 * (a : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
      rw [show 2 * ((a : ℝ) - 1) + 1 = 2 * (a : ℝ) - 1 by ring, div_mul_eq_mul_div, div_eq_iff hd]
      ring
  have hcα : alphaK 3 c * F3 a b (c + 1) =
      ((c : ℝ) + 1) * (2 * a + 1) * (2 * b + 1) * (G2Num.SixJ.three0Sq a b (c + 1) : ℝ) := by
    rw [alphaK, F3]
    have hd : (2 * (c : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have haα : alphaK 3 a * F3 (a + 1) b c =
      ((a : ℝ) + 1) * (2 * b + 1) * (2 * c + 1) * (G2Num.SixJ.three0Sq (a + 1) b c : ℝ) := by
    rw [alphaK, F3]
    have hd : (2 * (a : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hc, ha, hcα, haα]
  linear_combination (2 * (b : ℝ) + 1) * hq'

theorem three0Sq_diag (a : ℕ) : (G2Num.SixJ.three0Sq a a 0 : ℚ) = 1 / (2 * (a : ℚ) + 1) := by
  rw [three0Sq_eq (show a + a + 0 = 2 * a by ring), Pg, show ((a : ℤ) - a) = ((0 : ℕ) : ℤ) by simp,
    show ((a : ℤ) - ((0 : ℕ) : ℤ)) = ((a : ℕ) : ℤ) by simp, cbz_natCast, cbz_natCast, Nat.centralBinom_zero,
    centralBinom_cast, Nat.factorial_succ (2 * a)]
  have h1 : (Nat.factorial a : ℚ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (2 * a) : ℚ) ≠ 0 := by positivity
  have h3 : (2 * (a : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  try ring

theorem three0Sq_zero_of_ne {a b : ℕ} (h : a ≠ b) : G2Num.SixJ.three0Sq a b 0 = 0 := by
  unfold G2Num.SixJ.three0Sq
  rw [if_neg (fun hc => h (by omega))]

/-- ★ T(a,b,c) = (2a+1)(2b+1)(2c+1) (a b c; 0 0 0)² -/
theorem T3w_eq (w : Sph 3) : ∀ c a b : ℕ, T3w w a b c = F3 a b c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b
    rcases c with _ | c
    · rw [T3w_zero, F3]
      by_cases h : a = b
      · subst h
        rw [if_pos rfl]
        have hq : (G2Num.SixJ.three0Sq a a 0 : ℝ) = 1 / (2 * (a : ℝ) + 1) := by
          have h := congrArg (fun q : ℚ => (q : ℝ)) (three0Sq_diag a)
          rw [h]
          push_cast
          try rfl
        rw [hq]
        have hd : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        try ring
      · rw [if_neg h, three0Sq_zero_of_ne h]
        simp
    · have hrec := T3w_rec w a b c
      have hF := F3_rec a b c
      have h1 : T3w w (a + 1) b c = F3 (a + 1) b c := ih c (by omega) _ _
      have h2 : T3w w (a - 1) b c = F3 (a - 1) b c := ih c (by omega) _ _
      have h3 : T3w w a b (c - 1) = F3 a b (c - 1) := ih (c - 1) (by omega) _ _
      rw [h1, h2, h3] at hrec
      have hα : alphaK 3 c ≠ 0 := by
        unfold alphaK
        positivity
      have h4 : alphaK 3 c * T3w w a b (c + 1) = alphaK 3 c * F3 a b (c + 1) := by linarith
      exact mul_left_cancel₀ hα h4

/-- ★ T1: Θ at N = 3 (Gaunt's integral) -/
theorem Theta_N3 (s : Fin 3 → ℕ) :
    Theta 3 s = (2 * (s 0 : ℝ) + 1) * (2 * (s 1 : ℝ) + 1) * (2 * (s 2 : ℝ) + 1) *
      (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ) := by
  have := omega_isProbabilityMeasure 3 (by norm_num)
  rw [Theta_eq_net (by norm_num)]
  have e : ∀ w : Sph 3, ∫ w', zonal 3 (s 0) w w' * zonal 3 (s 1) w w' * zonal 3 (s 2) w w' ∂(omega 3) =
      F3 (s 0) (s 1) (s 2) := fun w => T3w_eq w (s 2) (s 0) (s 1)
  simp only [e]
  rw [show (∫ _ : Sph 3, F3 (s 0) (s 1) (s 2) ∂(omega 3)) = F3 (s 0) (s 1) (s 2) by simp]
  rfl

/-- ★ T1: hTheta3 holds with the signed 3j symbol three0R -/
theorem hTheta3_holds : hTheta3 three0R := by
  intro s
  rw [Theta_N3, three0R_sq]

theorem three0Sq_pos {x y z : ℕ} (h : adm x y z) : 0 < G2Num.SixJ.three0Sq x y z := by
  obtain ⟨he, hx, hy, hz⟩ := h
  unfold G2Num.SixJ.three0Sq
  rw [if_pos ⟨Nat.even_iff.mp he, hx, hy, hz⟩]
  positivity

/-- ★ T2: Θ ≠ 0 on the admissible cut states at N = 3 -/
theorem hRec3_0_holds (L : ℕ) : hRec3_0 L := by
  intro s hs
  have ha := (Finset.mem_filter.mp hs).2
  rw [Theta_N3]
  have hq : (0 : ℝ) < (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ) := by exact_mod_cast three0Sq_pos ha
  exact (mul_pos (by positivity) hq).ne'

end G2S4a
