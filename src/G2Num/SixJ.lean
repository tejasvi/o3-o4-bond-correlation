/-
G2Num.SixJ: the exact part of the shared 6j module, 53f90135; owner the authors): the definitions by the Racah
formula (N = 4: {a b c; d e f}² for doubled spins, exact in ℚ; N = 3: the signed symbol for integer spins and the g(000)
factors, in ℝ), their tetrahedral symmetries, and the agreement with the fast evaluator of G2Num.SixJCore. Kernel-only.
-/
import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Semifield
import G2Num.SixJCore

namespace G2Num.SixJ

open Nat

/-! ## Definitions (as -/

/-- triad of doubled spins -/
def triad (a b c : ℕ) : Prop := (a + b + c) % 2 = 0 ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

instance (a b c : ℕ) : Decidable (triad a b c) := by unfold triad; infer_instance

/-- Δ(a b c)² for doubled spins (meaningful under `triad a b c`) -/
def delta2 (a b c : ℕ) : ℚ :=
  ((a + b - c) / 2)! * ((a + c - b) / 2)! * ((b + c - a) / 2)! / ((a + b + c) / 2 + 1)!

/-- the ends of the Racah sum -/
def zlo (a b c d e f : ℕ) : ℕ :=
  max (max ((a + b + c) / 2) ((a + e + f) / 2)) (max ((d + b + f) / 2) ((d + e + c) / 2))
def zhi (a b c d e f : ℕ) : ℕ :=
  min (min ((a + b + d + e) / 2) ((b + c + e + f) / 2)) ((c + a + f + d) / 2)

/-- the Racah alternating sum (su2lib.sixj_sq, o3struct.sixj_c), doubled spins; 0 if zhi < zlo -/
def racahSum (a b c d e f : ℕ) : ℚ :=
  ∑ z ∈ Finset.Icc (zlo a b c d e f) (zhi a b c d e f),
    (-1) ^ z * ((z + 1)! : ℚ) /
      ((z - (a + b + c) / 2)! * (z - (a + e + f) / 2)! * (z - (d + b + f) / 2)! * (z - (d + e + c) / 2)! *
        ((a + b + d + e) / 2 - z)! * ((b + c + e + f) / 2 - z)! * ((c + a + f + d) / 2 - z)!)

/-- N = 4 form: {a b c; d e f}² for doubled spins, exact, total; 0 unless the four triads are admissible -/
def sixjSq (a b c d e f : ℕ) : ℚ :=
  if triad a b c ∧ triad a e f ∧ triad d b f ∧ triad d e c then
    delta2 a b c * delta2 a e f * delta2 d b f * delta2 d e c * racahSum a b c d e f ^ 2
  else 0

/-- N = 3 form: the signed {j1 j2 j3; j4 j5 j6} for integer spins (o3struct.sixj_c) -/
noncomputable def sixjInt (j1 j2 j3 j4 j5 j6 : ℕ) : ℝ :=
  if triad (2 * j1) (2 * j2) (2 * j3) ∧ triad (2 * j1) (2 * j5) (2 * j6) ∧ triad (2 * j4) (2 * j2) (2 * j6) ∧
      triad (2 * j4) (2 * j5) (2 * j3) then
    Real.sqrt ((delta2 (2 * j1) (2 * j2) (2 * j3) * delta2 (2 * j1) (2 * j5) (2 * j6) *
      delta2 (2 * j4) (2 * j2) (2 * j6) * delta2 (2 * j4) (2 * j5) (2 * j3) : ℚ)) *
      (racahSum (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℝ)
  else 0

/-- (x y z; 0 0 0)² for integer spins (o3struct.three0_sq) -/
def three0Sq (x y z : ℕ) : ℚ :=
  if (x + y + z) % 2 = 0 ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y then
    ((x + y + z - 2 * x)! * (x + y + z - 2 * y)! * (x + y + z - 2 * z)! / (x + y + z + 1)! : ℚ) *
      (((x + y + z) / 2)! / (((x + y + z) / 2 - x)! * ((x + y + z) / 2 - y)! * ((x + y + z) / 2 - z)!) : ℚ) ^ 2
  else 0

/-- g(x, y, z) = √((2x+1)(2y+1)(2z+1)) (x y z; 0 0 0), with the sign (-1)^((x+y+z)/2) (o3struct.gval) -/
noncomputable def gFac (x y z : ℕ) : ℝ :=
  (-1) ^ ((x + y + z) / 2) * Real.sqrt (((2 * x + 1) * (2 * y + 1) * (2 * z + 1) : ℚ) * three0Sq x y z)

/-! ## Elementary facts -/

theorem triadB_iff (a b c : ℕ) : triadB a b c = true ↔ triad a b c := by
  simp [triadB, triad, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem delta2_nonneg (a b c : ℕ) : 0 ≤ delta2 a b c := by unfold delta2; positivity

theorem sixjSq_nonneg (a b c d e f : ℕ) : 0 ≤ sixjSq a b c d e f := by
  unfold sixjSq
  split_ifs
  · have := delta2_nonneg a b c; have := delta2_nonneg a e f; have := delta2_nonneg d b f; have := delta2_nonneg d e c
    positivity
  · exact le_refl 0

theorem three0Sq_nonneg (x y z : ℕ) : 0 ≤ three0Sq x y z := by
  unfold three0Sq
  split_ifs
  · positivity
  · exact le_refl 0

theorem sixjInt_sq (j1 j2 j3 j4 j5 j6 : ℕ) :
    sixjInt j1 j2 j3 j4 j5 j6 ^ 2 = (sixjSq (2 * j1) (2 * j2) (2 * j3) (2 * j4) (2 * j5) (2 * j6) : ℝ) := by
  unfold sixjInt sixjSq
  split_ifs with h
  · have hX : (0 : ℝ) ≤ ((delta2 (2 * j1) (2 * j2) (2 * j3) * delta2 (2 * j1) (2 * j5) (2 * j6) *
        delta2 (2 * j4) (2 * j2) (2 * j6) * delta2 (2 * j4) (2 * j5) (2 * j3) : ℚ) : ℝ) := by
      have := delta2_nonneg (2 * j1) (2 * j2) (2 * j3); have := delta2_nonneg (2 * j1) (2 * j5) (2 * j6)
      have := delta2_nonneg (2 * j4) (2 * j2) (2 * j6); have := delta2_nonneg (2 * j4) (2 * j5) (2 * j3)
      exact_mod_cast (by positivity : (0 : ℚ) ≤ _)
    rw [mul_pow, Real.sq_sqrt hX]
    push_cast; ring
  · simp

/-! ## Tetrahedral symmetries -/

/-- the Racah sum as a function of the four triad half-sums and the three quadrilateral half-sums -/
def rgen (x1 x2 x3 x4 y1 y2 y3 : ℕ) : ℚ :=
  ∑ z ∈ Finset.Icc (max (max x1 x2) (max x3 x4)) (min (min y1 y2) y3),
    (-1) ^ z * ((z + 1)! : ℚ) / ((z - x1)! * (z - x2)! * (z - x3)! * (z - x4)! * (y1 - z)! * (y2 - z)! * (y3 - z)!)

theorem racahSum_eq_rgen (a b c d e f : ℕ) : racahSum a b c d e f =
    rgen ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2) ((a + b + d + e) / 2) ((b + c + e + f) / 2)
      ((c + a + f + d) / 2) := rfl

theorem rgen_x12 (x1 x2 x3 x4 y1 y2 y3 : ℕ) : rgen x2 x1 x3 x4 y1 y2 y3 = rgen x1 x2 x3 x4 y1 y2 y3 := by
  unfold rgen
  rw [show max (max x2 x1) (max x3 x4) = max (max x1 x2) (max x3 x4) by ac_rfl]
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem rgen_x23 (x1 x2 x3 x4 y1 y2 y3 : ℕ) : rgen x1 x3 x2 x4 y1 y2 y3 = rgen x1 x2 x3 x4 y1 y2 y3 := by
  unfold rgen
  rw [show max (max x1 x3) (max x2 x4) = max (max x1 x2) (max x3 x4) by ac_rfl]
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem rgen_x34 (x1 x2 x3 x4 y1 y2 y3 : ℕ) : rgen x1 x2 x4 x3 y1 y2 y3 = rgen x1 x2 x3 x4 y1 y2 y3 := by
  unfold rgen
  rw [show max (max x1 x2) (max x4 x3) = max (max x1 x2) (max x3 x4) by ac_rfl]
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem rgen_y12 (x1 x2 x3 x4 y1 y2 y3 : ℕ) : rgen x1 x2 x3 x4 y2 y1 y3 = rgen x1 x2 x3 x4 y1 y2 y3 := by
  unfold rgen
  rw [show min (min y2 y1) y3 = min (min y1 y2) y3 by ac_rfl]
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem rgen_y23 (x1 x2 x3 x4 y1 y2 y3 : ℕ) : rgen x1 x2 x3 x4 y1 y3 y2 = rgen x1 x2 x3 x4 y1 y2 y3 := by
  unfold rgen
  rw [show min (min y1 y3) y2 = min (min y1 y2) y3 by ac_rfl]
  exact Finset.sum_congr rfl (fun z _ => by ring)

theorem delta2_swap12 (a b c : ℕ) : delta2 b a c = delta2 a b c := by
  unfold delta2
  rw [show b + a - c = a + b - c by omega, show b + c - a = b + c - a by rfl, show a + c - b = a + c - b by rfl,
    show b + a + c = a + b + c by omega]
  ring

theorem delta2_swap23 (a b c : ℕ) : delta2 a c b = delta2 a b c := by
  unfold delta2
  rw [show c + b - a = b + c - a by omega, show a + c + b = a + b + c by omega]
  ring

theorem triad_swap12 (a b c : ℕ) : triad b a c ↔ triad a b c := by unfold triad; omega
theorem triad_swap23 (a b c : ℕ) : triad a c b ↔ triad a b c := by unfold triad; omega

/-- the four triad factors and the Racah sum, as functions of the symbol -/
theorem racahSum_swap12 (a b c d e f : ℕ) : racahSum b a c e d f = racahSum a b c d e f := by
  rw [racahSum_eq_rgen, racahSum_eq_rgen,
    show (b + a + c) / 2 = (a + b + c) / 2 by omega, show (b + d + f) / 2 = (d + b + f) / 2 by omega,
    show (e + a + f) / 2 = (a + e + f) / 2 by omega, show (e + d + c) / 2 = (d + e + c) / 2 by omega,
    show (b + a + e + d) / 2 = (a + b + d + e) / 2 by omega, show (a + c + d + f) / 2 = (c + a + f + d) / 2 by omega,
    show (c + b + f + e) / 2 = (b + c + e + f) / 2 by omega, rgen_x23, rgen_y23]

theorem racahSum_swap23 (a b c d e f : ℕ) : racahSum a c b d f e = racahSum a b c d e f := by
  rw [racahSum_eq_rgen, racahSum_eq_rgen,
    show (a + c + b) / 2 = (a + b + c) / 2 by omega, show (a + f + e) / 2 = (a + e + f) / 2 by omega,
    show (d + c + e) / 2 = (d + e + c) / 2 by omega, show (d + f + b) / 2 = (d + b + f) / 2 by omega,
    show (a + c + d + f) / 2 = (c + a + f + d) / 2 by omega, show (c + b + f + e) / 2 = (b + c + e + f) / 2 by omega,
    show (b + a + e + d) / 2 = (a + b + d + e) / 2 by omega, rgen_x34, rgen_y12, rgen_y23, rgen_y12]

theorem racahSum_flip12 (a b c d e f : ℕ) : racahSum d e c a b f = racahSum a b c d e f := by
  rw [racahSum_eq_rgen, racahSum_eq_rgen,
    show (d + e + a + b) / 2 = (a + b + d + e) / 2 by omega, show (e + c + b + f) / 2 = (b + c + e + f) / 2 by omega,
    show (c + d + f + a) / 2 = (c + a + f + d) / 2 by omega,
    show (d + b + f) / 2 = (d + b + f) / 2 by rfl, show (a + e + f) / 2 = (a + e + f) / 2 by rfl]
  rw [rgen_x34, rgen_x23, rgen_x12, rgen_x34, rgen_x23, rgen_x34]

theorem sixjSq_swap12 (a b c d e f : ℕ) : sixjSq b a c e d f = sixjSq a b c d e f := by
  unfold sixjSq
  rw [racahSum_swap12, delta2_swap12 a b c, delta2_swap12 d b f, delta2_swap12 a e f, delta2_swap12 d e c]
  simp only [triad_swap12 a b c, triad_swap12 d b f, triad_swap12 a e f, triad_swap12 d e c]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2⟩ h2
  · exact absurd ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2⟩ h1
  · rfl

theorem sixjSq_swap23 (a b c d e f : ℕ) : sixjSq a c b d f e = sixjSq a b c d e f := by
  unfold sixjSq
  rw [racahSum_swap23, delta2_swap23 a b c, delta2_swap23 a e f, delta2_swap23 d e c, delta2_swap23 d b f]
  simp only [triad_swap23 a b c, triad_swap23 a e f, triad_swap23 d e c, triad_swap23 d b f]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd ⟨h1.1, h1.2.1, h1.2.2.2, h1.2.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.1, h2.2.2.2, h2.2.2.1⟩ h1
  · rfl

theorem sixjSq_flip12 (a b c d e f : ℕ) : sixjSq d e c a b f = sixjSq a b c d e f := by
  unfold sixjSq
  rw [racahSum_flip12]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd ⟨h1.2.2.2, h1.2.2.1, h1.2.1, h1.1⟩ h2
  · exact absurd ⟨h2.2.2.2, h2.2.2.1, h2.2.1, h2.1⟩ h1
  · rfl

/-- the column transposition (1 3) and the row swaps in columns (1, 3) and (2, 3), from the generators -/
theorem sixjSq_swap13 (a b c d e f : ℕ) : sixjSq c b a f e d = sixjSq a b c d e f := by
  rw [← sixjSq_swap12, sixjSq_swap23, sixjSq_swap12]

theorem sixjSq_flip23 (a b c d e f : ℕ) : sixjSq a e f d b c = sixjSq a b c d e f := by
  rw [← sixjSq_swap13 a e f d b c, sixjSq_flip12, sixjSq_swap13]

theorem sixjSq_flip13 (a b c d e f : ℕ) : sixjSq d b f a e c = sixjSq a b c d e f := by
  rw [← sixjSq_swap23 d b f a e c, sixjSq_flip12, sixjSq_swap23]

/-! ## The N = 3 symbol under the same symmetries -/

theorem sixjInt_swap12 (j1 j2 j3 j4 j5 j6 : ℕ) : sixjInt j2 j1 j3 j5 j4 j6 = sixjInt j1 j2 j3 j4 j5 j6 := by
  unfold sixjInt
  rw [racahSum_swap12, delta2_swap12 (2 * j1) (2 * j2) (2 * j3), delta2_swap12 (2 * j4) (2 * j2) (2 * j6),
    delta2_swap12 (2 * j1) (2 * j5) (2 * j6), delta2_swap12 (2 * j4) (2 * j5) (2 * j3)]
  simp only [triad_swap12 (2 * j1) (2 * j2) (2 * j3), triad_swap12 (2 * j4) (2 * j2) (2 * j6),
    triad_swap12 (2 * j1) (2 * j5) (2 * j6), triad_swap12 (2 * j4) (2 * j5) (2 * j3)]
  split_ifs with h1 h2 h2
  · congr 2; ring
  · exact absurd ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2⟩ h2
  · exact absurd ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2⟩ h1
  · rfl

theorem sixjInt_swap23 (j1 j2 j3 j4 j5 j6 : ℕ) : sixjInt j1 j3 j2 j4 j6 j5 = sixjInt j1 j2 j3 j4 j5 j6 := by
  unfold sixjInt
  rw [racahSum_swap23, delta2_swap23 (2 * j1) (2 * j2) (2 * j3), delta2_swap23 (2 * j1) (2 * j5) (2 * j6),
    delta2_swap23 (2 * j4) (2 * j5) (2 * j3), delta2_swap23 (2 * j4) (2 * j2) (2 * j6)]
  simp only [triad_swap23 (2 * j1) (2 * j2) (2 * j3), triad_swap23 (2 * j1) (2 * j5) (2 * j6),
    triad_swap23 (2 * j4) (2 * j5) (2 * j3), triad_swap23 (2 * j4) (2 * j2) (2 * j6)]
  split_ifs with h1 h2 h2
  · congr 2; ring
  · exact absurd ⟨h1.1, h1.2.1, h1.2.2.2, h1.2.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.1, h2.2.2.2, h2.2.2.1⟩ h1
  · rfl

theorem sixjInt_flip12 (j1 j2 j3 j4 j5 j6 : ℕ) : sixjInt j4 j5 j3 j1 j2 j6 = sixjInt j1 j2 j3 j4 j5 j6 := by
  unfold sixjInt
  rw [racahSum_flip12]
  split_ifs with h1 h2 h2
  · congr 2; ring
  · exact absurd ⟨h1.2.2.2, h1.2.2.1, h1.2.1, h1.1⟩ h2
  · exact absurd ⟨h2.2.2.2, h2.2.2.1, h2.2.1, h2.1⟩ h1
  · rfl

theorem sixjInt_swap13 (j1 j2 j3 j4 j5 j6 : ℕ) : sixjInt j3 j2 j1 j6 j5 j4 = sixjInt j1 j2 j3 j4 j5 j6 := by
  rw [← sixjInt_swap12, sixjInt_swap23, sixjInt_swap12]

theorem sixjInt_flip23 (j1 j2 j3 j4 j5 j6 : ℕ) : sixjInt j1 j5 j6 j4 j2 j3 = sixjInt j1 j2 j3 j4 j5 j6 := by
  rw [← sixjInt_swap13 j1 j5 j6 j4 j2 j3, sixjInt_flip12, sixjInt_swap13]

theorem sixjInt_flip13 (j1 j2 j3 j4 j5 j6 : ℕ) : sixjInt j4 j2 j6 j1 j5 j3 = sixjInt j1 j2 j3 j4 j5 j6 := by
  rw [← sixjInt_swap23 j4 j2 j6 j1 j5 j3, sixjInt_flip12, sixjInt_swap23]

/-! ## The canonical key of the replay's cache -/

/-- the symbol of a six-tuple (top1, top2, top3, bottom1, bottom2, bottom3) -/
def sixjSqT (k : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℚ := sixjSq k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2
noncomputable def sixjIntT (k : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ := sixjInt k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2

theorem decodeKey_digits (x1 x2 x3 x4 x5 x6 : ℕ) (h1 : x1 < 128) (h2 : x2 < 128) (h3 : x3 < 128) (h4 : x4 < 128)
    (h5 : x5 < 128) (h6 : x6 < 128) :
    decodeKey (((((x1 * 128 + x2) * 128 + x3) * 128 + x4) * 128 + x5) * 128 + x6) = (x1, x2, x3, x4, x5, x6) := by
  simp only [decodeKey, show (128 : ℕ) ^ 5 = 34359738368 by norm_num, show (128 : ℕ) ^ 4 = 268435456 by norm_num,
    show (128 : ℕ) ^ 3 = 2097152 by norm_num, show (128 : ℕ) ^ 2 = 16384 by norm_num, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- the decoded key of encoded columns is a column permutation of the symbol -/
theorem decode_encCols (t1 b1 t2 b2 t3 b3 : ℕ) (h1 : t1 < 128) (h2 : b1 < 128) (h3 : t2 < 128) (h4 : b2 < 128)
    (h5 : t3 < 128) (h6 : b3 < 128) :
    decodeKey (encCols t1 b1 t2 b2 t3 b3) = (t1, t2, t3, b1, b2, b3) ∨
    decodeKey (encCols t1 b1 t2 b2 t3 b3) = (t1, t3, t2, b1, b3, b2) ∨
    decodeKey (encCols t1 b1 t2 b2 t3 b3) = (t3, t1, t2, b3, b1, b2) ∨
    decodeKey (encCols t1 b1 t2 b2 t3 b3) = (t2, t1, t3, b2, b1, b3) ∨
    decodeKey (encCols t1 b1 t2 b2 t3 b3) = (t2, t3, t1, b2, b3, b1) ∨
    decodeKey (encCols t1 b1 t2 b2 t3 b3) = (t3, t2, t1, b3, b2, b1) := by
  have q1 : (t1 * 128 + b1) / 128 = t1 := by omega
  have q2 : (t2 * 128 + b2) / 128 = t2 := by omega
  have q3 : (t3 * 128 + b3) / 128 = t3 := by omega
  have m1 : (t1 * 128 + b1) % 128 = b1 := by omega
  have m2 : (t2 * 128 + b2) % 128 = b2 := by omega
  have m3 : (t3 * 128 + b3) % 128 = b3 := by omega
  unfold encCols sort3
  split_ifs
  · left; simp only [q1, q2, q3, m1, m2, m3]; exact decodeKey_digits _ _ _ _ _ _ h1 h3 h5 h2 h4 h6
  · right; left; simp only [q1, q2, q3, m1, m2, m3]; exact decodeKey_digits _ _ _ _ _ _ h1 h5 h3 h2 h6 h4
  · right; right; left; simp only [q1, q2, q3, m1, m2, m3]; exact decodeKey_digits _ _ _ _ _ _ h5 h1 h3 h6 h2 h4
  · right; right; right; left; simp only [q1, q2, q3, m1, m2, m3]; exact decodeKey_digits _ _ _ _ _ _ h3 h1 h5 h4 h2 h6
  · right; right; right; right; left; simp only [q1, q2, q3, m1, m2, m3]
    exact decodeKey_digits _ _ _ _ _ _ h3 h5 h1 h4 h6 h2
  · right; right; right; right; right; simp only [q1, q2, q3, m1, m2, m3]
    exact decodeKey_digits _ _ _ _ _ _ h5 h3 h1 h6 h4 h2

theorem sixjSqT_encCols (t1 b1 t2 b2 t3 b3 : ℕ) (h1 : t1 < 128) (h2 : b1 < 128) (h3 : t2 < 128) (h4 : b2 < 128)
    (h5 : t3 < 128) (h6 : b3 < 128) : sixjSqT (decodeKey (encCols t1 b1 t2 b2 t3 b3)) = sixjSq t1 t2 t3 b1 b2 b3 := by
  rcases decode_encCols t1 b1 t2 b2 t3 b3 h1 h2 h3 h4 h5 h6 with H | H | H | H | H | H <;> rw [H] <;> unfold sixjSqT <;>
    simp only
  · exact sixjSq_swap23 t1 t2 t3 b1 b2 b3
  · rw [sixjSq_swap12 t1 t3 t2 b1 b3 b2, sixjSq_swap23]
  · exact sixjSq_swap12 t1 t2 t3 b1 b2 b3
  · rw [sixjSq_swap23 t2 t1 t3 b2 b1 b3, sixjSq_swap12]
  · exact sixjSq_swap13 t1 t2 t3 b1 b2 b3

theorem sixjIntT_encCols (t1 b1 t2 b2 t3 b3 : ℕ) (h1 : t1 < 128) (h2 : b1 < 128) (h3 : t2 < 128) (h4 : b2 < 128)
    (h5 : t3 < 128) (h6 : b3 < 128) : sixjIntT (decodeKey (encCols t1 b1 t2 b2 t3 b3)) = sixjInt t1 t2 t3 b1 b2 b3 := by
  rcases decode_encCols t1 b1 t2 b2 t3 b3 h1 h2 h3 h4 h5 h6 with H | H | H | H | H | H <;> rw [H] <;> unfold sixjIntT <;>
    simp only
  · exact sixjInt_swap23 t1 t2 t3 b1 b2 b3
  · rw [sixjInt_swap12 t1 t3 t2 b1 b3 b2, sixjInt_swap23]
  · exact sixjInt_swap12 t1 t2 t3 b1 b2 b3
  · rw [sixjInt_swap23 t2 t1 t3 b2 b1 b3, sixjInt_swap12]
  · exact sixjInt_swap13 t1 t2 t3 b1 b2 b3

theorem sixjSq_decodeKey (a b c d e f : ℕ) (h : a < 128 ∧ b < 128 ∧ c < 128 ∧ d < 128 ∧ e < 128 ∧ f < 128) :
    let k := decodeKey (canonKey a b c d e f)
    sixjSq k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 = sixjSq a b c d e f := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h
  show sixjSqT (decodeKey (canonKey a b c d e f)) = sixjSq a b c d e f
  unfold canonKey
  rcases min_choice (min (encCols a d b e c f) (encCols d a e b c f)) (min (encCols d a b e f c) (encCols a d e b f c))
    with H | H <;> rw [H]
  · rcases min_choice (encCols a d b e c f) (encCols d a e b c f) with H' | H' <;> rw [H']
    · exact sixjSqT_encCols a d b e c f ha hd hb he hc hf
    · rw [sixjSqT_encCols d a e b c f hd ha he hb hc hf]; exact sixjSq_flip12 a b c d e f
  · rcases min_choice (encCols d a b e f c) (encCols a d e b f c) with H' | H' <;> rw [H']
    · rw [sixjSqT_encCols d a b e f c hd ha hb he hf hc]; exact sixjSq_flip13 a b c d e f
    · rw [sixjSqT_encCols a d e b f c ha hd he hb hf hc]; exact sixjSq_flip23 a b c d e f

theorem sixjInt_decodeKey (j1 j2 j3 j4 j5 j6 : ℕ)
    (h : j1 < 128 ∧ j2 < 128 ∧ j3 < 128 ∧ j4 < 128 ∧ j5 < 128 ∧ j6 < 128) :
    let k := decodeKey (canonKey j1 j2 j3 j4 j5 j6)
    sixjInt k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 = sixjInt j1 j2 j3 j4 j5 j6 := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h
  show sixjIntT (decodeKey (canonKey j1 j2 j3 j4 j5 j6)) = sixjInt j1 j2 j3 j4 j5 j6
  unfold canonKey
  rcases min_choice (min (encCols j1 j4 j2 j5 j3 j6) (encCols j4 j1 j5 j2 j3 j6))
    (min (encCols j4 j1 j2 j5 j6 j3) (encCols j1 j4 j5 j2 j6 j3)) with H | H <;> rw [H]
  · rcases min_choice (encCols j1 j4 j2 j5 j3 j6) (encCols j4 j1 j5 j2 j3 j6) with H' | H' <;> rw [H']
    · exact sixjIntT_encCols j1 j4 j2 j5 j3 j6 ha hd hb he hc hf
    · rw [sixjIntT_encCols j4 j1 j5 j2 j3 j6 hd ha he hb hc hf]; exact sixjInt_flip12 j1 j2 j3 j4 j5 j6
  · rcases min_choice (encCols j4 j1 j2 j5 j6 j3) (encCols j1 j4 j5 j2 j6 j3) with H' | H' <;> rw [H']
    · rw [sixjIntT_encCols j4 j1 j2 j5 j6 j3 hd ha hb he hf hc]; exact sixjInt_flip13 j1 j2 j3 j4 j5 j6
    · rw [sixjIntT_encCols j1 j4 j5 j2 j6 j3 ha hd he hb hf hc]; exact sixjInt_flip23 j1 j2 j3 j4 j5 j6

/-! ## The fast evaluator of G2Num.SixJCore agrees with the definition -/

theorem fact_eq (n : ℕ) : fact n = n ! := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

theorem factTable_get {m i : ℕ} (h : i ≤ m) : (factTable m)[i]! = i ! := by
  have hs : i < (factTable m).size := by simp [factTable]; omega
  rw [getElem!_pos (factTable m) i hs]
  simp [factTable, fact_eq]

theorem list_sum_map_range {β : Type*} [AddCommMonoid β] (g : ℕ → β) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem cast_fact_div {p q : ℕ} (h : q ≤ p) : ((p ! / q ! : ℕ) : ℚ) = (p ! : ℚ) / q ! :=
  Nat.cast_div (Nat.factorial_dvd_factorial h) (by positivity)

theorem racahTermG_eq (m x1 x2 x3 x4 y1 y2 y3 zl zh z : ℕ) (hm : zh + 1 ≤ m) (hy1 : y1 ≤ m) (hy2 : y2 ≤ m)
    (hy3 : y3 ≤ m) (hz1 : zl ≤ z) (hz2 : z ≤ zh) (hx1 : x1 ≤ zl) (hx2 : x2 ≤ zl) (hx3 : x3 ≤ zl) (hx4 : x4 ≤ zl)
    (hzy1 : zh ≤ y1) (hzy2 : zh ≤ y2) (hzy3 : zh ≤ y3) :
    ((racahTermG (factTable m) x1 x2 x3 x4 y1 y2 y3 zl zh z : ℤ) : ℚ) =
      (((zh - x1)! * (zh - x2)! * (zh - x3)! * (zh - x4)! * (y1 - zl)! * (y2 - zl)! * (y3 - zl)! : ℕ) : ℚ) *
        ((-1) ^ z * ((z + 1)! : ℚ) /
          ((z - x1)! * (z - x2)! * (z - x3)! * (z - x4)! * (y1 - z)! * (y2 - z)! * (y3 - z)!)) := by
  have FT : ∀ i, i ≤ m → (factTable m)[i]! = i ! := fun i hi => factTable_get hi
  unfold racahTermG
  rw [FT (z + 1) (by omega), FT (zh - x1) (by omega), FT (z - x1) (by omega), FT (zh - x2) (by omega),
    FT (z - x2) (by omega), FT (zh - x3) (by omega), FT (z - x3) (by omega), FT (zh - x4) (by omega),
    FT (z - x4) (by omega), FT (y1 - zl) (by omega), FT (y1 - z) (by omega), FT (y2 - zl) (by omega),
    FT (y2 - z) (by omega), FT (y3 - zl) (by omega), FT (y3 - z) (by omega)]
  have c1 := cast_fact_div (show z - x1 ≤ zh - x1 by omega)
  have c2 := cast_fact_div (show z - x2 ≤ zh - x2 by omega)
  have c3 := cast_fact_div (show z - x3 ≤ zh - x3 by omega)
  have c4 := cast_fact_div (show z - x4 ≤ zh - x4 by omega)
  have c5 := cast_fact_div (show y1 - z ≤ y1 - zl by omega)
  have c6 := cast_fact_div (show y2 - z ≤ y2 - zl by omega)
  have c7 := cast_fact_div (show y3 - z ≤ y3 - zl by omega)
  have p1 : (0 : ℚ) < (z - x1)! := by positivity
  have p2 : (0 : ℚ) < (z - x2)! := by positivity
  have p3 : (0 : ℚ) < (z - x3)! := by positivity
  have p4 : (0 : ℚ) < (z - x4)! := by positivity
  have p5 : (0 : ℚ) < (y1 - z)! := by positivity
  have p6 : (0 : ℚ) < (y2 - z)! := by positivity
  have p7 : (0 : ℚ) < (y3 - z)! := by positivity
  rcases Nat.even_or_odd z with he | ho
  · have hz : z % 2 = 0 := Nat.even_iff.mp he
    simp only [hz, beq_self_eq_true, if_true, he.neg_one_pow, Int.cast_natCast, Nat.cast_mul, Int.cast_mul]
    rw [c1, c2, c3, c4, c5, c6, c7]
    field_simp
  · have hz : z % 2 = 1 := Nat.odd_iff.mp ho
    simp only [hz, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, if_false, ho.neg_one_pow, Int.cast_neg,
      Int.cast_natCast, Nat.cast_mul, Int.cast_mul]
    rw [c1, c2, c3, c4, c5, c6, c7]
    field_simp

theorem racahIntG_spec (m x1 x2 x3 x4 y1 y2 y3 : ℕ) (h1 : y1 + 1 ≤ m) (h2 : y2 + 1 ≤ m) (h3 : y3 + 1 ≤ m) :
    0 < (racahIntG (factTable m) x1 x2 x3 x4 y1 y2 y3).2 ∧
    (((racahIntG (factTable m) x1 x2 x3 x4 y1 y2 y3).1 : ℤ) : ℚ) =
      ((racahIntG (factTable m) x1 x2 x3 x4 y1 y2 y3).2 : ℚ) * rgen x1 x2 x3 x4 y1 y2 y3 := by
  have FT : ∀ i, i ≤ m → (factTable m)[i]! = i ! := fun i hi => factTable_get hi
  have hzy1 : min (min y1 y2) y3 ≤ y1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hzy2 : min (min y1 y2) y3 ≤ y2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hzy3 : min (min y1 y2) y3 ≤ y3 := min_le_right _ _
  have hx1 : x1 ≤ max (max x1 x2) (max x3 x4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx2 : x2 ≤ max (max x1 x2) (max x3 x4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx3 : x3 ≤ max (max x1 x2) (max x3 x4) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx4 : x4 ≤ max (max x1 x2) (max x3 x4) := le_trans (le_max_right _ _) (le_max_right _ _)
  generalize hzl : max (max x1 x2) (max x3 x4) = zl at hx1 hx2 hx3 hx4
  generalize hzh : min (min y1 y2) y3 = zh at hzy1 hzy2 hzy3
  have hK : (racahIntG (factTable m) x1 x2 x3 x4 y1 y2 y3).2 =
      (zh - x1)! * (zh - x2)! * (zh - x3)! * (zh - x4)! * (y1 - zl)! * (y2 - zl)! * (y3 - zl)! := by
    simp only [racahIntG, hzl, hzh]
    rw [FT (zh - x1) (by omega), FT (zh - x2) (by omega), FT (zh - x3) (by omega), FT (zh - x4) (by omega),
      FT (y1 - zl) (by omega), FT (y2 - zl) (by omega), FT (y3 - zl) (by omega)]
  have hS : (racahIntG (factTable m) x1 x2 x3 x4 y1 y2 y3).1 =
      ((List.range (zh + 1 - zl)).map (fun i => racahTermG (factTable m) x1 x2 x3 x4 y1 y2 y3 zl zh (zl + i))).sum := by
    simp only [racahIntG, hzl, hzh]
  refine ⟨by rw [hK]; positivity, ?_⟩
  rw [hS, hK, list_sum_map_range, Int.cast_sum, ← Finset.sum_Ico_eq_sum_range (fun z =>
    ((racahTermG (factTable m) x1 x2 x3 x4 y1 y2 y3 zl zh z : ℤ) : ℚ)) zl (zh + 1)]
  unfold rgen
  rw [hzl, hzh, Finset.mul_sum, Finset.Ico_add_one_right_eq_Icc]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  rw [Finset.mem_Icc] at hz
  rw [racahTermG_eq m x1 x2 x3 x4 y1 y2 y3 zl zh z (by omega) (by omega) (by omega) (by omega) hz.1 hz.2 hx1 hx2 hx3 hx4
    hzy1 hzy2 hzy3]

theorem racahInt_spec (m a b c d e f : ℕ) (hm : a + b + c + d + e + f + 2 ≤ m) :
    0 < (racahInt (factTable m) a b c d e f).2 ∧
    (((racahInt (factTable m) a b c d e f).1 : ℤ) : ℚ) =
      ((racahInt (factTable m) a b c d e f).2 : ℚ) * racahSum a b c d e f := by
  rw [racahSum_eq_rgen]
  exact racahIntG_spec m _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem sixjSqQ_spec (m a b c d e f : ℕ) (hm : a + b + c + d + e + f + 2 ≤ m) :
    let r := sixjSqQ (factTable m) a b c d e f
    0 < r.2 ∧ (r.1 : ℚ) / r.2 = sixjSq a b c d e f := by
  intro r
  have FT : ∀ i, i ≤ m → (factTable m)[i]! = i ! := fun i hi => factTable_get hi
  obtain ⟨hK, hS⟩ := racahInt_spec m a b c d e f hm
  generalize hSd : (racahInt (factTable m) a b c d e f).1 = S at hS
  generalize hKd : (racahInt (factTable m) a b c d e f).2 = K at hK hS
  by_cases hT : triad a b c ∧ triad a e f ∧ triad d b f ∧ triad d e c
  · have hB : (triadB a b c && triadB a e f && triadB d b f && triadB d e c) = true := by
      simp only [Bool.and_eq_true, triadB_iff]; exact ⟨⟨⟨hT.1, hT.2.1⟩, hT.2.2.1⟩, hT.2.2.2⟩
    simp only [r, sixjSqQ, hB, if_true, hSd, hKd]
    simp (disch := omega) only [FT]
    have hK' : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    refine ⟨mul_pos (by positivity) (mul_pos hK hK), ?_⟩
    rw [sixjSq, if_pos hT]
    unfold delta2
    have hR : racahSum a b c d e f = (S : ℚ) / K := by rw [hS]; field_simp
    rw [hR]
    push_cast
    simp only [Nat.cast_natAbs, Int.cast_abs, abs_mul_abs_self]
    field_simp
  · have hB : (triadB a b c && triadB a e f && triadB d b f && triadB d e c) = false := by
      cases h : (triadB a b c && triadB a e f && triadB d b f && triadB d e c) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, triadB_iff] at h
        exact hT ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    simp only [r, sixjSqQ, hB, Bool.false_eq_true, if_false]
    rw [sixjSq, if_neg hT]
    norm_num

theorem ceil_div_eq (x n : ℕ) (hn : 0 < n) : ⌈((x : ℚ) / n)⌉₊ = (x + n - 1) / n := by
  have h1 := Nat.lt_div_mul_add (a := x + n - 1) hn
  have h2 := Nat.div_mul_le_self (x + n - 1) n
  generalize hk : (x + n - 1) / n = k at h1 h2 ⊢
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hn']
    have : x ≤ k * n := by
      generalize k * n = Y at h1
      omega
    exact_mod_cast this
  · by_contra hlt
    push_neg at hlt
    have h3 : ⌈((x : ℚ) / n)⌉₊ ≤ k - 1 := by omega
    rw [Nat.ceil_le, div_le_iff₀ hn'] at h3
    have h4 : x ≤ (k - 1) * n := by exact_mod_cast h3
    rw [Nat.sub_mul, one_mul] at h4
    have hk1 : 1 ≤ k := by omega
    have hY : n ≤ k * n := by nlinarith
    generalize k * n = Y at h1 h2 h4 hY
    omega

theorem sixjSqP_spec (m P a b c d e f : ℕ) (hm : a + b + c + d + e + f + 2 ≤ m) :
    let r := sixjSqP (factTable m) P a b c d e f
    r.1 = ⌊sixjSq a b c d e f * 2 ^ P⌋₊ ∧ r.2 = ⌈sixjSq a b c d e f * 2 ^ P⌉₊ := by
  intro r
  have hq := sixjSqQ_spec m a b c d e f hm
  simp only at hq
  obtain ⟨hpos, heq⟩ := hq
  have hv : sixjSq a b c d e f * 2 ^ P =
      (((sixjSqQ (factTable m) a b c d e f).1 * 2 ^ P : ℕ) : ℚ) / ((sixjSqQ (factTable m) a b c d e f).2 : ℚ) := by
    rw [← heq]; push_cast; ring
  rw [hv]
  constructor
  · rw [Nat.floor_div_eq_div]; rfl
  · rw [ceil_div_eq _ _ hpos]; rfl

end G2Num.SixJ
