/-
G2Num.DI: verified fixed-point dyadic interval arithmetic, evaluable by the kernel (`decide +kernel`).

An interval at precision P is a pair of integers (lo, hi); it stands for the real interval [lo / 2^P, hi / 2^P].
Membership is stated without division: `I.mem P x` iff lo ≤ x * 2^P ≤ hi.
Every operation is structural (no well-founded recursion, no `Nat.rec` on large literals), so the kernel evaluates
it with GMP arithmetic on literals. Every operation has a soundness theorem: if the arguments contain x (and y),
the result contains the real result. Rounding is outward (floor for lower ends, ceiling for upper ends).
No mathematics of the paper is used here; this is library code for the certified-numerics backbone (S4-S7).
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace G2Num

/-! ### Scale and directed division -/

/-- 2^P as an integer, computed through `Nat.pow` (a GMP primitive of the kernel). -/
def sc (P : ℕ) : ℤ := ((2 ^ P : ℕ) : ℤ)

theorem sc_pos (P : ℕ) : 0 < sc P := by
  unfold sc
  positivity

theorem sc_cast (P : ℕ) : ((sc P : ℤ) : ℝ) = (2 : ℝ) ^ P := by
  unfold sc
  push_cast
  ring

theorem two_pow_pos (P : ℕ) : (0 : ℝ) < 2 ^ P := by positivity

/-- floor (x / 2^P) -/
def fdv (P : ℕ) (x : ℤ) : ℤ := x / sc P

/-- ceiling (x / 2^P) -/
def cdv (P : ℕ) (x : ℤ) : ℤ := -((-x) / sc P)

theorem fdv_mul_le (P : ℕ) (x : ℤ) : fdv P x * sc P ≤ x :=
  Int.ediv_mul_le x (ne_of_gt (sc_pos P))

theorem le_cdv_mul (P : ℕ) (x : ℤ) : x ≤ cdv P x * sc P := by
  have h := Int.ediv_mul_le (-x) (ne_of_gt (sc_pos P))
  have e : cdv P x * sc P = -((-x) / sc P * sc P) := by unfold cdv; ring
  rw [e]
  linarith

theorem fdv_le (P : ℕ) (x : ℤ) : ((fdv P x : ℤ) : ℝ) * 2 ^ P ≤ (x : ℝ) := by
  have h : ((fdv P x * sc P : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast fdv_mul_le P x
  rwa [Int.cast_mul, sc_cast] at h

theorem le_cdv (P : ℕ) (x : ℤ) : (x : ℝ) ≤ ((cdv P x : ℤ) : ℝ) * 2 ^ P := by
  have h : (x : ℝ) ≤ ((cdv P x * sc P : ℤ) : ℝ) := by exact_mod_cast le_cdv_mul P x
  rwa [Int.cast_mul, sc_cast] at h

/-! ### Intervals -/

/-- A dyadic interval: the real interval [lo / 2^P, hi / 2^P] at the precision P of the computation. -/
structure DI where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

namespace DI

/-- membership: lo ≤ x * 2^P ≤ hi -/
def mem (P : ℕ) (I : DI) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * 2 ^ P ∧ x * 2 ^ P ≤ (I.hi : ℝ)

theorem mem_iff_div (P : ℕ) (I : DI) (x : ℝ) :
    I.mem P x ↔ (I.lo : ℝ) / 2 ^ P ≤ x ∧ x ≤ (I.hi : ℝ) / 2 ^ P := by
  have h := two_pow_pos P
  unfold mem
  rw [div_le_iff₀ h, le_div_iff₀ h]

/-! #### Addition, negation, subtraction -/

def add (a b : DI) : DI := ⟨a.lo + b.lo, a.hi + b.hi⟩

theorem mem_add {P : ℕ} {a b : DI} {x y : ℝ} (ha : a.mem P x) (hb : b.mem P y) :
    (a.add b).mem P (x + y) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  unfold mem add
  push_cast
  rw [add_mul]
  constructor <;> linarith

def neg (a : DI) : DI := ⟨-a.hi, -a.lo⟩

theorem mem_neg {P : ℕ} {a : DI} {x : ℝ} (ha : a.mem P x) : a.neg.mem P (-x) := by
  obtain ⟨h1, h2⟩ := ha
  unfold mem neg
  push_cast
  rw [neg_mul]
  constructor <;> linarith

def sub (a b : DI) : DI := ⟨a.lo - b.hi, a.hi - b.lo⟩

theorem mem_sub {P : ℕ} {a b : DI} {x y : ℝ} (ha : a.mem P x) (hb : b.mem P y) :
    (a.sub b).mem P (x - y) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  unfold mem sub
  push_cast
  rw [sub_mul]
  constructor <;> linarith

/-! #### Multiplication -/

/-- the product of a point of [a, b] and a point of [c, d] lies between the least and the greatest corner product -/
theorem corner {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hy),
        le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hy),
        le_trans (mul_le_mul_of_nonpos_right hx1 hy) (le_max_left _ _)⟩
  have h2 : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    intro u
    rcases le_total 0 u with hu | hu
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hu),
        le_trans (mul_le_mul_of_nonneg_left hy2 hu) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 hu),
        le_trans (mul_le_mul_of_nonpos_left hy1 hu) (le_max_left _ _)⟩
  obtain ⟨ha1, ha2⟩ := h2 a
  obtain ⟨hb1, hb2⟩ := h2 b
  constructor
  · exact le_trans (le_min (le_trans (min_le_left _ _) ha1) (le_trans (min_le_right _ _) hb1)) h1.1
  · exact le_trans h1.2 (max_le (le_trans ha2 (le_max_left _ _)) (le_trans hb2 (le_max_right _ _)))

def mul (P : ℕ) (a b : DI) : DI :=
  ⟨fdv P (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))),
   cdv P (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))⟩

theorem mem_mul {P : ℕ} {a b : DI} {x y : ℝ} (ha : a.mem P x) (hb : b.mem P y) :
    (a.mul P b).mem P (x * y) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  have hS := two_pow_pos P
  have hc := corner h1 h2 h3 h4
  have key : x * 2 ^ P * (y * 2 ^ P) = x * y * 2 ^ P * 2 ^ P := by ring
  rw [key] at hc
  unfold mem mul
  constructor
  · have hf := fdv_le P (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))
    push_cast at hf
    exact le_of_mul_le_mul_right (le_trans hf hc.1) hS
  · have hf := le_cdv P (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
    push_cast at hf
    exact le_of_mul_le_mul_right (le_trans hc.2 hf) hS

/-! #### Square (tighter than `mul a a` on intervals that contain 0) -/

def sq (P : ℕ) (a : DI) : DI :=
  if 0 ≤ a.lo then ⟨fdv P (a.lo * a.lo), cdv P (a.hi * a.hi)⟩
  else if a.hi ≤ 0 then ⟨fdv P (a.hi * a.hi), cdv P (a.lo * a.lo)⟩
  else ⟨0, cdv P (max (a.lo * a.lo) (a.hi * a.hi))⟩

theorem mem_sq {P : ℕ} {a : DI} {x : ℝ} (ha : a.mem P x) : (a.sq P).mem P (x ^ 2) := by
  obtain ⟨h1, h2⟩ := ha
  have hS := two_pow_pos P
  have key : x ^ 2 * 2 ^ P * 2 ^ P = (x * 2 ^ P) * (x * 2 ^ P) := by ring
  unfold mem sq
  split_ifs with c1 c2
  · have c1' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast c1
    have hlo : (a.lo : ℝ) * a.lo ≤ (x * 2 ^ P) * (x * 2 ^ P) := mul_le_mul h1 h1 c1' (le_trans c1' h1)
    have hhi : (x * 2 ^ P) * (x * 2 ^ P) ≤ (a.hi : ℝ) * a.hi :=
      mul_le_mul h2 h2 (le_trans c1' h1) (le_trans (le_trans c1' h1) h2)
    constructor
    · have hf := fdv_le P (a.lo * a.lo)
      push_cast at hf
      exact le_of_mul_le_mul_right (by rw [key]; exact le_trans hf hlo) hS
    · have hf := le_cdv P (a.hi * a.hi)
      push_cast at hf
      exact le_of_mul_le_mul_right (by rw [key]; exact le_trans hhi hf) hS
  · have c2' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast c2
    have hX : x * 2 ^ P ≤ 0 := le_trans h2 c2'
    have hlo : (a.hi : ℝ) * a.hi ≤ (x * 2 ^ P) * (x * 2 ^ P) := by nlinarith
    have hhi : (x * 2 ^ P) * (x * 2 ^ P) ≤ (a.lo : ℝ) * a.lo := by nlinarith
    constructor
    · have hf := fdv_le P (a.hi * a.hi)
      push_cast at hf
      exact le_of_mul_le_mul_right (by rw [key]; exact le_trans hf hlo) hS
    · have hf := le_cdv P (a.lo * a.lo)
      push_cast at hf
      exact le_of_mul_le_mul_right (by rw [key]; exact le_trans hhi hf) hS
  · constructor
    · push_cast
      positivity
    · have hf := le_cdv P (max (a.lo * a.lo) (a.hi * a.hi))
      push_cast at hf
      have hhi : (x * 2 ^ P) * (x * 2 ^ P) ≤ max ((a.lo : ℝ) * a.lo) ((a.hi : ℝ) * a.hi) := by
        rcases le_total 0 (x * 2 ^ P) with hX | hX
        · exact le_trans (mul_le_mul h2 h2 hX (le_trans hX h2)) (le_max_right _ _)
        · exact le_trans (by nlinarith) (le_max_left _ _)
      exact le_of_mul_le_mul_right (by rw [key]; exact le_trans hhi hf) hS

/-! #### Natural powers -/

/-- the point interval of 1 -/
def one (P : ℕ) : DI := ⟨sc P, sc P⟩

theorem mem_one (P : ℕ) : (one P).mem P 1 := by
  unfold mem one
  rw [sc_cast, one_mul]
  exact ⟨le_refl _, le_refl _⟩

def pow (P : ℕ) (a : DI) : ℕ → DI
  | 0 => one P
  | n + 1 => mul P (pow P a n) a

theorem mem_pow {P : ℕ} {a : DI} {x : ℝ} (ha : a.mem P x) : ∀ n : ℕ, (a.pow P n).mem P (x ^ n)
  | 0 => by rw [pow_zero]; exact mem_one P
  | n + 1 => by rw [pow_succ]; exact mem_mul (mem_pow ha n) ha

/-! #### Reciprocal -/

/-- reciprocal of a positive interval: [floor(4^P / hi), ceil(4^P / lo)] -/
def invPos (P : ℕ) (a : DI) : DI := ⟨(sc P * sc P) / a.hi, -((-(sc P * sc P)) / a.lo)⟩

theorem mem_invPos {P : ℕ} {a : DI} {x : ℝ} (hpos : 0 < a.lo) (ha : a.mem P x) :
    (a.invPos P).mem P x⁻¹ := by
  obtain ⟨h1, h2⟩ := ha
  have hS := two_pow_pos P
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast hpos
  have hX : 0 < x * 2 ^ P := lt_of_lt_of_le hlo h1
  have hx : 0 < x := by
    by_contra hneg
    push_neg at hneg
    have : x * 2 ^ P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hS)
    linarith
  have hhi : (0 : ℝ) < a.hi := lt_of_lt_of_le hX h2
  have hhiZ : 0 < a.hi := by exact_mod_cast hhi
  -- x⁻¹ * 2^P = (2^P * 2^P) / (x * 2^P)
  have e : x⁻¹ * 2 ^ P = (2 ^ P * 2 ^ P) / (x * 2 ^ P) := by field_simp
  unfold mem invPos
  rw [e]
  constructor
  · -- q := S² / hi, q * hi ≤ S², so q * X ≤ S²
    have hq : (sc P * sc P) / a.hi * a.hi ≤ sc P * sc P := Int.ediv_mul_le _ (ne_of_gt hhiZ)
    have hq' : (((sc P * sc P) / a.hi : ℤ) : ℝ) * a.hi ≤ 2 ^ P * 2 ^ P := by
      have := (Int.cast_le (R := ℝ)).mpr hq
      push_cast [sc_cast] at this
      simpa [sc_cast] using this
    rw [le_div_iff₀ hX]
    rcases le_total (((sc P * sc P) / a.hi : ℤ) : ℝ) 0 with hq0 | hq0
    · have : (((sc P * sc P) / a.hi : ℤ) : ℝ) * (x * 2 ^ P) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hq0 (le_of_lt hX)
      nlinarith
    · nlinarith
  · have hc : (-(sc P * sc P)) / a.lo * a.lo ≤ -(sc P * sc P) := Int.ediv_mul_le _ (ne_of_gt hpos)
    have hc' : (((-(sc P * sc P)) / a.lo : ℤ) : ℝ) * a.lo ≤ -(2 ^ P * 2 ^ P) := by
      have := (Int.cast_le (R := ℝ)).mpr hc
      push_cast [sc_cast] at this
      simpa [sc_cast] using this
    rw [div_le_iff₀ hX]
    push_cast
    -- c := -q', c * lo ≥ S² > 0, so c > 0 and c * X ≥ c * lo ≥ S²
    have hcpos : 0 < -(((-(sc P * sc P)) / a.lo : ℤ) : ℝ) := by
      by_contra hneg
      push_neg at hneg
      have : -(((-(sc P * sc P)) / a.lo : ℤ) : ℝ) * a.lo ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hlo)
      nlinarith
    nlinarith

def inv (P : ℕ) (a : DI) : Option DI :=
  if 0 < a.lo then some (a.invPos P)
  else if a.hi < 0 then some (a.neg.invPos P).neg
  else none

theorem mem_inv {P : ℕ} {a I : DI} {x : ℝ} (ha : a.mem P x) (h : a.inv P = some I) : I.mem P x⁻¹ := by
  unfold inv at h
  split_ifs at h with c1 c2
  · cases h
    exact mem_invPos c1 ha
  · cases h
    have hn : 0 < a.neg.lo := by unfold neg; simp only; omega
    have := mem_neg (mem_invPos hn (mem_neg ha))
    rwa [inv_neg, neg_neg] at this

/-! #### Square root (Real.sqrt, which is 0 on negative numbers) -/

/-- bisection for a bit length: some k in (lo, hi] with n < 2^k (fuel-bounded; only a starting point) -/
def blSearch : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, hi => hi
  | f + 1, n, lo, hi =>
    if hi ≤ lo + 1 then hi else
      if n < 2 ^ ((lo + hi) / 2) then blSearch f n lo ((lo + hi) / 2) else blSearch f n ((lo + hi) / 2) hi

/-- Newton's iteration for the integer square root, from above (fuel-bounded; the result is checked below) -/
def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if x = 0 then 0 else
      if (x + n / x) / 2 < x then newton f n ((x + n / x) / 2) else x

/-- an integer square root candidate (correctness is not needed: `sqrtLo`, `sqrtHi` check it) -/
def isqrt (n : ℕ) : ℕ := newton 64 n (2 ^ (blSearch 64 n 0 65536 / 2 + 1))

/-- some s with s * s ≤ n -/
def sqrtLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0

/-- some t with n ≤ t * t -/
def sqrtHi (n : ℕ) : ℕ :=
  if n ≤ isqrt n * isqrt n then isqrt n
  else if n ≤ (isqrt n + 1) * (isqrt n + 1) then isqrt n + 1 else n + 1

theorem sqrtLo_sq (n : ℕ) : sqrtLo n * sqrtLo n ≤ n := by
  unfold sqrtLo
  split_ifs with h
  · exact h
  · simp

theorem sqrtHi_sq (n : ℕ) : n ≤ sqrtHi n * sqrtHi n := by
  unfold sqrtHi
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · nlinarith

def sqrt (P : ℕ) (a : DI) : DI :=
  ⟨((sqrtLo (a.lo.toNat * 2 ^ P) : ℕ) : ℤ), ((sqrtHi (a.hi.toNat * 2 ^ P) : ℕ) : ℤ)⟩

theorem mem_sqrt {P : ℕ} {a : DI} {x : ℝ} (ha : a.mem P x) : (a.sqrt P).mem P (Real.sqrt x) := by
  obtain ⟨h1, h2⟩ := ha
  have hS := two_pow_pos P
  unfold mem sqrt
  simp only [Int.cast_natCast]
  constructor
  · -- s * s ≤ lo⁺ * 2^P ≤ x * 4^P, hence s ≤ sqrt(x) * 2^P
    set s : ℕ := sqrtLo (a.lo.toNat * 2 ^ P)
    have hs : ((s : ℕ) : ℝ) * s ≤ ((a.lo.toNat : ℕ) : ℝ) * 2 ^ P := by
      have := sqrtLo_sq (a.lo.toNat * 2 ^ P)
      exact_mod_cast this
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    rcases le_total a.lo 0 with hl | hl
    · have : a.lo.toNat = 0 := Int.toNat_of_nonpos hl
      rw [this] at hs
      simp at hs
      have hs' : (s : ℝ) = 0 := by nlinarith
      rw [hs']
      positivity
    · have e : ((a.lo.toNat : ℕ) : ℝ) = (a.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hl
      rw [e] at hs
      have hlo0 : (0 : ℝ) ≤ a.lo := by exact_mod_cast hl
      have hx0 : 0 ≤ x := by
        have : 0 ≤ x * 2 ^ P := le_trans hlo0 h1
        exact nonneg_of_mul_nonneg_left this hS
      -- (s / 2^P)^2 ≤ x
      have hsq : ((s : ℝ) / 2 ^ P) ^ 2 ≤ x := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have : (a.lo : ℝ) * 2 ^ P ≤ x * 2 ^ P * 2 ^ P := mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
        nlinarith
      have := Real.le_sqrt_of_sq_le hsq
      rwa [div_le_iff₀ hS] at this
  · set t : ℕ := sqrtHi (a.hi.toNat * 2 ^ P)
    have ht : ((a.hi.toNat : ℕ) : ℝ) * 2 ^ P ≤ ((t : ℕ) : ℝ) * t := by
      have := sqrtHi_sq (a.hi.toNat * 2 ^ P)
      exact_mod_cast this
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hhi : x * 2 ^ P ≤ ((a.hi.toNat : ℕ) : ℝ) := by
      have : (a.hi : ℝ) ≤ ((a.hi.toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat a.hi
      linarith
    -- sqrt x ≤ t / 2^P since x ≤ (t / 2^P)^2
    have hle : Real.sqrt x ≤ (t : ℝ) / 2 ^ P := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : x * 2 ^ P * 2 ^ P ≤ ((a.hi.toNat : ℕ) : ℝ) * 2 ^ P := mul_le_mul_of_nonneg_right hhi (le_of_lt hS)
      nlinarith
    rwa [le_div_iff₀ hS] at hle

/-! #### Rational constants -/

/-- the interval [floor(n 2^P / d), ceil(n 2^P / d)] of n / d (d > 0) -/
def ofFrac (P : ℕ) (n : ℤ) (d : ℕ) : DI := ⟨(n * sc P) / (d : ℤ), -((-(n * sc P)) / (d : ℤ))⟩

theorem mem_ofFrac {P : ℕ} {n : ℤ} {d : ℕ} (hd : 0 < d) : (ofFrac P n d).mem P ((n : ℝ) / d) := by
  have hS := two_pow_pos P
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold mem ofFrac
  constructor
  · have hq : (n * sc P) / (d : ℤ) * (d : ℤ) ≤ n * sc P := Int.ediv_mul_le _ (ne_of_gt hdZ)
    have hq' : (((n * sc P) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ (n : ℝ) * 2 ^ P := by
      have := (Int.cast_le (R := ℝ)).mpr hq
      push_cast [sc_cast] at this
      simpa [sc_cast] using this
    rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
    exact hq'
  · have hq : (-(n * sc P)) / (d : ℤ) * (d : ℤ) ≤ -(n * sc P) := Int.ediv_mul_le _ (ne_of_gt hdZ)
    have hq' : (((-(n * sc P)) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤ -((n : ℝ) * 2 ^ P) := by
      have := (Int.cast_le (R := ℝ)).mpr hq
      push_cast [sc_cast] at this
      simpa [sc_cast] using this
    rw [div_mul_eq_mul_div, div_le_iff₀ hdR]
    push_cast
    linarith

/-! #### Checks against rational bounds (Bool, for `decide +kernel`) -/

/-- cn / cd ≤ lo / 2^P -/
def geQ (P : ℕ) (I : DI) (cn : ℤ) (cd : ℕ) : Bool := decide (cn * sc P ≤ I.lo * (cd : ℤ))

/-- hi / 2^P ≤ cn / cd -/
def leQ (P : ℕ) (I : DI) (cn : ℤ) (cd : ℕ) : Bool := decide (I.hi * (cd : ℤ) ≤ cn * sc P)

theorem geQ_sound {P : ℕ} {I : DI} {cn : ℤ} {cd : ℕ} {x : ℝ} (hd : 0 < cd) (h : I.geQ P cn cd = true)
    (hx : I.mem P x) : (cn : ℝ) / cd ≤ x := by
  unfold geQ at h
  have h' : cn * sc P ≤ I.lo * (cd : ℤ) := of_decide_eq_true h
  have h'' : (cn : ℝ) * 2 ^ P ≤ (I.lo : ℝ) * (cd : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr h'
    push_cast [sc_cast] at this
    simpa [sc_cast] using this
  have hdR : (0 : ℝ) < (cd : ℝ) := by exact_mod_cast hd
  have hS := two_pow_pos P
  rw [div_le_iff₀ hdR]
  have := hx.1
  have h3 : (cn : ℝ) * 2 ^ P ≤ x * 2 ^ P * cd := le_trans h'' (mul_le_mul_of_nonneg_right this (le_of_lt hdR))
  have h4 : (cn : ℝ) * 2 ^ P ≤ x * cd * 2 ^ P := by linarith [h3]
  exact le_of_mul_le_mul_right h4 hS

theorem leQ_sound {P : ℕ} {I : DI} {cn : ℤ} {cd : ℕ} {x : ℝ} (hd : 0 < cd) (h : I.leQ P cn cd = true)
    (hx : I.mem P x) : x ≤ (cn : ℝ) / cd := by
  unfold leQ at h
  have h' : I.hi * (cd : ℤ) ≤ cn * sc P := of_decide_eq_true h
  have h'' : (I.hi : ℝ) * (cd : ℝ) ≤ (cn : ℝ) * 2 ^ P := by
    have := (Int.cast_le (R := ℝ)).mpr h'
    push_cast [sc_cast] at this
    simpa [sc_cast] using this
  have hdR : (0 : ℝ) < (cd : ℝ) := by exact_mod_cast hd
  have hS := two_pow_pos P
  rw [le_div_iff₀ hdR]
  have := hx.2
  have h3 : x * 2 ^ P * cd ≤ (cn : ℝ) * 2 ^ P := le_trans (mul_le_mul_of_nonneg_right this (le_of_lt hdR)) h''
  have h4 : x * cd * 2 ^ P ≤ (cn : ℝ) * 2 ^ P := by linarith [h3]
  exact le_of_mul_le_mul_right h4 hS

end DI

end G2Num
