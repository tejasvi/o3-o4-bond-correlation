/- generated from G2Num.SISoundS4c (ce5212a6..., unchanged up to the renames S4c -> S3c of the core module, the
namespace and the module names; 8 renames). Its own header follows. -/
/- generated from G2Num.SISoundS4 (a9400d4f..., unchanged up to the namespace and, in TMExtra, the margin steps) -/
/- generated from G2Num.SISound4 (93938a23..., unchanged): namespace G2Num.PilotS3c, import G2Num.PilotSmallJ3c -/
/-
G2Num.SISoundS3c (kernel-only): real semantics of the scalar intervals SI of the replay program G2Num.PilotSmallJ3c and the soundness
of its basic interval operations (L4, first layer of the TM soundness). `a.Mem x` means a.lo ≤ x 2^Q ≤ a.hi (Q = 512). Every lemma
says: if the inputs enclose x (and y), the output encloses the real result. Nothing in G2Num.PilotSmallJ3c changes.
-/
import Mathlib.Tactic
import G2Num.PilotSmallJ3c

namespace G2Num.PilotS3c

/-- real semantics of a scalar interval at scale 2^Q -/
def SI.Mem (a : SI) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x * 2 ^ Q ∧ x * 2 ^ Q ≤ (a.hi : ℝ)

theorem fdiv_le (x d : ℤ) (hd : 0 < d) : ((fdiv x d : ℤ) : ℝ) ≤ (x : ℝ) / d := by
  unfold fdiv
  have h := Int.ediv_mul_le x (ne_of_gt hd)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast h

theorem le_cdiv (x d : ℤ) (hd : 0 < d) : (x : ℝ) / d ≤ ((cdiv x d : ℤ) : ℝ) := by
  have h := fdiv_le (-x) d hd
  unfold fdiv at h
  unfold cdiv
  push_cast at h ⊢
  have e : (-(x : ℝ)) / d = -((x : ℝ) / d) := by ring
  linarith

theorem SQ_pos : (0 : ℤ) < SQ := by unfold SQ; positivity

theorem SQ_cast : ((SQ : ℤ) : ℝ) = (2 : ℝ) ^ Q := by
  unfold SQ
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem fdQ_le (p : ℤ) : ((fdQ p : ℤ) : ℝ) ≤ (p : ℝ) / 2 ^ Q := by
  have h := fdiv_le p SQ SQ_pos
  rw [SQ_cast] at h
  exact h

theorem le_cdQ (p : ℤ) : (p : ℝ) / 2 ^ Q ≤ ((cdQ p : ℤ) : ℝ) := by
  have h := le_cdiv p SQ SQ_pos
  rw [SQ_cast] at h
  exact h

theorem between_mul (c : ℝ) {t p q : ℝ} (h1 : p ≤ t) (h2 : t ≤ q) :
    min (c * p) (c * q) ≤ c * t ∧ c * t ≤ max (c * p) (c * q) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h1 hc),
      le_trans (mul_le_mul_of_nonneg_left h2 hc) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h2 hc),
      le_trans (mul_le_mul_of_nonpos_left h1 hc) (le_max_left _ _)⟩

/-- a product over a box lies between the smallest and the largest corner product -/
theorem mul_mem_corners {u v a1 a2 b1 b2 : ℝ} (hu1 : a1 ≤ u) (hu2 : u ≤ a2) (hv1 : b1 ≤ v) (hv2 : v ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v ∧
    u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  obtain ⟨l1, r1⟩ := between_mul v hu1 hu2
  obtain ⟨l2, r2⟩ := between_mul a1 hv1 hv2
  obtain ⟨l3, r3⟩ := between_mul a2 hv1 hv2
  rw [mul_comm v u, mul_comm v a1, mul_comm v a2] at l1 r1
  exact ⟨le_trans (min_le_min l2 l3) l1, le_trans r1 (max_le_max r2 r3)⟩

/-- a quotient over a box with a positive denominator lies between the extreme corner quotients -/
theorem div_mem_corners {u v a1 a2 b1 b2 : ℝ} (hu1 : a1 ≤ u) (hu2 : u ≤ a2) (hv1 : b1 ≤ v) (hv2 : v ≤ b2) (hb : 0 < b1) :
    min (min (a1 / b1) (a1 / b2)) (min (a2 / b1) (a2 / b2)) ≤ u / v ∧
    u / v ≤ max (max (a1 / b1) (a1 / b2)) (max (a2 / b1) (a2 / b2)) := by
  have hv : 0 < v := lt_of_lt_of_le hb hv1
  have hb2 : 0 < b2 := lt_of_lt_of_le hv hv2
  have hi1 : b2⁻¹ ≤ v⁻¹ := inv_anti₀ hv hv2
  have hi2 : v⁻¹ ≤ b1⁻¹ := inv_anti₀ hb hv1
  obtain ⟨l1, _⟩ := between_mul a1 hi1 hi2
  obtain ⟨_, r2⟩ := between_mul a2 hi1 hi2
  simp only [← div_eq_mul_inv] at l1 r2
  rw [min_comm] at l1
  rw [max_comm] at r2
  have hl : a1 / v ≤ u / v := div_le_div_of_nonneg_right hu1 hv.le
  have hr : u / v ≤ a2 / v := div_le_div_of_nonneg_right hu2 hv.le
  exact ⟨le_trans (le_trans (min_le_left _ _) l1) hl, le_trans hr (le_trans r2 (le_max_right _ _))⟩

namespace SI

theorem mem_pt (v : ℤ) : (SI.pt v).Mem ((v : ℝ) / 2 ^ Q) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have e : (v : ℝ) / 2 ^ Q * 2 ^ Q = v := by field_simp
  exact ⟨le_of_eq e.symm, le_of_eq e⟩

theorem mem_ofInt (n : ℤ) : (SI.ofInt n).Mem n := by
  refine ⟨?_, ?_⟩ <;> simp [SI.ofInt, SQ_cast]

theorem mem_add {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (SI.add a b).Mem (x + y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩ <;> simp only [SI.add, Int.cast_add] <;> nlinarith

theorem mem_neg {a : SI} {x : ℝ} (ha : a.Mem x) : (SI.neg a).Mem (-x) := by
  obtain ⟨ha1, ha2⟩ := ha
  refine ⟨?_, ?_⟩ <;> simp only [SI.neg, Int.cast_neg] <;> nlinarith

theorem mem_sub {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (SI.sub a b).Mem (x - y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩ <;> simp only [SI.sub, Int.cast_sub] <;> nlinarith

theorem mem_mul {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (SI.mul a b).Mem (x * y) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have key : x * y * 2 ^ Q = (x * 2 ^ Q) * (y * 2 ^ Q) / 2 ^ Q := by field_simp
  unfold SI.mul
  split_ifs with hpt
  · have hp : a.lo = a.hi ∧ b.lo = b.hi := by simpa using hpt
    have hx : x * 2 ^ Q = (a.lo : ℝ) := by
      have h2 := ha.2
      rw [← hp.1] at h2
      exact le_antisymm h2 ha.1
    have hy : y * 2 ^ Q = (b.lo : ℝ) := by
      have h2 := hb.2
      rw [← hp.2] at h2
      exact le_antisymm h2 hb.1
    have k2 : x * y * 2 ^ Q = ((a.lo * b.lo : ℤ) : ℝ) / 2 ^ Q := by rw [key, hx, hy, Int.cast_mul]
    exact ⟨by rw [k2]; exact fdQ_le _, by rw [k2]; exact le_cdQ _⟩
  · obtain ⟨c1, c2⟩ := mul_mem_corners ha.1 ha.2 hb.1 hb.2
    refine ⟨?_, ?_⟩
    · calc (((fdQ (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))) : ℤ) : ℝ)
          ≤ ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / 2 ^ Q := fdQ_le _
        _ = min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi)) (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) / 2 ^ Q := by
          push_cast; rfl
        _ ≤ (x * 2 ^ Q) * (y * 2 ^ Q) / 2 ^ Q := by gcongr
        _ = x * y * 2 ^ Q := key.symm
    · calc x * y * 2 ^ Q = (x * 2 ^ Q) * (y * 2 ^ Q) / 2 ^ Q := key
        _ ≤ max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi)) (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) / 2 ^ Q := by
          gcongr
        _ = ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / 2 ^ Q := by
          push_cast; rfl
        _ ≤ _ := le_cdQ _

theorem mem_smulN (n : ℤ) {a : SI} {x : ℝ} (ha : a.Mem x) : (SI.smulN n a).Mem (n * x) := by
  obtain ⟨ha1, ha2⟩ := ha
  unfold SI.smulN
  split_ifs with hn
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_mul]
    · nlinarith [mul_le_mul_of_nonneg_left ha1 hn']
    · nlinarith [mul_le_mul_of_nonneg_left ha2 hn']
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hn))
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_mul]
    · nlinarith [mul_le_mul_of_nonpos_left ha2 hn']
    · nlinarith [mul_le_mul_of_nonpos_left ha1 hn']

theorem mem_divN {a : SI} {x : ℝ} (n : ℤ) (hn : 0 < n) (ha : a.Mem x) : (SI.divN a n).Mem (x / n) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : x / n * 2 ^ Q = x * 2 ^ Q / n := by ring
  refine ⟨?_, ?_⟩
  · show ((fdiv a.lo n : ℤ) : ℝ) ≤ x / n * 2 ^ Q
    rw [e]
    exact le_trans (fdiv_le a.lo n hn) (div_le_div_of_nonneg_right ha1 hn'.le)
  · show x / n * 2 ^ Q ≤ ((cdiv a.hi n : ℤ) : ℝ)
    rw [e]
    exact le_trans (div_le_div_of_nonneg_right ha2 hn'.le) (le_cdiv a.hi n hn)

theorem mem_hull_left {a : SI} (b : SI) {x : ℝ} (ha : a.Mem x) : (SI.hull a b).Mem x := by
  obtain ⟨ha1, ha2⟩ := ha
  refine ⟨?_, ?_⟩ <;> simp only [SI.hull, Int.cast_min, Int.cast_max]
  · exact le_trans (min_le_left _ _) ha1
  · exact le_trans ha2 (le_max_left _ _)

theorem mem_hull_right (a : SI) {b : SI} {x : ℝ} (hb : b.Mem x) : (SI.hull a b).Mem x := by
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩ <;> simp only [SI.hull, Int.cast_min, Int.cast_max]
  · exact le_trans (min_le_right _ _) hb1
  · exact le_trans hb2 (le_max_right _ _)

theorem mem_sym {r : ℤ} {x : ℝ} (h : |x| * 2 ^ Q ≤ r) : (SI.sym r).Mem x := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have h1 : |x * 2 ^ Q| ≤ r := by rw [abs_mul, abs_of_pos hQ]; exact h
  obtain ⟨l, u⟩ := abs_le.mp h1
  refine ⟨?_, ?_⟩ <;> simp only [SI.sym, Int.cast_neg]
  · exact l
  · exact u

theorem mem_addRad {a : SI} {r : ℤ} {x : ℝ} (hr : 0 ≤ r) (ha : a.Mem x) : (SI.addRad a r).Mem x := by
  obtain ⟨ha1, ha2⟩ := ha
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨?_, ?_⟩ <;> simp only [SI.addRad, Int.cast_sub, Int.cast_add] <;> linarith

theorem mem_divPos {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hb0 : 0 < b.lo) : (SI.divPos a b).Mem (x / y) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hb0' : (0 : ℝ) < b.lo := by exact_mod_cast hb0
  have hbb : (b.lo : ℝ) ≤ b.hi := le_trans hb.1 hb.2
  have hbh : (0 : ℝ) < b.hi := lt_of_lt_of_le hb0' hbb
  have hbhZ : 0 < b.hi := by exact_mod_cast hbh
  have hV : 0 < y * 2 ^ Q := lt_of_lt_of_le hb0' hb.1
  have hu1 : (a.lo : ℝ) * 2 ^ Q ≤ x * 2 ^ Q * 2 ^ Q := mul_le_mul_of_nonneg_right ha.1 hQ.le
  have hu2 : x * 2 ^ Q * 2 ^ Q ≤ (a.hi : ℝ) * 2 ^ Q := mul_le_mul_of_nonneg_right ha.2 hQ.le
  obtain ⟨c1, c2⟩ := div_mem_corners hu1 hu2 hb.1 hb.2 hb0'
  have key : x / y * 2 ^ Q = x * 2 ^ Q * 2 ^ Q / (y * 2 ^ Q) := by
    have hy : y ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hV; exact lt_irrefl 0 hV
    field_simp
  have cq : ∀ (p : ℤ), ((p * SQ : ℤ) : ℝ) = (p : ℝ) * 2 ^ Q := by intro p; rw [Int.cast_mul, SQ_cast]
  refine ⟨?_, ?_⟩
  · show ((min (min (fdiv (a.lo * SQ) b.lo) (fdiv (a.lo * SQ) b.hi)) (min (fdiv (a.hi * SQ) b.lo) (fdiv (a.hi * SQ) b.hi)) : ℤ) : ℝ)
      ≤ x / y * 2 ^ Q
    rw [key]
    push_cast
    refine le_trans ?_ c1
    have f1 := fdiv_le (a.lo * SQ) b.lo hb0
    have f2 := fdiv_le (a.lo * SQ) b.hi hbhZ
    have f3 := fdiv_le (a.hi * SQ) b.lo hb0
    have f4 := fdiv_le (a.hi * SQ) b.hi hbhZ
    rw [cq] at f1 f2 f3 f4
    exact min_le_min (min_le_min f1 f2) (min_le_min f3 f4)
  · show x / y * 2 ^ Q ≤ ((max (max (cdiv (a.lo * SQ) b.lo) (cdiv (a.lo * SQ) b.hi)) (max (cdiv (a.hi * SQ) b.lo) (cdiv (a.hi * SQ) b.hi)) : ℤ) : ℝ)
    rw [key]
    push_cast
    refine le_trans c2 ?_
    have f1 := le_cdiv (a.lo * SQ) b.lo hb0
    have f2 := le_cdiv (a.lo * SQ) b.hi hbhZ
    have f3 := le_cdiv (a.hi * SQ) b.lo hb0
    have f4 := le_cdiv (a.hi * SQ) b.hi hbhZ
    rw [cq] at f1 f2 f3 f4
    exact max_le_max (max_le_max f1 f2) (max_le_max f3 f4)

theorem mem_div {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hs : 0 < b.lo ∨ b.hi < 0) : (SI.div a b).Mem (x / y) := by
  unfold SI.div
  split_ifs with h1 h2
  · exact mem_divPos ha hb h1
  · have e : x / y = (-x) / (-y) := by rw [neg_div_neg_eq]
    rw [e]
    exact mem_divPos (mem_neg ha) (mem_neg hb) (by simp only [SI.neg]; omega)
  · exfalso; omega

end SI

end G2Num.PilotS3c
