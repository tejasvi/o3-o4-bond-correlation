/- generated from G2Num.SIExtraS4c (38b31a43..., unchanged up to the renames S4c -> S3c of the core module, the
namespace and the module names; 7 renames). Its own header follows. -/
/- generated from G2Num.SIExtraS4 (0dc34b49..., unchanged up to the namespace and, in TMExtra, the margin steps) -/
/- generated from G2Num.SIExtra5b (4a357eff..., unchanged): namespace G2Num.PilotS3c, import chain S4 -/
/-
G2Num.SIExtraS3c (kernel-only; L4.1, the operations of core 5 not covered by G2Num.SISoundS3c): SI.inv, SI.sqrt (core Lean's Nat.sqrt,
with ceilSqrt for the upper end) and the point models of TM.midTM, for G2Num.PilotSmallJ3c. Nothing in the core changes.
-/
import G2Num.TMSoundS3cb

namespace G2Num.PilotS3c

namespace SI

theorem mem_inv {b : SI} {y : ℝ} (hb : b.Mem y) (hs : 0 < b.lo ∨ b.hi < 0) : (SI.inv b).Mem (1 / y) := by
  have h1 : SI.one.Mem 1 := by
    have := mem_ofInt 1; simpa [SI.one] using this
  have := mem_div h1 hb hs
  simpa [SI.inv] using this

theorem SQ_toNat_cast : ((SQ.toNat : ℕ) : ℝ) = 2 ^ Q := by
  have h0 : (0 : ℤ) ≤ SQ := le_of_lt SQ_pos
  have : ((SQ.toNat : ℕ) : ℤ) = SQ := Int.toNat_of_nonneg h0
  have e : ((SQ.toNat : ℕ) : ℝ) = ((SQ : ℤ) : ℝ) := by exact_mod_cast this
  rw [e, SQ_cast]

/-- (Nat.sqrt n : ℝ) ≤ √n -/
theorem natSqrt_le_sqrt (n : ℕ) : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have := Nat.sqrt_le n
  have e : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 = ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) := by push_cast; ring
  rw [e]; exact_mod_cast this

/-- √n ≤ ceilSqrt n -/
theorem sqrt_le_ceilSqrt (n : ℕ) : Real.sqrt n ≤ ((ceilSqrt n : ℕ) : ℝ) := by
  rw [Real.sqrt_le_left (by positivity)]
  unfold ceilSqrt isqrtN
  dsimp only
  split_ifs with h
  · have := Nat.lt_succ_sqrt n
    have e : (((Nat.sqrt n + 1 : ℕ) : ℝ)) ^ 2 = (((Nat.sqrt n).succ * (Nat.sqrt n).succ : ℕ) : ℝ) := by push_cast; ring
    rw [e]; exact_mod_cast this.le
  · push_neg at h
    have e : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 = ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) := by push_cast; ring
    rw [e]; exact_mod_cast h

theorem mem_sqrt {a : SI} {x : ℝ} (ha : a.Mem x) (hx : 0 ≤ x) : (SI.sqrt a).Mem (Real.sqrt x) := by
  obtain ⟨h1, h2⟩ := ha
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hxQ : 0 ≤ x * 2 ^ Q := mul_nonneg hx hQ.le
  have hsx : Real.sqrt x * 2 ^ Q = Real.sqrt (x * 2 ^ Q * 2 ^ Q) := by
    rw [mul_assoc, Real.sqrt_mul hx, Real.sqrt_mul_self hQ.le]
  unfold SI.sqrt
  constructor
  · -- lower end: Nat.sqrt of (max lo 0) 2^Q
    show (((isqrtN ((max a.lo 0).toNat * SQ.toNat) : ℕ) : ℤ) : ℝ) ≤ Real.sqrt x * 2 ^ Q
    push_cast
    unfold isqrtN
    refine le_trans (natSqrt_le_sqrt _) ?_
    rw [hsx]
    apply Real.sqrt_le_sqrt
    push_cast
    rw [SQ_toNat_cast]
    have hm : (((max a.lo 0).toNat : ℕ) : ℝ) ≤ x * 2 ^ Q := by
      have e : (((max a.lo 0).toNat : ℕ) : ℝ) = ((max a.lo 0 : ℤ) : ℝ) := by
        have : (((max a.lo 0).toNat : ℕ) : ℤ) = max a.lo 0 := Int.toNat_of_nonneg (le_max_right _ _)
        exact_mod_cast this
      rw [e]; push_cast
      exact max_le h1 hxQ
    exact mul_le_mul_of_nonneg_right hm hQ.le
  · -- upper end: ceilSqrt of (max hi 0) 2^Q
    show Real.sqrt x * 2 ^ Q ≤ (((ceilSqrt ((max a.hi 0).toNat * SQ.toNat) : ℕ) : ℤ) : ℝ)
    push_cast
    refine le_trans ?_ (sqrt_le_ceilSqrt _)
    rw [hsx]
    apply Real.sqrt_le_sqrt
    push_cast
    rw [SQ_toNat_cast]
    have hm : x * 2 ^ Q ≤ (((max a.hi 0).toNat : ℕ) : ℝ) := by
      have e : (((max a.hi 0).toNat : ℕ) : ℝ) = ((max a.hi 0 : ℤ) : ℝ) := by
        have : (((max a.hi 0).toNat : ℕ) : ℤ) = max a.hi 0 := Int.toNat_of_nonneg (le_max_right _ _)
        exact_mod_cast this
      rw [e]; push_cast
      exact le_trans h2 (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hm hQ.le

end SI

namespace TM

/-- the point model of TM.midTM: it encloses the cubic with the midpoint coefficients -/
theorem encl_midTM (h : ℤ) (f : TM) :
    (TM.midTM f).Encl h (fun t => (TM.mid f.a0 : ℝ) / 2 ^ Q + (TM.mid f.a1 : ℝ) / 2 ^ Q * t +
      (TM.mid f.a2 : ℝ) / 2 ^ Q * t ^ 2 + (TM.mid f.R : ℝ) / 2 ^ Q * t ^ 3) := by
  refine ⟨(TM.mid f.a0 : ℝ) / 2 ^ Q, (TM.mid f.a1 : ℝ) / 2 ^ Q, (TM.mid f.a2 : ℝ) / 2 ^ Q, SI.mem_pt _, SI.mem_pt _,
    SI.mem_pt _, fun t _ => ⟨(TM.mid f.R : ℝ) / 2 ^ Q, SI.mem_pt _, rfl⟩⟩

end TM

end G2Num.PilotS3c
