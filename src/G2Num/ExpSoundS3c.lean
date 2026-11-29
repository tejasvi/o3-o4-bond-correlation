/- generated (mode s4c2s3c) from ExpSoundS4c.lean 89c3c703 -/
/- generated (mode f5c2s4c) from ExpSound5c.lean e6401b19 -/
/-
G2Num.ExpSoundS3c (kernel-only; L5.4 prerequisite for core 5c): soundness of expI. expSmall y: the Taylor sum of exp through z^100,
enclosed termwise (term_m ∋ z^m/m!, acc ∋ Σ_{i ≤ m} z^i/i!), widened by 2 units of 2^-Q, which holds the remainder for |z| ≤ 1
(Real.exp_bound: |exp z - Σ_{i ≤ 100} z^i/i!| ≤ |z|^101 · 102/(101! · 101), and 2^512 ≤ 101! by kernel evaluation). expPt x: the
halving x/2^k with |x/2^k| ≤ 2^Q, then k squarings. mem_expI: expI a ∋ exp z for every z ∈ a (exp monotone).
-/
import G2Num.IVecSoundS3c

namespace G2Num.PilotS3c

open Finset

theorem Q_eq' : Q = 512 := rfl

def expStep (y : SI) (s : SI × SI) (m : ℕ) : SI × SI := ((s.1 * y).divN (m : Int), s.2 + (s.1 * y).divN (m : Int))

theorem expSmall_spec (y : SI) : expSmall y = ((List.range' 1 100).foldl (expStep y) (SI.one, SI.one)).2.addRad 2 := by
  simp only [expSmall, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

theorem mem_one' : SI.one.Mem 1 := by
  have := SI.mem_ofInt 1; simpa [SI.one] using this

theorem expSmall_loop {Y : SI} {z : ℝ} (hY : Y.Mem z) :
    ∀ M ≤ 100, ((List.range' 1 M).foldl (expStep Y) (SI.one, SI.one)).1.Mem (z ^ M / (M.factorial : ℝ)) ∧
      ((List.range' 1 M).foldl (expStep Y) (SI.one, SI.one)).2.Mem (∑ i ∈ range (M + 1), z ^ i / (i.factorial : ℝ)) := by
  intro M
  induction M with
  | zero => intro _; exact ⟨by simpa using mem_one', by simpa using mem_one'⟩
  | succ M ih =>
    intro hM
    obtain ⟨ht, ha⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, one_mul]
    have hn : (0 : ℤ) < ((1 + M : ℕ) : ℤ) := by positivity
    have hterm := SI.mem_divN ((1 + M : ℕ) : ℤ) hn (SI.mem_mul ht hY)
    have hf : (M.factorial : ℝ) ≠ 0 := by positivity
    have e : z ^ M / (M.factorial : ℝ) * z / (((1 + M : ℕ) : ℤ) : ℝ) = z ^ (M + 1) / ((M + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [e] at hterm
    constructor
    · exact hterm
    · have := SI.mem_add ha hterm
      rw [Finset.sum_range_succ]
      exact this

/-- widening by r units holds every value within r 2^-Q of an enclosed value -/
theorem mem_addRad_near {a : SI} {r : ℤ} {s z : ℝ} (ha : a.Mem s) (hz : |z - s| ≤ r / 2 ^ Q) : (SI.addRad a r).Mem z := by
  obtain ⟨h1, h2⟩ := ha
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hz' : |z - s| * 2 ^ Q ≤ r := by rwa [le_div_iff₀ hQ] at hz
  obtain ⟨k1, k2⟩ := abs_le.mp hz
  have k1' : -(r : ℝ) ≤ (z - s) * 2 ^ Q := by
    have := mul_le_mul_of_nonneg_right k1 hQ.le
    rw [neg_mul, div_mul_cancel₀ _ hQ.ne'] at this; exact this
  have k2' : (z - s) * 2 ^ Q ≤ (r : ℝ) := by
    have := mul_le_mul_of_nonneg_right k2 hQ.le
    rw [div_mul_cancel₀ _ hQ.ne'] at this; exact this
  refine ⟨?_, ?_⟩ <;> simp only [SI.addRad, Int.cast_sub, Int.cast_add] <;> nlinarith

theorem fact101_ge : 2 ^ 512 ≤ Nat.factorial 101 := by decide +kernel

theorem mem_expSmall {Y : SI} {z : ℝ} (hY : Y.Mem z) (hz : |z| ≤ 1) : (expSmall Y).Mem (Real.exp z) := by
  rw [expSmall_spec]
  obtain ⟨_, ha⟩ := expSmall_loop hY 100 le_rfl
  apply mem_addRad_near ha
  have hb := Real.exp_bound hz (n := 101) (by norm_num)
  have hf : (2 : ℝ) ^ Q ≤ (Nat.factorial 101 : ℝ) := by rw [Q_eq']; exact_mod_cast fact101_ge
  have hzp : |z| ^ 101 ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
  have hF : (0 : ℝ) < (Nat.factorial 101 : ℝ) := by positivity
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have h102 : ((Nat.succ 101 : ℕ) : ℝ) = 102 := by norm_num
  rw [h102] at hb
  have hc : (102 : ℝ) / ((Nat.factorial 101 : ℝ) * 101) ≤ ((2 : ℤ) : ℝ) / 2 ^ Q := by
    rw [div_le_div_iff₀ (by positivity) hQ]
    push_cast
    nlinarith
  calc |Real.exp z - ∑ i ∈ range (100 + 1), z ^ i / (i.factorial : ℝ)|
      ≤ |z| ^ 101 * (102 / ((Nat.factorial 101 : ℝ) * 101)) := hb
    _ ≤ 1 * (102 / ((Nat.factorial 101 : ℝ) * 101)) := by
        apply mul_le_mul_of_nonneg_right hzp (by positivity)
    _ ≤ ((2 : ℤ) : ℝ) / 2 ^ Q := by rw [one_mul]; exact hc

/-- the halving exponent of expPt -/
def expK (x : ℤ) : ℕ := if x.natAbs ≤ SQ.toNat / 2 then 0 else Nat.log2 (x.natAbs / (SQ.toNat / 2)) + 1

theorem expPt_spec (x : ℤ) : expPt x = (List.range' 0 (expK x)).foldl (fun e _ => e * e)
    (expSmall ⟨fdiv x ((2 ^ expK x : ℕ) : ℤ), cdiv x ((2 ^ expK x : ℕ) : ℤ)⟩) := by
  simp only [expPt, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

theorem sq_fold {E : SI} {w : ℝ} (hE : E.Mem (Real.exp w)) :
    ∀ k : ℕ, ((List.range' 0 k).foldl (fun e _ => e * e) E).Mem (Real.exp (w * 2 ^ k)) := by
  intro k
  induction k with
  | zero => simpa using hE
  | succ k ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have := SI.mem_mul ih ih
    rw [← Real.exp_add] at this
    have e : w * 2 ^ k + w * 2 ^ k = w * 2 ^ (k + 1) := by ring
    rw [e] at this
    exact this

theorem expK_bound (x : ℤ) : x.natAbs ≤ 2 ^ expK x * (SQ.toNat / 2) := by
  have hq0 : 0 < SQ.toNat / 2 := by
    have h2 : (2 : ℝ) ≤ ((SQ.toNat : ℕ) : ℝ) := by
      rw [SI.SQ_toNat_cast]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Q := pow_le_pow_right₀ (by norm_num) (by rw [Q_eq']; norm_num)
    have h2' : 2 ≤ SQ.toNat := by exact_mod_cast h2
    exact Nat.div_pos h2' (by norm_num)
  unfold expK
  split_ifs with h
  · simpa using h
  · have h1 : x.natAbs / (SQ.toNat / 2) < 2 ^ (Nat.log2 (x.natAbs / (SQ.toNat / 2)) + 1) := Nat.lt_log2_self
    have h2 := (Nat.div_lt_iff_lt_mul hq0).mp h1
    exact h2.le

theorem mem_expPt (x : ℤ) : (expPt x).Mem (Real.exp ((x : ℝ) / 2 ^ Q)) := by
  rw [expPt_spec]
  have hd : (0 : ℤ) < ((2 ^ expK x : ℕ) : ℤ) := by positivity
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hK : (0 : ℝ) < 2 ^ expK x := by positivity
  have hmem : (⟨fdiv x ((2 ^ expK x : ℕ) : ℤ), cdiv x ((2 ^ expK x : ℕ) : ℤ)⟩ : SI).Mem ((x : ℝ) / 2 ^ Q / 2 ^ expK x) := by
    have e : (x : ℝ) / 2 ^ Q / 2 ^ expK x * 2 ^ Q = (x : ℝ) / (((2 ^ expK x : ℕ) : ℤ) : ℝ) := by
      push_cast; field_simp
    constructor
    · show ((fdiv x ((2 ^ expK x : ℕ) : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) / 2 ^ Q / 2 ^ expK x * 2 ^ Q
      rw [e]; exact fdiv_le x _ hd
    · show (x : ℝ) / 2 ^ Q / 2 ^ expK x * 2 ^ Q ≤ ((cdiv x ((2 ^ expK x : ℕ) : ℤ) : ℤ) : ℝ)
      rw [e]; exact le_cdiv x _ hd
  have hz : |(x : ℝ) / 2 ^ Q / 2 ^ expK x| ≤ 1 := by
    have hxa : |(x : ℝ)| = ((x.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hb := expK_bound x
    have hSQ : ((SQ.toNat / 2 : ℕ) : ℝ) ≤ 2 ^ Q := by
      have := Nat.div_le_self SQ.toNat 2
      calc ((SQ.toNat / 2 : ℕ) : ℝ) ≤ (SQ.toNat : ℝ) := by exact_mod_cast this
        _ = 2 ^ Q := SI.SQ_toNat_cast
    have hbR : ((x.natAbs : ℕ) : ℝ) ≤ 2 ^ expK x * 2 ^ Q := by
      have h1 : ((x.natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ expK x * ((SQ.toNat / 2 : ℕ) : ℝ) := by exact_mod_cast hb
      calc ((x.natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ expK x * ((SQ.toNat / 2 : ℕ) : ℝ) := h1
        _ ≤ 2 ^ expK x * 2 ^ Q := mul_le_mul_of_nonneg_left hSQ hK.le
    rw [abs_div, abs_div, abs_of_pos hQ, abs_of_pos hK, hxa, div_div, div_le_one (by positivity)]
    linarith [mul_comm ((2 : ℝ) ^ Q) (2 ^ expK x)]
  have h0 := mem_expSmall hmem hz
  have := sq_fold h0 (expK x)
  have e : (x : ℝ) / 2 ^ Q / 2 ^ expK x * 2 ^ expK x = (x : ℝ) / 2 ^ Q := by field_simp
  rw [e] at this
  exact this

theorem mem_expI {a : SI} {z : ℝ} (ha : a.Mem z) : (expI a).Mem (Real.exp z) := by
  obtain ⟨h1, h2⟩ := ha
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hlo : (a.lo : ℝ) / 2 ^ Q ≤ z := by rw [div_le_iff₀ hQ]; exact h1
  have hhi : z ≤ (a.hi : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ]; exact h2
  obtain ⟨l1, _⟩ := mem_expPt a.lo
  obtain ⟨_, u2⟩ := mem_expPt a.hi
  constructor
  · show ((expPt a.lo).lo : ℝ) ≤ Real.exp z * 2 ^ Q
    calc ((expPt a.lo).lo : ℝ) ≤ Real.exp ((a.lo : ℝ) / 2 ^ Q) * 2 ^ Q := l1
      _ ≤ Real.exp z * 2 ^ Q := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlo) hQ.le
  · show Real.exp z * 2 ^ Q ≤ ((expPt a.hi).hi : ℝ)
    calc Real.exp z * 2 ^ Q ≤ Real.exp ((a.hi : ℝ) / 2 ^ Q) * 2 ^ Q :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hhi) hQ.le
      _ ≤ ((expPt a.hi).hi : ℝ) := u2

end G2Num.PilotS3c
