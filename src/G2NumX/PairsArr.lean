/-
G2NumX.PairsArr (kernel-only;: soundness of the Bessel-pair checker G2NumX.PairsChk:
pairsOkArr_spec : pairsOkArr model a jn je = true → G2Num.Link.PairsEncl model a (jn/2^je). The chains as functions (Lseq, Useq)
bracket t_k 2^PP (t_0 exact at J = n/2^je, the ratio bt_succ with br = n²/rden, floor and ceiling), the loop returns their partial
sums at the first admissible cut-off M, and G2NumX.PairsEnc's encl_of_bounds closes each entry.
-/
import G2NumX.PairsEnc
import G2NumX.PairsChk

set_option autoImplicit false

noncomputable section

namespace G2Num.PairsB

open Finset

theorem factN_eq (n : ℕ) : factN n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factN, ih, Nat.factorial_succ]

theorem t0den_pos (model i je : ℕ) : 0 < t0den model i je := by
  unfold t0den
  split_ifs <;> rw [factN_eq] <;> positivity

theorem rden_pos (model i je m : ℕ) : 0 < rden model i je m := by
  unfold rden
  split_ifs <;> positivity

theorem half_pow (n je k : ℕ) : ((n : ℝ) / 2 ^ je / 2) ^ k = (n : ℝ) ^ k / 2 ^ ((je + 1) * k) := by
  rw [div_div, ← pow_succ, div_pow, ← pow_mul]

/-- t_0 exactly at J = n/2^je -/
theorem bt_zero (model i n je : ℕ) : bt model i ((n : ℝ) / 2 ^ je) 0 = (t0num model i n : ℝ) / (t0den model i je) := by
  unfold bt bt3 bt4 t0num t0den
  have hf1 : (0 : ℝ) < ((2 * i + 2).factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < (i.factorial : ℝ) := by positivity
  by_cases h3 : model = 3
  · simp only [if_pos h3, Nat.mul_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, half_pow, factN_eq]
    push_cast
    field_simp
  · simp only [if_neg h3, Nat.mul_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, half_pow, factN_eq]
    push_cast
    field_simp

/-- the term ratio at J = n/2^je -/
theorem br_eq (model i n je m : ℕ) : br model i ((n : ℝ) / 2 ^ je) m = ((n * n : ℕ) : ℝ) / (rden model i je m) := by
  unfold br rden
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases h3 : model = 3
  · simp only [if_pos h3]
    have hd : (0 : ℝ) < (i : ℝ) + m + 3 / 2 := by positivity
    rw [show ((n : ℝ) / 2 ^ je / 2) ^ 2 = (n : ℝ) ^ 2 / 2 ^ ((je + 1) * 2) from half_pow n je 2]
    push_cast
    field_simp
    ring
  · simp only [if_neg h3]
    have hd : (0 : ℝ) < (i : ℝ) + m + 1 := by positivity
    rw [show ((n : ℝ) / 2 ^ je / 2) ^ 2 = (n : ℝ) ^ 2 / 2 ^ ((je + 1) * 2) from half_pow n je 2]
    push_cast
    field_simp
    ring

theorem natdiv_le (x y : ℕ) : ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := Nat.cast_div_le

theorem le_cdivN (x y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ (cdivN x y : ℝ) := by
  have h1 := Nat.div_add_mod (x + y - 1) y
  have h2 := Nat.mod_lt (x + y - 1) hy
  have hle : x ≤ cdivN x y * y := by
    unfold cdivN
    rw [Nat.mul_comm]
    generalize y * ((x + y - 1) / y) = P at h1 ⊢
    omega
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ hy']
  exact_mod_cast hle

/-! ### The chains as functions -/

def Lseq (model i n je : ℕ) : ℕ → ℕ
  | 0 => t0num model i n * 2 ^ PP / t0den model i je
  | k + 1 => Lseq model i n je k * (n * n) / rden model i je k

def Useq (model i n je : ℕ) : ℕ → ℕ
  | 0 => cdivN (t0num model i n * 2 ^ PP) (t0den model i je)
  | k + 1 => cdivN (Useq model i n je k * (n * n)) (rden model i je k)

/-- L_k ≤ t_k 2^PP ≤ U_k -/
theorem seq_bounds (model i n je : ℕ) :
    ∀ k, (Lseq model i n je k : ℝ) ≤ bt model i ((n : ℝ) / 2 ^ je) k * 2 ^ PP ∧
      bt model i ((n : ℝ) / 2 ^ je) k * 2 ^ PP ≤ (Useq model i n je k : ℝ)
  | 0 => by
    have hd := t0den_pos model i je
    have e : bt model i ((n : ℝ) / 2 ^ je) 0 * 2 ^ PP = ((t0num model i n * 2 ^ PP : ℕ) : ℝ) / (t0den model i je) := by
      rw [bt_zero]
      push_cast
      ring
    rw [e]
    exact ⟨natdiv_le _ _, le_cdivN _ _ hd⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := seq_bounds model i n je k
    have hd := rden_pos model i je k
    have hd' : (0 : ℝ) < (rden model i je k : ℝ) := by exact_mod_cast hd
    have hq : (0 : ℝ) ≤ ((n * n : ℕ) : ℝ) / (rden model i je k : ℝ) := by positivity
    have e : bt model i ((n : ℝ) / 2 ^ je) (k + 1) * 2 ^ PP =
        ((n * n : ℕ) : ℝ) / (rden model i je k : ℝ) * (bt model i ((n : ℝ) / 2 ^ je) k * 2 ^ PP) := by
      rw [bt_succ, br_eq]
      ring
    rw [e]
    constructor
    · calc (Lseq model i n je (k + 1) : ℝ) = ((Lseq model i n je k * (n * n) / rden model i je k : ℕ) : ℝ) := rfl
        _ ≤ ((Lseq model i n je k * (n * n) : ℕ) : ℝ) / (rden model i je k : ℝ) := natdiv_le _ _
        _ = ((n * n : ℕ) : ℝ) / (rden model i je k : ℝ) * (Lseq model i n je k : ℝ) := by push_cast; ring
        _ ≤ ((n * n : ℕ) : ℝ) / (rden model i je k : ℝ) * (bt model i ((n : ℝ) / 2 ^ je) k * 2 ^ PP) :=
            mul_le_mul_of_nonneg_left h1 hq
    · calc ((n * n : ℕ) : ℝ) / (rden model i je k : ℝ) * (bt model i ((n : ℝ) / 2 ^ je) k * 2 ^ PP)
          ≤ ((n * n : ℕ) : ℝ) / (rden model i je k : ℝ) * (Useq model i n je k : ℝ) := mul_le_mul_of_nonneg_left h2 hq
        _ = ((Useq model i n je k * (n * n) : ℕ) : ℝ) / (rden model i je k : ℝ) := by push_cast; ring
        _ ≤ (cdivN (Useq model i n je k * (n * n)) (rden model i je k) : ℝ) := le_cdivN _ _ hd
        _ = (Useq model i n je (k + 1) : ℝ) := rfl

/-! ### The loop -/

theorem serLoop_spec (model i n je : ℕ) :
    ∀ (fuel m sl su sl' su' T : ℕ), sl = ∑ k ∈ range m, Lseq model i n je k → su = ∑ k ∈ range m, Useq model i n je k →
      serLoop model i n je fuel m (Lseq model i n je m) (Useq model i n je m) sl su = some (sl', su', T) →
      ∃ M, n * n < rden model i je M ∧ sl' = ∑ k ∈ range M, Lseq model i n je k ∧
        su' = ∑ k ∈ range M, Useq model i n je k ∧
        T = cdivN (Useq model i n je M * rden model i je M) (rden model i je M - n * n)
  | 0, m, sl, su, sl', su', T, _, _, h => by
    unfold serLoop at h
    exact absurd h (by simp)
  | fuel + 1, m, sl, su, sl', su', T, hsl, hsu, h => by
    unfold serLoop at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      exact ⟨m, hc.1, e1 ▸ hsl, e2 ▸ hsu, e3.symm⟩
    · exact serLoop_spec model i n je fuel (m + 1) _ _ sl' su' T (by rw [sum_range_succ, ← hsl])
        (by rw [sum_range_succ, ← hsu]) h

/-! ### One entry -/

theorem entryOk_spec (model : ℕ) (a : Array ℤ) (n je i : ℕ) (hi : model = 3 ∨ 1 ≤ i)
    (h : entryOk model a n je i = true) :
    (a[2 * i]! : ℝ) / 2 ^ 512 ≤ G2Num.Link.besselDatum model i ((n : ℝ) / 2 ^ je) ∧
      G2Num.Link.besselDatum model i ((n : ℝ) / 2 ^ je) ≤ (a[2 * i + 1]! : ℝ) / 2 ^ 512 := by
  unfold entryOk at h
  rcases hres : serLoop model i n je FUEL 0 (t0num model i n * 2 ^ PP / t0den model i je)
      (cdivN (t0num model i n * 2 ^ PP) (t0den model i je)) 0 0 with _ | ⟨sl, su, T⟩
  · rw [hres] at h
    exact absurd h (by simp)
  · rw [hres] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hA, hB⟩ := h
    obtain ⟨M, hM, hsl, hsu, hT⟩ := serLoop_spec model i n je FUEL 0 0 0 sl su T (by simp) (by simp) hres
    have hJ : (0 : ℝ) ≤ (n : ℝ) / 2 ^ je := by positivity
    have hP : (0 : ℝ) < 2 ^ PP := by positivity
    have hPP : (2 : ℝ) ^ PP = 2 ^ 512 * 2 ^ 128 := by
      rw [← pow_add]
      rfl
    have hdM := rden_pos model i je M
    have hdM' : (0 : ℝ) < (rden model i je M : ℝ) := by exact_mod_cast hdM
    have hlt : ((n * n : ℕ) : ℝ) < (rden model i je M : ℝ) := by exact_mod_cast hM
    have hsub : (0 : ℝ) < (rden model i je M : ℝ) - ((n * n : ℕ) : ℝ) := by linarith
    have hr1 : ((n * n : ℕ) : ℝ) / (rden model i je M : ℝ) < 1 := (div_lt_one hdM').mpr hlt
    have hb := seq_bounds model i n je
    refine encl_of_bounds model i hJ hi M (fun k => (Lseq model i n je k : ℝ) / 2 ^ PP)
      (fun k => (Useq model i n je k : ℝ) / 2 ^ PP) ((Useq model i n je M : ℝ) / 2 ^ PP)
      (((n * n : ℕ) : ℝ) / (rden model i je M : ℝ)) a[2 * i]! a[2 * i + 1]! ?_ ?_ ?_ ?_ hr1 ?_ ?_
    · intro k _
      rw [div_le_iff₀ hP]
      exact (hb k).1
    · intro k _
      rw [le_div_iff₀ hP]
      exact (hb k).2
    · rw [le_div_iff₀ hP]
      exact (hb M).2
    · exact le_of_eq (br_eq model i n je M)
    · rw [← Finset.sum_div, ← Nat.cast_sum, ← hsl]
      have hA' : (a[2 * i]! : ℝ) * 2 ^ 128 ≤ (sl : ℝ) := by
        have e : (PP - 512 : ℕ) = 128 := rfl
        rw [e] at hA
        exact_mod_cast hA
      calc (a[2 * i]! : ℝ) / 2 ^ 512 = (a[2 * i]! : ℝ) * 2 ^ 128 / 2 ^ PP := by
            rw [hPP]
            field_simp
        _ ≤ (sl : ℝ) / 2 ^ PP := div_le_div_of_nonneg_right hA' hP.le
    · rw [← Finset.sum_div, ← Nat.cast_sum, ← hsu]
      have hB' : ((su + T : ℕ) : ℝ) ≤ (a[2 * i + 1]! : ℝ) * 2 ^ 128 := by
        have e : (PP - 512 : ℕ) = 128 := rfl
        rw [e] at hB
        exact_mod_cast hB
      have hTc : (Useq model i n je M : ℝ) * (rden model i je M : ℝ) /
          ((rden model i je M : ℝ) - ((n * n : ℕ) : ℝ)) ≤ (T : ℝ) := by
        rw [hT]
        have e : ((rden model i je M - n * n : ℕ) : ℝ) = (rden model i je M : ℝ) - ((n * n : ℕ) : ℝ) := by
          rw [Nat.cast_sub hM.le]
        have := le_cdivN (Useq model i n je M * rden model i je M) (rden model i je M - n * n) (by omega)
        rw [e] at this
        push_cast at this ⊢
        exact this
      have htail : (Useq model i n je M : ℝ) / 2 ^ PP / (1 - ((n * n : ℕ) : ℝ) / (rden model i je M : ℝ)) =
          (Useq model i n je M : ℝ) * (rden model i je M : ℝ) /
            ((rden model i je M : ℝ) - ((n * n : ℕ) : ℝ)) / 2 ^ PP := by
        field_simp
      rw [htail]
      calc (su : ℝ) / 2 ^ PP + (Useq model i n je M : ℝ) * (rden model i je M : ℝ) /
            ((rden model i je M : ℝ) - ((n * n : ℕ) : ℝ)) / 2 ^ PP
          ≤ (su : ℝ) / 2 ^ PP + (T : ℝ) / 2 ^ PP := by
            have := div_le_div_of_nonneg_right hTc hP.le
            linarith
        _ = ((su + T : ℕ) : ℝ) / 2 ^ PP := by push_cast; ring
        _ ≤ (a[2 * i + 1]! : ℝ) * 2 ^ 128 / 2 ^ PP := div_le_div_of_nonneg_right hB' hP.le
        _ = (a[2 * i + 1]! : ℝ) / 2 ^ 512 := by
            rw [hPP]
            field_simp

/-! ### The array -/

/-- ★ soundness of the checker -/
theorem pairsOkArr_spec (model : ℕ) (a : Array ℤ) (jn : ℤ) (je : ℕ) (h : pairsOkArr model a jn je = true) :
    G2Num.Link.PairsEncl model a ((jn : ℝ) / 2 ^ je) := by
  unfold pairsOkArr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hj, hall⟩ := h
  intro i hsz hcond
  have hi : i < a.size / 2 := by omega
  have hent := hall i hi
  have hc : (model == 3 || decide (1 ≤ i)) = true := by
    rcases hcond with h3 | h1
    · simp [h3]
    · simp [h1]
  rw [hc] at hent
  simp only [Bool.not_true, Bool.false_or] at hent
  have hjn : (jn : ℝ) = ((jn.toNat : ℕ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
  rw [hjn]
  exact entryOk_spec model a jn.toNat je i hcond hent

end G2Num.PairsB
