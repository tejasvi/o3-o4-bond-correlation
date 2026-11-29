/- generated (mode n2s4c) from L5Fam1.lean 09f1d8f1 -/
/-
G2Num.SJ4.L5Fam1b (kernel-only; L5.2 for core 5c, part 1): `wfam_holds : stmt_L52_wfam`. wfam's plain weights are W p_k(ρ, r', r'')
with ρ = r - s and its inserted weights W Σ_j C(k, j) p_j r^{(k-j)} (binom rows = Nat.choose), k ≤ 3, by the interval rules.
-/
import G2Num.SJ4.L5StmtsF
import G2SJ.L5HelpS4
import G2Num.ExpSoundS4c

noncomputable section

namespace G2Num.CertSJ4.L5

open G2S4a G2Kernel G2Num.PilotS4c

theorem get4_0 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[0]! = a := rfl
theorem get4_1 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[1]! = b := rfl
theorem get4_2 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[2]! = c := rfl
theorem get4_3 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[3]! = d := rfl

theorem binom_get {k j : ℕ} (hk : k ≤ 3) (hj : j ≤ k) : (binom[k]!)[j]! = ((Nat.choose k j : ℕ) : ℤ) := by
  interval_cases k <;> interval_cases j <;> rfl

theorem wfam_holds : stmt_L52_wfam := by
  intro W r r1 r2 r3 s fW rR r1R r2R r3R sR hW hr hr1 hr2 hr3 hs k hk
  have hrho : (r - s).Mem (rR - sR) := SI.mem_sub hr hs
  have hps : ∀ j ≤ 3, ((#[1, r - s, (r - s) * (r - s) + r1, (r - s) * (r - s) * (r - s) + SI.smulN 3 ((r - s) * r1) + r2] :
      Array SI)[j]!).Mem (pkR j (rR - sR) r1R r2R) := by
    intro j hj
    interval_cases j
    · rw [get4_0]; exact mem_one'
    · rw [get4_1]; exact hrho
    · rw [get4_2]; exact SI.mem_add (SI.mem_mul hrho hrho) hr1
    · rw [get4_3]
      have h3 := SI.mem_smulN 3 (SI.mem_mul hrho hr1)
      have := SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hrho hrho) hrho) h3) hr2
      have e : (rR - sR) * (rR - sR) * (rR - sR) + ((3 : ℤ) : ℝ) * ((rR - sR) * r1R) + r2R =
          pkR 3 (rR - sR) r1R r2R := by
        unfold pkR; push_cast; ring
      rw [e] at this
      exact this
  have hrd : ∀ j ≤ 3, ((#[r, r1, r2, r3] : Array SI)[j]!).Mem (rdR rR r1R r2R r3R j) := by
    intro j hj
    interval_cases j
    · rw [get4_0]; exact hr
    · rw [get4_1]; exact hr1
    · rw [get4_2]; exact hr2
    · rw [get4_3]; exact hr3
  unfold wfam
  dsimp only
  constructor
  · rw [getElem!_amap _ _ (by simp; omega)]
    exact SI.mem_mul hW (hps k hk)
  · rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range 4) k (by simp; omega)]
    simp only [Array.getElem_range]
    unfold insR
    refine SI.mem_mul hW (mem_range_fold (k + 1) _ _ (fun j hj => ?_))
    have hj' : j ≤ k := by omega
    have hm := SI.mem_smulN ((binom[k]!)[j]!) (SI.mem_mul (hps j (by omega)) (hrd (k - j) (by omega)))
    have e : (((binom[k]!)[j]! : ℤ) : ℝ) * (pkR j (rR - sR) r1R r2R * rdR rR r1R r2R r3R (k - j)) =
        (Nat.choose k j : ℝ) * pkR j (rR - sR) r1R r2R * rdR rR r1R r2R r3R (k - j) := by
      rw [binom_get hk hj']; push_cast; ring
    rw [e] at hm
    exact hm

end G2Num.CertSJ4.L5
