/-
G2S4a.Bridge4: the left and right parts of a pair chain, and the transfer-matrix formula of Section 6.3:
  ∫ chainF(pair data with flags eL, eR) = ⟨Vec_{eL}(left end), T^m Vec_{eR}(right end)⟩.
-/
import G2S4a.Bridge3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem lvec_congr (w w' : ℕ → C(Col N, ℝ)) (κ κ' : ℕ → C(Col N × Col N, ℝ)) :
    ∀ c : ℕ, (∀ j ≤ c, w j = w' j) → (∀ j < c, κ j = κ' j) → lvec w κ c = lvec w' κ' c := by
  intro c
  induction c with
  | zero => intro h1 _; exact h1 0 le_rfl
  | succ c ih =>
    intro h1 h2
    show w (c + 1) * kint (mu3 N) (kswap (κ c)) (toL2 (mu3 N) (lvec w κ c)) =
      w' (c + 1) * kint (mu3 N) (kswap (κ' c)) (toL2 (mu3 N) (lvec w' κ' c))
    rw [h1 (c + 1) le_rfl, h2 c (Nat.lt_succ_self c),
      ih (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))]

theorem lvecL_congr (w w' : ℕ → C(Col N, ℝ)) (κ κ' : ℕ → C(Col N × Col N, ℝ)) (c : ℕ)
    (h1 : ∀ j ≤ c, w j = w' j) (h2 : ∀ j < c, κ j = κ' j) : lvecL w κ c = lvecL w' κ' c := by
  unfold lvecL; rw [lvec_congr w w' κ κ' c h1 h2]

theorem cm_mul_one {Y : Type*} [TopologicalSpace Y] (f : C(Y, ℝ)) : f * 1 = f := mul_one f

theorem pairK_symm (J : ℝ) (d : PairD) (eL eR : Bool) (c : ℕ) (x y : Col N) :
    pairK N J d eL eR c (x, y) = pairK N J d eL eR c (y, x) := by
  have hb : ∀ ty : EType, ∀ x y : Col N, bondIns N ty (x, y) = bondIns N ty (y, x) := by
    intro ty x y
    cases ty <;> simp [bondIns, rowDotC, dot_comm]
  simp only [pairK, ContinuousMap.mul_apply, κJ_symm J x y]
  split_ifs <;> simp [hb]

/-- a chain whose data are plain up to column c is the plain chain there -/
theorem lvecL_plain_upto (J : ℝ) (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (c : ℕ)
    (h1 : ∀ j ≤ c, w j = vJ N J) (h2 : ∀ j < c, κ j = κJ N J) : lvecL w κ c = chainVec N J c := by
  rw [lvecL_congr w (fun _ => vJ N J) κ (fun _ => κJ N J) c h1 h2, lvecL_plain]

/-- **the left part of an end**: a chain plain before column P, with column weight vJ · (insertion) at P -/
theorem lvecL_end (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ))
    (e : Bool) (ty : EType) (i : ℕ) (h1 : ∀ j < pos ty i, w j = vJ N J) (h2 : ∀ j < pos ty i, κ j = κJ N J)
    (h3 : w (pos ty i) = vJ N J * (if e = true then colIns N ty else 1)) :
    lvecL w κ (pos ty i) = pre N J e ty i := by
  have hci : ∀ x : Col N, (colIns N ty * 1) x = colIns N ty x := fun x => by simp
  rcases Nat.eq_zero_or_pos (pos ty i) with hp | hp
  · -- P = 0: a horizontal end at distance 0
    have hhor : ty.isHor = true := by
      by_contra h
      simp [pos, h] at hp
    rw [hp, lvecL_zero]
    rw [hp] at h3
    have hw : w 0 = vJ N J := by
      rw [h3]; split_ifs <;> ext x <;> simp [colIns_hor ty hhor]
    rw [hw]
    simp only [pre, hhor, hp]
    rw [if_neg (by simp)]
    rfl
  · obtain ⟨c, hc⟩ : ∃ c, pos ty i = c + 1 := ⟨pos ty i - 1, by omega⟩
    rw [hc, lvecL_succ w κ c (by rw [h2 c (by omega)]; exact κJ_symm J),
      lvecL_plain_upto J w κ c (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega)), h2 c (by omega)]
    rw [hc] at h3
    rw [h3]
    by_cases hh : ty.isHor = true
    · have hw : vJ N J * (if e = true then colIns N ty else 1) = vJ N J := by
        split_ifs <;> ext x <;> simp [colIns_hor ty hh]
      rw [hw]
      simp only [pre, hh, and_false, if_false, Bool.true_eq_false]
      rw [hc, chainVec, chainVec, pow_succ']
      rfl
    · have hv : pos ty i = i + 1 := by simp [pos, hh]
      have hci' : c = i := by omega
      subst hci'
      cases e
      · simp only [pre, Bool.false_eq_true, false_and, if_false, hc, cm_mul_one]
        rw [chainVec, chainVec, pow_succ']
        rfl
      · simp only [pre, hh, Bool.not_eq_true, and_self, if_true]
        rfl

end G2S4a
