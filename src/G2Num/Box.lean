/-
G2Num.Box: glue for certified boxes. Input intervals from rational bounds (`DI.ofQ`), the rational-bound form of the
check (`Ex.checkInQ`), and the facts about the weak-coupling box J ∈ [0, 1/100], w = J² ∈ [0, 1/10000].
-/
import G2Num.Ex
import G2Num.Series

namespace G2Num

/-- the input interval of a real known to lie in [L, U] -/
def DI.ofQ (P : ℕ) (L U : ℚ) : DI := DI.ofBounds P L.num L.den U.num U.den

theorem DI.mem_ofQ {P : ℕ} {L U : ℚ} {x : ℝ} (h1 : (L : ℝ) ≤ x) (h2 : x ≤ (U : ℝ)) :
    (DI.ofQ P L U).mem P x := by
  unfold DI.ofQ
  apply DI.mem_ofBounds L.den_pos U.den_pos
  · rw [← Rat.cast_def]
    exact h1
  · rw [← Rat.cast_def]
    exact h2

namespace Ex

/-- the check "the interval value of e lies in [lo, hi]" for rational lo, hi -/
def checkInQ (P : ℕ) (σ : List DI) (e : Ex) (lo hi : ℚ) : Bool := checkIn P σ e lo.num lo.den hi.num hi.den

theorem checkInQ_sound {P : ℕ} {σ : List DI} {ρ : List ℝ} {e : Ex} {lo hi : ℚ} (hF : EnvOK P σ ρ)
    (hc : checkInQ P σ e lo hi = true) : (lo : ℝ) ≤ e.eval ρ ∧ e.eval ρ ≤ (hi : ℝ) := by
  have h := checkIn_sound lo.den_pos hi.den_pos hF hc
  rw [← Rat.cast_def, ← Rat.cast_def] at h
  exact h

end Ex

/-! ### The weak-coupling box -/

theorem jsq_le {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : J ^ 2 ≤ ((1 / 10000 : ℚ) : ℝ) := by
  push_cast
  nlinarith

theorem jsq_le_one {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : J ^ 2 ≤ 1 := by
  nlinarith

theorem mem_J (P : ℕ) {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : (DI.ofQ P 0 (1 / 100)).mem P J :=
  DI.mem_ofQ (by push_cast; exact h0) (by push_cast; exact h1)

theorem mem_w (P : ℕ) {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : (DI.ofQ P 0 (1 / 10000)).mem P (J ^ 2) :=
  DI.mem_ofQ (by push_cast; exact sq_nonneg J) (jsq_le h0 h1)

theorem mem_unit (P : ℕ) {z : ℝ} (h : -1 ≤ z ∧ z ≤ 1) : (DI.ofQ P (-1) 1).mem P z :=
  DI.mem_ofQ (by push_cast; exact h.1) (by push_cast; exact h.2)

end G2Num
