/-
G2S1.W3Tb (W3f;: **Theorem 6.5.** The hypotheses (C1)-(C7) of Theorem 6.4 with m0 = 0 hold
for every J in (0, 1/100] at N = 3 and N = 4 (crit0_weak), and hWeak N follows (hWeak_holds, by hWeak_of_crit).
-/
import G2S1.W3C7i

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem C2_holds (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C2 N J := by
  rcases hN with rfl | rfl
  · exact C2_N3 hJ hJ1
  · exact C2_N4 hJ hJ1

/-- **Crit N J 0 on (0, 1/100]** -/
theorem crit0_weak (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : Crit N J 0 :=
  ⟨C1_holds hN hJ hJ1, C2_holds hN hJ hJ1, C3_holds hN hJ hJ1, pair_C4 hN hJ hJ1, pair_C5 hN hJ hJ1, C6_zero,
    colC7 hN hJ hJ1⟩

/-- **hWeak (Theorem 6.5)** -/
theorem hWeak_holds (hN : N = 3 ∨ N = 4) : hWeak N :=
  hWeak_of_crit hN (fun _ hJ hJ1 => crit0_weak hN hJ hJ1)

end G2S1W
