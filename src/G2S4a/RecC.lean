/-
G2S4a.RecC (Phase 3 stage C, §4): T5 and T6 at N = 4 under Racah's identity, stated as the planned
fallback: ONE named finite identity in ℚ (no operators, no integrals), hRacahId, checked exactly by racah_check over the
label tuples the certified runs use. With tet4_eq_Ycomb (Tet4c), hRacahId gives T5; with hRec4_ii_of_tet4 (Hub), T6; with
hRecoupling4_of_ii (Char3, parts (i) and (iii) proved), the full recoupling hypothesis at N = 4.
-/
import G2S4a.Tet4c

noncomputable section

namespace G2S4a

open G2Kernel

/-- Racah's identity (exact in ℚ, no operators), a named hypothesis -/
def hRacahId : Prop := ∀ a b c d e f : ℕ,
    ((a + 1) ^ 2 * (b + 1) ^ 2 * (c + 1) ^ 2 * (d + 1) ^ 2 * (e + 1) ^ 2 * (f + 1) ^ 2 : ℚ) *
      (Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c) * Ycomb a b c d e f ^ 2 = G2Num.SixJ.sixjSq a b c d e f

/-- ★ T5 -/
theorem tet4_eq (hR : hRacahId) (a b c d e f : ℕ) : tet 4 a b c d e f =
    ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) * ((f : ℝ) + 1) * sixjSqR a b c d e f := by
  rw [tet4_eq_Ycomb, sixjSqR, ← hR a b c d e f]
  push_cast
  generalize (a : ℝ) + 1 = A
  generalize (b : ℝ) + 1 = B
  generalize (c : ℝ) + 1 = C
  generalize (d : ℝ) + 1 = D
  generalize (e : ℝ) + 1 = E
  generalize (f : ℝ) + 1 = F
  ring

/-- ★ T6 -/
theorem hRec4_ii_holds (hR : hRacahId) (L : ℕ) : hRec4_ii sixjSqR L :=
  hRec4_ii_of_tet4 (tet4_eq hR) L

theorem hRecoupling4_holds (hR : hRacahId) (L : ℕ) : hRecoupling4 sixjSqR L :=
  hRecoupling4_of_ii (hRec4_ii_holds hR L)

end G2S4a
