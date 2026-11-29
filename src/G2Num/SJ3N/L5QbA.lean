/- G2Num.SJ3N.L5QbA (generated from G2Num.L5QbA; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5TruncR
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open Finset

def e3 : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ where
  toFun s := (s 0, s 1, s 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

end G2Num.CertSJ3N.L5
