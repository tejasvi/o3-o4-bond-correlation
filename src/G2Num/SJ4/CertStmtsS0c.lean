/- patched from CertStmtsS0c.lean f4fa0206 with (0 replacements) -/
/- generated (mode m2s4c) from CertStmtsS0c.lean 38510562 -/
/-
G2Num.SJ4.CertStmtsS0c (statement only; revision of stmt_S0_blEncl2 of G2Num.CertStmtsS0b 9b1649ea, which stays unchanged): S0.2 with the
extra hypothesis iv.L ≤ 59. Core 5c's buildBL reads BI.r, r1, r2, r3 at every vertical label l ≤ LV = 2L, and BI has AE + 1 = L + 60
entries, so for L ≥ 60 the weight families of the labels in (L + 59, 2L] read the default ⟨0, 0⟩ (FINDING in,
2026-11-28T05:50:07Z). Every certified strip has L ≤ 30.
-/
import G2Num.SJ4.CertStmtsS0b

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-- S0.2 (revised): the interval family encloses the factor data at every t of the interval, orders ≤ 3, for L ≤ 59 -/
def stmt_S0_blEncl3 : Prop :=
  ∀ iv : IvData, HypC iv → iv.L ≤ 59 → ∀ κc : ℕ → ℝ, L53At iv κc → ∀ t, InI iv t →
    OpEncl (BLOf iv) 3 (nSt iv) (nHub iv) (dRe iv t) (dRe iv t) (aRe iv (SOf iv).t1 (SOf iv).off1 κc t)
      (aRe iv (SOf iv).t2 (SOf iv).off2 κc t)

end G2Num.CertSJ4.M
