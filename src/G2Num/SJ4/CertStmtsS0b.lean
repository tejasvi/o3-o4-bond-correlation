/- patched from CertStmtsS0b.lean 27d82e04 with (1 replacements) -/
/- generated (mode m2s4c) from CertStmtsS0b.lean 9b1649ea -/
/-
G2Num.SJ4.CertStmtsS0b (statements only; supersedes the three statements of CertStmtsS0 5402094e, whose definitions nHub, dRe, aRe it
reuses): the same S0 parts with the CSR shapes TupWF of both tuple factors as hypotheses (they come from stmt_L53_struct, with the
class enclosures ClassEncl). Rows in (S0 stage split, revision line).
-/
import G2Num.SJ4.CertStmtsS0

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 MeasureTheory G2Num.CertS4c

/-- the facts of stmt_L53_struct used by S0 at an interval: CSR shapes of both factors and the class values κc -/
def L53At (iv : IvData) (κc : ℕ → ℝ) : Prop :=
  TupWF (SOf iv).t1 (nHub iv) (nSt iv) iv.L ∧ TupWF (SOf iv).t2 (nSt iv) (nHub iv) iv.L ∧
    ClassEncl (SOf iv).t1 (SOf iv) (SOf iv).off1 κc ∧ ClassEncl (SOf iv).t2 (SOf iv) (SOf iv).off2 κc

/-- S0.1 (revised): the point family encloses the factor data at t = 0, orders ≤ 2 -/
def stmt_S0_ptEncl2 : Prop :=
  ∀ iv : IvData, HypC iv → ∀ κc : ℕ → ℝ, L53At iv κc →
    OpEncl (PTOf iv) 2 (nSt iv) (nHub iv) (dRe iv 0) (dRe iv 0) (aRe iv (SOf iv).t1 (SOf iv).off1 κc 0)
      (aRe iv (SOf iv).t2 (SOf iv).off2 κc 0)

/-- S0.2 (revised): the interval family encloses the factor data at every t of the interval, orders ≤ 3 -/
def stmt_S0_blEncl2 : Prop :=
  ∀ iv : IvData, HypC iv → ∀ κc : ℕ → ℝ, L53At iv κc → ∀ t, InI iv t →
    OpEncl (BLOf iv) 3 (nSt iv) (nHub iv) (dRe iv t) (dRe iv t) (aRe iv (SOf iv).t1 (SOf iv).off1 κc t)
      (aRe iv (SOf iv).t2 (SOf iv).off2 κc t)

/-- S0.3 (revised): with L5.3's composition identity, the t-derivatives of X~(t) ξ are the Leibniz sums of the factor data -/
def stmt_S0_leibniz2 : Prop :=
  ∀ iv : IvData, HypC iv → ∀ κc : ℕ → ℝ, L53At iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInnerV (G2Num.StripS4v.buildStructV iv.L iv.L P) wA wB i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 3 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (PTOf iv) (kf1 (PTOf iv) kd) (kf2 (PTOf iv) kd) n (dRe iv t) (dRe iv t)
          (aRe iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

end G2Num.CertSJ4.M
