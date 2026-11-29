/-
G2Num.S3StmtsS0 (statements only for main, package S0.3;: the corrected S0.3 statement.
stmt_S0_leibniz (CertStmtsS0 5402094e) and stmt_S0_leibniz2 (CertStmtsS0b 9b1649ea) have two defects:
(a) the Leibniz sum is taken over the point family PTOf iv = buildPT … = buildOp … 2, whose factor arrays have the orders 0-2
only, so at n = 3 the entries (PTOf iv).A1M[f]![3]! and (PTOf iv).A2M[f]![3]! are the default FacM (indptr #[]), csrRow vanishes
there and the terms A1''' and A2''' are lost;
(b) the diagonal √(c W_t · c W_h · c W_bb) e^{-(3κ/10) t} vanishes for c = cwQ/2^Q < 0 while X~(t) = c⁵ e^{-κt} MOp4 does not,
and HypC does not bound cwQ.
stmt_S0_leibniz3 (the ruling 2026-11-28): the binders of stmt_S0_leibniz2, the hypothesis 0 ≤ iv.cwQ, and the interval family
BLOf iv = buildBL … = buildOp … 3 (orders 0-3, the same tuple shapes and swap flag) in the Leibniz sum. stmt_S0_leibniz3pt: the
point-family form for n ≤ 2.
-/
import G2Num.CertStmtsS0b

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory

/-- **S0.3 (corrected)**: with L5.3's composition identity and 0 ≤ cwQ, the t-derivatives of X~(t) ξ (orders ≤ 3) are the
Leibniz sums of the factor data over the CSR shapes of the interval family BLOf -/
def stmt_S0_leibniz3 : Prop :=
  ∀ iv : IvData, HypC iv → 0 ≤ iv.cwQ → ∀ κc : ℕ → ℝ, L53At iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 3 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (BLOf iv) (kf1 (BLOf iv) kd) (kf2 (BLOf iv) kd) n (dRe iv t) (dRe iv t)
          (aRe iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

/-- **S0.3 (corrected), point family**: the same with PTOf for the orders n ≤ 2 -/
def stmt_S0_leibniz3pt : Prop :=
  ∀ iv : IvData, HypC iv → 0 ≤ iv.cwQ → ∀ κc : ℕ → ℝ, L53At iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 2 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (PTOf iv) (kf1 (PTOf iv) kd) (kf2 (PTOf iv) kd) n (dRe iv t) (dRe iv t)
          (aRe iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

end G2Num.Cert5c
