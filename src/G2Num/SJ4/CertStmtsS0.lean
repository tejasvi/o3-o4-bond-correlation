/- patched from CertStmtsS0.lean 04561ee1 with (0 replacements) -/
/- generated (mode m2s4c) from CertStmtsS0.lean 5402094e -/
/-
G2Num.SJ4.CertStmtsS0 (statements only; the S0 stage of cert_of_verdict for core 5c, model 4, split into three parts; rows in
 written before any proof). X~(t) = c⁵ e^{-κt} MOp4 (J0 + t) is computed as D(t) A2(t) A1(t) D(t) (L5StmtsF). The
real data of the factors at t: dRe = the i-th t-derivative of the diagonal dDiag at the core's state s; aRe = the CSR entry
Σ_q g_q κ_{c q} w^{(k)}_{lab q}(t) of a tuple factor, w = wPl (plain, f = 0) or wIn (inserted, f = 1), κ = the exact 6j² class
values (stmt_L53_struct). S0.1: the point family PTOf encloses them at t = 0 (orders ≤ 2). S0.2: the interval family BLOf encloses
them at every t of the interval (orders ≤ 3). S0.3: the t-derivatives (orders ≤ 3) of X~(t) ξ are the Leibniz sums of these data.
With applyK_holds (L5.2) and scalar Taylor expansions per entry these give stmt_S0_vtmv.
-/
import G2SJ.MStmt4
import G2Num.SJ4.L5StmtsF

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 MeasureTheory G2Num.CertS4c

/-- the number of hubs of level L (rows of A1) -/
def nHub (iv : IvData) : ℕ := (G2Num.StripS4v.buildStructV iv.L iv.L P).nH

/-- the real diagonal data: D^{(i)}(t) at the core's state s -/
def dRe (iv : IvData) (t : ℝ) (i s : ℕ) : ℝ :=
  iteratedDeriv i (dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) ![(stOf iv).t[s]!, (stOf iv).h[s]!, (stOf iv).b[s]!]) t

/-- the real CSR entry e of the k-th t-derivative of a tuple factor with flag f (plain or inserted weights) -/
def aRe (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (t : ℝ) (f k e : ℕ) : ℝ :=
  ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κc (tupC T off q) *
    iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) T.lab[q]! else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) T.lab[q]!)
      t)).sum

/-- S0.1: the point family encloses the factor data at t = 0, orders ≤ 2 -/
def stmt_S0_ptEncl : Prop :=
  ∀ iv : IvData, HypC iv → ∀ κc : ℕ → ℝ, ClassEncl (SOf iv).t1 (SOf iv) (SOf iv).off1 κc →
    ClassEncl (SOf iv).t2 (SOf iv) (SOf iv).off2 κc →
    OpEncl (PTOf iv) 2 (nSt iv) (nHub iv) (dRe iv 0) (dRe iv 0) (aRe iv (SOf iv).t1 (SOf iv).off1 κc 0)
      (aRe iv (SOf iv).t2 (SOf iv).off2 κc 0)

/-- S0.2: the interval family encloses the factor data at every t of the interval, orders ≤ 3 -/
def stmt_S0_blEncl : Prop :=
  ∀ iv : IvData, HypC iv → ∀ κc : ℕ → ℝ, ClassEncl (SOf iv).t1 (SOf iv) (SOf iv).off1 κc →
    ClassEncl (SOf iv).t2 (SOf iv) (SOf iv).off2 κc → ∀ t, InI iv t →
    OpEncl (BLOf iv) 3 (nSt iv) (nHub iv) (dRe iv t) (dRe iv t) (aRe iv (SOf iv).t1 (SOf iv).off1 κc t)
      (aRe iv (SOf iv).t2 (SOf iv).off2 κc t)

/-- S0.3: with the exact class values of L5.3, the t-derivatives of X~(t) ξ are the Leibniz sums of the factor data -/
def stmt_S0_leibniz : Prop :=
  ∀ iv : IvData, HypC iv → ∀ κc : ℕ → ℝ, ClassEncl (SOf iv).t1 (SOf iv) (SOf iv).off1 κc →
    ClassEncl (SOf iv).t2 (SOf iv) (SOf iv).off2 κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInnerV (G2Num.StripS4v.buildStructV iv.L iv.L P) wA wB i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 3 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (PTOf iv) (kf1 (PTOf iv) kd) (kf2 (PTOf iv) kd) n (dRe iv t) (dRe iv t)
          (aRe iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

end G2Num.CertSJ4.M
