/- G2Num.SJ3N.CertStmtsS0_3 (generated from G2Num.CertStmtsS0_3; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5S0j
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 MeasureTheory

open G2Num.CertS3c

def wP3 (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 3 a J
  | .TX => fun a => deriv (kConc 3 a) J
  | .TY => fun a => kConc 3 a J
  | .TXY => fun a => deriv (kConc 3 a) J

def wQ3 (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 3 a J
  | .TX => fun a => kConc 3 a J
  | .TY => fun a => deriv (kConc 3 a) J
  | .TXY => fun a => deriv (kConc 3 a) J

def Xtil3 (iv : IvData) (k : Kind) (t : ℝ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  (cP iv ^ 5 * Real.exp (-(kapR iv * t))) •
    MOp3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.LinkS3c.J0S3 iv + t) iv.L (iv.L) (wP3 k (G2Num.LinkS3c.J0S3 iv + t)) (wQ3 k (G2Num.LinkS3c.J0S3 iv + t)) (stE iv)

def HypC3 (iv : IvData) : Prop := iv.model = 3 ∧ G2Num.LinkS3c.DataOKS3 iv ∧ (∀ L, hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L) ∧ setupOk iv = true

def wPl3 (J0 c kap : ℝ) (l : ℕ) (t : ℝ) : ℝ := c * kConc 3 l (J0 + t) * Real.exp (-(kap / 5 * t))

def wIn3 (J0 c kap : ℝ) (l : ℕ) (t : ℝ) : ℝ := c * kConc 3 l (J0 + t) * rate 3 l (J0 + t) * Real.exp (-(kap / 5 * t))

def dDiag3 (J0 c kap : ℝ) (s : Fin 3 → ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (c * kConc 3 (s 0) (J0 + t) * (c * kConc 3 (s 1) (J0 + t)) * (c * kConc 3 (s 2) (J0 + t))) * Real.exp (-(3 * kap / 10 * t))

def nHub3 (iv : IvData) : ℕ := (G2Num.StripS3v.buildStruct3V iv.L iv.L P).nH

def dRe3 (iv : IvData) (t : ℝ) (i s : ℕ) : ℝ :=
  iteratedDeriv i (dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) ![(stOf iv).t[s]!, (stOf iv).h[s]!, (stOf iv).b[s]!]) t

def aRe3 (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (t : ℝ) (f k e : ℕ) : ℝ :=
  ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κc (tupC T off q) *
    iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) T.lab[q]! else wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) T.lab[q]!)
      t)).sum

def L53At3 (iv : IvData) (κc : ℕ → ℝ) : Prop :=
  TupWF (SOf iv).t1 (nHub3 iv) (nSt iv) (iv.L) ∧ TupWF (SOf iv).t2 (nSt iv) (nHub3 iv) (iv.L) ∧
    ClassEncl (SOf iv).t1 (SOf iv) (SOf iv).off1 κc ∧ ClassEncl (SOf iv).t2 (SOf iv) (SOf iv).off2 κc

def stmt_S0_ptEncl2_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → ∀ κc : ℕ → ℝ, L53At3 iv κc →
    OpEncl (PTOf iv) 2 (nSt iv) (nHub3 iv) (dRe3 iv 0) (dRe3 iv 0) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0)
      (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0)

def stmt_S0_blEncl3_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → iv.L ≤ 59 → ∀ κc : ℕ → ℝ, L53At3 iv κc → ∀ t, InI iv t →
    OpEncl (BLOf iv) 3 (nSt iv) (nHub3 iv) (dRe3 iv t) (dRe3 iv t) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t)
      (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t)

def stmt_S0_leibniz3_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → ∀ κc : ℕ → ℝ, L53At3 iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), G2Num.L5.replayInner3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L) wB wA i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 3 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (BLOf iv) (kf1 (BLOf iv) kd) (kf2 (BLOf iv) kd) n (dRe3 iv t) (dRe3 iv t)
          (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

def stmt_S0_leibniz3pt_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → ∀ κc : ℕ → ℝ, L53At3 iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), G2Num.L5.replayInner3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L) wB wA i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 2 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (PTOf iv) (kf1 (PTOf iv) kd) (kf2 (PTOf iv) kd) n (dRe3 iv t) (dRe3 iv t)
          (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

def stmt_S0_vtmv2_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → iv.L ≤ 59 → ∀ (kinds : Array Kind) (v : VT) (φ : ℝ → ℕ → ℝ),
    VT.Encl (G2Num.L5S3.hQs3 iv) v (nSt iv) φ →
    ∀ q < kinds.size, VT.Encl (G2Num.L5S3.hQs3 iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds v).1[q]!) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)

end G2Num.CertSJ3N.M
