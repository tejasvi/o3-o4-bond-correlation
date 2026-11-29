/-
G2Num.CertStmtsS0_3 (statements only; generated part (a); rows in "N = 3 S0 chain"
): the N = 3 S0 chain for the strip (core 5c, model 3, vertical range Lv = 2L), the model-4 chain with the
deltas listed in the generator: W = k (kConc 3), rates of N = 3, the replay matrix MOp3 in the signed basis eS3, the N = 3 structure
buildStruct3 (one signed class per tuple, replayInner3 with the weight of t2 first), HypC3 with hRecoupling3.
-/
import G2Num.CertStmtsS0e
import G2Num.CertStmts5e
import G2Num.L5StmtsF3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory

/-! ### the model-3 objects -/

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
  (cR iv ^ 5 * Real.exp (-(kapR iv * t))) •
    MOp3 sixjR three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 k (J0F iv + t)) (wQ3 k (J0F iv + t)) (stE iv)

def HypC3 (iv : IvData) : Prop := iv.model = 3 ∧ DataOK iv ∧ (∀ L, hRecoupling3 sixjR three0R L) ∧ setupOk iv = true

def HypC2_3 (iv : IvData) : Prop := HypC3 iv ∧ DataCond5c iv

def wPl3 (J0 c kap : ℝ) (l : ℕ) (t : ℝ) : ℝ := c * kConc 3 l (J0 + t) * Real.exp (-(kap / 5 * t))

def wIn3 (J0 c kap : ℝ) (l : ℕ) (t : ℝ) : ℝ := c * kConc 3 l (J0 + t) * rate 3 l (J0 + t) * Real.exp (-(kap / 5 * t))

def dDiag3 (J0 c kap : ℝ) (s : Fin 3 → ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (c * kConc 3 (s 0) (J0 + t) * (c * kConc 3 (s 1) (J0 + t)) * (c * kConc 3 (s 2) (J0 + t))) * Real.exp (-(3 * kap / 10 * t))

def nHub3 (iv : IvData) : ℕ := (G2Num.StripS3.buildStruct3 iv.L P).nH

def dRe3 (iv : IvData) (t : ℝ) (i s : ℕ) : ℝ :=
  iteratedDeriv i (dDiag3 (J0F iv) (cR iv) (kapR iv) ![(stOf iv).t[s]!, (stOf iv).h[s]!, (stOf iv).b[s]!]) t

def aRe3 (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (t : ℝ) (f k e : ℕ) : ℝ :=
  ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κc (tupC T off q) *
    iteratedDeriv k (if f = 0 then wPl3 (J0F iv) (cR iv) (kapR iv) T.lab[q]! else wIn3 (J0F iv) (cR iv) (kapR iv) T.lab[q]!)
      t)).sum

def L53At3 (iv : IvData) (κc : ℕ → ℝ) : Prop :=
  TupWF (SOf iv).t1 (nHub3 iv) (nSt iv) (2 * iv.L) ∧ TupWF (SOf iv).t2 (nSt iv) (nHub3 iv) (2 * iv.L) ∧
    ClassEncl (SOf iv).t1 (SOf iv) (SOf iv).off1 κc ∧ ClassEncl (SOf iv).t2 (SOf iv) (SOf iv).off2 κc

/-! ### the N = 3 S0 chain (strip, Lv = 2L) -/

/-- S0.1 (revised): the point family encloses the factor data at t = 0, orders ≤ 2 -/
def stmt_S0_ptEncl2_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → ∀ κc : ℕ → ℝ, L53At3 iv κc →
    OpEncl (PTOf iv) 2 (nSt iv) (nHub3 iv) (dRe3 iv 0) (dRe3 iv 0) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0)
      (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0)

/-- S0.2 (revised): the interval family encloses the factor data at every t of the interval, orders ≤ 3, for L ≤ 59 -/
def stmt_S0_blEncl3_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → iv.L ≤ 59 → ∀ κc : ℕ → ℝ, L53At3 iv κc → ∀ t, InI iv t →
    OpEncl (BLOf iv) 3 (nSt iv) (nHub3 iv) (dRe3 iv t) (dRe3 iv t) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t)
      (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t)

/-- **S0.3 (corrected)**: with L5.3's composition identity and 0 ≤ cwQ, the t-derivatives of X~(t) ξ (orders ≤ 3) are the
Leibniz sums of the factor data over the CSR shapes of the interval family BLOf -/
def stmt_S0_leibniz3_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → 0 ≤ iv.cwQ → ∀ κc : ℕ → ℝ, L53At3 iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 3 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (BLOf iv) (kf1 (BLOf iv) kd) (kf2 (BLOf iv) kd) n (dRe3 iv t) (dRe3 iv t)
          (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

/-- **S0.3 (corrected), point family**: the same with PTOf for the orders n ≤ 2 -/
def stmt_S0_leibniz3pt_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → 0 ≤ iv.cwQ → ∀ κc : ℕ → ℝ, L53At3 iv κc →
    (∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j) →
    ∀ (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ), n ≤ 2 → ∀ t, InI iv t → ∀ i (hi : i < nSt iv),
      iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
        leibnizR (PTOf iv) (kf1 (PTOf iv) kd) (kf2 (PTOf iv) kd) n (dRe3 iv t) (dRe3 iv t)
          (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i

/-- S0 (revised): vtmv encloses X~ of its kinds on enclosed vector polynomials, for L ≤ 59 and cw ≥ 0 -/
def stmt_S0_vtmv2_3 : Prop :=
  ∀ iv : IvData, HypC3 iv → iv.L ≤ 59 → 0 ≤ iv.cwQ → ∀ (kinds : Array Kind) (v : VT) (φ : ℝ → ℕ → ℝ),
    VT.Encl (G2Num.L5.hQ iv) v (nSt iv) φ →
    ∀ q < kinds.size, VT.Encl (G2Num.L5.hQ iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds v).1[q]!) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)

end G2Num.Cert5c

#check @G2Num.Cert5c.Xtil3
#check @G2Num.Cert5c.HypC3
#check @G2Num.Cert5c.L53At3
#check @G2Num.Cert5c.stmt_S0_ptEncl2_3
#check @G2Num.Cert5c.stmt_S0_blEncl3_3
#check @G2Num.Cert5c.stmt_S0_leibniz3_3
#check @G2Num.Cert5c.stmt_S0_leibniz3pt_3
#check @G2Num.Cert5c.stmt_S0_vtmv2_3
