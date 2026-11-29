/-
G2Num.L5StmtsN3 (statements only; the N = 3 forms of L5 for core 5c, model 3; handed off by the routing 2026-11-28). The data
preparation is model 4's (G2Num.L5Stmts: J0Q, hQ, pairsSI, B0of, BIof, ksOf, tcOf, Ivl, all reading iv.model) with the model-3 data
i_l = kConc 3 l (the packed pair at index l, Link.besselDatum 3) and the model-3 branches of the core: besselTab (nu = l, k = W = the
hull of the endpoint pairs, u = i_{l+1}/i_l, c1 = 2l + 2, c2 = 2l + 3), ks[l] = the iHi pair l (no division), truncConsts (o3cert6:
three-j weights by G2Num.SixJ.three0SqQ, its own tail scheme for Qb and RQb, qr5 with 2 AE + 2). The targets are the model-4 ones
with N = 3: TriMode (general N, κ_Q^tri = kapQtri 3), Trunc5 norm_QL_bvec_sq / norm_QL_RKhalf_V_sq (Theta 3 = (2t+1)(2h+1)(2b+1)
three0Sq, G2S4a.Theta3 Theta_N3), the rate of N = 3.
-/
import G2Num.L5Stmts

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- the common hypotheses of a model-3 interval -/
def Hyp3 (iv : IvData) (cf : Cfg) : Prop :=
  iv.model = 3 ∧ G2Num.Link5c.DataOK iv ∧ iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ 0 < J0Q iv - hQ iv ∧ cf.L = iv.L

/-! ### L5.1 Bessel data, model 3 -/

/-- BI encloses k_l = i_l at every J of the interval -/
def stmt_bessel_k3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → ∀ l ≤ cf.AE, ∀ J ∈ Ivl iv, ((BIof iv cf).k[l]!).Mem (kConc 3 l J)

/-- BI encloses the rate r_l = k_l'/k_l and its first three derivatives at every J of the interval -/
def stmt_bessel_r3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → ∀ l ≤ cf.AE, ∀ J ∈ Ivl iv,
    ((BIof iv cf).r[l]!).Mem (rate 3 l J) ∧ ((BIof iv cf).r1[l]!).Mem (deriv (rate 3 l) J) ∧
      ((BIof iv cf).r2[l]!).Mem (deriv (deriv (rate 3 l)) J) ∧ ((BIof iv cf).r3[l]!).Mem (deriv (deriv (deriv (rate 3 l))) J)

/-- B0 encloses k_l, W_l = k_l, r_l and its first two derivatives at J0 -/
def stmt_bessel_J0_3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → ∀ l ≤ cf.LV,
    ((B0of iv cf).k[l]!).Mem (kConc 3 l (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).W[l]!).Mem (kConc 3 l (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).r[l]!).Mem (rate 3 l (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).r1[l]!).Mem (deriv (rate 3 l) (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).r2[l]!).Mem (deriv (deriv (rate 3 l)) (G2Num.Link5c.J0F iv))

/-- ks[l] encloses k_l(J0 + h) -/
def stmt_ks3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → ∀ l ≤ cf.AEX,
    ((ksOf iv cf)[l]!).Mem (kConc 3 l (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv))

/-! ### L5.4 truncation constants, model 3 (tri mode) -/

def stmt_tauInf3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    Real.exp (2 * J) * kapQtri 3 J iv.L ≤ ((tcOf iv cf).tauInf : ℝ) / 2 ^ Q

def stmt_cQ3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    Real.exp (2 * J) * Real.sqrt (kConc 3 0 J ^ 3 * kapQtri 3 J iv.L) ≤ ((tcOf iv cf).cQ : ℝ) / 2 ^ Q

def stmt_Qb3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    ‖QL 3 iv.L (bvec 3 J)‖ ≤ ((tcOf iv cf).Qb : ℝ) / 2 ^ Q

def stmt_RQb3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    Real.sqrt (∑ τ : Fin 3, ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2) ≤ ((tcOf iv cf).RQb : ℝ) / 2 ^ Q

def stmt_rQ3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp3 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv, ∀ l : ℕ, iv.L + 1 ≤ l →
    rate 3 l J * Real.sqrt (kConc 3 l J / kConc 3 (iv.L + 1) J) ≤ ((tcOf iv cf).rQ : ℝ) / 2 ^ Q

end G2Num.L5
