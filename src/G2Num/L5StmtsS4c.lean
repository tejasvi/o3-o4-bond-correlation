/-
G2Num.L5StmtsS4c (statements only; the small-J forms of L5 for the small-J core c, G2Num.PilotSmallJ4c, namespace PilotS4c, N = 4, op
mode; handed off by the routing 2026-11-28). Mirrors of the small-J checkInterval's data preparation: J0Qs, hQs, pairsSIs, B0ofS,
BIofS, ksOfS (l ≤ AE + 1 with AE = L + 20, LV = L), tcOfS (truncConstsOp); HypS includes the sizes the core checks at stage
"data size". L5.1: the same besselTab as core 5c, model 4. L5.4 op mode: the vertical tails with A = L (G2S4a.Trunc7
norm_Top_sub_vert_le, norm_TX_sub_vert_le / norm_TY_sub_vert_le, norm_TXY_sub_vert_le: epsV, dTX, dTXY), τ∞ and c with
κ_Q^op = k_{L+1} k_0² (G2S4a.Trunc4 kS_le_kapQ), Qb and RQb (region(F, G, F) over the labels > L, no finite part), rQ.
-/
import G2Num.LinkStmts5c
import G2Num.IVecSoundS4c
import G2S4a.TriMode
import G2S4a.Trunc7
import G2S4a.ZonalSum

noncomputable section

namespace G2Num.L5S

open G2S4a G2Kernel G2Num.PilotS4c

/-- J0 and h at scale 2^Q (the small-J checkInterval's J0, hq) -/
def J0Qs (iv : IvData) : Int := (iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int)
def hQs (iv : IvData) : Int := (iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int)

/-- the packed data as intervals -/
def pairsSIs (d : PackedData) : Array SI :=
  let a := unpackI d
  (Array.range (a.size / 2)).map (fun i => (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI))

/-- the Bessel table at J0 (before the cw scaling of W), over the interval, the k table, the truncation constants -/
def B0ofS (iv : IvData) (cf : Cfg) : BTab := besselTab iv.model (J0Qs iv) (J0Qs iv) (pairsSIs iv.iMid) (pairsSIs iv.iMid) cf.LV
def BIofS (iv : IvData) (cf : Cfg) : BTab :=
  besselTab iv.model (J0Qs iv - hQs iv) (J0Qs iv + hQs iv) (pairsSIs iv.iLo) (pairsSIs iv.iHi) cf.AE
def ksOfS (iv : IvData) (cf : Cfg) : Array SI :=
  (Array.range (cf.AE + 2)).map (fun l => (2 : SI) * (pairsSIs iv.iHi)[l + 1]! / SI.pt (J0Qs iv + hQs iv))
def tcOfS (iv : IvData) (cf : Cfg) : TC :=
  truncConstsOp cf (ksOfS iv cf) (BIofS iv cf) (SI.pt (J0Qs iv + hQs iv)) (SI.pt (J0Qs iv - hQs iv))

/-- the common hypotheses: model 4, the Bessel enclosures, the sizes of stage "data size", positive lower end, cf.L = iv.L -/
def HypS (iv : IvData) (cf : Cfg) : Prop :=
  iv.model = 4 ∧ G2Num.Link5c.DataOKS4 iv ∧ cf.AE + 3 ≤ (pairsSIs iv.iLo).size ∧ cf.AE + 3 ≤ (pairsSIs iv.iHi).size ∧
    cf.LV + 3 ≤ (pairsSIs iv.iMid).size ∧ iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ 0 < J0Qs iv - hQs iv ∧ cf.L = iv.L

/-- the interval [J0 - h, J0 + h] -/
def IvlS (iv : IvData) : Set ℝ := Set.Icc (G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)

/-! ### L5.1 Bessel data (as core 5c, model 4) -/

def stmt_bessel_kS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → ∀ l ≤ cf.AE, ∀ J ∈ IvlS iv, ((BIofS iv cf).k[l]!).Mem (kConc 4 l J)

def stmt_bessel_rS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → ∀ l ≤ cf.AE, ∀ J ∈ IvlS iv,
    ((BIofS iv cf).r[l]!).Mem (rate 4 l J) ∧ ((BIofS iv cf).r1[l]!).Mem (deriv (rate 4 l) J) ∧
      ((BIofS iv cf).r2[l]!).Mem (deriv (deriv (rate 4 l)) J) ∧ ((BIofS iv cf).r3[l]!).Mem (deriv (deriv (deriv (rate 4 l))) J)

def stmt_bessel_J0S : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → ∀ l ≤ cf.LV,
    ((B0ofS iv cf).k[l]!).Mem (kConc 4 l (G2Num.Link5c.J0S iv)) ∧
      ((B0ofS iv cf).W[l]!).Mem (((l : ℝ) + 1) * kConc 4 l (G2Num.Link5c.J0S iv)) ∧
      ((B0ofS iv cf).r[l]!).Mem (rate 4 l (G2Num.Link5c.J0S iv)) ∧
      ((B0ofS iv cf).r1[l]!).Mem (deriv (rate 4 l) (G2Num.Link5c.J0S iv)) ∧
      ((B0ofS iv cf).r2[l]!).Mem (deriv (deriv (rate 4 l)) (G2Num.Link5c.J0S iv))

def stmt_ksS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → ∀ l ≤ cf.AE + 1,
    ((ksOfS iv cf)[l]!).Mem (kConc 4 l (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv))

/-! ### L5.4 op mode -/

/-- eps_V bounds k_0³ τ (2e^J + τ), τ = ktail 4 J L (Trunc7 norm_Top_sub_vert_le with A = L) -/
def stmt_epsVS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    kConc 4 0 J ^ 3 * (ktail 4 J iv.L * (2 * Real.exp J + ktail 4 J iv.L)) ≤ ((tcOfS iv cf).epsV : ℝ) / 2 ^ Q

/-- dTX bounds k_0³ (τ' (e^J + τ) + e^J τ) (Trunc7 norm_TX_sub_vert_le and norm_TY_sub_vert_le) -/
def stmt_dTXS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    kConc 4 0 J ^ 3 * (dktail 4 J iv.L * (Real.exp J + ktail 4 J iv.L) + Real.exp J * ktail 4 J iv.L) ≤
      ((tcOfS iv cf).dTX : ℝ) / 2 ^ Q

/-- dTXY bounds k_0³ τ' (2e^J + τ') (Trunc7 norm_TXY_sub_vert_le) -/
def stmt_dTXYS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    kConc 4 0 J ^ 3 * (dktail 4 J iv.L * (2 * Real.exp J + dktail 4 J iv.L)) ≤ ((tcOfS iv cf).dTXY : ℝ) / 2 ^ Q

/-- τ∞ bounds e^{2J} κ_Q^op, κ_Q^op = k_{L+1} k_0² -/
def stmt_tauInfS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    Real.exp (2 * J) * (kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2) ≤ ((tcOfS iv cf).tauInf : ℝ) / 2 ^ Q

/-- c bounds e^{2J} (k_0³ κ_Q^op)^{1/2} -/
def stmt_cQS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    Real.exp (2 * J) * Real.sqrt (kConc 4 0 J ^ 3 * (kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2)) ≤
      ((tcOfS iv cf).cQ : ℝ) / 2 ^ Q

def stmt_QbS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    ‖QL 4 iv.L (bvec 4 J)‖ ≤ ((tcOfS iv cf).Qb : ℝ) / 2 ^ Q

def stmt_RQbS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv,
    Real.sqrt (∑ τ : Fin 3, ‖QL 4 iv.L (RKhalf 4 J τ (Vop 4 J (one 4)))‖ ^ 2) ≤ ((tcOfS iv cf).RQb : ℝ) / 2 ^ Q

def stmt_rQS : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS iv cf → (tcOfS iv cf).ok = true → ∀ J ∈ IvlS iv, ∀ l : ℕ, iv.L + 1 ≤ l →
    rate 4 l J * Real.sqrt (kConc 4 l J / kConc 4 (iv.L + 1) J) ≤ ((tcOfS iv cf).rQ : ℝ) / 2 ^ Q

end G2Num.L5S
