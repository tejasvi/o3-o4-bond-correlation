/-
G2Num.L5StmtsS3c (statements only; the L5 forms of the small-J N = 3 core G2Num.PilotSmallJ3c, namespace PilotS3c, N = 3, op mode;
for). The cross of G2Num.L5StmtsN3 (model-3 Bessel data) and
G2Num.L5StmtsS4c (op mode). Mirrors of the small-J N = 3 checkInterval's data preparation: J0Qs3, hQs3, pairsSIs3, B0ofS3, BIofS3,
ksOfS3 (ks[l] = Ihi[l], l ≤ AE + 1 with AE = L + 20, LV = L), tcOfS3 (truncConstsOp3); HypS3 includes the sizes the core checks at
stage "data size". L5.1: besselTab at model 3 (k_l = W_l = i_l). L5.4 op mode: the vertical tails with A = L (G2S4a.Trunc7, general in
N: d_a = 2a + 1 at N = 3), τ∞ and c with κ_Q^op = k_{L+1} k_0², Qb and RQb (the 3j sum identity, m_all and m_Q, split at L), rQ.
-/
import G2Num.LinkStmtsS3c
import G2Num.IVecSoundS3c
import G2S4a.TriMode
import G2S4a.Trunc7
import G2S4a.ZonalSum

set_option autoImplicit false

noncomputable section

namespace G2Num.L5S3

open G2S4a G2Kernel G2Num.PilotS3c

/-- J0 and h at scale 2^Q (the small-J N = 3 checkInterval's J0, hq) -/
def J0Qs3 (iv : IvData) : Int := (iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int)
def hQs3 (iv : IvData) : Int := (iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int)

/-- the packed data as intervals -/
def pairsSIs3 (d : PackedData) : Array SI :=
  let a := unpackI d
  (Array.range (a.size / 2)).map (fun i => (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI))

/-- the Bessel table at J0 (before the cw scaling of W), over the interval, the k table, the truncation constants -/
def B0ofS3 (iv : IvData) (cf : Cfg) : BTab := besselTab iv.model (J0Qs3 iv) (J0Qs3 iv) (pairsSIs3 iv.iMid) (pairsSIs3 iv.iMid) cf.LV
def BIofS3 (iv : IvData) (cf : Cfg) : BTab :=
  besselTab iv.model (J0Qs3 iv - hQs3 iv) (J0Qs3 iv + hQs3 iv) (pairsSIs3 iv.iLo) (pairsSIs3 iv.iHi) cf.AE
def ksOfS3 (iv : IvData) (cf : Cfg) : Array SI :=
  (Array.range (cf.AE + 2)).map (fun l => (pairsSIs3 iv.iHi)[l]!)
def tcOfS3 (iv : IvData) (cf : Cfg) : TC :=
  truncConstsOp3 cf (ksOfS3 iv cf) (BIofS3 iv cf) (SI.pt (J0Qs3 iv + hQs3 iv)) (SI.pt (J0Qs3 iv - hQs3 iv))

/-- the common hypotheses: model 3, the Bessel enclosures, the sizes of stage "data size", positive lower end, cf.L = iv.L -/
def HypS3 (iv : IvData) (cf : Cfg) : Prop :=
  iv.model = 3 ∧ G2Num.LinkS3c.DataOKS3 iv ∧ cf.AE + 3 ≤ (pairsSIs3 iv.iLo).size ∧ cf.AE + 3 ≤ (pairsSIs3 iv.iHi).size ∧
    cf.LV + 3 ≤ (pairsSIs3 iv.iMid).size ∧ iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ 0 < J0Qs3 iv - hQs3 iv ∧ cf.L = iv.L

/-- the interval [J0 - h, J0 + h] -/
def IvlS3 (iv : IvData) : Set ℝ :=
  Set.Icc (G2Num.LinkS3c.J0S3 iv - G2Num.LinkS3c.hS3 iv) (G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv)

/-! ### L5.1 Bessel data, model 3 -/

def stmt_bessel_kS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → ∀ l ≤ cf.AE, ∀ J ∈ IvlS3 iv, ((BIofS3 iv cf).k[l]!).Mem (kConc 3 l J)

def stmt_bessel_rS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → ∀ l ≤ cf.AE, ∀ J ∈ IvlS3 iv,
    ((BIofS3 iv cf).r[l]!).Mem (rate 3 l J) ∧ ((BIofS3 iv cf).r1[l]!).Mem (deriv (rate 3 l) J) ∧
      ((BIofS3 iv cf).r2[l]!).Mem (deriv (deriv (rate 3 l)) J) ∧ ((BIofS3 iv cf).r3[l]!).Mem (deriv (deriv (deriv (rate 3 l))) J)

def stmt_bessel_J0S3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → ∀ l ≤ cf.LV,
    ((B0ofS3 iv cf).k[l]!).Mem (kConc 3 l (G2Num.LinkS3c.J0S3 iv)) ∧
      ((B0ofS3 iv cf).W[l]!).Mem (kConc 3 l (G2Num.LinkS3c.J0S3 iv)) ∧
      ((B0ofS3 iv cf).r[l]!).Mem (rate 3 l (G2Num.LinkS3c.J0S3 iv)) ∧
      ((B0ofS3 iv cf).r1[l]!).Mem (deriv (rate 3 l) (G2Num.LinkS3c.J0S3 iv)) ∧
      ((B0ofS3 iv cf).r2[l]!).Mem (deriv (deriv (rate 3 l)) (G2Num.LinkS3c.J0S3 iv))

def stmt_ksS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → ∀ l ≤ cf.AE + 1,
    ((ksOfS3 iv cf)[l]!).Mem (kConc 3 l (G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv))

/-! ### L5.4 op mode, model 3 -/

/-- eps_V bounds k_0³ τ (2e^J + τ), τ = ktail 3 J L (Trunc7 norm_Top_sub_vert_le with A = L) -/
def stmt_epsVS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    kConc 3 0 J ^ 3 * (ktail 3 J iv.L * (2 * Real.exp J + ktail 3 J iv.L)) ≤ ((tcOfS3 iv cf).epsV : ℝ) / 2 ^ Q

/-- dTX bounds k_0³ (τ' (e^J + τ) + e^J τ) (Trunc7 norm_TX_sub_vert_le and norm_TY_sub_vert_le) -/
def stmt_dTXS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    kConc 3 0 J ^ 3 * (dktail 3 J iv.L * (Real.exp J + ktail 3 J iv.L) + Real.exp J * ktail 3 J iv.L) ≤
      ((tcOfS3 iv cf).dTX : ℝ) / 2 ^ Q

/-- dTXY bounds k_0³ τ' (2e^J + τ') (Trunc7 norm_TXY_sub_vert_le) -/
def stmt_dTXYS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    kConc 3 0 J ^ 3 * (dktail 3 J iv.L * (2 * Real.exp J + dktail 3 J iv.L)) ≤ ((tcOfS3 iv cf).dTXY : ℝ) / 2 ^ Q

/-- τ∞ bounds e^{2J} κ_Q^op, κ_Q^op = k_{L+1} k_0² -/
def stmt_tauInfS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    Real.exp (2 * J) * (kConc 3 (iv.L + 1) J * kConc 3 0 J ^ 2) ≤ ((tcOfS3 iv cf).tauInf : ℝ) / 2 ^ Q

/-- c bounds e^{2J} (k_0³ κ_Q^op)^{1/2} -/
def stmt_cQS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    Real.exp (2 * J) * Real.sqrt (kConc 3 0 J ^ 3 * (kConc 3 (iv.L + 1) J * kConc 3 0 J ^ 2)) ≤
      ((tcOfS3 iv cf).cQ : ℝ) / 2 ^ Q

def stmt_QbS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    ‖QL 3 iv.L (bvec 3 J)‖ ≤ ((tcOfS3 iv cf).Qb : ℝ) / 2 ^ Q

def stmt_RQbS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv,
    Real.sqrt (∑ τ : Fin 3, ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2) ≤ ((tcOfS3 iv cf).RQb : ℝ) / 2 ^ Q

def stmt_rQS3 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), HypS3 iv cf → (tcOfS3 iv cf).ok = true → ∀ J ∈ IvlS3 iv, ∀ l : ℕ, iv.L + 1 ≤ l →
    rate 3 l J * Real.sqrt (kConc 3 l J / kConc 3 (iv.L + 1) J) ≤ ((tcOfS3 iv cf).rQ : ℝ) / 2 ^ Q

end G2Num.L5S3
