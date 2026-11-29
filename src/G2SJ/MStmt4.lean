/-
G2SJ.MStmt4 (statements only, the small-J core c, N = 4): the statement layer of the strip proofs transported to
the small-J core (the approval 2026-11-28: the S0 port by the generator, L5.3 small-J a named hypothesis). Two namespaces:
- G2Num.CertSJ4.L5: the small-J L5.3, replayInnerV (replayM4 at Lv = L without its two square-root factors) and stmt_L53V
  (the strip's stmt_L53_struct, G2Num.L5StmtsF 676ff187, for buildStructV L L with labels ≤ L); a named hypothesis until
  L5.3 proof is ported.
- G2Num.CertSJ4.M, with small-J mirror G2Num.CertS4c (CertMirrorS4c 97be3d14) opened: the names of the 5c skeleton
  G2Num.CertStmts5c (8a450925) that the transported S0 and S1 proofs use, in small-J form. HypC: model 4, DataOKS4, the
  recoupling identity, the mirror's setupOk (its stage "data size" holds the sizes that the 5c DataOK carries). nSt = nAdm L and
  stE = stRep L as in the 5c skeleton (the states of buildStructV L L are those of buildStruct L 0). Xtil: op mode (Lv = L, J0S)
  with c₊ = max (cR) 0 as in the skeleton (G2SJ.Spec4d): the transported S0.3 holds for cwQ ≥ 0 (c₊ = c) and both of its
  sides vanish for cwQ < 0 (c₊ = 0 and the diagonal √(c³ W W W) = 0), so S0.3 and vtmv need no sign condition. InI with hQs.
-/
import G2Num.CertMirrorS4c
import G2Num.SJ4.L5StmtsF

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.L5

open G2S4a G2Kernel G2Num.PilotS4c

/-- the replay inner sum with vertical labels ≤ L between states i (output) and j (input) -/
def replayInnerV (SL : G2Num.StripS.StructL) (wA wB : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ g ∈ Finset.range (2 * SL.L + 1), ∑ a ∈ Finset.range (SL.L + 1), ∑ b ∈ Finset.range (SL.L + 1),
    (G2Num.Link.sixjSqR SL.ts[i]! SL.hs[i]! SL.bs[i]! b SL.bs[j]! g * wB b) *
      (G2Num.Link.sixjSqR SL.bs[j]! g SL.ts[i]! a SL.ts[j]! SL.hs[j]! * ((g : ℝ) + 1) * wA a)

/-- **L5.3 (small-J)**: for L ≤ 63 the two tuple factors of buildStructV L L are well formed with labels ≤ L, their classes
enclose the exact 6j² values, and A2(wB) A1(wA) is the replay inner sum with vertical labels ≤ L, for all label weights -/
def stmt_L53V : Prop :=
  ∀ L : ℕ, L ≤ 63 →
    let SL := G2Num.StripS4v.buildStructV L L P
    SL.L = L ∧ TupWF (tupOf SL.t1) SL.nH SL.nS L ∧ TupWF (tupOf SL.t2) SL.nS SL.nH L ∧
    ∃ κ : ℕ → ℝ, ClassEncl (tupOf SL.t1) (structOf SL) 0 κ ∧ ClassEncl (tupOf SL.t2) (structOf SL) 0 κ ∧
      ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < SL.nS →
        facAct (tupOf SL.t2) 0 κ wB (facAct (tupOf SL.t1) 0 κ wA y) i =
          ∑ j ∈ Finset.range SL.nS, replayInnerV SL wA wB i j * y j

end G2Num.CertSJ4.L5

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory G2Num.CertS4c
open scoped InnerProductSpace

/-- the common hypotheses of a small-J interval in the 5c shape (the sizes are in the mirror's setupOk) -/
def HypC (iv : IvData) : Prop := iv.model = 4 ∧ DataOKS4 iv ∧ (∀ L, hRecoupling4 sixjSqR L) ∧ setupOk iv = true

/-- the cut states of level L and their enumeration (the order of the replay structure) -/
def nSt (iv : IvData) : ℕ := nAdm iv.L
def stE (iv : IvData) : Fin (nSt iv) → Fin 3 → ℕ := stRep iv.L

/-- the scale c and the shift κ of the operator family -/
def cR (iv : IvData) : ℝ := (iv.cwQ : ℝ) / 2 ^ Q
def kapR (iv : IvData) : ℝ := (iv.kapQ : ℝ) / 2 ^ Q

/-- the vertical weights of a kind at J -/
def wA (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 4 a J
  | .TX => fun a => deriv (kConc 4 a) J
  | .TY => fun a => kConc 4 a J
  | .TXY => fun a => deriv (kConc 4 a) J
def wB (k : Kind) (J : ℝ) : ℕ → ℝ :=
  match k with
  | .S => fun a => kConc 4 a J
  | .TX => fun a => kConc 4 a J
  | .TY => fun a => deriv (kConc 4 a) J
  | .TXY => fun a => deriv (kConc 4 a) J

/-- the positive part c₊ of the scale (what the families carry) -/
def cP (iv : IvData) : ℝ := max (cR iv) 0

/-- the scaled shifted family of a kind, op mode: X~(t) = c₊⁵ e^{-κ t} MOp4 (J0 + t) with Lv = L -/
def Xtil (iv : IvData) (k : Kind) (t : ℝ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  (cP iv ^ 5 * Real.exp (-(kapR iv * t))) •
    MOp4 sixjSqR (J0S iv + t) iv.L iv.L (wA k (J0S iv + t)) (wB k (J0S iv + t)) (stE iv)

/-- t in the interval: |t| 2^Q ≤ hQ -/
def InI (iv : IvData) (t : ℝ) : Prop := |t| * 2 ^ Q ≤ (G2Num.L5S.hQs iv : ℝ)

end G2Num.CertSJ4.M
