/-
G2NumX.CertS8bStmts (statements only; the rulings of 2026-11-28 on the stages S11-S14 of G2Num.CertStmts5c).
1. stmt_S11_pairs2: S11 with 0 ≤ cwQ (the pending condition) and the dominance thresholds fixed to the core's, c.mth = mthC.
2. stmt_S12_c62: (C6) at the core's thresholds mthC (S12 asked it for every mth ≤ 1, but the core evaluates (C6) only for the class
   pairs of its pair loop with m > 0, at the steps below m), from the class vectors (ClassVecFacts).
3. stmt_S13_c72: S13 with 0 ≤ cwQ.
The predicates the stages need from other owners: ClassVecFacts and IterFacts (stage 10, to be exported by S10's owner),
FlipFacts (the authors: the structure's flip array is flipL on the cut states), KindNormFacts (the model: the (C7) error term bounds
every kind by λ1's bound lhi0).
-/
import G2Num.CertStmts5c
import G2Num.VTSound5cb

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- the core's dominance threshold of a pair: the m of pairOf for the classes of its two edges -/
def mthC (iv : IvData) (s : ItSt) (dataF : Array CData) (d : PairD) : ℕ :=
  (pairOf iv s dataF (findCOf dataF (typOf d.tyL) (posOf d.tyL d.iL)) (findCOf dataF (typOf d.tyR) (posOf d.tyR d.iR))).m

/-- a function enclosed by a vector Taylor model, at t, as a vector of the cut-state space -/
def vecAt (n : ℕ) (φ : ℝ → ℕ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => φ t i.val)

/-- **ClassVecFacts** (stage 10): at every t of the interval, the vectors L1, LE of every final class enclose functions which,
embedded, lie within the core's deviation radii devOf of one common positive multiple of the model vectors L1, LE of every edge
type and distance the class stands for -/
def ClassVecFacts (iv : IvData) (s : ItSt) (data0 dataF : Array CData) (etav av amv : Int) : Prop :=
  ∀ t, InI iv t → ∀ k < dataF.size, ∀ (ty : EType) (i : ℕ), typOf ty = dataF[k]!.typ → posOf ty i = dataF[k]!.pos →
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VT.Encl (G2Num.L5.hQ iv) dataF[k]!.L1 (nSt iv) φ1 ∧
      VT.Encl (G2Num.L5.hQ iv) dataF[k]!.LE (nSt iv) φE ∧
      ‖μ • L1 4 (J0F iv + t) ty i - embS 4 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((devOf iv s data0 dataF etav av amv k).1 : ℝ) / 2 ^ Q ∧
      ‖μ • LE 4 (J0F iv + t) ty i - embS 4 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((devOf iv s data0 dataF etav av amv k).2 : ℝ) / 2 ^ Q

/-- **IterFacts** (stages 8 and 10): at every t of the interval and for every number of steps i, a positive multiple of T^i b lies
within the core's relative radius (dy, plus ed at the last position II + 1, which stands for every i ≥ II + 1) of the embedded
function enclosed by the iterate s.1[min i (II + 1)] -/
def IterFacts (iv : IvData) (s : ItSt) (data0 : Array CData) : Prop :=
  ∀ t, InI iv t → ∀ i : ℕ, ∃ (μ : ℝ) (φ : ℝ → ℕ → ℝ), 0 < μ ∧ VT.Encl (G2Num.L5.hQ iv) s.1[min i (II + 1)]! (nSt iv) φ ∧
    ‖μ • (Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)) - embS 4 (stE iv) (vecAt (nSt iv) φ t)‖ ≤
      ((dyOf iv s data0 + (if II + 1 ≤ i then edOf iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ t‖

/-- **FlipFacts** : the structure's flip array is a permutation of the cut states that realizes flipL -/
def FlipFacts (iv : IvData) : Prop :=
  (stOf iv).flip.size = nSt iv ∧ (∀ i < nSt iv, (stOf iv).flip[i]! < nSt iv) ∧
    ∀ y : EuclideanSpace ℝ (Fin (nSt iv)), flipL 4 (embS 4 (stE iv) y) =
      embS 4 (stE iv) (WithLp.toLp 2 (fun i => if h : (stOf iv).flip[i.val]! < nSt iv then y ⟨_, h⟩ else 0))

/-- **KindNormFacts** (the model): Top and the kinds TX, TY, TXY have operator norm at most λ1 (the (C7) error term bounds every
kind by lhi0, the upper end of the scaled λ1) -/
def KindNormFacts : Prop :=
  ∀ J : ℝ, 0 < J → ‖Top 4 J‖ ≤ lam 4 J 1 ∧ ‖TX 4 J‖ ≤ lam 4 J 1 ∧ ‖TY 4 J‖ ≤ lam 4 J 1 ∧ ‖TXY 4 J‖ ≤ lam 4 J 1

/-- **S11'** (C3)-(C5) with 0 ≤ cwQ and the core's thresholds: as stmt_S11_pairs, plus c.mth = mthC -/
def stmt_S11_pairs2 : Prop :=
  ∀ iv : IvData, HypC iv → 0 ≤ iv.cwQ → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassFacts iv (dataFOf iv s data0 etav av amv) → BlockFacts iv (dataFOf iv s data0 etav av amv) →
      ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ c : CertR,
        (∀ ty i, c.a2 ty i ≤ c.s2 * ahat 4 J ty i 2) ∧ (∀ ty i, c.a4 ty i ≤ c.s4 * ahat 4 J ty i 4) ∧
        (∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 4 J ty i 3)) ∧
        (∀ d : PairD, d.topBottom → c.pp d ≤ pl 4 J d 2 - pl 4 J d 4) ∧
        (∀ d : PairD, d.topBottom → c.f0 d ≤ pl 4 J d 2 + pl 4 J d 4 + pl 4 J d 3) ∧
        (∀ d : PairD, d.valid → c.base d ≤ bsum 4 J d) ∧
        (∀ d : PairD, d.valid → ‖Q5 4 J (uTil 4 J d.tyL d.iL)‖ * ‖Q5 4 J (uTil 4 J d.tyR d.iR)‖ ≤ c.q55 d) ∧
        (∀ d : PairD, d.valid → ‖uTil 4 J d.tyL d.iL‖ * ‖epsL 4 J d.tyL d.iL‖ * ‖uTil 4 J d.tyR d.iR‖ * ‖epsL 4 J d.tyR d.iR‖ ≤ c.aa d) ∧
        (∀ d : PairD, d.valid → ratA 4 J d ≤ c.ra d) ∧ (∀ d : PairD, d.valid → ratB 4 J d ≤ c.rb d) ∧
        (c.s2 = 1 ∨ c.s2 = -1) ∧ (c.s3 = 1 ∨ c.s3 = -1) ∧ (c.s4 = 1 ∨ c.s4 = -1) ∧
        (∀ ty i, 0 < c.a2 ty i) ∧ (∀ ty i, 0 < c.a4 ty i) ∧ (∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i) ∧
        (∀ d : PairD, d.topBottom → 0 < c.pp d) ∧ (∀ d : PairD, d.topBottom → 0 < c.f0 d) ∧
        (∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d) ∧
        (∀ d : PairD, d.valid → c.mth d ≤ 1) ∧
        (∀ d : PairD, c.mth d = mthC iv s (dataFOf iv s data0 etav av amv) d)

/-- **S12'** (C6) at the core's thresholds: the pairs below them have a positive determinant lower bound -/
def stmt_S12_c62 : Prop :=
  ∀ iv : IvData, HypC iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s →
    ∀ data0 : Array CData, data0Of iv s = some data0 →
    ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
      ClassVecFacts iv s data0 (dataFOf iv s data0 etav av amv) etav av amv →
      ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ det : PairD → ℝ,
        (∀ d : PairD, d.valid → d.m < mthC iv s (dataFOf iv s data0 etav av amv) d → det d ≤ pDet 4 J d) ∧
        (∀ d : PairD, d.valid → d.m < mthC iv s (dataFOf iv s data0 etav av amv) d → 0 < det d)

/-- **S13'** (C7) with 0 ≤ cwQ: the same-column determinants are positive -/
def stmt_S13_c72 : Prop :=
  ∀ iv : IvData, HypC iv → 0 ≤ iv.cwQ → verdictOf iv = true → ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
    ∀ i i' : ℕ, 0 < c7det 4 J i i'

end G2Num.Cert5c

#check @G2Num.Cert5c.stmt_S11_pairs2
#check @G2Num.Cert5c.stmt_S12_c62
#check @G2Num.Cert5c.stmt_S13_c72
#check @G2Num.Cert5c.ClassVecFacts
#check @G2Num.Cert5c.IterFacts
#check @G2Num.Cert5c.FlipFacts
#check @G2Num.Cert5c.KindNormFacts
