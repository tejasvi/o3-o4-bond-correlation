/-
G2Num.L7Stmts (statements only; design (b) of milestone 18,: one generic theorem from
the reals a verdict certifies to G2S4a.Crit, for both cores and N = 3, 4. CertR: the certified reals at one coupling J;
Structural N J: facts of the model that hold for every certificate (proved once, outside the numerics); Faithful N J c: every
certified real bounds its true quantity; Checklist c m0: the cores' verdict (closed ∧ parityOk) as inequalities on the certified
reals. stmt_crit_of_cert: Structural ∧ Faithful ∧ Checklist ⟹ Crit N J m0.
-/
import G2S4a.Final

namespace G2Num.L7

open G2S4a G2Kernel
open scoped InnerProductSpace

/-- the side of an edge type: +1 top (t, a), -1 bottom (bb, b), 0 middle (h) -/
def side : EType → ℝ
  | .t => 1 | .a => 1 | .bb => -1 | .b => -1 | .h => 0

/-- the reals one verdict certifies at one coupling J -/
structure CertR where
  /-- lower bounds of λ1 - λ2, λ2 - λ3, λ3 - λ4, λ4 - λ5 and of λ2 + λ4 - 2 λ3 -/
  d12 : ℝ
  d23 : ℝ
  d34 : ℝ
  d45 : ℝ
  conv : ℝ
  /-- upper bound of λ2² / (λ1 λ4) -/
  x22 : ℝ
  /-- upper bound of ⟪φ3, flipL φ3⟫ -/
  par : ℝ
  /-- the signs of φ2, φ3, φ4 -/
  s2 : ℝ
  s3 : ℝ
  s4 : ℝ
  /-- per type and distance: lower bounds of s2 â2, s4 â4 and side · s3 â3 -/
  a2 : EType → ℕ → ℝ
  a4 : EType → ℕ → ℝ
  a3 : EType → ℕ → ℝ
  /-- per pair: lower bounds of p2 - p4 and p2 + p4 + p3 (top-bottom pairs) and of the bracket of B(m) -/
  pp : PairD → ℝ
  f0 : PairD → ℝ
  base : PairD → ℝ
  /-- per pair: upper bounds of the two tail factors and of the two ratios, and the dominance threshold -/
  q55 : PairD → ℝ
  aa : PairD → ℝ
  ra : PairD → ℝ
  rb : PairD → ℝ
  mth : PairD → ℕ
  /-- per pair below its threshold: a lower bound of the determinant -/
  det : PairD → ℝ
  /-- per column pair (i, i'): a lower bound of the (C7) determinant -/
  c7 : ℕ → ℕ → ℝ

/-- the (C7) determinant at the column pair (i, i') -/
noncomputable def c7det (N : ℕ) (J : ℝ) (i i' : ℕ) : ℝ :=
  ⟪(Top N J ^ i) (bvec N J), TXY N J ((Top N J ^ i') (bvec N J))⟫_ℝ *
      ⟪(Top N J ^ i) (bvec N J), Top N J ((Top N J ^ i') (bvec N J))⟫_ℝ -
    ⟪(Top N J ^ i) (bvec N J), TX N J ((Top N J ^ i') (bvec N J))⟫_ℝ *
      ⟪(Top N J ^ i) (bvec N J), TY N J ((Top N J ^ i') (bvec N J))⟫_ℝ

open Classical in
/-- the first ratio of (C5) after division by (λ3/λ1)^m (top-bottom pairs) or (λ4/λ1)^m (other pairs) -/
noncomputable def ratA (N : ℕ) (J : ℝ) (d : PairD) : ℝ :=
  if d.topBottom then lam N J 5 / lam N J 3 else lam N J 5 / lam N J 4

open Classical in
/-- the second ratio of (C5) after the same division -/
noncomputable def ratB (N : ℕ) (J : ℝ) (d : PairD) : ℝ :=
  if d.topBottom then lam N J 2 ^ 2 / (lam N J 1 * lam N J 3) else lam N J 2 ^ 2 / (lam N J 1 * lam N J 4)

open Classical in
/-- the bracket of B(m) -/
noncomputable def bsum (N : ℕ) (J : ℝ) (d : PairD) : ℝ :=
  if d.topBottom then pl N J d 2 + pl N J d 4 + pl N J d 3 else pl N J d 2 + pl N J d 4

/-- facts of the model at J that hold for every certificate (proved once, outside the numerics) -/
structure Structural (N : ℕ) (J : ℝ) : Prop where
  hN : 2 ≤ N
  hJ : 0 < J
  lam5 : 0 ≤ lam N J 5
  norm3 : 0 < lam N J 3 → ‖phi N J 3‖ = 1
  flip3 : lam N J 4 < lam N J 3 → lam N J 3 < lam N J 2 →
    flipL N (phi N J 3) = phi N J 3 ∨ flipL N (phi N J 3) = -phi N J 3
  a3h : flipL N (phi N J 3) = -phi N J 3 → ∀ i, ahat N J EType.h i 3 = 0
  zpos : ∀ d : PairD, d.valid → 0 < ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ

/-- every certified real bounds its true quantity at J -/
structure Faithful (N : ℕ) (J : ℝ) (c : CertR) : Prop where
  l12 : c.d12 ≤ lam N J 1 - lam N J 2
  l23 : c.d23 ≤ lam N J 2 - lam N J 3
  l34 : c.d34 ≤ lam N J 3 - lam N J 4
  l45 : c.d45 ≤ lam N J 4 - lam N J 5
  lconv : c.conv ≤ lam N J 2 + lam N J 4 - 2 * lam N J 3
  lx22 : lam N J 2 ^ 2 / (lam N J 1 * lam N J 4) ≤ c.x22
  par : ⟪phi N J 3, flipL N (phi N J 3)⟫_ℝ ≤ c.par
  a2 : ∀ ty i, c.a2 ty i ≤ c.s2 * ahat N J ty i 2
  a4 : ∀ ty i, c.a4 ty i ≤ c.s4 * ahat N J ty i 4
  a3 : ∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat N J ty i 3)
  pp : ∀ d : PairD, d.topBottom → c.pp d ≤ pl N J d 2 - pl N J d 4
  f0 : ∀ d : PairD, d.topBottom → c.f0 d ≤ pl N J d 2 + pl N J d 4 + pl N J d 3
  base : ∀ d : PairD, d.valid → c.base d ≤ bsum N J d
  q55 : ∀ d : PairD, d.valid →
    ‖Q5 N J (uTil N J d.tyL d.iL)‖ * ‖Q5 N J (uTil N J d.tyR d.iR)‖ ≤ c.q55 d
  aa : ∀ d : PairD, d.valid →
    ‖uTil N J d.tyL d.iL‖ * ‖epsL N J d.tyL d.iL‖ * ‖uTil N J d.tyR d.iR‖ * ‖epsL N J d.tyR d.iR‖ ≤ c.aa d
  ra : ∀ d : PairD, d.valid → ratA N J d ≤ c.ra d
  rb : ∀ d : PairD, d.valid → ratB N J d ≤ c.rb d
  det : ∀ d : PairD, d.valid → d.m < c.mth d → c.det d ≤ pDet N J d
  c7 : ∀ i i' : ℕ, c.c7 i i' ≤ c7det N J i i'

/-- the verdict of the cores (closed ∧ parityOk) as inequalities on the certified reals -/
structure Checklist (c : CertR) (m0 : ℕ) : Prop where
  d12 : 0 < c.d12
  d23 : 0 < c.d23
  d34 : 0 < c.d34
  d45 : 0 < c.d45
  conv : 0 < c.conv
  x22 : c.x22 < 1
  par : c.par < 1
  s2 : c.s2 = 1 ∨ c.s2 = -1
  s3 : c.s3 = 1 ∨ c.s3 = -1
  s4 : c.s4 = 1 ∨ c.s4 = -1
  a2 : ∀ ty i, 0 < c.a2 ty i
  a4 : ∀ ty i, 0 < c.a4 ty i
  a3 : ∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i
  pp : ∀ d : PairD, d.topBottom → 0 < c.pp d
  f0 : ∀ d : PairD, d.topBottom → 0 < c.f0 d
  dom : ∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d
  mth : ∀ d : PairD, d.valid → c.mth d ≤ m0
  det : ∀ d : PairD, d.valid → d.m < c.mth d → 0 < c.det d
  c7 : ∀ i i' : ℕ, 0 < c.c7 i i'
  m0 : m0 ≤ 1

/-- **the generic L7 theorem** (proved once, for both cores and N = 3, 4) -/
def stmt_crit_of_cert : Prop :=
  ∀ (N : ℕ) (J : ℝ) (c : CertR) (m0 : ℕ), Structural N J → Faithful N J c → Checklist c m0 → Crit N J m0

end G2Num.L7
