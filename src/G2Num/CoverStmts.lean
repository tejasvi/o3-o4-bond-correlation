/-
G2Num.CoverStmts (statements first; N1 of the plan,): the concrete
covers of [99/10000, stripTop N] by the certified intervals, checked on integers at the common scale 2^S, and the Theorem 6.6 assembly
from a cover (proved here from G2Num.Link.stmt_cert_cover_holds). The interval lists themselves are generated (G2Num.CoverListN4,
G2Num.CoverListN3), sorted by their lower ends, so the walk needs no sort; stmt_cover4 and stmt_cover3 are in G2Num.CoverStmtsL.
-/
import G2Num.LinkL6

set_option autoImplicit false

namespace G2Num.Cover

open G2S4a G2Kernel G2Num.Link

/-- an interval by its exact binary data, as in the data modules (j0Num / 2^j0Exp, hNum / 2^hExp) -/
structure IvB where
  j0Num : ℕ
  j0Exp : ℕ
  hNum : ℕ
  hExp : ℕ

/-- the real (center, radius) of an interval -/
noncomputable def IvB.toRC (p : IvB) : ℝ × ℝ := ((p.j0Num : ℝ) / 2 ^ p.j0Exp, (p.hNum : ℝ) / 2 ^ p.hExp)

/-- the lower and upper ends at scale 2^S, in exact Nat products (exact when both exponents are at most S) -/
def IvB.loZ (S : ℕ) (p : IvB) : ℤ := ((p.j0Num * 2 ^ (S - p.j0Exp) : ℕ) : ℤ) - ((p.hNum * 2 ^ (S - p.hExp) : ℕ) : ℤ)
def IvB.hiZ (S : ℕ) (p : IvB) : ℤ := ((p.j0Num * 2 ^ (S - p.j0Exp) : ℕ) : ℤ) + ((p.hNum * 2 ^ (S - p.hExp) : ℕ) : ℤ)

/-- the walk: reach starts at a; each interval in the given order needs its lower end at most reach, and extends reach to its upper end -/
def walkZ (S : ℕ) : List IvB → ℤ → Option ℤ
  | [], r => some r
  | p :: l, r => if p.loZ S ≤ r then walkZ S l (max r (p.hiZ S)) else none

/-- the cover check: every exponent is at most S, and the walk from a - 1 (one unit below a, so that [a, reach] starts empty and the
point a itself must be covered) ends at a reach of at least b -/
def coverCheckZ (S : ℕ) (l : List IvB) (a b : ℤ) : Bool :=
  l.all (fun p => decide (p.j0Exp ≤ S) && decide (p.hExp ≤ S)) &&
    match walkZ S l (a - 1) with
    | some r => decide (b ≤ r)
    | none => false

/-- **soundness of the cover check** -/
def stmt_coverCheck_sound : Prop :=
  ∀ (S : ℕ) (l : List IvB) (a b : ℤ), coverCheckZ S l a b = true →
    CoverOK (l.map IvB.toRC) ((a : ℝ) / 2 ^ S) ((b : ℝ) / 2 ^ S)

/-- Theorem 6.6 from a cover of [99/10000, stripTop N] by intervals on each of which the conclusion holds -/
theorem hThm66_of_cover (N : ℕ) (ivs : List (ℝ × ℝ)) (hcov : CoverOK ivs (99 / 10000) (stripTop N))
    (hiv : ∀ p ∈ ivs, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit N J m0) : hThm66 N := by
  intro J hJ1 hJ2
  exact stmt_cert_cover_holds N ivs _ _ hcov hiv J ⟨hJ1, hJ2⟩

#print axioms hThm66_of_cover

end G2Num.Cover
