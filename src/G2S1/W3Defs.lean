/-
G2S1.W3Defs (W3;: the per-N constants of W3 (N = 4: Appendix A §A.5; N = 3: the §A.8 table
and text), and the statements of W3 as propositions, so that their elaboration is checked before the proofs.
-/
import G2S1.W2cA3FixN3
import G2S1.W2cA3Fix
import G2S4a.Final

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

def cLam1 (N : ℕ) : ℝ := if N = 3 then 54 / 1000 else 17 / 1000
def cLam (N : ℕ) : ℝ := if N = 3 then 484 / 1000 else 266 / 1000
def cTau (N : ℕ) : ℝ := if N = 3 then 1 / 132 else 1 / 376
def cChi1 (N : ℕ) : ℝ := if N = 3 then 174 / 1000 else 103 / 1000
def cChi (N : ℕ) : ℝ := if N = 3 then 53 / 100 else 415 / 1000
def cW1 (N : ℕ) : ℝ := if N = 3 then 54 / 1000 else 17 / 1000
def cW (N : ℕ) : ℝ := if N = 3 then 93 / 10 else 123 / 10
def cEps (N : ℕ) : ℝ := if N = 3 then 215 / 1000 else 102 / 1000
def cE2h (N : ℕ) : ℝ := if N = 3 then 35 / 100 else 45 / 100
def cE2v (N : ℕ) : ℝ := if N = 3 then 5 / 100 else 3 / 100
def cU (N : ℕ) : ℝ := if N = 3 then 28 / 100 else 181 / 1000
def cQ5 (N : ℕ) : ℝ := if N = 3 then 59 / 100 else 78 / 100
def unitN (N : ℕ) (J : ℝ) : ℝ := if N = 3 then Real.sqrt 3 * J / 18 else J / 16
def cDel (N : ℕ) : ℝ := if N = 3 then 4 / 10 else 29 / 100
def cDelH (N : ℕ) : ℝ := if N = 3 then 24 / 100 else 20 / 100
def cDmd (N : ℕ) : ℝ := if N = 3 then 67 / 100 else 48 / 100
def cF0 (N : ℕ) : ℝ := if N = 3 then 99 / 24300 else 93 / 100000

/-! ### The statements of W3 as propositions (elaboration check; the theorems are stated in the stage modules) -/

def S_errE0_lam : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 → ∀ (hM : (Mw N J).IsSymmetric),
    |lam N J 1 - hM.eigenvalues finrank_euclideanSpace_fin 0| ≤ cLam1 N * J ^ 8 ∧
    (∀ k : Fin 4, k ≠ 0 → |lam N J (k.val + 1) - hM.eigenvalues finrank_euclideanSpace_fin k| ≤ cLam N * J ^ 6) ∧
    lam N J 5 ≤ cTau N * J ^ 4
def S_errE0_chi : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ‖Qw N (phi N J 1)‖ ≤ cChi1 N * J ^ 4 ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ‖Qw N (phi N J k)‖ ≤ cChi N * J ^ 2
def S_errE0_w : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 → ∀ (hM : (Mw N J).IsSymmetric),
    ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) 0) (coordw N (Pw N (phi N J 1)))‖ ≤
      cW1 N * J ^ 8 ∧
    ∀ k : Fin 4, k ≠ 0 → ‖G2Num.Eigen.perpPart ((hM.eigenvectorBasis finrank_euclideanSpace_fin) k)
      (coordw N (Pw N (phi N J (k.val + 1))))‖ ≤ cW N * J ^ 3
def S_errE0_parity : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    flipL N (phi N J 1) = phi N J 1 ∧ flipL N (phi N J 2) = phi N J 2 ∧ flipL N (phi N J 3) = - phi N J 3 ∧
    flipL N (phi N J 4) = phi N J 4
def S_Q5_parity : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ∀ (x : Lp ℝ 2 (mu3 N)), x ∈ H4 N →
    ‖Q5 N J x‖ ≤ Real.sqrt (max (‖Qw N (phi N J 1)‖ ^ 2 + ‖Qw N (phi N J 2)‖ ^ 2 + ‖Qw N (phi N J 4)‖ ^ 2)
      (‖Qw N (phi N J 3)‖ ^ 2)) * ‖x‖
def S_errE1 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    9999 / 10000 ≤ |⟪G2S4a.phi1 N J, bvec N J⟫_ℝ| ∧
    ∀ (ty : EType) (i : ℕ), ‖epsL N J ty i‖ ≤ (lam N J 2 / lam N J 1) ^ pos ty i * (cEps N * J ^ 4)
def S_errE2 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ∀ (ty : EType) (i : ℕ), ‖Qw N (uTil N J ty i)‖ ≤ (if ty.isHor then cE2h N else cE2v N) * J ^ 3
def S_errE3 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ∀ (ty : EType) (i : ℕ), ‖uTil N J ty i‖ ≤ cU N * J
def S_errE4 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ∀ (ty : EType) (i : ℕ), ‖Q5 N J (uTil N J ty i)‖ ≤ cQ5 N * J ^ 3
def S_errE5 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ∃ s2 s3 s4 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧
      ∀ (ty : EType) (i : ℕ),
        ((ty.isTop ∨ ty.isBot) → |s2 * ahat N J ty i 2 / unitN N J - 1| ≤ cDel N * J ∧
            |s4 * ahat N J ty i 4 / unitN N J - 1| ≤ cDel N * J ∧
            cDmd N * J ≤ s2 * ahat N J ty i 2 / unitN N J - s4 * ahat N J ty i 4 / unitN N J) ∧
        (ty.isTop → |s3 * ahat N J ty i 3 / unitN N J - Real.sqrt 2| ≤ cDel N * J) ∧
        (ty.isBot → |s3 * ahat N J ty i 3 / unitN N J + Real.sqrt 2| ≤ cDel N * J) ∧
        (ty = EType.h → |s2 * ahat N J ty i 2 / unitN N J - 2| ≤ cDelH N * J ∧
            |s4 * ahat N J ty i 4 / unitN N J - 2| ≤ cDelH N * J ∧ ahat N J ty i 3 = 0)
def S_F0_lower : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 →
    ∀ d : PairD, d.topBottom → cF0 N * J ^ 4 ≤ pl N J d 2 + pl N J d 4 + pl N J d 3
def S_pair_C4 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 → C4 N J
def S_pair_C5 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 → C5 N J 0
def S_colC7 : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 → C7 N J
def S_crit0_weak : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → ∀ {J : ℝ}, 0 < J → J ≤ 1 / 100 → Crit N J 0
def S_hWeak_holds : Prop := ∀ (N : ℕ), (N = 3 ∨ N = 4) → hWeak N

end G2S1W
