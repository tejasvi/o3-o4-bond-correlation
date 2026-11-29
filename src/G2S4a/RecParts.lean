/-
G2S4a.RecParts (Phase 3, §3): 6j and 3j(000) symbols as real functions (read-only copy of
G2Num.SixJ), the parts of the frozen recoupling hypotheses as separate propositions (the conjuncts of
hRecoupling4 / hRecoupling3 word for word), and the tetrahedral integral of zonal functions. No new mathematics.
-/
import G2S4a.TriN3
import G2Num.SixJ

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-- squared 6j symbol {a b c; d e f}² (doubled spins) as a real function -/
def sixjSqR (a b c d e f : ℕ) : ℝ := (G2Num.SixJ.sixjSq a b c d e f : ℝ)

/-- the signed 3j symbol (x y z; 0 0 0) for integer spins: (-1)^((x+y+z)/2) √(three0Sq x y z) -/
def three0R (x y z : ℕ) : ℝ := (-1 : ℝ) ^ ((x + y + z) / 2) * Real.sqrt (G2Num.SixJ.three0Sq x y z : ℝ)

theorem three0Sq_nonneg_real (x y z : ℕ) : (0 : ℝ) ≤ (G2Num.SixJ.three0Sq x y z : ℝ) := by
  exact_mod_cast G2Num.SixJ.three0Sq_nonneg x y z

theorem three0R_sq (x y z : ℕ) : three0R x y z ^ 2 = (G2Num.SixJ.three0Sq x y z : ℝ) := by
  rw [three0R, mul_pow, Real.sq_sqrt (three0Sq_nonneg_real x y z), ← pow_mul, mul_comm ((x + y + z) / 2) 2, pow_mul]
  norm_num

/-- g3 with three0R is gFac (o3struct.gval) -/
theorem g3_three0R (x y z : ℕ) : g3 three0R x y z = G2Num.SixJ.gFac x y z := by
  have hP : (0 : ℝ) ≤ (2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1) := by positivity
  rw [g3, three0R, G2Num.SixJ.gFac]
  push_cast
  rw [Real.sqrt_mul hP]
  ring

/-! ### The parts of hRecoupling4 -/

/-- (i) multiplicity one: on H, P_L is the sum over the admissible cut states of the rank-one maps e_s ⊗ e_s -/
def hRec4_i (L : ℕ) : Prop := ∀ x ∈ Hinv 4, PL 4 L x = ∑ s ∈ admBox L, ⟪eS 4 s, x⟫_ℝ • eS 4 s

/-- (ii) the matrix of K^{1/2} V_Lv K^{1/2} in the basis e_s is the replay's -/
def hRec4_ii (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ J : ℝ, 0 < J → ∀ (Lv : ℕ) (cA cB : ℕ → ℝ), ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    vertMat 4 J Lv cA cB s' s = replayM4 sixjSq J L Lv cA cB s' s

/-- (iii) the vertical cutoff 2L is exact for T, T_X, T_Y, T_XY between cut states -/
def hRec4_iii (L : ℕ) : Prop :=
  ∀ J : ℝ, 0 < J → ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    ⟪eS 4 s', Top 4 J (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L) (fun a => kConc 4 a J) (fun a => kConc 4 a J) s' s ∧
    ⟪eS 4 s', TX 4 J (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L) (fun a => deriv (kConc 4 a) J) (fun a => kConc 4 a J) s' s ∧
    ⟪eS 4 s', TY 4 J (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L) (fun a => kConc 4 a J) (fun a => deriv (kConc 4 a) J) s' s ∧
    ⟪eS 4 s', TXY 4 J (eS 4 s)⟫_ℝ =
      vertMat 4 J (2 * L) (fun a => deriv (kConc 4 a) J) (fun a => deriv (kConc 4 a) J) s' s

theorem hRecoupling4_iff (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) :
    hRecoupling4 sixjSq L ↔ hRec4_i L ∧ hRec4_ii sixjSq L ∧ hRec4_iii L := Iff.rfl

/-! ### The parts of hRecoupling3 -/

/-- (0) Θ ≠ 0 on the admissible cut states -/
def hRec3_0 (L : ℕ) : Prop := ∀ s ∈ admBox L, Theta 3 s ≠ 0

/-- (i) multiplicity one at N = 3 -/
def hRec3_i (L : ℕ) : Prop := ∀ x ∈ Hinv 3, PL 3 L x = ∑ s ∈ admBox L, ⟪eS 3 s, x⟫_ℝ • eS 3 s

/-- (ii) the replay's matrix in the signed basis e'_s -/
def hRec3_ii (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ J : ℝ, 0 < J → ∀ (Lv : ℕ) (cP cQ : ℕ → ℝ), ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    ⟪eS3 s', (Khalf 3 J ∘L mop (mu3 3) (vertC 3 Lv cP cQ) ∘L Khalf 3 J) (eS3 s)⟫_ℝ =
      replayM3 sixj three0 J L Lv cP cQ s' s

/-- (iii) the vertical cutoff 2L is exact at N = 3 -/
def hRec3_iii (L : ℕ) : Prop :=
  ∀ J : ℝ, 0 < J → ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    ⟪eS 3 s', Top 3 J (eS 3 s)⟫_ℝ = vertMat 3 J (2 * L) (fun a => kConc 3 a J) (fun a => kConc 3 a J) s' s ∧
    ⟪eS 3 s', TX 3 J (eS 3 s)⟫_ℝ = vertMat 3 J (2 * L) (fun a => deriv (kConc 3 a) J) (fun a => kConc 3 a J) s' s ∧
    ⟪eS 3 s', TY 3 J (eS 3 s)⟫_ℝ = vertMat 3 J (2 * L) (fun a => kConc 3 a J) (fun a => deriv (kConc 3 a) J) s' s ∧
    ⟪eS 3 s', TXY 3 J (eS 3 s)⟫_ℝ =
      vertMat 3 J (2 * L) (fun a => deriv (kConc 3 a) J) (fun a => deriv (kConc 3 a) J) s' s

theorem hRecoupling3_iff (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ) :
    hRecoupling3 sixj three0 L ↔ hRec3_0 L ∧ hRec3_i L ∧ hRec3_ii sixj three0 L ∧ hRec3_iii L := Iff.rfl

/-! ### The tetrahedral integral -/

/-- the tetrahedral integral of zonal functions; vertex 0 carries the triad (a b c), 1: (a e f), 2: (d b f), 3: (d e c),
the triads of {a b c; d e f} -/
def tet (N a b c d e f : ℕ) : ℝ :=
  ∫ x : Fin 4 → Sph N, zonal N a (x 0) (x 1) * zonal N b (x 0) (x 2) * zonal N c (x 0) (x 3) *
    zonal N d (x 2) (x 3) * zonal N e (x 1) (x 3) * zonal N f (x 1) (x 2) ∂(freeMeasure N (Fin 4))

end G2S4a
