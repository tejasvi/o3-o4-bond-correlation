/- generated from G2SJ.S2e3 ef46a755 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2e3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part e): e ≥ ‖T0 - Vᵀ Λ V‖_F and the eigenvalue enclosures of
T0 by the rank-m Eckart-Young data: λ_j(T0) ∈ [encLo_j, encHi_j] / 2^Q for j < m and |λ_j(T0)| ≤ e for j ≥ m (Weyl in Frobenius
form and Ostrowski for the low-rank model, G2Num.Eigen; the SI arithmetic of the stage).
-/
import G2SJ.S2d3y
import G2Num.EigenLowRank

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- a real matrix equal to its transpose is a symmetric operator -/
theorem toLin_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, A i j = A j i) :
    (Matrix.toEuclideanLin A).IsSymmetric := by
  rw [← Matrix.isHermitian_iff_isSymmetric]
  ext i j
  simp [Matrix.conjTranspose_apply, h j i]

/-- the hypotheses of the Eckart-Young part on T0: symmetric, dense columns, order-0 action on the vectors -/
structure EYHyp (r : R0) (T0 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) : Prop where
  sym : ∀ i j, T0 i j = T0 j i
  col : ∀ s < pmN r, (denseCol r s).1.Mem (pmN r - s)
      (fun i0 => if h : s + i0 < pmN r ∧ s < pmN r then T0 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0)
  act : ∀ k < pmM r, (((applyK r.PT (pmVv r)[k]! #[.S] #[0]).1[0]!)[0]!).Mem (pmN r)
      (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), T0 ⟨i, h⟩ j * (((r.Vm[k]!)[j.val]! : ℝ) / 2 ^ P) else 0)

/-- **e ≥ ‖T0 - Vᵀ Λ V‖_F** (scale 2^Q) -/
theorem e_bound (r : R0) (hV : VShape r) (T0 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hE : EYHyp r T0) :
    Real.sqrt (∑ i, ∑ j, (T0 i j - ((Vr r).transpose * Matrix.diagonal (Lr r) * Vr r) i j) ^ 2) ≤
      (pmEQ r : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hP2 : (0 : ℝ) < 2 ^ (2 * P) := by positivity
  have h2 := fro_bound r T0 hE.sym hE.col
  have h3 := trLo_bound r hV T0 hE.act
  have h4 := ggUp_bound r hV
  have hsc : ((pmFr r).1 : ℝ) * (2 : ℝ) ^ (Q - 2 * P) / 2 ^ Q = ((pmFr r).1 : ℝ) / 2 ^ (2 * P) := by
    have := pow_Q2P
    rw [show (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P by rw [two_mul, pow_add]]
    field_simp
    nlinarith [this]
  have he2 : ∑ i, ∑ j, (T0 i j - ((Vr r).transpose * Matrix.diagonal (Lr r) * Vr r) i j) ^ 2 ≤ (pmE2 r : ℝ) / 2 ^ Q := by
    rw [frob_expand]
    have hE2 : (pmE2 r : ℝ) / 2 ^ Q = ((pmFr r).1 : ℝ) / 2 ^ (2 * P) - 2 * ((pmTrLo r : ℝ) / 2 ^ Q) +
        (pmGgUp r : ℝ) / 2 ^ Q := by
      rw [← hsc]
      simp only [pmE2]
      push_cast
      rw [SQ2P_cast]
      ring
    rw [hE2]
    have h2' : ∑ i, ∑ j, T0 i j ^ 2 ≤ ((pmFr r).1 : ℝ) / 2 ^ (2 * P) := by rw [le_div_iff₀ hP2]; exact h2
    linarith
  have hm := SI.mem_sqrt (SI.mem_pt (max (pmE2 r) 0)) (by positivity)
  have hhi := hm.2
  have hmono : Real.sqrt (∑ i, ∑ j, (T0 i j - ((Vr r).transpose * Matrix.diagonal (Lr r) * Vr r) i j) ^ 2) ≤
      Real.sqrt (((max (pmE2 r) 0 : ℤ) : ℝ) / 2 ^ Q) := by
    apply Real.sqrt_le_sqrt
    have : (pmE2 r : ℝ) ≤ ((max (pmE2 r) 0 : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
    have := div_le_div_of_nonneg_right this (le_of_lt hQ)
    linarith
  rw [le_div_iff₀ hQ]
  have : Real.sqrt (∑ i, ∑ j, (T0 i j - ((Vr r).transpose * Matrix.diagonal (Lr r) * Vr r) i j) ^ 2) * 2 ^ Q ≤
      Real.sqrt (((max (pmE2 r) 0 : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q := mul_le_mul_of_nonneg_right hmono (le_of_lt hQ)
  exact le_trans this hhi

end G2Num.CertSJ3Y
