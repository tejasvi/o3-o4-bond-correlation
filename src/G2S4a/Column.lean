/-
G2S4a.Column: the two vertical edges of an interior column (condition (C7) of Theorem 6.4, tex l.1834-1838):
  Cov(s_a, s_b) Z² = ⟨L₀, T_XY R₀⟩⟨L₀, T R₀⟩ - ⟨L₀, T_X R₀⟩⟨L₀, T_Y R₀⟩,  L₀ = T^i b, R₀ = T^{i'} b,
for the column i + 1 of P_3 × P_{i+i'+3}.
-/
import G2S4a.StripDecomp

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- the integral with the column insertion g = X^a Y^b at column i + 1 -/
theorem column_integral' (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i i' : ℕ) (g : C(Col N, ℝ))
    (F : Config N (Fin 3 × Fin (i + i' + 2 + 1)) → ℝ)
    (hF : ∀ σ, F σ = g (colOf σ ⟨i + 1, by omega⟩)) :
    ∫ σ, F σ * Real.exp (energy (strip (i + i' + 2 + 1)) (uniform J) σ) ∂(freeMeasure N (Fin 3 × Fin (i + i' + 2 + 1))) =
      ⟪(Top N J ^ i) (bvec N J), Khalf N J (mop (mu3 N) (vJ N J * g) (Khalf N J ((Top N J ^ i') (bvec N J))))⟫_ℝ := by
  rw [← column_integral hN hJ i i' g]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  rw [hF, exp_energy_eq_chainF]
  have h := chainF_update_w (fun _ => vJ N J) (fun _ => κJ N J) σ ⟨i + 1, by omega⟩ g
  simp only at h
  rw [h]
  ring

theorem cov_column_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i i' : ℕ) :
    gibbsCov N (strip (i + i' + 2 + 1)) (uniform J) (bond (vUp ⟨i + 1, by omega⟩)) (bond (vDown ⟨i + 1, by omega⟩)) *
        partition N (strip (i + i' + 2 + 1)) (uniform J) ^ 2 =
      ⟪(Top N J ^ i) (bvec N J), TXY N J ((Top N J ^ i') (bvec N J))⟫_ℝ *
          ⟪(Top N J ^ i) (bvec N J), Top N J ((Top N J ^ i') (bvec N J))⟫_ℝ -
        ⟪(Top N J ^ i) (bvec N J), TX N J ((Top N J ^ i') (bvec N J))⟫_ℝ *
          ⟪(Top N J ^ i) (bvec N J), TY N J ((Top N J ^ i') (bvec N J))⟫_ℝ := by
  set n := i + i' + 2 + 1
  set j : Fin n := ⟨i + 1, by omega⟩
  have hZ := partition_pos (N := N) (by omega) (strip n) (uniform J)
  have hXY := column_integral' hN hJ i i' (XC N * YC N) (fun σ => bond (vUp j) σ * bond (vDown j) σ)
    (fun σ => by rw [← verE_zero, ← verE_one, bond_verE0, bond_verE1]; rfl)
  have hX := column_integral' hN hJ i i' (XC N) (fun σ => bond (vUp j) σ)
    (fun σ => by rw [← verE_zero, bond_verE0]; rfl)
  have hY := column_integral' hN hJ i i' (YC N) (fun σ => bond (vDown j) σ)
    (fun σ => by rw [← verE_one, bond_verE1]; rfl)
  have h1 := column_integral' hN hJ i i' 1 (fun _ => 1) (fun σ => rfl)
  simp only [one_mul, mul_one] at h1
  have hZe : partition N (strip n) (uniform J) = ⟪(Top N J ^ i) (bvec N J), Top N J ((Top N J ^ i') (bvec N J))⟫_ℝ := by
    unfold partition
    rw [h1]
    rfl
  unfold gibbsCov gibbsExp
  rw [hXY, hX, hY, hZe]
  rw [hZe] at hZ
  have e1 : Khalf N J (mop (mu3 N) (vJ N J * (XC N * YC N)) (Khalf N J ((Top N J ^ i') (bvec N J)))) =
      TXY N J ((Top N J ^ i') (bvec N J)) := by
    simp only [TXY, XYVop, ContinuousLinearMap.comp_apply, mul_assoc]
  have e2 : Khalf N J (mop (mu3 N) (vJ N J * XC N) (Khalf N J ((Top N J ^ i') (bvec N J)))) =
      TX N J ((Top N J ^ i') (bvec N J)) := rfl
  have e3 : Khalf N J (mop (mu3 N) (vJ N J * YC N) (Khalf N J ((Top N J ^ i') (bvec N J)))) =
      TY N J ((Top N J ^ i') (bvec N J)) := rfl
  rw [e1, e2, e3]
  field_simp

/-- the column formula for a general interior column j of P_3 × P_n -/
theorem cov_column_general (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (n : ℕ) (j : Fin n) (hj0 : 0 < j.val)
    (hj1 : j.val + 1 < n) :
    gibbsCov N (strip n) (uniform J) (bond (vUp j)) (bond (vDown j)) * partition N (strip n) (uniform J) ^ 2 =
      ⟪(Top N J ^ (j.val - 1)) (bvec N J), TXY N J ((Top N J ^ (n - 2 - j.val)) (bvec N J))⟫_ℝ *
          ⟪(Top N J ^ (j.val - 1)) (bvec N J), Top N J ((Top N J ^ (n - 2 - j.val)) (bvec N J))⟫_ℝ -
        ⟪(Top N J ^ (j.val - 1)) (bvec N J), TX N J ((Top N J ^ (n - 2 - j.val)) (bvec N J))⟫_ℝ *
          ⟪(Top N J ^ (j.val - 1)) (bvec N J), TY N J ((Top N J ^ (n - 2 - j.val)) (bvec N J))⟫_ℝ := by
  obtain ⟨i, hi⟩ : ∃ i, j.val = i + 1 := ⟨j.val - 1, by omega⟩
  obtain ⟨i', hi'⟩ : ∃ i', n = i + i' + 2 + 1 := ⟨n - 3 - i, by omega⟩
  subst hi'
  have hj : j = ⟨i + 1, by omega⟩ := Fin.ext hi
  rw [hj]
  simp only [Nat.add_sub_cancel, show i + i' + 2 + 1 - 2 - (i + 1) = i' by omega]
  exact cov_column_eq hN hJ i i'

end G2S4a
