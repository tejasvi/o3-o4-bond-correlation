/-
G2S4a.Bridge6: the transfer-matrix formulas of Section 6.3 for the Gibbs quantities of P_3 × P_n (tex l.1764-1774):
  Z = ⟨L¹, T^m R¹⟩,  Cov(s_e, s_f) Z² = ⟨Lᴱ,T^mRᴱ⟩⟨L¹,T^mR¹⟩ - ⟨Lᴱ,T^mR¹⟩⟨L¹,T^mRᴱ⟩,
and for the two vertical edges of column i + 1 (condition (C7)):
  Cov(s_a, s_b) Z² = ⟨L₀, T_XY R₀⟩⟨L₀, T R₀⟩ - ⟨L₀, T_X R₀⟩⟨L₀, T_Y R₀⟩,  L₀ = T^i b, R₀ = T^{i'} b.
-/
import G2S4a.Bridge5
import G2Kernel.Proofs.CycleProof

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- the 2 × 2 determinant of a pair (tex l.1773) -/
def pDet (N : ℕ) (J : ℝ) (d : PairD) : ℝ :=
  ⟪LE N J d.tyL d.iL, (Top N J ^ d.m) (LE N J d.tyR d.iR)⟫_ℝ * ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ -
    ⟪LE N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ * ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (LE N J d.tyR d.iR)⟫_ℝ

/-- a pair is valid unless it is one horizontal edge counted twice -/
def PairD.valid (d : PairD) : Prop := ¬ (d.m = 0 ∧ d.tyL = d.tyR ∧ d.tyL.isHor = true)

/-- the integrals of the Gibbs weight times the bond energies of a pair -/
theorem strip_pair_integral (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (d : PairD) (hv : d.valid) (eL eR : Bool) (n : ℕ)
    (hn : d.ncol = n + 1) :
    ∫ σ, Real.exp (energy (strip (n + 1)) (uniform J) σ) *
        (if eL then bond (edgeAt (n + 1) d.tyL (pos d.tyL d.iL) (by unfold PairD.ncol at hn; omega)) σ else 1) *
        (if eR then bond (edgeAt (n + 1) d.tyR (n + 1 - 2 - d.iR) (by unfold PairD.ncol at hn; omega)) σ else 1)
        ∂(freeMeasure N (Fin 3 × Fin (n + 1))) =
      ⟪Vec N J eL d.tyL d.iL, (Top N J ^ d.m) (Vec N J eR d.tyR d.iR)⟫_ℝ := by
  have h := fun σ => exp_energy_pair (N := N) J d n hn eL eR σ
  simp only [h]
  rw [integral_chainF, pair_formula hN hJ d hv eL eR n hn]

/-- **Z = ⟨L¹, T^m R¹⟩** -/
theorem partition_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (d : PairD) (hv : d.valid) (n : ℕ) (hn : d.ncol = n + 1) :
    partition N (strip (n + 1)) (uniform J) = ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ := by
  have h := strip_pair_integral hN hJ d hv false false n hn
  simp only [Bool.false_eq_true, if_false, mul_one] at h
  unfold partition
  rw [h]
  rfl

/-- **Cov(s_e, s_f) Z² is the determinant** -/
theorem cov_mul_sq_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (d : PairD) (hv : d.valid) (n : ℕ) (hn : d.ncol = n + 1) :
    gibbsCov N (strip (n + 1)) (uniform J)
        (bond (edgeAt (n + 1) d.tyL (pos d.tyL d.iL) (by unfold PairD.ncol at hn; omega)))
        (bond (edgeAt (n + 1) d.tyR (n + 1 - 2 - d.iR) (by unfold PairD.ncol at hn; omega))) *
      partition N (strip (n + 1)) (uniform J) ^ 2 = pDet N J d := by
  set e := edgeAt (n + 1) d.tyL (pos d.tyL d.iL) (by unfold PairD.ncol at hn; omega)
  set f := edgeAt (n + 1) d.tyR (n + 1 - 2 - d.iR) (by unfold PairD.ncol at hn; omega)
  have hZ := partition_pos (N := N) (by omega) (strip (n + 1)) (uniform J)
  have i11 := strip_pair_integral hN hJ d hv false false n hn
  have iE1 := strip_pair_integral hN hJ d hv true false n hn
  have i1E := strip_pair_integral hN hJ d hv false true n hn
  have iEE := strip_pair_integral hN hJ d hv true true n hn
  simp only [Vec, Bool.false_eq_true, if_false, if_true, mul_one] at i11 iE1 i1E iEE
  have hZeq : partition N (strip (n + 1)) (uniform J) = ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ :=
    partition_eq hN hJ d hv n hn
  have g1 : ∫ σ, bond e σ * Real.exp (energy (strip (n + 1)) (uniform J) σ) ∂(freeMeasure N (Fin 3 × Fin (n + 1))) =
      ⟪LE N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ := by
    rw [← iE1]; congr 1; funext σ; ring
  have g2 : ∫ σ, bond f σ * Real.exp (energy (strip (n + 1)) (uniform J) σ) ∂(freeMeasure N (Fin 3 × Fin (n + 1))) =
      ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (LE N J d.tyR d.iR)⟫_ℝ := by
    rw [← i1E]; congr 1; funext σ; ring
  have g3 : ∫ σ, bond e σ * bond f σ * Real.exp (energy (strip (n + 1)) (uniform J) σ)
      ∂(freeMeasure N (Fin 3 × Fin (n + 1))) = ⟪LE N J d.tyL d.iL, (Top N J ^ d.m) (LE N J d.tyR d.iR)⟫_ℝ := by
    rw [← iEE]; congr 1; funext σ; ring
  unfold gibbsCov gibbsExp
  rw [g1, g2, g3, hZeq]
  rw [hZeq] at hZ
  unfold pDet
  field_simp

/-! ### The two vertical edges of one column -/

theorem colOf_val {N n : ℕ} (σ : Config N (Fin 3 × Fin n)) (j : Fin n) : colOf σ j = fun τ => σ (τ, j) := rfl

/-- the integral with a column insertion g at column i + 1 of a strip with i + i' + 3 columns -/
theorem column_integral (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i i' : ℕ) (g : C(Col N, ℝ)) :
    ∫ σ, chainF (Function.update (fun _ => vJ N J) (i + 1) (vJ N J * g)) (fun _ => κJ N J) σ
        ∂(freeMeasure N (Fin 3 × Fin (i + i' + 2 + 1))) =
      ⟪(Top N J ^ i) (bvec N J), Khalf N J (mop (mu3 N) (vJ N J * g) (Khalf N J ((Top N J ^ i') (bvec N J))))⟫_ℝ := by
  set w := Function.update (fun _ => vJ N J) (i + 1) (vJ N J * g)
  have hκ : ∀ c x y, (fun _ : ℕ => κJ N J) c (x, y) = (fun _ : ℕ => κJ N J) c (y, x) := fun _ x y => κJ_symm J x y
  rw [integral_chainF, show i + i' + 2 = (i + 1) + i' + 1 by ring, glue w _ hκ i' (i + 1)]
  have hleft : lvecL w (fun _ => κJ N J) (i + 1) = mop (mu3 N) (vJ N J * g) (Kop N J (chainVec N J i)) := by
    rw [lvecL_succ w _ i (κJ_symm J), lvecL_plain_upto J w (fun _ => κJ N J) i
      (fun j hj => by simp only [w]; rw [Function.update_of_ne (by omega)]) (fun _ _ => rfl)]
    simp only [w, Function.update_self]
    rfl
  have hright : lvecL (revW w ((i + 1) + i' + 1)) (revK (fun _ => κJ N J) ((i + 1) + i' + 1)) i' = chainVec N J i' := by
    refine lvecL_plain_upto J _ _ i' (fun j hj => ?_) (fun _ _ => rfl)
    simp only [revW, w]
    rw [Function.update_of_ne (by omega)]
  rw [hleft, hright, ← Khalf_chainVec hN hJ i, ← Khalf_chainVec hN hJ i']
  have hsaK : IsSelfAdjoint (Kop N J) := kop_isSelfAdjoint _ _ (κJ_symm J)
  have hsaM : IsSelfAdjoint (mop (mu3 N) (vJ N J * g)) := mop_isSelfAdjoint _ _
  have hKK : ∀ x, Khalf N J (Khalf N J x) = Kop N J x := Khalf_Khalf_apply hN hJ
  calc ⟪chainVec N J i', kop (mu3 N) (κJ N J) (mop (mu3 N) (vJ N J * g) (Kop N J (chainVec N J i)))⟫_ℝ
      = ⟪Kop N J (chainVec N J i'), mop (mu3 N) (vJ N J * g) (Kop N J (chainVec N J i))⟫_ℝ :=
        (sa_inner _ hsaK _ _).symm
    _ = ⟪mop (mu3 N) (vJ N J * g) (Kop N J (chainVec N J i')), Kop N J (chainVec N J i)⟫_ℝ :=
        (sa_inner _ hsaM _ _).symm
    _ = ⟪Kop N J (chainVec N J i), mop (mu3 N) (vJ N J * g) (Kop N J (chainVec N J i'))⟫_ℝ := real_inner_comm _ _
    _ = ⟪Khalf N J (Khalf N J (chainVec N J i)),
          mop (mu3 N) (vJ N J * g) (Khalf N J (Khalf N J (chainVec N J i')))⟫_ℝ := by rw [hKK, hKK]
    _ = ⟪Khalf N J (chainVec N J i),
          Khalf N J (mop (mu3 N) (vJ N J * g) (Khalf N J (Khalf N J (chainVec N J i'))))⟫_ℝ :=
        sa_inner _ (Khalf_isSelfAdjoint hN hJ) _ _

end G2S4a
