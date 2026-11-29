/-
G2NumX.S3S10Vt2N3 (kernel-only; generated from G2NumX.S3S10Vt2M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt2M used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt2N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt2M.
-/
import G2NumX.S3S10Vt2M
import G2NumX.S3S10Vt1N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s3_TX_memN3 {J : ℝ} (hJ : 0 < J) (y : Lp ℝ 2 (mu3 3)) (hy : y ∈ Hinv 3) : TX 3 J y ∈ Hinv 3 :=
  Khalf_mem (by norm_num) hJ _ (mopIns_mem J (XC 3) XC_rot _ (Khalf_mem (by norm_num) hJ y hy))

theorem s3_TY_memN3 {J : ℝ} (hJ : 0 < J) (y : Lp ℝ 2 (mu3 3)) (hy : y ∈ Hinv 3) : TY 3 J y ∈ Hinv 3 :=
  Khalf_mem (by norm_num) hJ _ (mopIns_mem J (YC 3) YC_rot _ (Khalf_mem (by norm_num) hJ y hy))

theorem s3_TX_saN3 {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 3)) : ⟪TX 3 J f, g⟫_ℝ = ⟪f, TX 3 J g⟫_ℝ := by
  have hK := Khalf_isSelfAdjoint (N := 3) (by norm_num) hJ
  have hX : IsSelfAdjoint (XVop 3 J) := mop_isSelfAdjoint (mu3 3) _
  show ⟪Khalf 3 J (XVop 3 J (Khalf 3 J f)), g⟫_ℝ = ⟪f, Khalf 3 J (XVop 3 J (Khalf 3 J g))⟫_ℝ
  rw [inner_map_sa _ hK, inner_map_sa _ hX, inner_map_sa _ hK]

theorem s3_TY_saN3 {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 3)) : ⟪TY 3 J f, g⟫_ℝ = ⟪f, TY 3 J g⟫_ℝ := by
  have hK := Khalf_isSelfAdjoint (N := 3) (by norm_num) hJ
  have hY : IsSelfAdjoint (YVop 3 J) := mop_isSelfAdjoint (mu3 3) _
  show ⟪Khalf 3 J (YVop 3 J (Khalf 3 J f)), g⟫_ℝ = ⟪f, Khalf 3 J (YVop 3 J (Khalf 3 J g))⟫_ℝ
  rw [inner_map_sa _ hK, inner_map_sa _ hY, inner_map_sa _ hK]

/-- an operator that preserves H and has |⟨f, Op g⟩| ≤ λ_1 ‖f‖ ‖g‖ on H is bounded by λ_1 on H -/
theorem s3_norm_le_lamN3 {J : ℝ} (hl : 0 ≤ lam 3 J 1) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (z : Lp ℝ 2 (mu3 3)) (hz : z ∈ Hinv 3) (hOz : Op z ∈ Hinv 3)
    (hM : ∀ f g, f ∈ Hinv 3 → g ∈ Hinv 3 → |⟪f, Op g⟫_ℝ| ≤ lam 3 J 1 * (‖f‖ * ‖g‖)) :
    ‖Op z‖ ≤ lam 3 J 1 * ‖z‖ := by
  have h1 : ‖Op z‖ ^ 2 ≤ lam 3 J 1 * (‖Op z‖ * ‖z‖) := by
    rw [← real_inner_self_eq_norm_sq]; exact le_trans (le_abs_self _) (hM _ _ hOz hz)
  by_cases h0 : ‖Op z‖ = 0
  · rw [h0]; exact mul_nonneg hl (norm_nonneg _)
  · have hpos : 0 < ‖Op z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 : ‖Op z‖ * ‖Op z‖ ≤ (lam 3 J 1 * ‖z‖) * ‖Op z‖ := by nlinarith [h1]
    exact le_of_mul_le_mul_right h2 hpos

/-- the cut operators of the kinds, embedded: embS3 (X~_k y) = s P_L Op (embS3 y) when the replay matrix holds Op's entries -/
theorem s3_embS_kfunN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (hOpH : ∀ y ∈ Hinv 3, Op y ∈ Hinv 3)
    (hent : ∀ i j, MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 k (J0F iv + t)) (wQ3 k (J0F iv + t)) (stE iv) i j =
      ⟪eS3 (stE iv i), Op (eS3 (stE iv j))⟫_ℝ) (φ : ℝ → ℕ → ℝ) :
    embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * φ t k'.val else 0) t) =
      sR iv t • PL 3 iv.L (Op (embS3 (stE iv) (vecAt (nSt iv) φ t))) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have e : vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * φ t k'.val else 0) t =
      sR iv t • Matrix.toEuclideanLin (MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 k (J0F iv + t))
        (wQ3 k (J0F iv + t)) (stE iv)) (vecAt (nSt iv) φ t) := by
    ext j
    rw [PiLp.smul_apply, toEuclideanLin_apply_coord]
    simp only [vecAt, PiLp.toLp_apply, dite_eq_left j.isLt, Xtil3, Matrix.smul_apply, smul_eq_mul, sR]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  rw [e, embS_smulN3, ← PL_op_embS3 G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hst Op hOpH _ hent]

theorem s3_ent_TXN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (hJ : 0 < J0F iv + t) (i j : Fin (nSt iv)) :
    MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 Kind.TX (J0F iv + t)) (wQ3 Kind.TX (J0F iv + t)) (stE iv) i j =
      ⟪eS3 (stE iv i), TX 3 (J0F iv + t) (eS3 (stE iv j))⟫_ℝ := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [MOp4_kindN3 (hC.2.2.1 iv.L) hst hJ Kind.TX i j]
  rfl

theorem s3_ent_TYN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (hJ : 0 < J0F iv + t) (i j : Fin (nSt iv)) :
    MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 Kind.TY (J0F iv + t)) (wQ3 Kind.TY (J0F iv + t)) (stE iv) i j =
      ⟪eS3 (stE iv i), TY 3 (J0F iv + t) (eS3 (stE iv j))⟫_ℝ := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [MOp4_kindN3 (hC.2.2.1 iv.L) hst hJ Kind.TY i j]
  rfl

end G2Num.Cert5c
