/-
G2NumX.S3S8IterN3 (kernel-only; generated from G2Num.S3S8Iter with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.S3S8Iter used by S10. Hand blocks
scripts/n3s10hand/S3S8IterN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.S3S8Iter.
-/
import G2Num.S3S8Iter
import G2NumX.S3S7BvecN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- φ_0 = q0 · bFnN3, φ_{i+1} = q_{i+1} · X~_S φ_i -/
def phiItN3 (iv : IvData) (s : ItSt) (q0 : TM) : ℕ → ℝ → ℕ → ℝ
  | 0 => fun t j => qFn q0 t * bFnN3 iv t j
  | i + 1 => fun t j => qFn s.2.1[i + 1]! t *
      (if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil3 iv .S t ⟨j, h⟩ k * phiItN3 iv s q0 i t k.val else 0)

theorem embS_smulN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    embS3 st (a • y) = a • embS3 st y := by
  unfold embS3
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_smul]

theorem vecAt_phiIt_succN3 (iv : IvData) (s : ItSt) (q0 : TM) (i : ℕ) (t : ℝ) :
    vecAt (nSt iv) (phiItN3 iv s q0 (i + 1)) t =
      (qFn s.2.1[i + 1]! t * sR iv t) • Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (J0F iv + t) iv.L (stE iv))
        (vecAt (nSt iv) (phiItN3 iv s q0 i) t) := by
  ext j
  rw [PiLp.smul_apply, toEuclideanLin_apply_coord]
  simp only [vecAt, PiLp.toLp_apply, phiItN3, dite_eq_left j.isLt, Xtil3, Matrix.smul_apply, smul_eq_mul, sR]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [M3, wP3, wQ3]
  ring

theorem embS_phiIt_succN3 {iv : IvData} (hC : HypC3 iv) (s : ItSt) (q0 : TM) (i : ℕ) {t : ℝ} (hJ : 0 < J0F iv + t) :
    embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 (i + 1)) t) =
      (qFn s.2.1[i + 1]! t * sR iv t) • PL 3 iv.L (S0op 3 (J0F iv + t) (embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 i) t))) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [vecAt_phiIt_succN3, embS_smulN3, ← PL_S0_embS3 G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hJ hst]

/-- hand block (N = 3): the coordinates in the signed basis do not see P_L (PL_eS for e_s, and e'_s = ± e_s) -/
theorem coordS_PLN3 (L : ℕ) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 3)) :
    coordS3 st (PL 3 L x) = coordS3 st x := by
  ext i
  simp only [coordS3, PiLp.toLp_apply]
  rw [← sa_inner _ (PL_isSelfAdjoint L)]
  unfold eS3
  rw [map_smul, PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst i)).1]

theorem PL_PLN3 (L : ℕ) (x : Lp ℝ 2 (mu3 3)) : PL 3 L (PL 3 L x) = PL 3 L x := by
  rw [← ContinuousLinearMap.comp_apply, PL_idem (by norm_num) L]

theorem embS_phiIt_zeroN3 {iv : IvData} (hC : HypC3 iv) (s : ItSt) (q0 : TM) {t : ℝ} (hJ : 0 < J0F iv + t) :
    embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 0) t) =
      (qFn q0 t * Real.exp (-(kbR iv * t))) • PL 3 iv.L (bvec 3 (J0F iv + t)) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have e : vecAt (nSt iv) (phiItN3 iv s q0 0) t = (qFn q0 t * Real.exp (-(kbR iv * t))) •
      coordS3 (stE iv) (PL 3 iv.L (bvec 3 (J0F iv + t))) := by
    rw [coordS_PLN3 iv.L hst]
    ext j
    simp only [vecAt, PiLp.toLp_apply, phiItN3, bFnN3, dite_eq_left j.isLt, PiLp.smul_apply, smul_eq_mul, coordS3]
    ring
  have hb := bvec_mem (N := 3) (by norm_num) hJ
  rw [e, embS_smulN3, embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hst _ (PL_mem iv.L _ hb) (PL_PLN3 iv.L _)]

end G2Num.Cert5c
