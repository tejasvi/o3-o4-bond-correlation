/-
G2NumX.CertS13N3 (kernel-only; generated from G2NumX.CertS13 with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertS13 in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertS13N3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertS13.
-/
import G2NumX.CertS13
import G2NumX.CertS12bN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
/-- the model operator of a kind -/
def kOpN3 (k : Kind) (J : ℝ) : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3) :=
  match k with
  | .S => Top 3 J
  | .TX => TX 3 J
  | .TY => TY 3 J
  | .TXY => TXY 3 J

/-- hand block (N = 3): the replay entries of a kind are its matrix elements in the signed basis eS3: hRecoupling3 (iii) gives
the sandwich (MOp3_eq_sandwich), inner_eS3_sandwich and vertMat_eqN move to the basis eS 3, where (iv) gives the kind -/
theorem MOp4_kindN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hR : hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L) (hst : IsEnum L st) {J : ℝ}
    (hJ : 0 < J) (k : Kind) (i j : Fin m) :
    MOp3 G2Num.Link.sixjR G2Num.Link.three0R J L (2 * L) (wP3 k J) (wQ3 k J) st i j = ⟪eS3 (st i), kOpN3 k J (eS3 (st j))⟫_ℝ := by
  have h23 : (2 : ℕ) ≤ 3 := by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := hR.2.2.2 J hJ (st j) (mem_enum hst j) (st i) (mem_enum hst i)
  rw [MOp3_eq_sandwich G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst, inner_eS3_sandwich hJ, ← vertMat_eqN h23 hJ]
  cases k
  · simp only [wP3, wQ3, kOpN3]; rw [← h1]; unfold eS3
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  · simp only [wP3, wQ3, kOpN3]; rw [← h2]; unfold eS3
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  · simp only [wP3, wQ3, kOpN3]; rw [← h3]; unfold eS3
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  · simp only [wP3, wQ3, kOpN3]; rw [← h4]; unfold eS3
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring

theorem bil_embSN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (M : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, M i j = ⟪eS3 (st i), Op (eS3 (st j))⟫_ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : ⟪embS3 st x, Op (embS3 st y)⟫_ℝ = ∑ i, x i * ∑ j, M i j * y j := by
  show ⟪embE (fun i => eS3 (st i)) x, Op (embE (fun i => eS3 (st i)) y)⟫_ℝ = _
  rw [inner_embE_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold embE
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, hent, mul_comm]

/-- the dot product of x with a kind applied to y holds c⁵e^{-κt} ⟨x̂, K ŷ⟩ at t -/
theorem kind_valN3 {iv : IvData} (hC : HypC3 iv) (hE : IsEnum iv.L (stE iv)) (hS0 : stmt_S0_vtmv2_3) (hL59 : iv.L ≤ 59)
    (hcw : 0 ≤ iv.cwQ) {x y : VT} {φx φy : ℝ → ℕ → ℝ} (hx : VT.Encl (G2Num.L5.hQ iv) x (nSt iv) φx)
    (hy : VT.Encl (G2Num.L5.hQ iv) y (nSt iv) φy) {t : ℝ} (hI : InI iv t) (hJ : 0 < J0F iv + t) {q : ℕ} (hq : q < 4) :
    TMMemAt (vdot (ctxOf iv) x ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 y).1[q]!)) t
      (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ⟪embS3 (stE iv) (vecAt (nSt iv) φx t),
        kOpN3 kinds4[q]! (J0F iv + t) (embS3 (stE iv) (vecAt (nSt iv) φy t))⟫_ℝ) := by
  have hw := hS0 iv hC hL59 hcw kinds4 y φy hy q (by rw [show kinds4.size = 4 from rfl]; exact hq)
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, hval⟩ := memAt_of_encl (encl_vdot hx hw) hI
  refine ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, ?_⟩
  rw [← hval, bil_embSN3 _ _ _ (MOp4_kindN3 (hC.2.2.1 iv.L) hE hJ _), Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
  simp only [Xtil3, vecAt, PiLp.toLp_apply, Fin.eta, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem kind_radN3 {U V xh yh : Lp ℝ 2 (mu3 3)} {K : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)} {c5 dL dR nL nR lh : ℝ}
    (hc5 : 0 ≤ c5) (hU : ‖U - xh‖ ≤ dL) (hx : ‖xh‖ ≤ nL) (hV : ‖V - yh‖ ≤ dR) (hy : ‖yh‖ ≤ nR) (hK : c5 * ‖K‖ ≤ lh) :
    |c5 * ⟪U, K V⟫_ℝ - c5 * ⟪xh, K yh⟫_ℝ| ≤ lh * (dL * (nR + dR) + nL * dR) := by
  have hKV : ‖K V - K yh‖ ≤ ‖K‖ * dR := by
    rw [← map_sub]; exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
  have hKy : ‖K yh‖ ≤ ‖K‖ * nR := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hd := inner_devN3 hU hx hKV hKy
  have hB : 0 ≤ dL * (nR + dR) + nL * dR := by
    have := (norm_nonneg _).trans hU; have := (norm_nonneg _).trans hx
    have := (norm_nonneg _).trans hV; have := (norm_nonneg _).trans hy; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hc5]
  calc c5 * |⟪U, K V⟫_ℝ - ⟪xh, K yh⟫_ℝ| ≤ c5 * (dL * (‖K‖ * nR) + nL * (‖K‖ * dR) + dL * (‖K‖ * dR)) :=
        mul_le_mul_of_nonneg_left hd hc5
    _ = (c5 * ‖K‖) * (dL * (nR + dR) + nL * dR) := by ring
    _ ≤ lh * (dL * (nR + dR) + nL * dR) := mul_le_mul_of_nonneg_right hK hB

theorem J_posN3 {iv : IvData} (hC : HypC3 iv) {J : ℝ} (hJ : J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv)) : 0 < J := by
  have hset := hC.2.2.2
  simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq] at hset
  have h1 : (0 : ℝ) < ((G2Num.L5.J0Q iv - G2Num.L5.hQ iv : ℤ) : ℝ) := by exact_mod_cast hset.2.2
  rw [Int.cast_sub, J0Q_castS8 iv hC.2.1.1.1, hQ_castS8 iv hC.2.1.1.2.1, ← sub_mul] at h1
  have := (mul_pos_iff_of_pos_right twoQ_pos).mp h1
  linarith [hJ.1]

end G2Num.Cert5c
