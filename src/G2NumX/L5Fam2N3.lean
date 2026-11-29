/-
G2NumX.L5Fam2N3 (kernel-only; generated from G2Num.L5Fam2 with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.L5Fam2 used by S10. Hand blocks
scripts/n3s10hand/L5Fam2N3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.L5Fam2.
-/
import G2Num.L5Fam2
import G2Num.CertStmtsSt3
import G2NumX.CertStmtsIR3
import G2NumX.CertStmts16N3
import G2S4a.LinkN3A
import G2S4a.Link3
import G2S4a.VecN3a
import G2S4a.L53Va
import G2NumX.N3Rate
import G2NumX.IterRad3V
import G2S4a.S3S1Frame2N3
import G2NumX.S10N3Base

noncomputable section
namespace G2Num.L5
open G2S4a G2Kernel G2Num.PilotF5c
theorem deriv_kConc4_eqN3 {l : ℕ} {J : ℝ} (hJ : 0 < J) : deriv (kConc 3 l) J = rate 3 l J * kConc 3 l J := by
  have hk := kConc_pos (N := 3) (by norm_num) l hJ
  unfold rate; field_simp

/-- hand block (N = 3): the weight W3 = k (W4 = (l + 1) k at N = 4) has W3' = W3 · rate 3 -/
theorem hasDerivAt_W4N3 (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => W3 (J0 + t) l) (W3 (J0 + y) l * rate 3 l (J0 + y)) y := by
  have h := hasDerivAt_shift (hasDerivAt_kConc3 l (J0 + y))
  unfold W3
  refine h.congr_deriv ?_
  rw [deriv_kConc4_eqN3 hy, mul_comm]

/-- hand block (N = 3): W3 > 0 -/
theorem W4_posN3 {J : ℝ} (hJ : 0 < J) (l : ℕ) : 0 < W3 J l := W3_pos hJ l

end G2Num.L5
