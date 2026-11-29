/-
G2NumX.L5S0cN3 (kernel-only; generated from G2Num.L5S0c with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.L5S0c used by S10. Hand blocks
scripts/n3s10hand/L5S0cN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.L5S0c.
-/
import G2Num.L5S0c
import G2NumX.L5S0aN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5
theorem inI_absN3 (iv : IvData) (hC : HypC3 iv) {t : ℝ} (ht : InI iv t) : |t| ≤ G2Num.Link5c.hF iv := by
  obtain ⟨_, _, _, hhe, _, _⟩ := hyp4_of_hypCN3 iv hC
  have hc := hQ_cast iv hhe
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  unfold InI at ht
  rw [hc] at ht
  exact le_of_mul_le_mul_right ht h2

theorem J0hF_posN3 (iv : IvData) (hC : HypC3 iv) : 0 < J0F iv - G2Num.Link5c.hF iv := by
  obtain ⟨_, _, he, hhe, hpos, _⟩ := hyp4_of_hypCN3 iv hC
  have hc := hQ_cast iv hhe
  have hcl := J0Q_cast iv he
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  have : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
  push_cast at this
  rw [hc, hcl] at this
  nlinarith

theorem pos_of_absN3 (iv : IvData) (hC : HypC3 iv) {y : ℝ} (hy : |y| ≤ G2Num.Link5c.hF iv) : 0 < J0F iv + y := by
  have := J0hF_posN3 iv hC
  rw [abs_le] at hy
  linarith [hy.1]

end G2Num.Cert5c
