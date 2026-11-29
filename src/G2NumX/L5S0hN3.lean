/-
G2NumX.L5S0hN3 (kernel-only; generated from G2Num.L5S0h with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.L5S0h used by S10. Hand blocks
scripts/n3s10hand/L5S0hN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.L5S0h.
-/
import G2Num.L5S0h
import G2NumX.L5S0cN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5
theorem iteratedDeriv_kSerN3 (l j m : ℕ) : iteratedDeriv m (kSer 3 l j) = kSer 3 l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_kSer (by norm_num)]; rfl

theorem contDiff_kSer4N3 (l j n : ℕ) : ContDiff ℝ n (kSer 3 l j) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_kSerN3]
  exact differentiable_kSer (by norm_num) l (j + m)

theorem contDiff_kConc4N3 (l n : ℕ) : ContDiff ℝ n (kConc 3 l) := by
  rw [kConc_eq_kSer]; exact contDiff_kSer4N3 l 0 n

theorem contDiff_dkConc4N3 (l n : ℕ) : ContDiff ℝ n (deriv (kConc 3 l)) := by
  rw [kConc_eq_kSer, deriv_kSer (by norm_num)]; exact contDiff_kSer4N3 l 1 n

end G2Num.Cert5c
