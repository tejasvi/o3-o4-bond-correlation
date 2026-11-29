/-
G2NumX.CertS11bN3 (kernel-only; generated from G2NumX.CertS11b with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertS11b in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertS11bN3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertS11b.
-/
import G2NumX.CertS11b
import G2NumX.CertS14N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
theorem sigF_pmN3 (iv : IvData) (l : ℕ) (t : ℝ) : sigF3 iv l t = 1 ∨ sigF3 iv l t = -1 := by
  unfold sigF3 sgnR; split_ifs <;> simp

end G2Num.Cert5c
