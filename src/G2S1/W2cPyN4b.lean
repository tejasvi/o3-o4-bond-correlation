/-
G2S1.W2cPyN4b (generated 4): the named real functions of corrected h-type boxes
(: d2hc, d4hc), nodes already named in G2S1.W2cPyN4 referenced there, and the unfolding identities
e_X.eval ρ = bx_X ρ for the boxes of G2Num.WeakW2cFixN4.
-/
import G2S1.W2cPyN4
import G2Num.WeakW2cFixN4

set_option maxRecDepth 200000

noncomputable section

namespace G2S1W.PyN4b

open G2Num G2S1W

def small_h2c (ρ : List ℝ) : ℝ :=
  ((PyN4.pref0 ρ) * ((nthR ρ 20) * (((((nthR ρ 1) * (PyN4.sigh_w2 ρ)) * (PyN4.cq (221) 1250)) * (nthR ρ 0)) + ((((nthR ρ 1) * (nthR ρ 1)) * (PyN4.sigh_w2 ρ)) * (PyN4.gamJ3 ρ)))))

def bx_d2hc (ρ : List ℝ) : ℝ :=
  (((((PyN4.cq (2) 1) * (nthR ρ 0)) * (PyN4.inner_h2 ρ)) - ((((PyN4.cq (2) 1) * (PyN4.Php ρ)) * (PyN4.nu2 ρ)) * (nthR ρ 10))) + (small_h2c ρ))

def small_h4c (ρ : List ℝ) : ℝ :=
  ((PyN4.pref0 ρ) * ((nthR ρ 21) * (((((nthR ρ 1) * (PyN4.sigh_w2 ρ)) * (PyN4.cq (221) 1250)) * (nthR ρ 0)) + ((((nthR ρ 1) * (nthR ρ 1)) * (PyN4.sigh_w2 ρ)) * (PyN4.gamJ3 ρ)))))

def bx_d4hc (ρ : List ℝ) : ℝ :=
  (((((PyN4.cq (2) 1) * (nthR ρ 0)) * (PyN4.inner_h4 ρ)) + ((((PyN4.cq (2) 1) * (PyN4.Php ρ)) * (PyN4.nu4 ρ)) * (nthR ρ 11))) + (small_h4c ρ))

set_option maxHeartbeats 4000000 in
theorem eval_d2hc (ρ : List ℝ) : G2Num.WeakW2cFixN4.e_d2hc.eval ρ = bx_d2hc ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d4hc (ρ : List ℝ) : G2Num.WeakW2cFixN4.e_d4hc.eval ρ = bx_d4hc ρ := rfl

end G2S1W.PyN4b
