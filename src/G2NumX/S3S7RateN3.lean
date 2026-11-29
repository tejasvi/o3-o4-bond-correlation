/-
G2NumX.S3S7RateN3 (kernel-only; generated from G2Num.S3S7Rate with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.S3S7Rate used by S10. Hand blocks
scripts/n3s10hand/S3S7RateN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.S3S7Rate.
-/
import G2Num.S3S7Rate
import G2NumX.L5S0hN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5
theorem labA_sizeN3 (iv : IvData) (hm : iv.model = 3) (τ : Fin 3) : (labA iv τ).size = nSt iv := by
  have hn : nSt iv = (G2S4a.L53.admTriples iv.L).length := by unfold nSt nAdm; exact G2S4a.L53.nS_eq iv.L 0
  fin_cases τ
  · exact stOf_sizeN3 iv hm
  · show (stOf iv).h.size = nSt iv
    rw [stOf_hN3 iv hm, hn, ← Array.length_toList, G2S4a.L53.hs_toList, List.length_map]
  · show (stOf iv).b.size = nSt iv
    rw [stOf_bN3 iv hm, hn, ← Array.length_toList, G2S4a.L53.bs_toList, List.length_map]

theorem labA_getN3 (iv : IvData) (hm : iv.model = 3) (τ : Fin 3) {j : ℕ} (hj : j < nSt iv) :
    (labA iv τ)[j]! = stE iv ⟨j, hj⟩ τ := by
  fin_cases τ
  · show (stOf iv).t[j]! = _
    rw [stOf_tN3 iv hm]; rfl
  · show (stOf iv).h[j]! = _
    rw [stOf_hN3 iv hm]; rfl
  · show (stOf iv).b[j]! = _
    rw [stOf_bN3 iv hm]; rfl

theorem rate_contDiffOnN3 (l : ℕ) : ContDiffOn ℝ 3 (rate 3 l) (Set.Ioi 0) := by
  have e : rate 3 l = fun J => deriv (kConc 3 l) J / kConc 3 l J := funext fun J => rfl
  rw [e]
  exact (contDiff_dkConc4N3 l 3).contDiffOn.div (contDiff_kConc4N3 l 3).contDiffOn
    (fun x hx => (G2Kernel.kConc_pos (by norm_num) l hx).ne')

end G2Num.Cert5c
