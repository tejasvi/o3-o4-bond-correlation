/-
G2NumX.L5S0aN3 (kernel-only; generated from G2Num.L5S0a with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.L5S0a used by S10. Hand blocks
scripts/n3s10hand/L5S0aN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.L5S0a.
-/
import G2Num.L5S0a
import G2NumX.L5Fam2N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5
theorem cfOf_m4N3 (iv : IvData) (h : iv.model = 3) :
    cfOf iv = ⟨iv.L, (G2Num.StripS.buildStruct iv.L P).nS, (G2Num.StripS.buildStruct iv.L P).nH⟩ := by
  unfold cfOf; rw [h]; rfl

theorem stOf_m4N3 (iv : IvData) (h : iv.model = 3) : stOf iv = statesOf (G2Num.StripS.buildStruct iv.L P) := by
  unfold stOf; rw [h]; rfl

theorem stOf_tN3 (iv : IvData) (h : iv.model = 3) : (stOf iv).t = (G2Num.StripS.buildStruct iv.L 0).ts := by
  rw [stOf_m4N3 iv h, ← bs_ts_P iv.L P]; rfl

theorem stOf_hN3 (iv : IvData) (h : iv.model = 3) : (stOf iv).h = (G2Num.StripS.buildStruct iv.L 0).hs := by
  rw [stOf_m4N3 iv h, ← bs_hs_P iv.L P]; rfl

theorem stOf_bN3 (iv : IvData) (h : iv.model = 3) : (stOf iv).b = (G2Num.StripS.buildStruct iv.L 0).bs := by
  rw [stOf_m4N3 iv h, ← bs_bs_P iv.L P]; rfl

theorem stOf_sizeN3 (iv : IvData) (h : iv.model = 3) : (stOf iv).t.size = nSt iv := by
  rw [stOf_tN3 iv h]; unfold nSt nAdm; rw [bs_nS_ts]

theorem hyp4_of_hypCN3 (iv : IvData) (hC : HypC3 iv) : Hyp3 iv (cfOf iv) := by
  obtain ⟨hmod, hD, _, hset⟩ := hC
  obtain ⟨⟨he, hhe, _, _⟩, _⟩ := id hD
  refine ⟨hmod, hD, he, hhe, ?_, ?_⟩
  · unfold setupOk at hset
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hset
    exact hset.2.2
  · rw [cfOf_m4N3 iv hmod]

theorem J0F_posN3 (iv : IvData) (hC : HypC3 iv) : 0 < J0F iv := by
  obtain ⟨_, _, he, _, hpos, _⟩ := hyp4_of_hypCN3 iv hC
  have hcl := J0Q_cast iv he
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have hj0 : 0 < J0Q iv := by omega
  have hq : (0 : ℝ) < ((J0Q iv : ℤ) : ℝ) := by exact_mod_cast hj0
  rw [hcl] at hq
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  nlinarith

end G2Num.Cert5c
