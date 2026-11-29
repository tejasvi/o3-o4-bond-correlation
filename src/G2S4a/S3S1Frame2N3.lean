/-
G2S4a.S3S1Frame2N3 (kernel-only; N = 3 port, hand-written): N = 3 frame stage stmt_S1_frame2_3 (G2Num.CertStmtsSt3)
from the N = 3 S0 stage statement stmt_S0_vtmv2_3 (G2Num.CertStmtsS0_3), taken as a hypothesis: S1_core
(G2Num.S3S1Frame 3318524f) and S1_frame2_of_vtmv2 (G2Num.S3S1Frame2 c808763a) at model 3, over frame_enclN3.
-/
import G2S4a.S3S1FrameN3
import G2Num.S3S1Frame2

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

theorem S1_coreN3 (iv : IvData) (hC : HypC3 iv) (hF : frameOk iv = true) (k : ℕ) (hk : k < 4)
    (hS : VT.Encl (G2Num.L5.hQ iv) (frSv iv k) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv .S t ⟨i, h⟩ j * G2Num.S3L.vFn iv k t j.val else 0)) :
    TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) ∧
    TM.Encl (G2Num.L5.hQ iv) (frRho iv k) (rhoR3 iv k) ∧
    ∀ t, InI iv t →
      normR (fun i => (Xtil3 iv .S t).mulVec (vFr iv k t) i - midPoly (TM.midTM (frRho iv k)) t * vFr iv k t i) ≤
        (frRk iv k : ℝ) / 2 ^ Q := by
  have hV := frame_enclN3 iv hC k hk
  have hh : 0 ≤ G2Num.L5.hQ iv := by unfold G2Num.L5.hQ; positivity
  -- the denominator
  have hden := encl_vdot hV hV
  have eden : (fun t => ∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv k t i * G2Num.S3L.vFn iv k t i) =
      fun t => dotR (vFr iv k t) (vFr iv k t) := by
    funext t
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => G2Num.S3L.vFn iv k t i * G2Num.S3L.vFn iv k t i) (nSt iv)]
    rfl
  rw [eden] at hden
  -- the numerator
  have hnum := encl_vdot hV hS
  have enum : (fun t => ∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv k t i *
      (if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv .S t ⟨i, h⟩ j * G2Num.S3L.vFn iv k t j.val else 0)) =
      fun t => dotR (vFr iv k t) ((Xtil3 iv .S t).mulVec (vFr iv k t)) := by
    funext t
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => G2Num.S3L.vFn iv k t i *
      (if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv .S t ⟨i, h⟩ j * G2Num.S3L.vFn iv k t j.val else 0)) (nSt iv)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dite_eq_left i.isLt]
    rfl
  rw [enum] at hnum
  refine ⟨hden, ?_, ?_⟩
  · -- the Rayleigh quotient
    have hinv := TM.encl_inv hh hden (Or.inl (G2Num.S3L.frameOk_margin iv hF k hk))
    have hrho := TM.encl_mul hnum hinv
    have erho : (fun t => dotR (vFr iv k t) ((Xtil3 iv .S t).mulVec (vFr iv k t)) *
        (1 / dotR (vFr iv k t) (vFr iv k t))) = rhoR3 iv k := by
      funext t
      unfold rhoR3
      rw [mul_one_div]
    rw [erho] at hrho
    exact hrho
  · -- the residual
    intro t ht
    have hmid := TM.encl_midTM (G2Num.L5.hQ iv) (frRho iv k)
    have hsm := encl_vsmul hmid hV
    have hres := VT.encl_sub hS hsm
    have hb := G2Num.S3L.vt_norm_bound hres ht
    have hQ : (0 : ℝ) < 2 ^ Q := by positivity
    rw [le_div_iff₀ hQ]
    refine le_trans (le_of_eq ?_) hb
    unfold normR dotR
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq]
    congr 1
    simp only [dite_eq_left i.isLt, G2Num.S3L.midPoly_midTM]
    rfl

/-- ★ **S1 at N = 3** (stmt_S1_frame2_3) from the N = 3 S0 stage statement stmt_S0_vtmv2_3 -/
theorem S1_frame2_of_vtmv2N3 (h0 : stmt_S0_vtmv2_3) : stmt_S1_frame2_3 := by
  intro iv hC2 hF k hk
  obtain ⟨hC, hL, hc⟩ := hC2
  exact S1_coreN3 iv hC hF k hk
    (h0 iv hC hL hc #[Kind.S] ((VFOf iv)[k]!) (G2Num.S3L.vFn iv k) (frame_enclN3 iv hC k hk) 0 (by simp))

end G2S4a.Cert

#check @G2S4a.Cert.S1_frame2_of_vtmv2N3
#print axioms G2S4a.Cert.S1_frame2_of_vtmv2N3
