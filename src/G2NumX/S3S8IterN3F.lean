/-
G2NumX.S3S8IterN3 (kernel-only; generated from G2Num.S3S8Iter with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2Num.S3S8Iter used by S10. Hand blocks
scripts/n3s10hand/S3S8IterN3__<name>.lean replace generated blocks; model-free declarations are used from G2Num.S3S8Iter.
-/
import G2Num.S3S8Iter
import G2NumX.S3S7BvecN3F
import G2NumX.S3S8IterN3
import G2Num.CertStmtsSt3F
import G2NumX.CertStmtsIR3F
import G2NumX.CertStmts16N3F
import G2NumX.IterRad3VF
import G2NumX.S3S8TruncMF

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem itOf_specN3F {iv : IvData} {s : ItSt} (h : itOfF iv = some s) :
    ∃ q0, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0 ∧
      s.1.size = II + 2 ∧ s.2.1.size = II + 2 ∧ s.2.2.1.size = II + 2 ∧ s.2.2.2.size = II + 2 ∧
      s.1[0]! = vsmul (ctxOf iv) q0 (bvtOfF iv) ∧ (∀ i < II + 1, StepOK iv s i) ∧
      s.2.2.2[II + 1]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[II + 1]!).1 := by
  unfold itOfF at h
  split at h
  · exact absurd h (by simp)
  · rename_i q0 hq0
    split at h
    · exact absurd h (by simp)
    · rename_i s' hs'
      obtain rfl := (Option.some.inj h)
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := fold_spec iv _ (II + 1) s' hs'
      refine ⟨q0, hq0, z1, z2, z3, by simp [z4], z5, fun i hi => ?_, ?_⟩
      · obtain ⟨q, hq, f1, f2, f3⟩ := z6 i hi
        exact ⟨q, hq, f1, f2, by simp only; rw [push_get_lt _ _ (by omega), f3]⟩
      · simp only
        rw [show II + 1 = s'.2.2.2.size by omega, push_get_eq, ← show II + 1 = s'.2.2.2.size by omega]


theorem phiIt_enclN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) {s : ItSt} {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOfF iv)) = some q0)
    (hx0 : s.1[0]! = vsmul (ctxOf iv) q0 (bvtOfF iv)) (hok : ∀ i < II + 1, StepOK iv s i) :
    ∀ i ≤ II + 1, VT.Encl (G2Num.L5.hQ iv) s.1[i]! (nSt iv) (phiItN3 iv s q0 i) := by
  obtain ⟨hC, hL, hc⟩ := hC2
  intro i hi
  induction i with
  | zero => rw [hx0]; exact encl_vsmul (qpoly_encl hq0) (bvt_enclN3F iv hC)
  | succ i ih =>
    obtain ⟨qj, hq, f1, f2, _⟩ := hok i (by omega)
    have hres := h0 iv hC hL hc kinds4 s.1[i]! (phiItN3 iv s q0 i) (ih (by omega)) 0 (by decide)
    rw [f1]
    have e : phiItN3 iv s q0 (i + 1) = fun t j => qFn qj t *
        (if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil3 iv kinds4[0]! t ⟨j, h⟩ k * phiItN3 iv s q0 i t k.val else 0) := by
      funext t j; simp only [phiItN3, f2]; rfl
    rw [e]
    exact encl_vsmul (qpoly_encl hq) hres







end G2Num.Cert5c
