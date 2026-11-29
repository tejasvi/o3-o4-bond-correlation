/-
G2NumX.CertS13 (kernel-only): stage 13 of cert_of_verdict for core 5c, model 4, (C7):
  S13_c73_of : KindNormFacts → stmt_iter_rad → stmt_stRep_isEnum → stmt_S0_vtmv2 → stmt_S5_schur3 → stmt_S10_classes3 →
    stmt_S13_c73.
For i, i' put iL = min i (II+1), iR = min i' (II+1). negcOfF = 0 gives lower(cv) > 0 at (iL, iR); s.1 encloses μ T^i b up to the
relative radius dy (+ ed) (IterFacts); s.2.2.2[iR] is vtmv of the four kinds on s.1[iR] (iter_MVF), and its dot product with s.1[iL]
holds c⁵e^{-κt} ⟨x̂, K ŷ⟩ (S0, hRecoupling4). With ‖K‖ ≤ λ1 (KindNormFacts), S5 and dy, ed ≥ 0 (stmt_iter_rad), the core's radius e
covers the move to c⁵e^{-κt} ⟨μ T^i b, K μ' T^i' b⟩, so lower(cv)/2^Q ≤ (c⁵e^{-κt} μ μ')² c7det.
-/
import G2NumX.CertS12b
import G2NumX.CertS11c
import G2Num.CertStmtsS0e
import G2NumX.CertS13
import G2NumX.CertS11aF
import G2NumX.CertS14F

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace


theorem verdict_someF {iv : IvData} (hv : verdictOfF iv = true) : ∃ (s : ItSt) (data0 : Array CData) (etav av amv : Int),
    itOfF iv = some s ∧ data0Of iv s = some data0 ∧ deepFoldOfF iv s data0 = some (etav, av, amv) := by
  unfold verdictOfF at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, hm⟩ := hv
  split at hm
  · exact absurd hm Bool.false_ne_true
  · rename_i s hs
    split at hm
    · exact absurd hm Bool.false_ne_true
    · rename_i d0 h0
      simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · rename_i e a am hd
        exact ⟨s, d0, e, a, am, hs, h0, hd⟩

/-! ### the products MV of the iteration -/





theorem iter_MVF {iv : IvData} {s : ItSt} (hs : itOfF iv = some s) {j : ℕ} (hj : j ≤ II + 1) :
    s.2.2.2[j]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[j]!).1 := by
  unfold itOfF at hs
  split at hs
  · exact absurd hs (by simp)
  · split at hs
    · exact absurd hs (by simp)
    · rename_i st hst
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨_, s2, s3⟩ := iter_inv iv _ rfl rfl (II + 1) st hst
      rcases Nat.lt_or_ge j (II + 1) with hlt | hge
      · show (st.2.2.2.push _)[j]! = _
        rw [push_get _ _ (by omega), s3 j hlt]
      · obtain rfl : j = II + 1 := by omega
        show (st.2.2.2.push _)[II + 1]! = _
        rw [← s2, push_last]

/-! ### the (C7) count of the verdict -/


/-- the radius of the (C7) entries at (iL, iR) -/
def eCF (iv : IvData) (s : ItSt) (data0 : Array CData) (iL iR : ℕ) : Int :=
  let nl := (Array.range (II + 2)).map (fun i => vnorm (ctxOf iv) s.1[i]!)
  let dL := umul (dyOfF iv s data0 + (if iL == II + 1 then edOfF iv s data0 else 0)) nl[iL]!
  let dR := umul (dyOfF iv s data0 + (if iR == II + 1 then edOfF iv s data0 else 0)) nl[iR]!
  umul (lhiOf iv 0) (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)

/-- the (C7) minor at (iL, iR) -/
def cvCF (iv : IvData) (s : ItSt) (data0 : Array CData) (iL iR : ℕ) : TM :=
  let v (k : Nat) : TM := TM.addball (vdot (ctxOf iv) s.1[iL]! ((s.2.2.2[iR]!)[k]!)) (eCF iv s data0 iL iR)
  TM.mul (ctxOf iv) (v 3) (v 0) - TM.mul (ctxOf iv) (v 1) (v 2)



theorem negc_specF {iv : IvData} {s : ItSt} {data0 : Array CData} (h : negcOfF iv s data0 = 0) {iL iR : ℕ}
    (hL : iL < II + 2) (hR : iR < II + 2) : 0 < TM.lower (ctxOf iv) (cvCF iv s data0 iL iR) := by
  unfold negcOfF at h
  simp only at h
  obtain ⟨-, hout⟩ := foldl_zero _ (fun a iL => foldl_mono _ (· ≤ ·) le_refl (fun _ _ _ => le_trans)
    (fun a iR => le_ite_succ _ _) _ a) _ _ h
  obtain ⟨-, hin⟩ := foldl_zero _ (fun a iR => le_ite_succ _ _) _ _
    (hout iL (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  have hc := not_of_ite_succ (hin iR (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
  exact hc

/-! ### the four kinds on the cut states -/











/-! ### stage 13 -/


end G2Num.Cert5c

#check @G2Num.Cert5c.S13_c73_of
#print axioms G2Num.Cert5c.S13_c73_of
