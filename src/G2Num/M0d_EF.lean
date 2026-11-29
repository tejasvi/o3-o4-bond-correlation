-- G2Num.M0d_EF: N3F copy of G2Num.M0d_E (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.M0d_E), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.M0d_E (kernel-only; M0 for core 5d, part E: stages 11-14 and the verdict): the (C3) signs, the pair loop of (C4)/(C5), the direct
(C6) evaluation, the (C7) count and the (C1) parity of core 5d equal the mirror definitions (G2Num.Cert5c), and
`verdict5_eqF : verdict5F iv = verdictOfF iv` for every interval record iv. Core 5d's pair record PairR5 and the mirror's PairRes are
different structures; the pair loop is matched field by field. Wherever two different matchers meet, the specialized discriminants
are generalized to variables first (M0d_D header). parityOkOf is unfolded by delta: generating its equation lemma makes the
elaborator evaluate 2^512 (as for M0d_Fun, which skips it). Decidable.decide has abbrev reducibility hints (probe), so the
kernel unfolds a decide before any regular definition it is compared with, and then evaluates the decision by iota: the applied
equation parityOkOf iv = decide (...) is therefore derived from the function-level one, where the other side is a lambda.
-/
import G2Num.M0d_DF
import G2Num.M0d_E

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

attribute [local irreducible] SI.div SI.mul

/-! ### stage 11: (C3) signs -/


/-! ### stage 11: (C4)/(C5) pair loop -/


section
variable (iv : IvData) (s : ItSt5) (data : Array CData) (dX dY : CData)

theorem pair5_oppF : (pair5 (E5F iv) dX dY).opp = (pairOf iv s data dX dY).opp := by
  rw [pair5_def, pairOf_app]
  simp only [c_eqF, efB_eqF, thB_eqF, r5_pF, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_baseF : (pair5 (E5F iv) dX dY).base = (pairOf iv s data dX dY).base := by
  rw [pair5_def, pairOf_app]
  simp only [c_eqF, efB_eqF, thB_eqF, r5_pF, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_F0F : (pair5 (E5F iv) dX dY).F0 = (pairOf iv s data dX dY).F0 := by
  rw [pair5_def, pairOf_app]
  simp only [c_eqF, efB_eqF, thB_eqF, r5_pF, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_ppF : (pair5 (E5F iv) dX dY).pp = (pairOf iv s data dX dY).pp := by
  rw [pair5_def, pairOf_app]
  simp only [c_eqF, efB_eqF, thB_eqF, r5_pF, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_mF : (pair5 (E5F iv) dX dY).m = (pairOf iv s data dX dY).m := by
  rw [pair5_def, pairOf_app]
  simp only [c_eqF, efB_eqF, thB_eqF, r5_pF, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl

end

theorem pairLoop5_eqF (iv : IvData) (s : ItSt5) (data : Array CData) : pairLoop5 (E5F iv) data = pairLoopOf iv s data := by
  rw [pairLoop5, pairLoopOf_app]
  simp only [← pair5_oppF iv s data, ← pair5_F0F iv s data, ← pair5_ppF iv s data, ← pair5_baseF iv s data, ← pair5_mF iv s data] <;>
    rfl

/-! ### stage 12: (C6) direct evaluation -/

theorem dev5_eqF (iv : IvData) (s : ItSt5) (data0 data : Array CData) (etav av amv : Int) (i : Nat) :
    dev5 (E6F iv s data0) data etav av amv i = devOfF iv s data0 data etav av amv i := by
  rw [dev5_def, dvv5_eqF, dy_eqF, RdY_eqF, yv5_eqF, edv_eqF, ed_eqF, dRy5_eqF, r6_p, lhi0_eqF, c_eqF, devOf_appF]

theorem c6Step5_eqF (iv : IvData) (data : Array CData) (iX iY : Nat) (dX1 dXE : Int) (stt : C6St5) (mm : Nat) :
    c6Step5 (E5F iv) data iX iY dX1 dXE stt mm = c6StepOf iv data iX iY dX1 dXE stt mm := by
  obtain ⟨r1, rE, n1, nE, d1c, dEc, neg⟩ := stt
  rw [c6Step5, c6StepOf_fun]
  simp only [c_eqF, PT_eqF, BL_eqF, phi0_eqF, qpoly5_eq, lhi0_eqF, ct5_eqF, sc5_eqF]
  generalize qpolyC (ctxOf iv) = qp
  rfl

theorem c65_eqF (iv : IvData) (s : ItSt5) (data0 data : Array CData) (etav av amv : Int) (need : Array (Nat × Nat × Nat)) :
    c65 (E6F iv s data0) data etav av amv need = c6OfF iv s data0 data etav av amv need := by
  rw [c65, c6OfF]
  simp only [dev5_eqF, r6_p, c_eqF, show c6Step5 (E5F iv) data = c6StepOf iv data from by
    funext iX iY dX1 dXE stt mm; exact c6Step5_eqF iv data iX iY dX1 dXE stt mm]
  generalize devOfF iv s data0 data etav av amv = dv
  rfl

/-! ### stages 13-14: (C7) same-column pairs, (C1) parity -/

theorem negc5_eqF (iv : IvData) (s : ItSt5) (data0 : Array CData) : negc5 (E6F iv s data0) = negcOfF iv s data0 := by
  rw [negc5_def, dy_eqF, ed_eqF, r6_s, r6_p, c_eqF, lhi0_eqF, negcOf_appF]

theorem par5_eqF (iv : IvData) : par5 (E5F iv) = parOf iv := by
  rw [par5_def, c_eqF, r5_pF, vlnF_eq, r4_p, r3_p, r2_p, r1_p, e0_st, parOf_app]

theorem parityOk5_appF (iv : IvData) : parityOk5 (E5F iv) = decide (parOf iv < SQ - 2 * umul sq2C5 (thetaOf iv 2)) := by
  rw [parityOk5_def, par5_eqF, r5_pF, thetaF_eq]
theorem parityOk5_eqF (iv : IvData) : parityOk5 (E5F iv) = parityOkOf iv :=
  (parityOk5_appF iv).trans ((parity_sq2C iv).trans (parityOkOf_app iv).symm)

/-! ### the verdict -/

theorem verdict5_eqF (iv : IvData) : verdict5F iv = verdictOfF iv := by
  rw [verdict5F, verdictOfF]
  simp only [split_eq]
  simp only [setupOk5_eq, frameOk5_eq, gapsOk5_eq, truncOk5_eq, schurOk15_eq, schurOk25_eq, angleOk5_eq, it5_eqF, data05_eqF,
    truncClassOk5_eqF, vertNormOk5_eqF, deepFold5_eqF, dataF5_eqF, c_eqF, ← pairLoop5_eqF, c65_eqF, orderOk5_eq, convLo5_eq, ok2_5_eq,
    ok3_5_eq, ok4_5_eq, negc5_eqF, x22_45_eq, parityOk5_eqF, Bool.and_assoc]
  generalize itOfF iv = os
  generalize data0Of iv = d0f
  generalize deepFoldOfF iv = dff
  generalize pairLoop5 (E5F iv) = plf
  generalize c6OfF iv = c6f
  rfl

end G2Num.M0d
