/-
G2Num.M0d_E (kernel-only; M0 for core 5d, part E: stages 11-14 and the verdict): the (C3) signs, the pair loop of (C4)/(C5), the direct
(C6) evaluation, the (C7) count and the (C1) parity of core 5d equal the mirror definitions (G2Num.Cert5c), and
`verdict5_eq : verdict5 iv = verdictOf iv` for every interval record iv. Core 5d's pair record PairR5 and the mirror's PairRes are
different structures; the pair loop is matched field by field. Wherever two different matchers meet, the specialized discriminants
are generalized to variables first (M0d_D header). parityOkOf is unfolded by delta: generating its equation lemma makes the
elaborator evaluate 2^512 (as for M0d_Fun, which skips it). Decidable.decide has abbrev reducibility hints (probe), so the
kernel unfolds a decide before any regular definition it is compared with, and then evaluates the decision by iota: the applied
equation parityOkOf iv = decide (...) is therefore derived from the function-level one, where the other side is a lambda.
-/
import G2Num.M0d_D

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

attribute [local irreducible] SI.div SI.mul

/-! ### stage 11: (C3) signs -/

theorem sgnC5_eq : sgnC5 = sgnC := by
  funext x
  rw [sgnC5_def, sgnC_app]
theorem findC5_eq : findC5 = findCOf := by
  funext data typ pos
  rw [findC5_def, findCOf_app]
theorem s2_5_eq : s2_5 = s2Of := by
  funext data
  rw [s2_5_def, findC5_eq, sgnC5_eq, s2Of_app]
theorem s4_5_eq : s4_5 = s4Of := by
  funext data
  rw [s4_5_def, findC5_eq, sgnC5_eq, s4Of_app]
theorem s3_5_eq : s3_5 = s3Of := by
  funext data
  rw [s3_5_def, findC5_eq, sgnC5_eq, s3Of_app]
theorem ok2_5_eq : ok2_5 = ok2Of := by
  funext c data
  rw [ok2_5_def, s2_5_eq, ok2Of_app]
theorem ok4_5_eq : ok4_5 = ok4Of := by
  funext c data
  rw [ok4_5_def, s4_5_eq, ok4Of_app]
theorem ok3_5_eq : ok3_5 = ok3Of := by
  funext c data
  rw [ok3_5_def, s3_5_eq, ok3Of_app]

/-! ### stage 11: (C4)/(C5) pair loop -/

theorem mLoop5_eq : mLoop5 = mLoopC := by
  funext base q55 AA ra rb n
  induction n with
  | zero =>
    funext pa pb m
    rfl
  | succ n ih =>
    funext pa pb m
    rw [mLoop5, mLoopC, ih]

section
variable (iv : IvData) (s : ItSt5) (data : Array CData) (dX dY : CData)

theorem pair5_opp : (pair5 (E5 iv) dX dY).opp = (pairOf iv s data dX dY).opp := by
  rw [pair5_def, pairOf_app]
  simp only [c_eq, efB_eq, thB_eq, r5_p, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_base : (pair5 (E5 iv) dX dY).base = (pairOf iv s data dX dY).base := by
  rw [pair5_def, pairOf_app]
  simp only [c_eq, efB_eq, thB_eq, r5_p, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_F0 : (pair5 (E5 iv) dX dY).F0 = (pairOf iv s data dX dY).F0 := by
  rw [pair5_def, pairOf_app]
  simp only [c_eq, efB_eq, thB_eq, r5_p, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_pp : (pair5 (E5 iv) dX dY).pp = (pairOf iv s data dX dY).pp := by
  rw [pair5_def, pairOf_app]
  simp only [c_eq, efB_eq, thB_eq, r5_p, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl
theorem pair5_m : (pair5 (E5 iv) dX dY).m = (pairOf iv s data dX dY).m := by
  rw [pair5_def, pairOf_app]
  simp only [c_eq, efB_eq, thB_eq, r5_p, r51_35_eq, x22_35_eq, r51_45_eq, x22_45_eq, mLoop5_eq]
  split <;> rfl

end

theorem pairLoop5_eq (iv : IvData) (s : ItSt5) (data : Array CData) : pairLoop5 (E5 iv) data = pairLoopOf iv s data := by
  rw [pairLoop5, pairLoopOf_app]
  simp only [← pair5_opp iv s data, ← pair5_F0 iv s data, ← pair5_pp iv s data, ← pair5_base iv s data, ← pair5_m iv s data] <;>
    rfl

/-! ### stage 12: (C6) direct evaluation -/

theorem dev5_eq (iv : IvData) (s : ItSt5) (data0 data : Array CData) (etav av amv : Int) (i : Nat) :
    dev5 (E6 iv s data0) data etav av amv i = devOf iv s data0 data etav av amv i := by
  rw [dev5_def, dvv5_eq, dy_eq, RdY_eq, yv5_eq, edv_eq, ed_eq, dRy5_eq, r6_p, lhi0_eq, c_eq, devOf_app]

theorem c6Step5_eq (iv : IvData) (data : Array CData) (iX iY : Nat) (dX1 dXE : Int) (stt : C6St5) (mm : Nat) :
    c6Step5 (E5 iv) data iX iY dX1 dXE stt mm = c6StepOf iv data iX iY dX1 dXE stt mm := by
  obtain ⟨r1, rE, n1, nE, d1c, dEc, neg⟩ := stt
  rw [c6Step5, c6StepOf_fun]
  simp only [c_eq, PT_eq, BL_eq, phi0_eq, qpoly5_eq, lhi0_eq, ct5_eq, sc5_eq]
  generalize qpolyC (ctxOf iv) = qp
  rfl

theorem c65_eq (iv : IvData) (s : ItSt5) (data0 data : Array CData) (etav av amv : Int) (need : Array (Nat × Nat × Nat)) :
    c65 (E6 iv s data0) data etav av amv need = c6Of iv s data0 data etav av amv need := by
  rw [c65, c6Of]
  simp only [dev5_eq, r6_p, c_eq, show c6Step5 (E5 iv) data = c6StepOf iv data from by
    funext iX iY dX1 dXE stt mm; exact c6Step5_eq iv data iX iY dX1 dXE stt mm]
  generalize devOf iv s data0 data etav av amv = dv
  rfl

/-! ### stages 13-14: (C7) same-column pairs, (C1) parity -/

theorem negc5_eq (iv : IvData) (s : ItSt5) (data0 : Array CData) : negc5 (E6 iv s data0) = negcOf iv s data0 := by
  rw [negc5_def, dy_eq, ed_eq, r6_s, r6_p, c_eq, lhi0_eq, negcOf_app]

theorem par5_eq (iv : IvData) : par5 (E5 iv) = parOf iv := by
  rw [par5_def, c_eq, r5_p, vlnF_eq, r4_p, r3_p, r2_p, r1_p, e0_st, parOf_app]

theorem parityOk5_app (iv : IvData) : parityOk5 (E5 iv) = decide (parOf iv < SQ - 2 * umul sq2C5 (thetaOf iv 2)) := by
  rw [parityOk5_def, par5_eq, r5_p, thetaF_eq]
theorem parity_sq2C (iv : IvData) :
    decide (parOf iv < SQ - 2 * umul sq2C5 (thetaOf iv 2)) = decide (parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2)) := by
  rw [sq2C5_eq]
theorem parityOkOf_fun2 : parityOkOf = fun iv => decide (parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2)) := by
  delta parityOkOf
  rfl
theorem parityOkOf_app (iv : IvData) : parityOkOf iv = decide (parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2)) := by
  rw [parityOkOf_fun2]
theorem parityOk5_eq (iv : IvData) : parityOk5 (E5 iv) = parityOkOf iv :=
  (parityOk5_app iv).trans ((parity_sq2C iv).trans (parityOkOf_app iv).symm)

/-! ### the verdict -/

theorem verdict5_eq (iv : IvData) : verdict5 iv = verdictOf iv := by
  rw [verdict5, verdictOf]
  simp only [split_eq]
  simp only [setupOk5_eq, frameOk5_eq, gapsOk5_eq, truncOk5_eq, schurOk15_eq, schurOk25_eq, angleOk5_eq, it5_eq, data05_eq,
    truncClassOk5_eq, vertNormOk5_eq, deepFold5_eq, dataF5_eq, c_eq, ← pairLoop5_eq, c65_eq, orderOk5_eq, convLo5_eq, ok2_5_eq,
    ok3_5_eq, ok4_5_eq, negc5_eq, x22_45_eq, parityOk5_eq, Bool.and_assoc]
  generalize itOf iv = os
  generalize data0Of iv = d0f
  generalize deepFoldOf iv = dff
  generalize pairLoop5 (E5 iv) = plf
  generalize c6Of iv = c6f
  rfl

end G2Num.M0d
