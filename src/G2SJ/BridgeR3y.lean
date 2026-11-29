/- generated from G2SJ.BridgeR3x 737fe25a (re-pointed to the fixed core; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.BridgeR3x (kernel-only, the small-J core c, N = 3; the ruling 2026-11-28 on the sweep's (c), GapCond): the
extended rerun core (G2SJ.Stage3rx, RC.checkIntervalCX) against the stage forms of G2SJ.Spec3h. verdictOfCFX iv =
(verdictOfCF iv && the gap condition at the rerun core's stages) is a Bool identity through the lets (and_move2); the stage-2
value of RC equals that of G2SJ.Stage3b (pointSt_lam5) and verdictOfCF = verdictOfC (copies of G2SJ.BridgeR3's lemmas, which
imports Spec3g), so ok = true gives verdictOfB iv = true and XOK_SJ iv (stmt_M0, the one-way bridge); gapCond_of decodes
gapCondOk_SJ into GapCond_SJ (as gapCond_of, G2S4a.Cert, CertW1).
-/
import G2SJ.Spec3y

set_option autoImplicit false

namespace G2Num.CertSJ3Y.BRX

open G2Num.PilotS3c

theorem pointSt_lam5 (r : R0) (f : R1) : (RC.pointSt r f).lam5 = (pointSt r f).lam5 := rfl

-- as G2SJ.BridgeR3: the elaborator's defeq check unfolds the limb data at every entry (34 s), the kernel's is quick
set_option maxHeartbeats 20000000 in
theorem verdictOfC_eq (iv : IvData) : RC.verdictOfC iv = verdictOfC iv := rfl

theorem and_move (a b c d x e : Bool) :
    (a && (b && (c && (d && (x && e))))) = ((a && (b && (c && (d && e)))) && x) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases e <;> rfl

theorem verdictOfCF_eq (iv : IvData) : RC.verdictOfCF iv = RC.verdictOfC iv := and_move _ _ _ _ _ _

theorem and_move2 (a b c d x e s y R : Bool) :
    (a && (b && (c && (d && (x && (e && (s && (y && R)))))))) =
      ((a && (b && (c && (d && (x && (e && (s && R))))))) && y) := by
  revert a b c d x e s y R
  decide

/-- the gap condition at the rerun core's stages (the lets of verdictOfCFX) -/
def gcR (iv : IvData) : Bool :=
  gapCondOkR (setupS iv) (gapsS (setupS iv) (frameS (setupS iv)) (RC.pointSt (setupS iv) (frameS (setupS iv))).lam5)
    (schurS (setupS iv) (frameS (setupS iv)) (RC.pointSt (setupS iv) (frameS (setupS iv))).lam5
      (gapsS (setupS iv) (frameS (setupS iv)) (RC.pointSt (setupS iv) (frameS (setupS iv))).lam5) (truncS (setupS iv)))

theorem verdictOfCFX_eq (iv : IvData) : RC.verdictOfCFX iv = (RC.verdictOfCF iv && gcR iv) :=
  and_move2 _ _ _ _ _ _ _ _ _

theorem gcR_eq (iv : IvData) : gcR iv = gapCondOk_SJ iv := by
  unfold gcR gapCondOk_SJ s5Of s3Of tcOf lam5Of pmOf s1Of s0Of
  rw [pointSt_lam5]

/-- ★ **M0** (G2SJ.Spec3h): ok = true of the extended rerun core gives the staged verdict and XOK_SJ (one-way bridge) -/
theorem M0_holds : stmt_M0 := by
  intro iv h
  have h1 : RC.verdictOfCFX iv = true := h
  rw [verdictOfCFX_eq, Bool.and_eq_true, verdictOfCF_eq, verdictOfC_eq, gcR_eq] at h1
  obtain ⟨hv, hg⟩ := h1
  unfold verdictOfC at hv
  rw [Bool.and_eq_true] at hv
  refine ⟨hv.1, ?_⟩
  show (extraOkOf_SJ iv && gapCondOk_SJ iv) = true
  rw [hv.2, hg]
  rfl

theorem bimp {p q : Prop} [Decidable p] [Decidable q] (h : (!decide p || decide q) = true) (hp : p) : q := by
  rw [decide_eq_true hp] at h
  exact of_decide_eq_true h

/-- gapCondOk_SJ decodes into GapCond_SJ -/
theorem gapCond_of {iv : IvData} (h : gapCondOk_SJ iv = true) : GapCond_SJ iv := by
  intro l hl
  unfold gapCondOk_SJ gapCondOkR at h
  rw [List.all_eq_true] at h
  have hl' := h l (List.mem_range.mpr hl)
  rw [Bool.and_eq_true, Bool.and_eq_true] at hl'
  exact ⟨bimp hl'.1.1, bimp hl'.1.2, bimp hl'.2⟩

/-- XOK_SJ (Spec3h) gives the fail-safe conjunct of Spec3g and the gap condition -/
theorem xok_parts {iv : IvData} (hX : XOK_SJ iv) : extraOkOf_SJ iv = true ∧ GapCond_SJ iv := by
  unfold XOK_SJ extraOkOf_SJx at hX
  rw [Bool.and_eq_true] at hX
  exact ⟨hX.1, gapCond_of hX.2⟩

end G2Num.CertSJ3Y.BRX
