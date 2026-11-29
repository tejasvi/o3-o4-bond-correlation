/-
G2Num.M0d_A0 (kernel-only; M0 for core 5d, part A0: stages 0-1): every field and accessor of core 5d's records R0-R2, built from the
mirror's structure data, equals the mirror definition of the same name (G2Num.Cert5c, CertMirror5c), for every index. Pattern: generic
lemmas on the record builders (for a variable record, so that no specialized record is unfolded), then the mirror lemmas by rewriting.
-/
import G2Num.PilotFullCore5d
import G2Num.CertMirror5cc

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

/-! ### array reads -/

theorem grm {α : Type} [Inhabited α] (F : Nat → α) {n i : Nat} (hi : i < n) : ((Array.range n).map F)[i]! = F i := by
  rw [getElem!_pos ((Array.range n).map F) i (by simp; omega)]
  simp

/-! ### stage 0 -/

theorem split_eq (iv : IvData) : splitOf iv = (cfOf iv, stOf iv, SOf iv) := by
  unfold splitOf cfOf stOf SOf
  by_cases h : iv.model == 3 <;> simp [h]

abbrev E0 (iv : IvData) : R0 := r0Of iv (cfOf iv) (stOf iv) (SOf iv)
abbrev E1 (iv : IvData) : R1 := r1Of (E0 iv)
abbrev E2 (iv : IvData) : R2 := r2Of (E1 iv)

theorem setupOk5_eq (iv : IvData) : setupOk5 iv = setupOk iv := rfl
theorem e0_c (iv : IvData) : (E0 iv).c = ctxOf iv := rfl
theorem e0_VF (iv : IvData) : (E0 iv).VF = VFOf iv := rfl
theorem e0_PT (iv : IvData) : (E0 iv).PT = PTOf iv := rfl
theorem e0_BL (iv : IvData) : (E0 iv).BL = BLOf iv := rfl
theorem e0_cf (iv : IvData) : (E0 iv).cf = cfOf iv := rfl
theorem e0_V (iv : IvData) : (E0 iv).V = VOf iv := rfl

theorem r1_p (e : R0) : (r1Of e).p = e := rfl
theorem r2_p (e : R1) : (r2Of e).p = e := rfl

/-! ### stage 1 -/

theorem frSvF_g (e : R0) (k : Nat) : frSvF (r1Of e) k = (vtmv e.c e.PT e.BL #[Kind.S] e.VF[k]!).1[0]! := by
  by_cases h : k < 4
  · simp only [frSvF, if_pos h, r1Of, grm _ h]
  · simp only [frSvF, if_neg h, r1_p]

theorem frNumF_g (e : R0) (k : Nat) : frNumF (r1Of e) k = vdot e.c e.VF[k]! (frSvF (r1Of e) k) := by
  by_cases h : k < 4
  · simp only [frNumF, frSvF, if_pos h, r1Of, grm _ h]
  · simp only [frNumF, if_neg h, r1_p]

theorem frDenF_g (e : R0) (k : Nat) : frDenF (r1Of e) k = vdot e.c e.VF[k]! e.VF[k]! := by
  by_cases h : k < 4
  · simp only [frDenF, if_pos h, r1Of, grm _ h]
  · simp only [frDenF, if_neg h, r1_p]

theorem frRhoF_g (e : R0) (k : Nat) :
    frRhoF (r1Of e) k = TM.mul e.c (frNumF (r1Of e) k) (TM.inv e.c (frDenF (r1Of e) k)) := by
  by_cases h : k < 4
  · simp only [frRhoF, frNumF, frDenF, frSvF, if_pos h, r1Of, grm _ h]
  · simp only [frRhoF, if_neg h, r1_p]

theorem frRkF_g (e : R0) (k : Nat) : frRkF (r1Of e) k = rkOf e.c (frSvF (r1Of e) k) (frRhoF (r1Of e) k) e.VF[k]! := by
  by_cases h : k < 4
  · simp only [frRkF, frRhoF, frNumF, frDenF, frSvF, if_pos h, r1Of, grm _ h]
  · simp only [frRkF, if_neg h, r1_p]

theorem frSvF_eq (iv : IvData) (k : Nat) : frSvF (E1 iv) k = frSv iv k := by
  rw [frSvF_g, e0_c, e0_PT, e0_BL, e0_VF]; rfl
theorem frNumF_eq (iv : IvData) (k : Nat) : frNumF (E1 iv) k = frNum iv k := by
  rw [frNumF_g, frSvF_eq, e0_c, e0_VF]; rfl
theorem frDenF_eq (iv : IvData) (k : Nat) : frDenF (E1 iv) k = frDen iv k := by
  rw [frDenF_g, e0_c, e0_VF]; rfl
theorem frRhoF_eq (iv : IvData) (k : Nat) : frRhoF (E1 iv) k = frRho iv k := by
  rw [frRhoF_g, frNumF_eq, frDenF_eq, e0_c]; rfl
theorem frRkF_eq (iv : IvData) (k : Nat) : frRkF (E1 iv) k = frRk iv k := by
  rw [frRkF_g, frSvF_eq, frRhoF_eq, e0_c, e0_VF]; rfl

theorem frameOk5_eq (iv : IvData) : frameOk5 (E1 iv) = frameOk iv := by
  unfold frameOk5 frameOk; simp only [frDenF_eq, r1_p, e0_c]

end G2Num.M0d
