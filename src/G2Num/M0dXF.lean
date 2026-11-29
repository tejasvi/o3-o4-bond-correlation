/-
G2Num.M0dX (kernel-only; M0 prime:):
the strip core with the extra conjunct, verdict5xF (G2Num.PilotFullCore5dX), against the restaged statement forms. verdict5xF is
verdict5's text with `&& extraOk5 iv e1 e2 e3 e4 e5 s` as the last conjunct of the innermost scope, so (verdict5x_splitF) a true
verdict5xF gives a true verdict5F and a true extraOk5 on the core's records at the core's iterate; under the M0 equations every
component of extraOk5 is the corresponding component of extraOkOfF (G2NumX.CertStmts13 26949a10, byte copy), so
(extraOk5_xokF) XOKF iv; with verdict5_eqF (M0): verdict5x_okF : verdict5xF iv = true → verdictOfF iv = true ∧ XOKF iv.
The discriminants of the verdict's matches are generalized to variables before any case split (M0d_D header).
-/
import G2Num.M0d_EF
import G2Num.PilotFullCore5dXF
import G2NumX.CertStmts13F
import G2Num.M0dX
import G2Num.M0d_CF
import G2Num.CertMirror5cbF
import G2Num.PilotFullCore5dF
import G2Num.CertMirror5ccF

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

attribute [local irreducible] SI.div SI.mul

/-! ### the extra conjunct sits in verdict5's innermost scope -/

theorem verdict5x_splitF (iv : IvData) (h : verdict5xF iv = true) :
    verdict5F iv = true ∧ ∃ s, it5 (E5F iv) = some s ∧ extraOk5 iv (E1 iv) (E2 iv) (E3 iv) (E4 iv) (E5F iv) s = true := by
  rw [verdict5xF] at h
  rw [verdict5F]
  simp only [split_eq] at h ⊢
  generalize extraOk5 iv (E1 iv) (E2 iv) (E3 iv) (E4 iv) (E5F iv) = X at h ⊢
  generalize it5 (E5F iv) = os at h ⊢
  cases os with
  | none => simp at h
  | some s =>
    simp only at h ⊢
    generalize data05 (E5F iv) s = od at h ⊢
    cases od with
    | none => simp at h
    | some data0 =>
      simp only at h ⊢
      generalize deepFold5 (r6Of (E5F iv) s data0) = odf at h ⊢
      cases odf with
      | none => simp at h
      | some tr =>
        obtain ⟨etav, av, amv⟩ := tr
        simp only at h ⊢
        generalize pairLoop5 (E5F iv) (dataF5 (r6Of (E5F iv) s data0) etav av amv) = pl at h ⊢
        obtain ⟨wF0, wpp, wsame, m0, need⟩ := pl
        simp only at h ⊢
        generalize c65 (r6Of (E5F iv) s data0) (dataF5 (r6Of (E5F iv) s data0) etav av amv) etav av amv need = oc at h ⊢
        cases oc with
        | none => simp at h
        | some c6ok =>
          simp only at h ⊢
          cases hX : X s
          · rw [hX] at h
            simp at h
          · rw [hX, Bool.and_true] at h
            exact ⟨h, s, rfl, hX⟩

/-! ### the components of extraOk5 are those of extraOkOfF -/




theorem extraOk5_xokF (iv : IvData) (s : ItSt5) (hs : itOfF iv = some s)
    (h : extraOk5 iv (E1 iv) (E2 iv) (E3 iv) (E4 iv) (E5F iv) s = true) : XOKF iv := by
  delta extraOk5 at h
  simp only [c_eqF, rrF_eq, lam5_eq, frRhoF_eq, lloF_eq, ct_eq, vlnF_eq, gapF_eq, lamTF_eq, lam5full_eq, beq0_eq, le3_eq,
    bne3_eq] at h
  delta XOKF extraOkOfF sepOkOf scaleOkOf betaItOkOfF betaFrOkOf gapCondOkOf
  rw [hs]
  simp only [List.range_eq_range']
  exact h

/-! ### the per-core hypothesis of the strip assembly -/

theorem verdict5x_okF (iv : IvData) (h : verdict5xF iv = true) : verdictOfF iv = true ∧ XOKF iv := by
  obtain ⟨h5, s, hs, hx⟩ := verdict5x_splitF iv h
  rw [it5_eqF] at hs
  refine ⟨?_, extraOk5_xokF iv s hs hx⟩
  rw [← verdict5_eqF]
  exact h5

end G2Num.M0d

#print axioms G2Num.M0d.verdict5x_splitF
#print axioms G2Num.M0d.extraOk5_xokF
#print axioms G2Num.M0d.verdict5x_okF
