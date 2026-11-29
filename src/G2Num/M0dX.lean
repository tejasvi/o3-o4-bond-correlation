/-
G2Num.M0dX (kernel-only; M0 prime:):
the strip core with the extra conjunct, verdict5x (G2Num.PilotFullCore5dX), against the restaged statement forms. verdict5x is
verdict5's text with `&& extraOk5 iv e1 e2 e3 e4 e5 s` as the last conjunct of the innermost scope, so (verdict5x_split) a true
verdict5x gives a true verdict5 and a true extraOk5 on the core's records at the core's iterate; under the M0 equations every
component of extraOk5 is the corresponding component of extraOkOf (G2NumX.CertStmts13 26949a10, byte copy), so
(extraOk5_xok) XOK iv; with verdict5_eq (M0): verdict5x_ok : verdict5x iv = true → verdictOf iv = true ∧ XOK iv.
The discriminants of the verdict's matches are generalized to variables before any case split (M0d_D header).
-/
import G2Num.M0d_E
import G2Num.PilotFullCore5dX
import G2NumX.CertStmts13

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

attribute [local irreducible] SI.div SI.mul

/-! ### the extra conjunct sits in verdict5's innermost scope -/

theorem verdict5x_split (iv : IvData) (h : verdict5x iv = true) :
    verdict5 iv = true ∧ ∃ s, it5 (E5 iv) = some s ∧ extraOk5 iv (E1 iv) (E2 iv) (E3 iv) (E4 iv) (E5 iv) s = true := by
  rw [verdict5x] at h
  rw [verdict5]
  simp only [split_eq] at h ⊢
  generalize extraOk5 iv (E1 iv) (E2 iv) (E3 iv) (E4 iv) (E5 iv) = X at h ⊢
  generalize it5 (E5 iv) = os at h ⊢
  cases os with
  | none => simp at h
  | some s =>
    simp only at h ⊢
    generalize data05 (E5 iv) s = od at h ⊢
    cases od with
    | none => simp at h
    | some data0 =>
      simp only at h ⊢
      generalize deepFold5 (r6Of (E5 iv) s data0) = odf at h ⊢
      cases odf with
      | none => simp at h
      | some tr =>
        obtain ⟨etav, av, amv⟩ := tr
        simp only at h ⊢
        generalize pairLoop5 (E5 iv) (dataF5 (r6Of (E5 iv) s data0) etav av amv) = pl at h ⊢
        obtain ⟨wF0, wpp, wsame, m0, need⟩ := pl
        simp only at h ⊢
        generalize c65 (r6Of (E5 iv) s data0) (dataF5 (r6Of (E5 iv) s data0) etav av amv) etav av amv need = oc at h ⊢
        cases oc with
        | none => simp at h
        | some c6ok =>
          simp only at h ⊢
          cases hX : X s
          · rw [hX] at h
            simp at h
          · rw [hX, Bool.and_true] at h
            exact ⟨h, s, rfl, hX⟩

/-! ### the components of extraOk5 are those of extraOkOf -/

theorem beq0_eq (l : ℕ) : (l == 0) = !decide (0 < l) := by
  cases l <;> simp

theorem le3_eq (l : ℕ) : decide (3 ≤ l) = !decide (l < 3) := by
  by_cases h : l < 3
  · have h' : ¬ 3 ≤ l := by omega
    simp [h, h']
  · have h' : 3 ≤ l := by omega
    simp [h, h']

theorem bne3_eq (l : ℕ) : (l != 3) = !decide (l = 3) := by
  by_cases h : l = 3 <;> simp [h]

theorem extraOk5_xok (iv : IvData) (s : ItSt5) (hs : itOf iv = some s)
    (h : extraOk5 iv (E1 iv) (E2 iv) (E3 iv) (E4 iv) (E5 iv) s = true) : XOK iv := by
  delta extraOk5 at h
  simp only [c_eq, rrF_eq, lam5_eq, frRhoF_eq, lloF_eq, ct_eq, vlnF_eq, gapF_eq, lamTF_eq, lam5full_eq, beq0_eq, le3_eq,
    bne3_eq] at h
  delta XOK extraOkOf sepOkOf scaleOkOf betaItOkOf betaFrOkOf gapCondOkOf
  rw [hs]
  simp only [List.range_eq_range']
  exact h

/-! ### the per-core hypothesis of the strip assembly -/

theorem verdict5x_ok (iv : IvData) (h : verdict5x iv = true) : verdictOf iv = true ∧ XOK iv := by
  obtain ⟨h5, s, hs, hx⟩ := verdict5x_split iv h
  rw [it5_eq] at hs
  refine ⟨?_, extraOk5_xok iv s hs hx⟩
  rw [← verdict5_eq]
  exact h5

end G2Num.M0d

#print axioms G2Num.M0d.verdict5x_split
#print axioms G2Num.M0d.extraOk5_xok
#print axioms G2Num.M0d.verdict5x_ok
