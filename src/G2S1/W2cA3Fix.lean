/-
G2S1.W2cA3Fix (W2c part 2, type h closed;: corrected h-type boxes
(G2Num.WeakW2cFixN4: box_d2hc, box_d4hc) evaluate, by the rfl links of G2S1.W2cPyN4b, to bx_d2hc, bx_d4hc; these equal the
corrected formulas d2hC, d4hC of G2S1.W2cA3H by ring. Hence the named hypotheses BoxD2hN4 and BoxD4hN4 hold, and Lemma A.3
at N = 4 holds with no hypothesis (lemA3_N4).
-/
import G2S1.W2cA3
import G2S1.W2cPyN4b

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-- corrected d2hc is the formula d2hC of the A.3 statements -/
theorem bx_d2hc_eq (ρ : List ℝ) : PyN4b.bx_d2hc ρ = d2hC ρ := by
  unfold PyN4b.bx_d2hc PyN4b.small_h2c d2hC PyN4.bx_d2h PyN4.small_h2
  ring

/-- corrected d4hc is the formula d4hC of the A.3 statements -/
theorem bx_d4hc_eq (ρ : List ℝ) : PyN4b.bx_d4hc ρ = d4hC ρ := by
  unfold PyN4b.bx_d4hc PyN4b.small_h4c d4hC PyN4.bx_d4h PyN4.small_h4
  ring

/-- the named hypothesis BoxD2hN4 holds: box_d2hc -/
theorem boxD2hN4_holds : BoxD2hN4 := by
  unfold BoxD2hN4
  intro J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5
    ht6 ht7 ht8
  have hb := G2Num.WeakW2cFixN4.box_d2hc (J := J) (z := z) (z' := z') (m := m) (S2 := S2) (S4 := S4) (C2 := C2)
    (C4 := C4) (V2 := V2) (V4 := V4) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (t7 := t7)
    (t8 := t8) h0 h1 hz hz' ⟨by push_cast; linarith [hm.1], by push_cast; linarith [hm.2]⟩
    ⟨by push_cast; linarith [hS2.1], by push_cast; linarith [hS2.2]⟩
    ⟨by push_cast; linarith [hS4.1], by push_cast; linarith [hS4.2]⟩
    ⟨by push_cast; linarith [hC2.1], by push_cast; linarith [hC2.2]⟩
    ⟨by push_cast; linarith [hC4.1], by push_cast; linarith [hC4.2]⟩
    ⟨by push_cast; linarith [hV2.1], by push_cast; linarith [hV2.2]⟩
    ⟨by push_cast; linarith [hV4.1], by push_cast; linarith [hV4.2]⟩
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
  rw [PyN4b.eval_d2hc, bx_d2hc_eq] at hb
  push_cast at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- the named hypothesis BoxD4hN4 holds: box_d4hc -/
theorem boxD4hN4_holds : BoxD4hN4 := by
  unfold BoxD4hN4
  intro J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5
    ht6 ht7 ht8
  have hb := G2Num.WeakW2cFixN4.box_d4hc (J := J) (z := z) (z' := z') (m := m) (S2 := S2) (S4 := S4) (C2 := C2)
    (C4 := C4) (V2 := V2) (V4 := V4) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (t7 := t7)
    (t8 := t8) h0 h1 hz hz' ⟨by push_cast; linarith [hm.1], by push_cast; linarith [hm.2]⟩
    ⟨by push_cast; linarith [hS2.1], by push_cast; linarith [hS2.2]⟩
    ⟨by push_cast; linarith [hS4.1], by push_cast; linarith [hS4.2]⟩
    ⟨by push_cast; linarith [hC2.1], by push_cast; linarith [hC2.2]⟩
    ⟨by push_cast; linarith [hC4.1], by push_cast; linarith [hC4.2]⟩
    ⟨by push_cast; linarith [hV2.1], by push_cast; linarith [hV2.2]⟩
    ⟨by push_cast; linarith [hV4.1], by push_cast; linarith [hV4.2]⟩
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
  rw [PyN4b.eval_d4hc, bx_d4hc_eq] at hb
  push_cast at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Lemma A.3 at N = 4 with no hypothesis: lemA3 with BoxD2hN4 and BoxD4hN4 discharged by corrected boxes -/
theorem lemA3_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
    ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ ψ ∧
      (∀ k, Mw 4 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) ∧
      (∃ β γ : ℝ, ψ 0 = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β ∧
        J ^ 2 / 8 * (9999 / 10000) ≤ β ∧ β ≤ J ^ 2 / 8 * (10001 / 10000) ∧
        J ^ 3 / 32 * (99986 / 100000) ≤ γ ∧ γ ≤ J ^ 3 / 32 * (10003 / 10000)) ∧
      ψ 2 = v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) ∧
      (∃ p2 p4 ε2 ε4 : ℝ,
        ψ 1 = v4 p2 (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2)
          (Real.sqrt (1 - p2 ^ 2) * Real.sin (Real.pi / 4 + ε2))
          (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2) ∧
        ψ 3 = v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
          (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
          (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2) ∧
        866 / 10000 * J ≤ ε2 ∧ ε2 ≤ 886 / 10000 * J ∧ 866 / 10000 * J ≤ ε4 ∧ ε4 ≤ 886 / 10000 * J ∧
        |p2| ≤ 1768 / 10000 * J ^ 2 ∧ |p4| ≤ 1768 / 10000 * J ^ 2 ∧
        1 - J ^ 4 / 63 ≤ Real.sqrt (1 - p2 ^ 2) ∧ 1 - J ^ 4 / 63 ≤ Real.sqrt (1 - p4 ^ 2)) ∧
      (∀ u ∈ [cvec (rhoE 4 J) Dt (ψ 0) (ψ 0), cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0)],
        26377 / 100000 * J ≤ 16 / J * ⟪ψ 1, u⟫_ℝ - 1 ∧ 16 / J * ⟪ψ 1, u⟫_ℝ - 1 ≤ 26579 / 100000 * J ∧
        -(26656 / 100000) * J ≤ 16 / J * ⟪ψ 3, u⟫_ℝ - 1 ∧ 16 / J * ⟪ψ 3, u⟫_ℝ - 1 ≤ -(26453 / 100000) * J) ∧
      (∀ u ∈ [uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0),
          refl4 (uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))],
        26313 / 100000 * J ≤ 16 / J * ⟪ψ 1, u⟫_ℝ - 1 ∧ 16 / J * ⟪ψ 1, u⟫_ℝ - 1 ≤ 26579 / 100000 * J ∧
        -(26719 / 100000) * J ≤ 16 / J * ⟪ψ 3, u⟫_ℝ - 1 ∧ 16 / J * ⟪ψ 3, u⟫_ℝ - 1 ≤ -(26453 / 100000) * J) ∧
      (-(17902 / 100000) * J ≤ 16 / J * ⟪ψ 1, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ∧
        16 / J * ⟪ψ 1, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ≤ -(17670 / 100000) * J ∧
        17454 / 100000 * J ≤ 16 / J * ⟪ψ 3, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ∧
        16 / J * ⟪ψ 3, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ≤ 17685 / 100000 * J ∧
        ⟪ψ 2, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ = 0) ∧
      (∀ u ∈ [cvec (rhoE 4 J) Dt (ψ 0) (ψ 0), cvec (rhoE 4 J) Dt (ψ 0) (bEnd 4 J),
          uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)],
        ∀ v ∈ [cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0), cvec (rhoE 4 J) Dbb (ψ 0) (bEnd 4 J),
          refl4 (uaE 4 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))],
        ⟪ψ 1, u⟫_ℝ * ⟪ψ 1, v⟫_ℝ + ⟪ψ 2, u⟫_ℝ * ⟪ψ 2, v⟫_ℝ + ⟪ψ 3, u⟫_ℝ * ⟪ψ 3, v⟫_ℝ = ⟪u, v⟫_ℝ ∧
        9994 / 10000 * (J ^ 4 / 1024) ≤ ⟪u, v⟫_ℝ) :=
  lemA3 boxD2hN4_holds boxD4hN4_holds hJ hJ1 hM

end G2S1W
