/-
G2S1.W2cA3FixN3 (W2c part 3, the N = 3 port of G2S1.W2cA3Fix by with hand patches for the
√N, β_0, γ_0 and unit steps;: corrected h-type boxes
(G2Num.WeakW2cFixN3: box_d2hc, box_d4hc) evaluate, by the rfl links of G2S1.W2cPyN3b, to bx_d2hc, bx_d4hc; these equal the
corrected formulas d2hC3, d4hC3 of G2S1.W2cA3H by ring. Hence the named hypotheses BoxD2hN3 and BoxD4hN3 hold, and Lemma A.3
at N = 3 holds with no hypothesis (lemA3_N3).
-/
import G2S1.W2cA3N3
import G2S1.W2cPyN3b

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-- corrected d2hc is the formula d2hC3 of the A.3 statements -/
theorem bx_d2hc_eq3 (ρ : List ℝ) : PyN3b.bx_d2hc ρ = d2hC3 ρ := by
  unfold PyN3b.bx_d2hc PyN3b.small_h2c d2hC3 PyN3.bx_d2h PyN3.small_h2
  ring

/-- corrected d4hc is the formula d4hC3 of the A.3 statements -/
theorem bx_d4hc_eq3 (ρ : List ℝ) : PyN3b.bx_d4hc ρ = d4hC3 ρ := by
  unfold PyN3b.bx_d4hc PyN3b.small_h4c d4hC3 PyN3.bx_d4h PyN3.small_h4
  ring

/-- the named hypothesis BoxD2hN3 holds: box_d2hc -/
theorem boxD2hN3_holds : BoxD2hN3 := by
  unfold BoxD2hN3
  intro J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5
    ht6 ht7 ht8
  have hb := G2Num.WeakW2cFixN3.box_d2hc (J := J) (z := z) (z' := z') (m := m) (S2 := S2) (S4 := S4) (C2 := C2)
    (C4 := C4) (V2 := V2) (V4 := V4) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (t7 := t7)
    (t8 := t8) h0 h1 hz hz' ⟨by push_cast; linarith [hm.1], by push_cast; linarith [hm.2]⟩
    ⟨by push_cast; linarith [hS2.1], by push_cast; linarith [hS2.2]⟩
    ⟨by push_cast; linarith [hS4.1], by push_cast; linarith [hS4.2]⟩
    ⟨by push_cast; linarith [hC2.1], by push_cast; linarith [hC2.2]⟩
    ⟨by push_cast; linarith [hC4.1], by push_cast; linarith [hC4.2]⟩
    ⟨by push_cast; linarith [hV2.1], by push_cast; linarith [hV2.2]⟩
    ⟨by push_cast; linarith [hV4.1], by push_cast; linarith [hV4.2]⟩
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
  rw [PyN3b.eval_d2hc, bx_d2hc_eq3] at hb
  push_cast at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- the named hypothesis BoxD4hN3 holds: box_d4hc -/
theorem boxD4hN3_holds : BoxD4hN3 := by
  unfold BoxD4hN3
  intro J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5
    ht6 ht7 ht8
  have hb := G2Num.WeakW2cFixN3.box_d4hc (J := J) (z := z) (z' := z') (m := m) (S2 := S2) (S4 := S4) (C2 := C2)
    (C4 := C4) (V2 := V2) (V4 := V4) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (t7 := t7)
    (t8 := t8) h0 h1 hz hz' ⟨by push_cast; linarith [hm.1], by push_cast; linarith [hm.2]⟩
    ⟨by push_cast; linarith [hS2.1], by push_cast; linarith [hS2.2]⟩
    ⟨by push_cast; linarith [hS4.1], by push_cast; linarith [hS4.2]⟩
    ⟨by push_cast; linarith [hC2.1], by push_cast; linarith [hC2.2]⟩
    ⟨by push_cast; linarith [hC4.1], by push_cast; linarith [hC4.2]⟩
    ⟨by push_cast; linarith [hV2.1], by push_cast; linarith [hV2.2]⟩
    ⟨by push_cast; linarith [hV4.1], by push_cast; linarith [hV4.2]⟩
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8
  rw [PyN3b.eval_d4hc, bx_d4hc_eq3] at hb
  push_cast at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Lemma A.3 at N = 3 with no hypothesis: lemA3c3 with BoxD2hN3 and BoxD4hN3 discharged by corrected boxes -/
theorem lemA3_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ ψ ∧
      (∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) ∧
      (∃ β γ : ℝ, ψ 0 = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β ∧
        Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) ≤ β ∧ β ≤ Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000) ∧
        Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) ≤ γ ∧ γ ≤ Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000)) ∧
      ψ 2 = v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) ∧
      (∃ p2 p4 ε2 ε4 : ℝ,
        ψ 1 = v4 p2 (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2)
          (Real.sqrt (1 - p2 ^ 2) * Real.sin (Real.pi / 4 + ε2))
          (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2) ∧
        ψ 3 = v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
          (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
          (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2) ∧
        106020 / 1000000 * J ≤ ε2 ∧ ε2 ≤ 106115 / 1000000 * J ∧ 106020 / 1000000 * J ≤ ε4 ∧ ε4 ≤ 106115 / 1000000 * J ∧
        |p2| ≤ 2722 / 10000 * J ^ 2 ∧ |p4| ≤ 2722 / 10000 * J ^ 2 ∧
        1 - J ^ 4 / 26 ≤ Real.sqrt (1 - p2 ^ 2) ∧ 1 - J ^ 4 / 26 ≤ Real.sqrt (1 - p4 ^ 2)) ∧
      (∀ u ∈ [cvec (rhoE 3 J) Dt (ψ 0) (ψ 0), cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0)],
        36323 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ≤ 36633 / 100000 * J ∧
        -(36745 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ≤ -(36434 / 100000) * J) ∧
      (∀ u ∈ [uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0),
          refl4 (uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))],
        36210 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ≤ 36633 / 100000 * J ∧
        -(36856 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ≤ -(36433 / 100000) * J) ∧
      (-(21546 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ∧
        18 / (Real.sqrt 3 * J) * ⟪ψ 1, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ≤ -(21203 / 100000) * J ∧
        20881 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ∧
        18 / (Real.sqrt 3 * J) * ⟪ψ 3, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ≤ 21223 / 100000 * J ∧
        ⟪ψ 2, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ = 0) ∧
      (∀ u ∈ [cvec (rhoE 3 J) Dt (ψ 0) (ψ 0), cvec (rhoE 3 J) Dt (ψ 0) (bEnd 3 J),
          uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)],
        ∀ v ∈ [cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0), cvec (rhoE 3 J) Dbb (ψ 0) (bEnd 3 J),
          refl4 (uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))],
        ⟪ψ 1, u⟫_ℝ * ⟪ψ 1, v⟫_ℝ + ⟪ψ 2, u⟫_ℝ * ⟪ψ 2, v⟫_ℝ + ⟪ψ 3, u⟫_ℝ * ⟪ψ 3, v⟫_ℝ = ⟪u, v⟫_ℝ ∧
        9994 / 10000 * (J ^ 4 / 243) ≤ ⟪u, v⟫_ℝ) :=
  lemA3c3 boxD2hN3_holds boxD4hN3_holds hJ hJ1 hM

end G2S1W
