/-
G2S1.W3F0c (W3d;: F(0) for every top-bottom pair, generic in N. Each edge is compared with
the model of Lemma A.3 that its type and position select (end model at the end of a horizontal chain, deep model elsewhere,
uaE and its reflection for the vertical types), and F0_combine bounds F(0) below by f(0) of Lemma A.3 minus the errors.
-/
import G2S1.W3F0b

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

set_option maxHeartbeats 800000 in
theorem F0_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw N J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) (hr0 : refl4 (ψ 0) = ψ 0)
    (f0 : ℝ) (hf0 : ∀ u ∈ [cvec (rhoE N J) Dt (ψ 0) (ψ 0), cvec (rhoE N J) Dt (ψ 0) (bEnd N J),
        uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)],
      ∀ v ∈ [cvec (rhoE N J) Dbb (ψ 0) (ψ 0), cvec (rhoE N J) Dbb (ψ 0) (bEnd N J),
        refl4 (uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))], f0 ≤ ⟪u, v⟫_ℝ)
    (φ : Fin 4 → Lp ℝ 2 (mu3 N)) (hφ : ∀ j : Fin 4, φ j = dPhi (S0op N J) j)
    (hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (ε X t X1 U Q E0 E1 C KX CX CT μ' Λ R X1Qb X1Q Emax : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ x, x ∈ H4 N → (1 - ε) * ‖x‖ ^ 2 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2) (hX : ∀ j : Fin 4, j ≠ 0 → ‖Qw N (φ j)‖ ≤ X)
    (ht : ‖coordw N (G2S4a.phi1 N J) - σ • ψ 0‖ ≤ t) (ht1 : t ≤ 1 / 100) (hX1 : ‖Qw N (G2S4a.phi1 N J)‖ ≤ X1)
    (hU : ∀ ty i, ‖uTil N J ty i‖ ≤ U) (hQ : ∀ ty i, ‖Qw N (uTil N J ty i)‖ ≤ Q)
    (hE0 : ∀ i, ‖epsL N J EType.t i‖ ≤ E0) (hE1 : ∀ ty i, 1 ≤ pos ty i → ‖epsL N J ty i‖ ≤ E1)
    (hρ0 : 0 ≤ rhoE N J)
    (hhor : ∀ (τ : Fin 3) (i : ℕ), 0 < |⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| ∧
      |rate N 0 J - ⟪G2S4a.phi1 N J, RKhalf N J τ (chainVec N J i)⟫_ℝ /
        ⟪G2S4a.phi1 N J, Khalf N J (chainVec N J i)⟫_ℝ| ≤ J)
    (hB : ‖bEnd N J‖ ≤ 2) (hβ : 1 / 2 ≤ ⟪ψ 0, bEnd N J⟫_ℝ) (hR : ∀ τ : Fin 3, ‖rhoE N J • Drow τ (bEnd N J)‖ ≤ R)
    (hQb : |⟪Qw N (G2S4a.phi1 N J), Qw N (bvec N J)⟫_ℝ| / (momJ N 0 J ^ 3 * Real.sqrt (momJ N 0 J)) ≤ X1Qb)
    (hX1Qb : X1Qb ≤ 1 / 100) (hQu : ∀ ty, |⟪Qw N (G2S4a.phi1 N J), Qw N (uTil N J ty 0)⟫_ℝ| ≤ X1Q)
    (hver : ∀ i, ⟪G2S4a.phi1 N J, (Top N J ^ i) (bvec N J)⟫_ℝ ≠ 0 ∧
      |⟪G2S4a.phi1 N J, TX N J ((Top N J ^ i) (bvec N J))⟫_ℝ /
        ⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ| ≤ C ∧
      |⟪G2S4a.phi1 N J, TY N J ((Top N J ^ i) (bvec N J))⟫_ℝ /
        ⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ| ≤ C)
    (hKX : ∀ v, ‖MXw N J v‖ ≤ KX * ‖v‖) (hCX0 : 0 ≤ CX) (hCT0 : 0 ≤ CT)
    (hCX : ∀ p, p ∈ H4 N → ‖Qw N (TX N J p)‖ ≤ CX * ‖p‖) (hCT : ∀ p, p ∈ H4 N → ‖Qw N (Top N J p)‖ ≤ CT * ‖p‖)
    (hl : 1 ≤ lam N J 1) (hμ' : ∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k| ≤ μ')
    (hμ00 : hM.eigenvalues finrank_euclideanSpace_fin 0 ≠ 0)
    (hΛ : |(lam N J 1)⁻¹ - (hM.eigenvalues finrank_euclideanSpace_fin 0)⁻¹| ≤ Λ) (hKX0 : 0 ≤ KX)
    (hEd : (J + rhoE N J) * (t + E1) ≤ Emax) (hEe : 100 * (t + X1Qb) * R + 5 * X1Q ≤ Emax)
    (hEv : KX * (t + E0) + Λ * KX + CX * (X1 + E0) + C * (μ' * (t + E0)) + C * (CT * (X1 + E0)) ≤ Emax) :
    ∀ d : PairD, d.topBottom →
      f0 - (Emax * U + (U + Emax) * Emax + (X1 * Q + t * U) ^ 2 + (X1 * Q) ^ 2 + ε * U ^ 2 +
        2 * Real.sqrt 3 * X * U * Q + 3 * X ^ 2 * Q ^ 2) ≤ pl N J d 2 + pl N J d 4 + pl N J d 3 := by
  have hψ0 : ‖ψ 0‖ = 1 := hon.1 0
  have hon' : Orthonormal ℝ φ := by rw [funext hφ]; exact dPhi_orthonormal4 hN hJ hdec
  have hφH : ∀ j, φ j ∈ Hinv N := fun j => by rw [hφ j]; exact dPhi_mem hN hJ _
  have e0 : φ 0 = G2S4a.phi1 N J := (hφ 0).trans rfl
  have e1 : φ 1 = phi N J 2 := (hφ 1).trans rfl
  have e2 : φ 2 = phi N J 3 := (hφ 2).trans rfl
  have e3 : φ 3 = phi N J 4 := (hφ 3).trans rfl
  -- the vertical side
  have ver : ∀ (i : ℕ) (c : ℝ) (x : Lp ℝ 2 (mu3 N)),
      x = (⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ)⁻¹ •
        Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J ((Top N J ^ i) (bvec N J)))) → |c| ≤ C →
      ‖G2Num.Eigen.perpPart (ψ 0) (coordw N x) - σ • uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)‖ ≤
        Emax := by
    intro i c x hx hc
    refine (side_ver hN hJ i c x hx (hver i).1 hM ψ hon heig σ hσ KX CX CT C μ' hKX hCX0 hCT0 hCX hCT hc hl hμ'
      hμ00).trans (le_trans ?_ hEv)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hver i).2.1
    have hμ0 : 0 ≤ μ' := (abs_nonneg _).trans (hμ' 1 (by decide))
    have h1 := mul_le_mul_of_nonneg_left (add_le_add ht (hE0 i)) hKX0
    have h2 := mul_le_mul_of_nonneg_right hΛ hKX0
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hX1 (hE0 i)) hCX0
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ht (hE0 i)) hμ0) hC0
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hX1 (hE0 i)) hCT0) hC0
    linarith
  -- the horizontal sides: deep (position ≥ 1) and at the end (position 0)
  have hor : ∀ (ty : EType) (τ : Fin 3) (i : ℕ), L1 N J ty i = Khalf N J (chainVec N J i) →
      LE N J ty i = RKhalf N J τ (chainVec N J i) → 1 ≤ pos ty i →
      ‖G2Num.Eigen.perpPart (ψ 0) (coordw N (uTil N J ty i)) - σ • cvec (rhoE N J) (Drow τ) (ψ 0) (ψ 0)‖ ≤ Emax := by
    intro ty τ i hL1 hLE hp
    have hu : ⟪G2S4a.phi1 N J, L1 N J ty i⟫_ℝ ≠ 0 := by rw [hL1]; exact abs_pos.mp (hhor τ i).1
    refine (side_hor hN hJ ty τ i hL1 hLE hu (ψ 0) hψ0 σ J (hhor τ i).2 hρ0).trans (le_trans ?_ hEd)
    exact mul_le_mul (le_refl _) (add_le_add ht (hE1 ty i hp)) (by positivity) (by linarith)
  have hend : ∀ (ty : EType) (τ : Fin 3), L1 N J ty 0 = Khalf N J (chainVec N J 0) →
      LE N J ty 0 = RKhalf N J τ (chainVec N J 0) →
      ‖G2Num.Eigen.perpPart (ψ 0) (coordw N (uTil N J ty 0)) - σ • cvec (rhoE N J) (Drow τ) (ψ 0) (bEnd N J)‖ ≤
        Emax := by
    intro ty τ hL1 hLE
    have hu : ⟪G2S4a.phi1 N J, L1 N J ty 0⟫_ℝ ≠ 0 := by rw [hL1]; exact abs_pos.mp (hhor τ 0).1
    exact (side_end hN hJ ty τ hL1 hLE hu (ψ 0) hψ0 σ hσ t R X1Qb X1Q hB hβ (hR τ) ht ht1 hQb hX1Qb
      (hQu ty)).trans hEe
  -- the sides by type
  have sideT : ∀ (ty : EType) (i : ℕ), ty.isTop → ∃ m, m ∈ [cvec (rhoE N J) Dt (ψ 0) (ψ 0),
      cvec (rhoE N J) Dt (ψ 0) (bEnd N J), uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)] ∧
      ‖G2Num.Eigen.perpPart (ψ 0) (coordw N (uTil N J ty i)) - σ • m‖ ≤ Emax := by
    intro ty i hty
    cases ty with
    | t =>
      rcases i with _ | i
      · exact ⟨cvec (rhoE N J) Dt (ψ 0) (bEnd N J), by simp, hend EType.t 0 (L1_t hN hJ 0) rfl⟩
      · exact ⟨cvec (rhoE N J) Dt (ψ 0) (ψ 0), by simp,
          hor EType.t 0 (i + 1) (L1_t hN hJ _) rfl (by simp [pos, EType.isHor])⟩
    | a => exact ⟨uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0), by simp,
        ver i _ _ (uTil_a_eq i) (hver i).2.1⟩
    | h => exact False.elim hty
    | bb => exact False.elim hty
    | b => exact False.elim hty
  have sideB : ∀ (ty : EType) (i : ℕ), ty.isBot → ∃ m, m ∈ [cvec (rhoE N J) Dbb (ψ 0) (ψ 0),
      cvec (rhoE N J) Dbb (ψ 0) (bEnd N J), refl4 (uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))] ∧
      ‖G2Num.Eigen.perpPart (ψ 0) (coordw N (uTil N J ty i)) - σ • m‖ ≤ Emax := by
    intro ty i hty
    cases ty with
    | bb =>
      rcases i with _ | i
      · exact ⟨cvec (rhoE N J) Dbb (ψ 0) (bEnd N J), by simp, hend EType.bb 2 (L1_bb hN hJ 0) rfl⟩
      · exact ⟨cvec (rhoE N J) Dbb (ψ 0) (ψ 0), by simp,
          hor EType.bb 2 (i + 1) (L1_bb hN hJ _) rfl (by simp [pos, EType.isHor])⟩
    | b =>
      refine ⟨refl4 (uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)), by simp, ?_⟩
      have hx : flipL N (uTil N J EType.b i) = (⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ)⁻¹ •
          Khalf N J (mop (mu3 N) (vJ N J * (XC N - (⟪G2S4a.phi1 N J, TY N J ((Top N J ^ i) (bvec N J))⟫_ℝ /
            ⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ) • 1)) (Khalf N J ((Top N J ^ i) (bvec N J)))) := by
        rw [uTil_b_eq, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ, flipL_Tpow_b hN hJ]
      have e := side_flip hN (ψ 0) (uaE N J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)) hr0
        (flipL N (uTil N J EType.b i)) σ
      rw [flipL_flipL] at e
      exact e.trans_le (ver i _ _ hx (hver i).2.2)
    | t => exact False.elim hty
    | h => exact False.elim hty
    | a => exact False.elim hty
  -- the pairs
  intro d hd
  have hcomb := fun (u v : Lp ℝ 2 (mu3 N)) (hu : u ∈ Hinv N) (hv : v ∈ Hinv N)
      (hu1 : ⟪G2S4a.phi1 N J, u⟫_ℝ = 0) (hv1 : ⟪G2S4a.phi1 N J, v⟫_ℝ = 0) (mL mR : EuclideanSpace ℝ (Fin 4))
      (hEL : ‖G2Num.Eigen.perpPart (ψ 0) (coordw N u) - σ • mL‖ ≤ Emax)
      (hER : ‖G2Num.Eigen.perpPart (ψ 0) (coordw N v) - σ • mR‖ ≤ Emax) (hUu : ‖u‖ ≤ U) (hUv : ‖v‖ ≤ U)
      (hQu' : ‖Qw N u‖ ≤ Q) (hQv : ‖Qw N v‖ ≤ Q) =>
    F0_combine hN φ hon' hφH e0 ε hε0 hε X hX (ψ 0) hψ0 σ hσ u v hu hv hu1 hv1 mL mR Emax Emax U Q t X1 hEL hER
      hUu hUv hQu' hQv ht hX1
  simp only [pl, ahat]
  rcases hd with ⟨hL, hR'⟩ | ⟨hL, hR'⟩
  · obtain ⟨mL, hmL, hEL⟩ := sideT _ d.iL hL
    obtain ⟨mR, hmR, hER⟩ := sideB _ d.iR hR'
    have h := hcomb _ _ (uTil_mem hN hJ _ _) (uTil_mem hN hJ _ _) (uTil_orth _ _) (uTil_orth _ _) mL mR hEL hER
      (hU _ _) (hU _ _) (hQ _ _) (hQ _ _)
    rw [e1, e2, e3] at h
    linarith [hf0 mL hmL mR hmR]
  · obtain ⟨mL, hmL, hEL⟩ := sideB _ d.iL hL
    obtain ⟨mR, hmR, hER⟩ := sideT _ d.iR hR'
    have h := hcomb _ _ (uTil_mem hN hJ _ _) (uTil_mem hN hJ _ _) (uTil_orth _ _) (uTil_orth _ _) mR mL hER hEL
      (hU _ _) (hU _ _) (hQ _ _) (hQ _ _)
    rw [e1, e2, e3] at h
    have c2 := mul_comm ⟪phi N J 2, uTil N J d.tyL d.iL⟫_ℝ ⟪phi N J 2, uTil N J d.tyR d.iR⟫_ℝ
    have c3 := mul_comm ⟪phi N J 3, uTil N J d.tyL d.iL⟫_ℝ ⟪phi N J 3, uTil N J d.tyR d.iR⟫_ℝ
    have c4 := mul_comm ⟪phi N J 4, uTil N J d.tyL d.iL⟫_ℝ ⟪phi N J 4, uTil N J d.tyR d.iR⟫_ℝ
    linarith [hf0 mR hmR mL hmL]

end G2S1W
