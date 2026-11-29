/-
G2S1.W2cA3Def (W2c part 2;: the objects of Lemma A.3 (tex l.2838-2859) in the four-state
model: ρ = r_1 - r_0, the edge diagonals, the top-bottom reflection, the centred vectors of horizontal bonds (deep and at an end),
the block T_{X,4} and the vertical vector ũ^(a); with the glue ρ = m_2/k_1 - k_1/k_0, the paper's deep forms, the reflection, and
ũ ⊥ ψ_1.
-/
import G2S1.W2cA2

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### The objects -/

/-- ρ = r_1 - r_0, r_ℓ(J) = ∂_J log k_ℓ(J) with k_ℓ = kConc N ℓ (l.250, l.2779; S2's form of r_ℓ) -/
def rhoE (N : ℕ) (J : ℝ) : ℝ := deriv (kConc N 1) J / kConc N 1 J - deriv (kConc N 0) J / kConc N 0 J
/-- the states e_110, e_101, e_011 touched by a horizontal bond of the top row (t), the bottom row (bb), the middle row (h) -/
def Dt (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := v4 0 (v 1) (v 2) 0
def Dbb (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := v4 0 0 (v 2) (v 3)
def Dh (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := v4 0 (v 1) 0 (v 3)
/-- the top-bottom reflection e_110 ↔ e_011 -/
def refl4 (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := v4 (v 0) (v 3) (v 2) (v 1)
/-- the centred vector of a horizontal bond in the four-state model: ũ = (L^E - c_e L^1)/u^1_1 with L^1 = v, R_τ = r_0 + ρ D on H_4,
c_e = ⟨ψ_1, L^E⟩/⟨ψ_1, L^1⟩, u^1_1 = ⟨ψ_1, L^1⟩ (l.1782-1796) -/
def cvec (ρ : ℝ) (D : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (ψ1 v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  (ρ / ⟪ψ1, v⟫_ℝ) • (D v - (⟪ψ1, D v⟫_ℝ / ⟪ψ1, v⟫_ℝ) • v)
/-- the four-state part of b near an end is k_0^{7/2}(1, β_b, γ_b, β_b), β_b = √N k_1²/k_0², γ_b = √N k_1³/k_0³ (l.2845); cvec is
homogeneous of degree 0 in v, so the factor k_0^{7/2} is left out -/
def bEnd (N : ℕ) (J : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  v4 1 (Real.sqrt N * momJ N 1 J ^ 2 / momJ N 0 J ^ 2) (Real.sqrt N * momJ N 1 J ^ 3 / momJ N 0 J ^ 3)
    (Real.sqrt N * momJ N 1 J ^ 2 / momJ N 0 J ^ 2)
/-- T_{X,4}: the matrix of T_X on H_4 in the basis e_i, as Mw for T (its entries are D^{1/2} (XV)_4 D^{1/2}, l.2742-2751, by
W1's TX4_entry) -/
def MXw (N : ℕ) (J : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanLin (Matrix.of fun i j => ⟪eL N i, TX N J (eL N j)⟫_ℝ)
/-- ũ^(a) = (T_{X,4} - c_a T_4)ψ_1/μ_1, c_a = ⟨ψ_1, T_{X,4}ψ_1⟩/μ_1 (l.2844) -/
def uaE (N : ℕ) (J μ1 : ℝ) (ψ1 : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (1 / μ1) • (MXw N J ψ1 - (⟪ψ1, MXw N J ψ1⟫_ℝ / μ1) • Mw N J ψ1)

/-! ### Coordinates -/

theorem v4_sub (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) :
    v4 x0 x1 x2 x3 - v4 y0 y1 y2 y3 = v4 (x0 - y0) (x1 - y1) (x2 - y2) (x3 - y3) := by
  ext i; fin_cases i <;> rfl
theorem refl4_v4 (a b c d : ℝ) : refl4 (v4 a b c d) = v4 a d c b := rfl
theorem Dt_v4 (a b c d : ℝ) : Dt (v4 a b c d) = v4 0 b c 0 := rfl
theorem Dbb_v4 (a b c d : ℝ) : Dbb (v4 a b c d) = v4 0 0 c d := rfl
theorem Dh_v4 (a b c d : ℝ) : Dh (v4 a b c d) = v4 0 b 0 d := rfl
theorem refl4_refl4 (v : EuclideanSpace ℝ (Fin 4)) : refl4 (refl4 v) = v := (v4_eta v).symm

theorem inner_refl4 (x y : EuclideanSpace ℝ (Fin 4)) : ⟪refl4 x, y⟫_ℝ = ⟪x, refl4 y⟫_ℝ := by
  rw [v4_eta x, v4_eta y, refl4_v4, refl4_v4, inner_v4, inner_v4]; ring

theorem refl4_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : refl4 (c • v) = c • refl4 v := by
  rw [v4_eta v, v4_smul, refl4_v4, refl4_v4, v4_smul]

theorem refl4_sub (u v : EuclideanSpace ℝ (Fin 4)) : refl4 (u - v) = refl4 u - refl4 v := by
  rw [v4_eta u, v4_eta v, v4_sub, refl4_v4, refl4_v4, refl4_v4, v4_sub]

theorem bEnd_refl (N : ℕ) (J : ℝ) : refl4 (bEnd N J) = bEnd N J := rfl

/-! ### The glue -/

/-- ρ = m_2/k_1 - k_1/k_0 (k_0' = k_1, k_1' = m_2; S2's kConc_logDeriv_eq and kConc_three_term) -/
theorem rhoE_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : rhoE N J = momJ N 2 J / momJ N 1 J - momJ N 1 J / momJ N 0 J := by
  have h1 := kConc_logDeriv_eq N hN 1 hJ
  have h0 := kConc_logDeriv_eq N hN 0 hJ
  have h3 := kConc_three_term N hN 0 J
  have hk1 := kConc_pos hN 1 hJ
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < N := by linarith
  have hB : ((N : ℝ) - 1) * kConc N 2 J = (N : ℝ) * momJ N 2 J - kConc N 0 J := by
    have hN1' : (N : ℝ) - 1 ≠ 0 := by linarith
    rw [← BJ_eq_kConc hN, BJ, momJ_zero_eq hN]; field_simp
  simp only [Nat.cast_one, Nat.cast_zero, zero_div, zero_add, mul_zero, Nat.reduceAdd] at h1 h0 h3
  rw [rhoE, h1, h0, momJ_zero_eq hN, momJ_one_eq hN]
  have hkey : (N : ℝ) * (kConc N 1 J + J * kConc N 2 J - J * momJ N 2 J) = 0 := by
    linear_combination J * hB - h3
  have hkey' : kConc N 1 J + J * kConc N 2 J = J * momJ N 2 J := by
    have := (mul_eq_zero.mp hkey).resolve_left (by positivity)
    linarith
  have hJ0 : J ≠ 0 := hJ.ne'
  have hk1' : kConc N 1 J ≠ 0 := hk1.ne'
  have hsum : 1 / J + kConc N 2 J / kConc N 1 J = momJ N 2 J / kConc N 1 J := by
    rw [div_add_div _ _ hJ0 hk1', div_eq_div_iff (mul_ne_zero hJ0 hk1') hk1']
    linear_combination kConc N 1 J * hkey'
  rw [hsum]

/-- the deep centred vector of a top bond, for ψ_1 = n (1, β, γ, β) with n² (1 + 2β² + γ²) = 1 -/
theorem cvec_Dt_smul (ρ n β γ : ℝ) (hs : n ^ 2 * (1 + 2 * β ^ 2 + γ ^ 2) = 1) :
    cvec ρ Dt (n • v4 1 β γ β) (n • v4 1 β γ β) = (ρ * n) • v4 (-(n ^ 2 * (β ^ 2 + γ ^ 2)))
      (β * (1 - n ^ 2 * (β ^ 2 + γ ^ 2))) (γ * (1 - n ^ 2 * (β ^ 2 + γ ^ 2))) (-(n ^ 2 * (β ^ 2 + γ ^ 2)) * β) := by
  have hpp : n * 1 * (n * 1) + n * β * (n * β) + n * γ * (n * γ) + n * β * (n * β) = 1 := by linear_combination hs
  rw [cvec, v4_smul, Dt_v4, inner_v4, inner_v4, hpp, v4_smul, v4_sub, v4_smul, v4_smul]
  congr 1 <;> ring

/-- the deep centred vector of a middle bond -/
theorem cvec_Dh_smul (ρ n β γ : ℝ) (hs : n ^ 2 * (1 + 2 * β ^ 2 + γ ^ 2) = 1) :
    cvec ρ Dh (n • v4 1 β γ β) (n • v4 1 β γ β) = (ρ * n) • v4 (-(2 * n ^ 2 * β ^ 2))
      (β * (1 - 2 * n ^ 2 * β ^ 2)) (-(2 * n ^ 2 * β ^ 2) * γ) (β * (1 - 2 * n ^ 2 * β ^ 2)) := by
  have hpp : n * 1 * (n * 1) + n * β * (n * β) + n * γ * (n * γ) + n * β * (n * β) = 1 := by linear_combination hs
  rw [cvec, v4_smul, Dh_v4, inner_v4, inner_v4, hpp, v4_smul, v4_sub, v4_smul, v4_smul]
  congr 1 <;> ring

theorem rpow_neg_half_sq {s : ℝ} (hs : 0 < s) : (s ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / s := by
  rw [rpow_neg_half hs, div_pow, one_pow, Real.sq_sqrt hs.le]

/-- the deep horizontal vectors are the paper's (l.2838-2842) -/
theorem cvec_deep (ρ β γ : ℝ) :
    cvec ρ Dt ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
      = (ρ * (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) • v4 (-((β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2)))
          (β * (1 - (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2))) (γ * (1 - (β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2)))
          (-((β ^ 2 + γ ^ 2) / (1 + 2 * β ^ 2 + γ ^ 2)) * β) ∧
    cvec ρ Dh ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β) ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
      = (ρ * (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) • v4 (-(2 * β ^ 2 / (1 + 2 * β ^ 2 + γ ^ 2)))
          (β * (1 - 2 * β ^ 2 / (1 + 2 * β ^ 2 + γ ^ 2))) (-(2 * β ^ 2 / (1 + 2 * β ^ 2 + γ ^ 2)) * γ)
          (β * (1 - 2 * β ^ 2 / (1 + 2 * β ^ 2 + γ ^ 2))) := by
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have h2 := rpow_neg_half_sq hs
  have hn : ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (1 + 2 * β ^ 2 + γ ^ 2) = 1 := by
    rw [h2]; field_simp
  refine ⟨?_, ?_⟩
  · rw [cvec_Dt_smul ρ _ β γ hn, h2]
    congr 2 <;> ring
  · rw [cvec_Dh_smul ρ _ β γ hn, h2]
    congr 2 <;> ring

/-- bb is the reflection of t, at an end and in the interior -/
theorem cvec_refl (ρ : ℝ) (ψ1 v : EuclideanSpace ℝ (Fin 4)) (hψ : refl4 ψ1 = ψ1) (hv : refl4 v = v) :
    cvec ρ Dbb ψ1 v = refl4 (cvec ρ Dt ψ1 v) := by
  have hD : Dbb v = refl4 (Dt v) := by
    have h3 : v 3 = v 1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) hv
    rw [v4_eta v, Dbb_v4, Dt_v4, refl4_v4]
    rw [h3]
  have hi : ⟪ψ1, Dbb v⟫_ℝ = ⟪ψ1, Dt v⟫_ℝ := by rw [hD, ← inner_refl4, hψ]
  rw [cvec, cvec, hi, hD, refl4_smul, refl4_sub, refl4_smul, hv]

/-- centred vectors are orthogonal to ψ_1 -/
theorem inner_cvec (ρ : ℝ) (D : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (ψ1 v : EuclideanSpace ℝ (Fin 4))
    (h : ⟪ψ1, v⟫_ℝ ≠ 0) : ⟪ψ1, cvec ρ D ψ1 v⟫_ℝ = 0 := by
  rw [cvec, real_inner_smul_right, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h, sub_self, mul_zero]

theorem inner_uaE {J μ1 : ℝ} {ψ1 : EuclideanSpace ℝ (Fin 4)} (hμ : μ1 ≠ 0) (h1 : ‖ψ1‖ = 1)
    (he : Mw N J ψ1 = μ1 • ψ1) : ⟪ψ1, uaE N J μ1 ψ1⟫_ℝ = 0 := by
  rw [uaE, he, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h1]
  field_simp
  ring

theorem inner_refl4_of_even {x : EuclideanSpace ℝ (Fin 4)} (hx : refl4 x = x) (u : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, refl4 u⟫_ℝ = ⟪x, u⟫_ℝ := by
  rw [← inner_refl4, hx]

end G2S1W
