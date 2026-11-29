/-
G2S1.W2cAlg (W2c of the Theorem 6.5 assembly;: the real-variable algebra behind the proof
of Lemma A.2 (tex l.2826-2834). For the symmetric 2×2 matrix [[P, Q], [Q, S]]: the eigenvalues (P+S)/2 ± R,
R = ((P-S)²/4 + Q²)^{1/2}, and, for Q > 0, the unit eigenvectors (cos θ, sin θ), (sin θ, -cos θ) with θ = π/4 + ε,
tan 2ε = (S - P)/(2Q) (the arctan step). For the symmetric 3×3 matrix E = [[d, a, b], [a, p, q], [b, q, s]]: the Schur lift of
an eigenvector v of S(z) = [[p, q], [q, s]] - (a, b)(a, b)ᵀ/(d - z) to an eigenvector (x_0, v) of E, and the top eigenvector
(1, x_1, x_2) by Cramer's rule at a fixed point of the scalar Schur map. The intermediate value theorem gives the fixed points.
-/
import G2S1.W2cData

noncomputable section
open Real

namespace G2S1W

/-! ### 2×2 -/

/-- the eigenvalues of [[P, Q], [Q, S]] -/
def lamP (P Q S : ℝ) : ℝ := (P + S) / 2 + Real.sqrt (((P - S) / 2) ^ 2 + Q ^ 2)
def lamM (P Q S : ℝ) : ℝ := (P + S) / 2 - Real.sqrt (((P - S) / 2) ^ 2 + Q ^ 2)
/-- the angle offset: θ = π/4 + ε with tan 2ε = (S - P)/(2Q) -/
def epsA (P Q S : ℝ) : ℝ := Real.arctan ((S - P) / (2 * Q)) / 2

theorem sqrt_R_ge_abs (P Q S : ℝ) : |Q| ≤ Real.sqrt (((P - S) / 2) ^ 2 + Q ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((P - S) / 2)])

theorem sqrt_R_le (P Q S : ℝ) : Real.sqrt (((P - S) / 2) ^ 2 + Q ^ 2) ≤ |(P - S) / 2| + |Q| := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg ((P - S) / 2), abs_nonneg Q, sq_abs ((P - S) / 2), sq_abs Q,
    mul_nonneg (abs_nonneg ((P - S) / 2)) (abs_nonneg Q)]

theorem lamP_ge (P Q S : ℝ) : (P + S) / 2 + |Q| ≤ lamP P Q S := by
  unfold lamP; linarith [sqrt_R_ge_abs P Q S]

theorem lamP_le (P Q S : ℝ) : lamP P Q S ≤ max P S + |Q| := by
  unfold lamP
  have h := sqrt_R_le P Q S
  have hm : (P + S) / 2 + |(P - S) / 2| = max P S := by
    rcases le_total P S with h1 | h1
    · rw [abs_of_nonpos (by linarith), max_eq_right h1]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h1]; ring
  linarith

theorem lamM_le (P Q S : ℝ) : lamM P Q S ≤ (P + S) / 2 - |Q| := by
  unfold lamM; linarith [sqrt_R_ge_abs P Q S]

theorem lamM_ge (P Q S : ℝ) : min P S - |Q| ≤ lamM P Q S := by
  unfold lamM
  have h := sqrt_R_le P Q S
  have hm : (P + S) / 2 - |(P - S) / 2| = min P S := by
    rcases le_total P S with h1 | h1
    · rw [abs_of_nonpos (by linarith), min_eq_left h1]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h1]; ring
  linarith

/-- the eigenvectors for Q > 0: (cos θ, sin θ) for λ_+ and (sin θ, -cos θ) for λ_-, θ = π/4 + ε -/
theorem eig2 (P Q S : ℝ) (hQ : 0 < Q) :
    P * Real.cos (π / 4 + epsA P Q S) + Q * Real.sin (π / 4 + epsA P Q S) = lamP P Q S * Real.cos (π / 4 + epsA P Q S) ∧
    Q * Real.cos (π / 4 + epsA P Q S) + S * Real.sin (π / 4 + epsA P Q S) = lamP P Q S * Real.sin (π / 4 + epsA P Q S) ∧
    P * Real.sin (π / 4 + epsA P Q S) - Q * Real.cos (π / 4 + epsA P Q S) = lamM P Q S * Real.sin (π / 4 + epsA P Q S) ∧
    Q * Real.sin (π / 4 + epsA P Q S) - S * Real.cos (π / 4 + epsA P Q S)
      = lamM P Q S * (-Real.cos (π / 4 + epsA P Q S)) := by
  set u := (S - P) / (2 * Q) with hu
  set θ := π / 4 + epsA P Q S with hθ
  set c := Real.cos θ
  set s := Real.sin θ
  have h2θ : 2 * θ = Real.arctan u + π / 2 := by rw [hθ, epsA]; ring
  have hcos2 : c ^ 2 - s ^ 2 = -(u / Real.sqrt (1 + u ^ 2)) := by
    have h := Real.cos_two_mul θ
    rw [h2θ, Real.cos_add_pi_div_two, Real.sin_arctan] at h
    have h1 := Real.sin_sq_add_cos_sq θ
    nlinarith [h, h1]
  have hsin2 : 2 * s * c = 1 / Real.sqrt (1 + u ^ 2) := by
    have h := Real.sin_two_mul θ
    rw [h2θ, Real.sin_add_pi_div_two, Real.cos_arctan] at h
    linarith
  have hone : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  set r := Real.sqrt (1 + u ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrr : r ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hRr : Real.sqrt (((P - S) / 2) ^ 2 + Q ^ 2) = Q * r := by
    have e : ((P - S) / 2) ^ 2 + Q ^ 2 = (Q * r) ^ 2 := by
      rw [mul_pow, hrr, hu]; field_simp; ring
    rw [e, Real.sqrt_sq (by positivity)]
  have hoff : (P - S) * c * s - Q * (c ^ 2 - s ^ 2) = 0 := by
    rw [hcos2]
    have : (P - S) * c * s = (P - S) / 2 * (1 / r) := by rw [← hsin2]; ring
    rw [this, hu]; field_simp; ring
  have hQu : Q * u = (S - P) / 2 := by rw [hu]; field_simp
  have hlam : P * c ^ 2 + 2 * Q * s * c + S * s ^ 2 = lamP P Q S := by
    unfold lamP
    rw [hRr]
    have e1 : P * c ^ 2 + 2 * Q * s * c + S * s ^ 2 = (P + S) / 2 * (s ^ 2 + c ^ 2) + (P - S) / 2 * (c ^ 2 - s ^ 2)
        + Q * (2 * s * c) := by ring
    rw [e1, hone, hcos2, hsin2]
    have h0 : (P - S) / 2 * (-(u / r)) + Q * (1 / r) - Q * r = 0 := by
      rw [show (P - S) / 2 * (-(u / r)) + Q * (1 / r) - Q * r
          = (u * ((S - P) / 2 - Q * u) + Q * (1 + u ^ 2 - r ^ 2)) / r by field_simp; ring, hQu, hrr]
      ring
    linarith
  have hlamM : lamM P Q S = P + S - lamP P Q S := by unfold lamM lamP; ring
  rw [hlamM, ← hlam]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s * hoff - (P * c + Q * s) * hone
  · linear_combination (-c) * hoff - (Q * c + S * s) * hone
  · linear_combination c * hoff + (Q * c + S * s) * hone
  · linear_combination s * hoff - (P * c + Q * s) * hone

/-- the arctan step: u/(2(1 + u²)^{1/2}) ≤ ε ≤ u/2 for u = (S - P)/(2Q) ≥ 0 -/
theorem epsA_bounds (P Q S : ℝ) (hu : 0 ≤ (S - P) / (2 * Q)) :
    (S - P) / (2 * Q) / (2 * Real.sqrt (1 + ((S - P) / (2 * Q)) ^ 2)) ≤ epsA P Q S ∧ epsA P Q S ≤ (S - P) / (2 * Q) / 2 := by
  set u := (S - P) / (2 * Q)
  unfold epsA
  constructor
  · have h1 : Real.sin (Real.arctan u) ≤ Real.arctan u := Real.sin_le (Real.arctan_nonneg.mpr hu)
    rw [Real.sin_arctan] at h1
    have : u / (2 * Real.sqrt (1 + u ^ 2)) = u / Real.sqrt (1 + u ^ 2) / 2 := by ring
    rw [this]; linarith
  · linarith [Real.arctan_le_self hu]

/-! ### 3×3 -/

/-- the Schur lift: an eigenvector v of S(z) with eigenvalue z gives the eigenvector (x_0, v) of E, x_0 = (a v_1 + b v_2)/(z - d) -/
theorem schur_lift (d a b p q s z v1 v2 : ℝ) (hz : z ≠ d)
    (h1 : (p - a ^ 2 / (d - z)) * v1 + (q - a * b / (d - z)) * v2 = z * v1)
    (h2 : (q - a * b / (d - z)) * v1 + (s - b ^ 2 / (d - z)) * v2 = z * v2) :
    d * ((a * v1 + b * v2) / (z - d)) + a * v1 + b * v2 = z * ((a * v1 + b * v2) / (z - d)) ∧
    a * ((a * v1 + b * v2) / (z - d)) + p * v1 + q * v2 = z * v1 ∧
    b * ((a * v1 + b * v2) / (z - d)) + q * v1 + s * v2 = z * v2 := by
  have hdz : d - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hzd : z - d ≠ 0 := sub_ne_zero.mpr hz
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · have e : a * ((a * v1 + b * v2) / (z - d)) = -(a ^ 2 / (d - z)) * v1 - a * b / (d - z) * v2 := by
      field_simp; ring
    rw [e]; linarith
  · have e : b * ((a * v1 + b * v2) / (z - d)) = -(a * b / (d - z)) * v1 - b ^ 2 / (d - z) * v2 := by
      field_simp; ring
    rw [e]; linarith

/-- the top eigenvector by Cramer's rule: if t is a fixed point of the scalar Schur map, (1, x_1, x_2) is an eigenvector -/
theorem cramer_top (d a b p q s t : ℝ) (hdet : (t - p) * (t - s) - q ^ 2 ≠ 0)
    (hfix : d + (a ^ 2 * (t - s) + 2 * a * b * q + b ^ 2 * (t - p)) / ((t - p) * (t - s) - q ^ 2) = t) :
    d * 1 + a * ((a * (t - s) + b * q) / ((t - p) * (t - s) - q ^ 2)) + b * ((b * (t - p) + a * q) / ((t - p) * (t - s) - q ^ 2))
      = t * 1 ∧
    a * 1 + p * ((a * (t - s) + b * q) / ((t - p) * (t - s) - q ^ 2)) + q * ((b * (t - p) + a * q) / ((t - p) * (t - s) - q ^ 2))
      = t * ((a * (t - s) + b * q) / ((t - p) * (t - s) - q ^ 2)) ∧
    b * 1 + q * ((a * (t - s) + b * q) / ((t - p) * (t - s) - q ^ 2)) + s * ((b * (t - p) + a * q) / ((t - p) * (t - s) - q ^ 2))
      = t * ((b * (t - p) + a * q) / ((t - p) * (t - s) - q ^ 2)) := by
  set D := (t - p) * (t - s) - q ^ 2 with hD
  refine ⟨?_, ?_, ?_⟩
  · have e : d * 1 + a * ((a * (t - s) + b * q) / D) + b * ((b * (t - p) + a * q) / D)
        = d + (a ^ 2 * (t - s) + 2 * a * b * q + b ^ 2 * (t - p)) / D := by
      field_simp; ring
    rw [e, hfix, mul_one]
  · rw [show a * 1 + p * ((a * (t - s) + b * q) / D) + q * ((b * (t - p) + a * q) / D)
        = (a * D + p * (a * (t - s) + b * q) + q * (b * (t - p) + a * q)) / D by field_simp,
      show t * ((a * (t - s) + b * q) / D) = t * (a * (t - s) + b * q) / D by ring]
    congr 1
    rw [hD]; ring
  · rw [show b * 1 + q * ((a * (t - s) + b * q) / D) + s * ((b * (t - p) + a * q) / D)
        = (b * D + q * (a * (t - s) + b * q) + s * (b * (t - p) + a * q)) / D by field_simp,
      show t * ((b * (t - p) + a * q) / D) = t * (b * (t - p) + a * q) / D by ring]
    congr 1
    rw [hD]; ring

/-- a continuous self-map of [z1, z2] has a fixed point -/
theorem fixed_point_Icc {f : ℝ → ℝ} {z1 z2 : ℝ} (h12 : z1 ≤ z2) (hf : ContinuousOn f (Set.Icc z1 z2))
    (hmap : ∀ z ∈ Set.Icc z1 z2, f z ∈ Set.Icc z1 z2) : ∃ z ∈ Set.Icc z1 z2, f z = z := by
  have hg : ContinuousOn (fun z => f z - z) (Set.Icc z1 z2) := hf.sub continuousOn_id
  have ha := hmap z1 ⟨le_rfl, h12⟩
  have hb := hmap z2 ⟨h12, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (f z2 - z2) (f z1 - z1) := ⟨by linarith [hb.2], by linarith [ha.1]⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' h12 hg h0
  exact ⟨z, hz, by simp only at hz0; linarith⟩

end G2S1W
