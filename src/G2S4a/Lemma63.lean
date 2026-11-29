/-
G2S4a.Lemma63: the Hilbert-space algebra of Lemma 6.3 (display (6)) of the paper, coordinate-free.
For a self-adjoint A (= T^m), a unit vector φ with A φ = μ φ (μ = λ_1^m), and L¹, Lᴱ, R¹, Rᴱ with u = ⟨φ, L¹⟩ ≠ 0,
v = ⟨φ, R¹⟩ ≠ 0, put ũ = (Lᴱ - c_e L¹)/u, ε_L = (L¹ - u φ)/u (and ṽ, ε_R on the right). Then
  det := ⟨Lᴱ, A Rᴱ⟩⟨L¹, A R¹⟩ - ⟨Lᴱ, A R¹⟩⟨L¹, A Rᴱ⟩ = u² v² (μ ⟨ũ, A ṽ⟩ + D(ũ, ε_L; ṽ, ε_R)),
  ⟨L¹, A R¹⟩ = u v (μ + ⟨ε_L, A ε_R⟩),
with D(a, b; c, d) = ⟨a, A c⟩⟨b, A d⟩ - ⟨a, A d⟩⟨b, A c⟩ (the paper's R_CE before normalization), and
  |⟨a, x⟩⟨b, y⟩ - ⟨a, y⟩⟨b, x⟩| ≤ ‖a‖ ‖b‖ ‖x‖ ‖y‖ (two-vector Cauchy-Schwarz).
-/
import G2S4a.Spec

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The two-vector Cauchy-Schwarz inequality -/

theorem norm_cross_le (u e c : E) : ‖⟪e, c⟫_ℝ • u - ⟪u, c⟫_ℝ • e‖ ≤ ‖u‖ * ‖e‖ * ‖c‖ := by
  by_cases hc : c = 0
  · subst hc
    simp only [inner_zero_right, zero_smul, sub_self, norm_zero, mul_zero, le_refl]
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set ch := ‖c‖⁻¹ • c
  have hch : ‖ch‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
  have hchch : ⟪ch, ch⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hch]; norm_num
  set α := ⟪u, ch⟫_ℝ
  set β := ⟪e, ch⟫_ℝ
  have hcc : c = ‖c‖ • ch := by
    simp only [ch, smul_smul, mul_inv_cancel₀ hcn.ne', one_smul]
  have hec : ⟪e, c⟫_ℝ = ‖c‖ * β := by
    rw [show ⟪e, c⟫_ℝ = ⟪e, ‖c‖ • ch⟫_ℝ by rw [← hcc], inner_smul_right]
  have huc : ⟪u, c⟫_ℝ = ‖c‖ * α := by
    rw [show ⟪u, c⟫_ℝ = ⟪u, ‖c‖ • ch⟫_ℝ by rw [← hcc], inner_smul_right]
  have hx : ⟪e, c⟫_ℝ • u - ⟪u, c⟫_ℝ • e = ‖c‖ • (β • (u - α • ch) - α • (e - β • ch)) := by
    rw [hec, huc]
    module
  set u' := u - α • ch
  set e' := e - β • ch
  have hu' : ⟪u', ch⟫_ℝ = 0 := by simp only [u', inner_sub_left, inner_smul_left, conj_trivial, hchch]; ring
  have he' : ⟪e', ch⟫_ℝ = 0 := by simp only [e', inner_sub_left, inner_smul_left, conj_trivial, hchch]; ring
  have hnu : ‖u‖ ^ 2 = α ^ 2 + ‖u'‖ ^ 2 := by
    have : u = α • ch + u' := by simp [u']
    rw [this, norm_add_sq_real, norm_smul, hch, inner_smul_left, conj_trivial, real_inner_comm, hu',
      Real.norm_eq_abs]
    simp only [mul_one, mul_zero, add_zero, sq_abs]
  have hne : ‖e‖ ^ 2 = β ^ 2 + ‖e'‖ ^ 2 := by
    have : e = β • ch + e' := by simp [e']
    rw [this, norm_add_sq_real, norm_smul, hch, inner_smul_left, conj_trivial, real_inner_comm, he',
      Real.norm_eq_abs]
    simp only [mul_one, mul_zero, add_zero, sq_abs]
  rw [hx, norm_smul, Real.norm_of_nonneg hcn.le]
  have h1 : ‖β • u' - α • e'‖ ≤ |β| * ‖u'‖ + |α| * ‖e'‖ := by
    calc ‖β • u' - α • e'‖ ≤ ‖β • u'‖ + ‖α • e'‖ := norm_sub_le _ _
      _ = |β| * ‖u'‖ + |α| * ‖e'‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |β| * ‖u'‖ + |α| * ‖e'‖ ≤ ‖u‖ * ‖e‖ := by
    have hsq : (|β| * ‖u'‖ + |α| * ‖e'‖) ^ 2 ≤ (‖u‖ * ‖e‖) ^ 2 := by
      rw [mul_pow, hnu, hne]
      have hb := sq_abs β
      have ha := sq_abs α
      nlinarith [sq_nonneg (|β| * |α| - ‖u'‖ * ‖e'‖), sq_nonneg (|α| * ‖u'‖), abs_nonneg α, abs_nonneg β,
        norm_nonneg u', norm_nonneg e']
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  calc ‖c‖ * ‖β • u' - α • e'‖ ≤ ‖c‖ * (‖u‖ * ‖e‖) := mul_le_mul_of_nonneg_left (h1.trans h2) hcn.le
    _ = ‖u‖ * ‖e‖ * ‖c‖ := by ring

/-- |⟨a, x⟩⟨b, y⟩ - ⟨a, y⟩⟨b, x⟩| ≤ ‖a‖ ‖b‖ ‖x‖ ‖y‖ -/
theorem abs_det_le (a b x y : E) :
    |⟪a, x⟫_ℝ * ⟪b, y⟫_ℝ - ⟪a, y⟫_ℝ * ⟪b, x⟫_ℝ| ≤ ‖a‖ * ‖b‖ * ‖x‖ * ‖y‖ := by
  have h : ⟪a, x⟫_ℝ * ⟪b, y⟫_ℝ - ⟪a, y⟫_ℝ * ⟪b, x⟫_ℝ = ⟪⟪b, y⟫_ℝ • a - ⟪a, y⟫_ℝ • b, x⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    ring
  rw [h]
  calc |⟪⟪b, y⟫_ℝ • a - ⟪a, y⟫_ℝ • b, x⟫_ℝ| ≤ ‖⟪b, y⟫_ℝ • a - ⟪a, y⟫_ℝ • b‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖a‖ * ‖b‖ * ‖y‖) * ‖x‖ := mul_le_mul_of_nonneg_right (norm_cross_le a b y) (norm_nonneg x)
    _ = ‖a‖ * ‖b‖ * ‖x‖ * ‖y‖ := by ring

/-! ### The Cauchy-Binet expansion of the 2 × 2 determinant -/

/-- ũ = (Lᴱ - c_e L¹)/u with u = ⟨φ, L¹⟩, c_e = ⟨φ, Lᴱ⟩/u -/
def uT (φ L1 LE : E) : E := (⟪φ, L1⟫_ℝ)⁻¹ • (LE - (⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) • L1)
/-- ε = (L¹ - u φ)/u -/
def eT (φ L1 : E) : E := (⟪φ, L1⟫_ℝ)⁻¹ • (L1 - ⟪φ, L1⟫_ℝ • φ)
/-- D(a, b; c, d) = ⟨a, A c⟩⟨b, A d⟩ - ⟨a, A d⟩⟨b, A c⟩ -/
def detD (A : E →L[ℝ] E) (a b c d : E) : ℝ := ⟪a, A c⟫_ℝ * ⟪b, A d⟫_ℝ - ⟪a, A d⟫_ℝ * ⟪b, A c⟫_ℝ

theorem inner_uT (φ L1 LE : E) (hφ : ⟪φ, φ⟫_ℝ = 1) (hu : ⟪φ, L1⟫_ℝ ≠ 0) : ⟪φ, uT φ L1 LE⟫_ℝ = 0 := by
  unfold uT
  rw [inner_smul_right, inner_sub_right, inner_smul_right]
  field_simp
  ring

theorem inner_eT (φ L1 : E) (hφ : ⟪φ, φ⟫_ℝ = 1) (hu : ⟪φ, L1⟫_ℝ ≠ 0) : ⟪φ, eT φ L1⟫_ℝ = 0 := by
  unfold eT
  rw [inner_smul_right, inner_sub_right, inner_smul_right, hφ]
  ring

theorem L1_decomp (φ L1 : E) (hu : ⟪φ, L1⟫_ℝ ≠ 0) : L1 = ⟪φ, L1⟫_ℝ • φ + ⟪φ, L1⟫_ℝ • eT φ L1 := by
  unfold eT
  rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
  abel

theorem LE_decomp (φ L1 LE : E) (hu : ⟪φ, L1⟫_ℝ ≠ 0) :
    LE = (⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) • L1 + ⟪φ, L1⟫_ℝ • uT φ L1 LE := by
  unfold uT
  rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
  abel

/-- **Lemma 6.3, Cauchy-Binet part (abstract form)**: with L¹ = u(φ + q), Lᴱ = c L¹ + u p, R¹ = v(φ + s),
Rᴱ = d R¹ + v r and p, q, r, s ⊥ φ -/
theorem det_expand_abs (A : E →L[ℝ] E) (hA : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (φ : E) (hφ : ⟪φ, φ⟫_ℝ = 1)
    (μ : ℝ) (hAφ : A φ = μ • φ) (p q r s : E) (hp : ⟪φ, p⟫_ℝ = 0) (hq : ⟪φ, q⟫_ℝ = 0) (hr : ⟪φ, r⟫_ℝ = 0)
    (hs : ⟪φ, s⟫_ℝ = 0) (u v c d : ℝ) :
    detD A ((c * u) • φ + (c * u) • q + u • p) (u • φ + u • q) ((d * v) • φ + (d * v) • s + v • r) (v • φ + v • s) =
      u ^ 2 * v ^ 2 * (μ * ⟪p, A r⟫_ℝ + detD A p q r s) ∧
    ⟪u • φ + u • q, A (v • φ + v • s)⟫_ℝ = u * v * (μ + ⟪q, A s⟫_ℝ) := by
  have hAz : ∀ x : E, ⟪φ, x⟫_ℝ = 0 → ⟪x, A φ⟫_ℝ = 0 := by
    intro x hx
    rw [hAφ, inner_smul_right, real_inner_comm, hx, mul_zero]
  have hzA : ∀ x : E, ⟪φ, x⟫_ℝ = 0 → ⟪φ, A x⟫_ℝ = 0 := by
    intro x hx
    rw [← hA, hAφ, inner_smul_left, conj_trivial, hx, mul_zero]
  have hφAφ : ⟪φ, A φ⟫_ℝ = μ := by rw [hAφ, inner_smul_right, hφ, mul_one]
  have a1 := hAz p hp
  have a2 := hAz q hq
  have a3 := hzA r hr
  have a4 := hzA s hs
  constructor
  · unfold detD
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hφAφ, a1, a2, a3, a4]
    ring
  · simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hφAφ, a2, a4]
    ring

/-- **Lemma 6.3, Cauchy-Binet part**: the determinant and Z in terms of ũ, ε_L, ṽ, ε_R -/
theorem det_expand (A : E →L[ℝ] E) (hA : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (φ : E) (hφ : ⟪φ, φ⟫_ℝ = 1) (μ : ℝ)
    (hAφ : A φ = μ • φ) (L1 LE R1 RE : E) (hu : ⟪φ, L1⟫_ℝ ≠ 0) (hv : ⟪φ, R1⟫_ℝ ≠ 0) :
    detD A LE L1 RE R1 = ⟪φ, L1⟫_ℝ ^ 2 * ⟪φ, R1⟫_ℝ ^ 2 *
      (μ * ⟪uT φ L1 LE, A (uT φ R1 RE)⟫_ℝ + detD A (uT φ L1 LE) (eT φ L1) (uT φ R1 RE) (eT φ R1)) ∧
    ⟪L1, A R1⟫_ℝ = ⟪φ, L1⟫_ℝ * ⟪φ, R1⟫_ℝ * (μ + ⟪eT φ L1, A (eT φ R1)⟫_ℝ) := by
  have hL1 := L1_decomp φ L1 hu
  have hR1 := L1_decomp φ R1 hv
  have hLE : LE = ((⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) * ⟪φ, L1⟫_ℝ) • φ + ((⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) * ⟪φ, L1⟫_ℝ) • eT φ L1
      + ⟪φ, L1⟫_ℝ • uT φ L1 LE := by
    have h := LE_decomp φ L1 LE hu
    calc LE = (⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) • L1 + ⟪φ, L1⟫_ℝ • uT φ L1 LE := h
      _ = (⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) • (⟪φ, L1⟫_ℝ • φ + ⟪φ, L1⟫_ℝ • eT φ L1) + ⟪φ, L1⟫_ℝ • uT φ L1 LE := by
          rw [← hL1]
      _ = _ := by module
  have hRE : RE = ((⟪φ, RE⟫_ℝ / ⟪φ, R1⟫_ℝ) * ⟪φ, R1⟫_ℝ) • φ + ((⟪φ, RE⟫_ℝ / ⟪φ, R1⟫_ℝ) * ⟪φ, R1⟫_ℝ) • eT φ R1
      + ⟪φ, R1⟫_ℝ • uT φ R1 RE := by
    have h := LE_decomp φ R1 RE hv
    calc RE = (⟪φ, RE⟫_ℝ / ⟪φ, R1⟫_ℝ) • R1 + ⟪φ, R1⟫_ℝ • uT φ R1 RE := h
      _ = (⟪φ, RE⟫_ℝ / ⟪φ, R1⟫_ℝ) • (⟪φ, R1⟫_ℝ • φ + ⟪φ, R1⟫_ℝ • eT φ R1) + ⟪φ, R1⟫_ℝ • uT φ R1 RE := by
          rw [← hR1]
      _ = _ := by module
  have key := det_expand_abs A hA φ hφ μ hAφ (uT φ L1 LE) (eT φ L1) (uT φ R1 RE) (eT φ R1)
    (inner_uT φ L1 LE hφ hu) (inner_eT φ L1 hφ hu) (inner_uT φ R1 RE hφ hv) (inner_eT φ R1 hφ hv)
    ⟪φ, L1⟫_ℝ ⟪φ, R1⟫_ℝ (⟪φ, LE⟫_ℝ / ⟪φ, L1⟫_ℝ) (⟪φ, RE⟫_ℝ / ⟪φ, R1⟫_ℝ)
  rw [← hL1, ← hR1, ← hLE, ← hRE] at key
  exact key

end G2S4a
