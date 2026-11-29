/-
G2S1.W2cA2 (W2c of the Theorem 6.5 assembly;: Lemma A.2 (the four-state eigen-data,
tex l.2814-2834) at N = 4. The eigenvectors of T_4 = Mw are built in the frame (e_0, e_+, e_101, e_-): ψ_1 from the fixed point
μ_1 of the scalar Schur map (Cramer), ψ_2 and ψ_4 by the Schur lift of the eigenvectors (cos θ, sin θ), (sin θ, -cos θ) of S(z_±)
at the fixed points z_± (θ = π/4 + ε, the arctan step), ψ_3 = e_-. They are orthonormal (distinct eigenvalues), so by min-max
they carry Mathlib's sorted eigenvalues; the bounds come from G2S1.W2cEig on the ranges of G2S1.W2cData.
-/
import G2S1.W2cEig
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

/-! ### Helpers -/

theorem rg4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    Rg J (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (hPE 4 J) (h1E 4 J) (omE 4 J) (hME 4 J) := by
  obtain ⟨d1, d2⟩ := dE_bounds hJ hJ1
  obtain ⟨a1, a2⟩ := aE_bounds hJ hJ1
  obtain ⟨b1, b2⟩ := bE_bounds hJ hJ1
  obtain ⟨k1, k2⟩ := kapE_bounds hJ hJ1
  obtain ⟨p1, p2⟩ := hPE_bounds hJ hJ1
  obtain ⟨s1, s2⟩ := h1E_bounds hJ hJ1
  obtain ⟨o1, o2⟩ := omE_bounds hJ hJ1
  obtain ⟨m1, m2⟩ := hME_bounds hJ hJ1
  exact ⟨hJ, hJ1, d1, d2, a1, a2, b1, b2, k1, k2, p1, p2, s1, s2, o1, o2, m1, m2⟩

theorem Ef_sum (N : ℕ) (J : ℝ) (x : Fin 4 → ℝ) :
    (∑ j, Ef N J 0 j * x j = dE N J * x 0 + aE N J * x 1 + bE N J * x 2) ∧
    (∑ j, Ef N J 1 j * x j = aE N J * x 0 + kapE N J * hPE N J * x 1 + kapE N J * omE N J * x 2) ∧
    (∑ j, Ef N J 2 j * x j = bE N J * x 0 + kapE N J * omE N J * x 1 + kapE N J * h1E N J * x 2) ∧
    (∑ j, Ef N J 3 j * x j = kapE N J * hME N J * x 3) := by
  simp only [Fin.sum_univ_four, Ef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem norm_frv (x : Fin 4 → ℝ) : ‖∑ j, x j • fr j‖ = Real.sqrt (∑ j, x j ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_frv]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- the trace in two orthonormal bases -/
theorem trace_two (M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (ψ φ : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (hψ : Orthonormal ℝ ψ) (hφ : Orthonormal ℝ φ) : ∑ k, ⟪ψ k, M (ψ k)⟫_ℝ = ∑ k, ⟪φ k, M (φ k)⟫_ℝ := by
  have hsψ : ⊤ ≤ Submodule.span ℝ (Set.range ψ) := (hψ.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hsφ : ⊤ ≤ Submodule.span ℝ (Set.range φ) := (hφ.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have e1 := LinearMap.trace_eq_sum_inner M (OrthonormalBasis.mk hψ hsψ)
  have e2 := LinearMap.trace_eq_sum_inner M (OrthonormalBasis.mk hφ hsφ)
  simp only [OrthonormalBasis.coe_mk] at e1 e2
  rw [← e1, ← e2]

theorem sqrt_one_sub_div (x : ℝ) : Real.sqrt (1 - (x / Real.sqrt (1 + x ^ 2)) ^ 2) = 1 / Real.sqrt (1 + x ^ 2) := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hp.le, show 1 - x ^ 2 / (1 + x ^ 2) = 1 / (1 + x ^ 2) by field_simp; ring, Real.sqrt_div' 1 hp.le,
    Real.sqrt_one]

/-- orthogonality of eigenvectors with distinct eigenvalues -/
theorem inner_eq_zero_of_eig {M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} (hM : M.IsSymmetric)
    {u v : EuclideanSpace ℝ (Fin 4)} {l1 l2 : ℝ} (hu : M u = l1 • u) (hv : M v = l2 • v) (hne : l1 ≠ l2) : ⟪u, v⟫_ℝ = 0 := by
  have h := hM u v
  rw [hu, hv, real_inner_smul_left, real_inner_smul_right] at h
  have : (l1 - l2) * ⟪u, v⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)


/-! ### The eigenvectors -/

/-- the Cramer coordinates of ψ_1 -/
def x1T (J t : ℝ) : ℝ := (aE 4 J * (t - kapE 4 J * h1E 4 J) + bE 4 J * (kapE 4 J * omE 4 J)) /
  ((t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2)
def x2T (J t : ℝ) : ℝ := (bE 4 J * (t - kapE 4 J * hPE 4 J) + aE 4 J * (kapE 4 J * omE 4 J)) /
  ((t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2)
/-- the angle θ = π/4 + ε of the eigenvectors of S(z) -/
def thZ (J z : ℝ) : ℝ := π / 4 + epsA (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) z)
  (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) z) (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) z)
/-- the e_0 components of the Schur lifts -/
def x0P (J z : ℝ) : ℝ := (aE 4 J * Real.cos (thZ J z) + bE 4 J * Real.sin (thZ J z)) / (z - dE 4 J)
def x0M (J z : ℝ) : ℝ := (aE 4 J * Real.sin (thZ J z) + bE 4 J * (-Real.cos (thZ J z))) / (z - dE 4 J)

/-- the frame coordinates of the four eigenvectors -/
def X4 (J t zp zm : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1, x1T J t, x2T J t, 0], ![x0P J zp, Real.cos (thZ J zp), Real.sin (thZ J zp), 0], ![0, 0, 0, 1],
    ![x0M J zm, Real.sin (thZ J zm), -Real.cos (thZ J zm), 0]]

theorem X4_norm_pos (J t zp zm : ℝ) (k : Fin 4) : 0 < ‖∑ j, X4 J t zp zm k j • fr j‖ := by
  rw [norm_frv]
  apply Real.sqrt_pos.mpr
  have c1 := Real.sin_sq_add_cos_sq (thZ J zp)
  have c2 := Real.sin_sq_add_cos_sq (thZ J zm)
  fin_cases k <;> simp only [X4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    nlinarith [sq_nonneg (x1T J t), sq_nonneg (x2T J t), sq_nonneg (x0P J zp), sq_nonneg (x0M J zm)]

theorem norm_normalize {v : EuclideanSpace ℝ (Fin 4)} (h : 0 < ‖v‖) : ‖(1 / ‖v‖) • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h), one_div, inv_mul_cancel₀ h.ne']

theorem vec4_strictAnti {a b c d : ℝ} (h1 : b < a) (h2 : c < b) (h3 : d < c) : StrictAnti ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

theorem abs_div_sub_one_le {x κ c : ℝ} (hk : 0 < κ) (h1 : κ * (1 - c) ≤ x) (h2 : x ≤ κ * (1 + c)) :
    |x / κ - 1| ≤ c := by
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hk]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hk]; linarith

theorem rpow_neg_half {y : ℝ} (hy : 0 < y) : y ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt y := by
  rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hy.le, one_div (y ^ (1 / 2 : ℝ))]

/-- the frame eigen-equations of the four coordinate vectors -/
theorem X4_eqs {J t zp zm : ℝ}
    (hD : (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 ≠ 0)
    (htfix : phi1 (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J * hPE 4 J) (kapE 4 J * omE 4 J) (kapE 4 J * h1E 4 J) t = t)
    (hzpd : zp ≠ dE 4 J) (hzmd : zm ≠ dE 4 J)
    (hQp : 0 < sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp)
    (hQm : 0 < sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm)
    (hzpfix : lamP (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zp) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp)
      (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zp) = zp)
    (hzmfix : lamM (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zm) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm)
      (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zm) = zm) (k i : Fin 4) :
    ∑ j, Ef 4 J i j * X4 J t zp zm k j = ![t, zp, kapE 4 J * hME 4 J, zm] k * X4 J t zp zm k i := by
  have ctp := cramer_top (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J * hPE 4 J) (kapE 4 J * omE 4 J) (kapE 4 J * h1E 4 J) t
    hD htfix
  obtain ⟨ep1, ep2, -, -⟩ := eig2 (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zp)
    (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp) (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zp) hQp
  obtain ⟨-, -, em1, em2⟩ := eig2 (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zm)
    (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm) (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zm) hQm
  rw [hzpfix] at ep1 ep2
  rw [hzmfix] at em1 em2
  have slp := schur_lift (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J * hPE 4 J) (kapE 4 J * omE 4 J) (kapE 4 J * h1E 4 J) zp
    (Real.cos (thZ J zp)) (Real.sin (thZ J zp)) hzpd ep1 ep2
  have slm := schur_lift (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J * hPE 4 J) (kapE 4 J * omE 4 J) (kapE 4 J * h1E 4 J) zm
    (Real.sin (thZ J zm)) (-Real.cos (thZ J zm)) hzmd (by rw [mul_neg, ← sub_eq_add_neg]; exact em1)
    (by rw [mul_neg, ← sub_eq_add_neg]; exact em2)
  obtain ⟨r0, r1, r2, r3⟩ := Ef_sum 4 J (X4 J t zp zm k)
  fin_cases k <;> fin_cases i <;>
    simp only [X4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at r0 r1 r2 r3 ⊢ <;>
    first
      | (rw [r0]; simpa [x1T, x2T] using ctp.1) | (rw [r1]; simpa [x1T, x2T] using ctp.2.1)
      | (rw [r2]; simpa [x1T, x2T] using ctp.2.2)
      | (rw [r0]; simpa [x0P, thZ] using slp.1) | (rw [r1]; simpa [x0P, thZ] using slp.2.1)
      | (rw [r2]; simpa [x0P, thZ] using slp.2.2)
      | (rw [r0]; simpa [x0M, thZ] using slm.1) | (rw [r1]; simpa [x0M, thZ] using slm.2.1)
      | (rw [r2]; simpa [x0M, thZ] using slm.2.2)
      | (rw [r0] <;> ring) | (rw [r1] <;> ring) | (rw [r2] <;> ring) | (rw [r3] <;> ring)

/-- the strict order μ_4 < μ_3 = κ h_- < μ_2 < μ_1 -/
theorem order4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t zp zm : ℝ}
    (ht : t ∈ Set.Icc (dE 4 J) (dE 4 J + 2 * (aE 4 J ^ 2 + bE 4 J ^ 2)))
    (hzp : zp ∈ Set.Icc (kapE 4 J * (1 - 3 / 5 * J)) (kapE 4 J * (1 + 3 / 5 * J)))
    (hzpfix : lamP (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zp) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp)
      (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zp) = zp)
    (hzm : zm ∈ Set.Icc (kapE 4 J * (1 - 3 / 5 * J)) (kapE 4 J * (1 + 3 / 5 * J)))
    (hzmfix : lamM (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zm) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm)
      (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zm) = zm) :
    kapE 4 J * hME 4 J < zp ∧ zp < t ∧ zm < kapE 4 J * hME 4 J := by
  have h := rg4 hJ hJ1
  have hk := h.kpos
  obtain ⟨tl, -⟩ := h.t_bounds ht
  obtain ⟨zpl, zph⟩ := h.zp_bounds hzp hzpfix
  obtain ⟨-, zmh⟩ := h.zm_bounds hzm hzmfix
  have hkJ := mul_pos hk hJ
  have hkJJ : kapE 4 J * J * J ≤ kapE 4 J * J * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 hkJ.le
  have hkJ' : kapE 4 J ≤ 1 / 100000 := by nlinarith [h.k_hi, h.J2]
  have hmlo := mul_le_mul_of_nonneg_left h.hm_lo hk.le
  have hmhi := mul_le_mul_of_nonneg_left h.hm_hi hk.le
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · nlinarith
  · linarith

/-- the trace identity μ_1 + μ_2 + μ_3 + μ_4 = d + κ(h_+ + h_101 + h_-) -/
theorem trace_N4 {J : ℝ} (hJ : 0 < J) {ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hon : Orthonormal ℝ ψ) {μ : Fin 4 → ℝ}
    (heig : ∀ k, Mw 4 J (ψ k) = μ k • ψ k) :
    μ 0 + μ 1 + μ 2 + μ 3 = dE 4 J + kapE 4 J * hPE 4 J + kapE 4 J * h1E 4 J + kapE 4 J * hME 4 J := by
  have htr := trace_two (Mw 4 J) ψ fr hon fr_orthonormal
  simp only [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hon.1, Mw_fr_entry (by norm_num : 2 ≤ 4) hJ,
    Fin.sum_univ_four, one_pow, mul_one] at htr
  exact htr.trans rfl

/-- the four eigenpairs of T_4 at N = 4: the fixed points t, z_±, the identification with the sorted eigenvalues,
and the normalized eigenvectors in frame coordinates -/
theorem four_state_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
    ∃ t zp zm : ℝ,
      t ∈ Set.Icc (dE 4 J) (dE 4 J + 2 * (aE 4 J ^ 2 + bE 4 J ^ 2)) ∧
      phi1 (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J * hPE 4 J) (kapE 4 J * omE 4 J) (kapE 4 J * h1E 4 J) t = t ∧
      zp ∈ Set.Icc (kapE 4 J * (1 - 3 / 5 * J)) (kapE 4 J * (1 + 3 / 5 * J)) ∧
      lamP (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zp) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp)
        (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zp) = zp ∧
      zm ∈ Set.Icc (kapE 4 J * (1 - 3 / 5 * J)) (kapE 4 J * (1 + 3 / 5 * J)) ∧
      lamM (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zm) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm)
        (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zm) = zm ∧
      (∀ k, hM.eigenvalues finrank_euclideanSpace_fin k = ![t, zp, kapE 4 J * hME 4 J, zm] k) ∧
      ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ ψ ∧
        (∀ k, Mw 4 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) ∧
        (∀ k, ψ k = (1 / ‖∑ j, X4 J t zp zm k j • fr j‖) • ∑ j, X4 J t zp zm k j • fr j) := by
  have h := rg4 hJ hJ1
  obtain ⟨t, ht, htfix⟩ := h.mu1_fixed
  obtain ⟨⟨zp, hzp, hzpfix⟩, ⟨zm, hzm, hzmfix⟩⟩ := h.fixed_points
  obtain ⟨o2, o1, o3⟩ := order4 hJ hJ1 ht hzp hzpfix hzm hzmfix
  have hD : (t - kapE 4 J * hPE 4 J) * (t - kapE 4 J * h1E 4 J) - (kapE 4 J * omE 4 J) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (h.D_pos ht.1)).ne'
  have hzpd : zp ≠ dE 4 J := (by linarith [h.dz_pos hzp.2] : zp < dE 4 J).ne
  have hzmd : zm ≠ dE 4 J := (by linarith [h.dz_pos hzm.2] : zm < dE 4 J).ne
  have hQp : 0 < sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp :=
    lt_of_lt_of_le (mul_pos h.kpos (mul_pos (by norm_num) hJ)) (h.sQ_bounds hzp.2).1
  have hQm : 0 < sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm :=
    lt_of_lt_of_le (mul_pos h.kpos (mul_pos (by norm_num) hJ)) (h.sQ_bounds hzm.2).1
  have heqs := X4_eqs hD htfix hzpd hzmd hQp hQm hzpfix hzmfix
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4),
      ∀ k, ψ k = (1 / ‖∑ j, X4 J t zp zm k j • fr j‖) • ∑ j, X4 J t zp zm k j • fr j := ⟨_, fun k => rfl⟩
  have heig : ∀ k, Mw 4 J (ψ k) = ![t, zp, kapE 4 J * hME 4 J, zm] k • ψ k := by
    intro k
    rw [hψ k, map_smul, Mw_eig_frame (by norm_num) hJ _ _ (heqs k), smul_comm]
  have hs := vec4_strictAnti o1 o2 o3
  have hon : Orthonormal ℝ ψ := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hψ i]; exact norm_normalize (X4_norm_pos J t zp zm i)
    · intro i j hij
      exact inner_eq_zero_of_eig (Mw_isSymmetric (by norm_num) hJ) (heig i) (heig j) (fun he => hij (hs.injective he))
  have hid := eigenvalues_of_basis hM ψ hon _ hs.antitone heig
  refine ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, fun k => ?_, hψ⟩
  rw [hid k]; exact heig k

/-! ### Lemma A.2 at N = 4 -/

/-- Lemma A.2 (a) -/
theorem lemA2_a {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
    1 + 5 / 8 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin 0 ∧
    hM.eigenvalues finrank_euclideanSpace_fin 0 ≤ 1 + 6253 / 10000 * J ^ 2 ∧
    1249 / 10000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin 2 / kapE 4 J - 1 ∧
    hM.eigenvalues finrank_euclideanSpace_fin 2 / kapE 4 J - 1 ≤ 127 / 1000 * J ^ 2 := by
  obtain ⟨t, zp, zm, ht, -, -, -, -, -, hid, -⟩ := four_state_N4 hJ hJ1 hM
  have h := rg4 hJ hJ1
  have e0 : hM.eigenvalues finrank_euclideanSpace_fin 0 = t := hid 0
  have e2 : hM.eigenvalues finrank_euclideanSpace_fin 2 = kapE 4 J * hME 4 J := hid 2
  obtain ⟨tl, th⟩ := h.t_bounds ht
  rw [e0, e2, mul_div_cancel_left₀ _ h.kpos.ne']
  exact ⟨tl, th, by linarith [h.hm_lo], by linarith [h.hm_hi]⟩

/-- Lemma A.2 (b) -/
theorem lemA2_b {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
    3522 / 10000 * J ≤ (hM.eigenvalues finrank_euclideanSpace_fin 1 - hM.eigenvalues finrank_euclideanSpace_fin 2) / kapE 4 J ∧
    3516 / 10000 * J ≤ (hM.eigenvalues finrank_euclideanSpace_fin 2 - hM.eigenvalues finrank_euclideanSpace_fin 3) / kapE 4 J ∧
    (∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k / kapE 4 J - 1| ≤ 36 / 100 * J) ∧
    12 / 100 * kapE 4 J * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin 1 + hM.eigenvalues finrank_euclideanSpace_fin 3
      - 2 * hM.eigenvalues finrank_euclideanSpace_fin 2 := by
  obtain ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, -⟩ := four_state_N4 hJ hJ1 hM
  have h := rg4 hJ hJ1
  have hk := h.kpos
  have heig' : ∀ k, Mw 4 J (ψ k) = ![t, zp, kapE 4 J * hME 4 J, zm] k • ψ k := fun k => by rw [heig k, hid k]
  have htr : t + zp + kapE 4 J * hME 4 J + zm
      = dE 4 J + kapE 4 J * hPE 4 J + kapE 4 J * h1E 4 J + kapE 4 J * hME 4 J := trace_N4 hJ hon heig'
  have e1 : hM.eigenvalues finrank_euclideanSpace_fin 1 = zp := hid 1
  have e2 : hM.eigenvalues finrank_euclideanSpace_fin 2 = kapE 4 J * hME 4 J := hid 2
  have e3 : hM.eigenvalues finrank_euclideanSpace_fin 3 = zm := hid 3
  obtain ⟨zpl, zph⟩ := h.zp_bounds hzp hzpfix
  obtain ⟨zml, zmh⟩ := h.zm_bounds hzm hzmfix
  have td := h.t_sub_d ht htfix
  have hkJ := mul_pos hk hJ
  have hkJJ : kapE 4 J * J * J ≤ kapE 4 J * J * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 hkJ.le
  have hkJ2 : 0 ≤ kapE 4 J * J ^ 2 := by positivity
  have hmlo := mul_le_mul_of_nonneg_left h.hm_lo hk.le
  have hmhi := mul_le_mul_of_nonneg_left h.hm_hi hk.le
  have hplo := mul_le_mul_of_nonneg_left h.hp_lo hk.le
  have h1lo := mul_le_mul_of_nonneg_left h.h1_lo hk.le
  rw [e1, e2, e3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hk]; linarith
  · rw [le_div_iff₀ hk]; linarith
  · intro k hk0
    rw [hid k]
    fin_cases k
    · exact (hk0 rfl).elim
    · show |zp / kapE 4 J - 1| ≤ 36 / 100 * J
      exact abs_div_sub_one_le hk (by linarith) zph
    · show |kapE 4 J * hME 4 J / kapE 4 J - 1| ≤ 36 / 100 * J
      exact abs_div_sub_one_le hk (by linarith) (by linarith)
    · show |zm / kapE 4 J - 1| ≤ 36 / 100 * J
      exact abs_div_sub_one_le hk zml (by linarith)
  · linarith

/-- Lemma A.2 (c): unit eigenvectors of the stated forms -/
theorem lemA2_c {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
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
        1 - J ^ 4 / 63 ≤ Real.sqrt (1 - p2 ^ 2) ∧ 1 - J ^ 4 / 63 ≤ Real.sqrt (1 - p4 ^ 2)) := by
  obtain ⟨t, zp, zm, ht, -, hzp, -, hzm, -, -, ψ, hon, heig, hψ⟩ := four_state_N4 hJ hJ1 hM
  have h := rg4 hJ hJ1
  have c1 := Real.cos_sq_add_sin_sq (thZ J zp)
  have c2 : Real.sin (thZ J zm) ^ 2 + (-Real.cos (thZ J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  obtain ⟨pp1, pp2⟩ := h.psi0_nu hzp c1
  obtain ⟨pm1, pm2⟩ := h.psi0_nu hzm c2
  obtain ⟨ep1, ep2⟩ := h.eps_bounds hzp
  obtain ⟨em1, em2⟩ := h.eps_bounds hzm
  obtain ⟨b1, b2⟩ := h.beta_bounds ht
  obtain ⟨g1, g2⟩ := h.gamma_bounds ht
  have s0 : Real.sqrt (∑ j, X4 J t zp zm 0 j ^ 2) =
      Real.sqrt (1 + 2 * (x1T J t / Real.sqrt 2) ^ 2 + x2T J t ^ 2) := by
    congr 1
    simp only [X4, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have s1 : Real.sqrt (∑ j, X4 J t zp zm 1 j ^ 2) = Real.sqrt (1 + x0P J zp ^ 2) := by
    congr 1
    simp only [X4, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination c1
  have s3 : Real.sqrt (∑ j, X4 J t zp zm 3 j ^ 2) = Real.sqrt (1 + x0M J zm ^ 2) := by
    congr 1
    simp only [X4, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination c2
  have e2 : ∑ j, X4 J t zp zm 2 j • fr j = fr 3 := by
    simp only [X4, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_smul, one_smul, zero_add]
  refine ⟨ψ, hon, heig, ⟨x1T J t / Real.sqrt 2, x2T J t, ?_, b1, b2, g1, g2⟩, ?_,
    ⟨x0P J zp / Real.sqrt (1 + x0P J zp ^ 2), x0M J zm / Real.sqrt (1 + x0M J zm ^ 2),
      epsA (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zp) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zp)
        (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zp),
      epsA (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) zm) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) zm)
        (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) zm),
      ?_, ?_, ep1, ep2, em1, em2, pp1, pm1, pp2, pm2⟩⟩
  · rw [hψ 0, norm_frv, s0, frv_eq, rpow_neg_half (by positivity)]
    simp only [v4_smul, X4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 2, e2, fr_orthonormal.1 3, div_one, one_smul]
    rfl
  · rw [hψ 1, norm_frv, s1, frv_eq, sqrt_one_sub_div]
    simp only [v4_smul, X4, thZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 3, norm_frv, s3, frv_eq, sqrt_one_sub_div]
    simp only [v4_smul, X4, thZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring

end G2S1W
