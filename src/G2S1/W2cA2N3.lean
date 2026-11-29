/-
G2S1.W2cA2N3 (W2c part 3;: Lemma A.2 (a), (b) at N = 3 (§A.8 with Lemma A.2's shape), the
N = 3 port of G2S1.W2cA2: the four eigenpairs of T_4 = Mw 3 J from the fixed points t, z_± (ranges Rg3 of G2S1.W2cEig3 on the
entries of G2S1.W2cData3), their identification with Mathlib's sorted eigenvalues, and the bounds of (a), (b). (c) follows in
G2S1.W2cA3Env3 with the box enclosure of ε_k.
-/
import G2S1.W2cA2
import G2S1.W2cEig3
import G2S1.W2cData3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

theorem rg3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    Rg3 J (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (hPE 3 J) (h1E 3 J) (omE 3 J) (hME 3 J) := by
  obtain ⟨d1, d2⟩ := dE_bounds3 hJ hJ1
  obtain ⟨a1, a2⟩ := aE_bounds3 hJ hJ1
  obtain ⟨b1, b2⟩ := bE_bounds3 hJ hJ1
  obtain ⟨k1, k2⟩ := kapE_bounds3 hJ hJ1
  obtain ⟨p1, p2⟩ := hPE_bounds3 hJ hJ1
  obtain ⟨s1, s2⟩ := h1E_bounds3 hJ hJ1
  obtain ⟨o1, o2⟩ := omE_bounds3 hJ hJ1
  obtain ⟨m1, m2⟩ := hME_bounds3 hJ hJ1
  obtain ⟨q1, q2⟩ := a2_bounds3 hJ hJ1
  exact ⟨hJ, hJ1, d1, d2, a1, a2, b1, b2, k1, k2, p1, p2, s1, s2, o1, o2, m1, m2, q1, q2⟩

/-- the Cramer coordinates of ψ_1 -/
def x1T3 (J t : ℝ) : ℝ := (aE 3 J * (t - kapE 3 J * h1E 3 J) + bE 3 J * (kapE 3 J * omE 3 J)) /
  ((t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2)
def x2T3 (J t : ℝ) : ℝ := (bE 3 J * (t - kapE 3 J * hPE 3 J) + aE 3 J * (kapE 3 J * omE 3 J)) /
  ((t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2)
/-- the angle θ = π/4 + ε of the eigenvectors of S(z) -/
def thZ3 (J z : ℝ) : ℝ := π / 4 + epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) z)
  (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) z) (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) z)
/-- the e_0 components of the Schur lifts -/
def x0P3 (J z : ℝ) : ℝ := (aE 3 J * Real.cos (thZ3 J z) + bE 3 J * Real.sin (thZ3 J z)) / (z - dE 3 J)
def x0M3 (J z : ℝ) : ℝ := (aE 3 J * Real.sin (thZ3 J z) + bE 3 J * (-Real.cos (thZ3 J z))) / (z - dE 3 J)

/-- the frame coordinates of the four eigenvectors -/
def X43 (J t zp zm : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1, x1T3 J t, x2T3 J t, 0], ![x0P3 J zp, Real.cos (thZ3 J zp), Real.sin (thZ3 J zp), 0], ![0, 0, 0, 1],
    ![x0M3 J zm, Real.sin (thZ3 J zm), -Real.cos (thZ3 J zm), 0]]

theorem X43_norm_pos (J t zp zm : ℝ) (k : Fin 4) : 0 < ‖∑ j, X43 J t zp zm k j • fr j‖ := by
  rw [norm_frv]
  apply Real.sqrt_pos.mpr
  have c1 := Real.sin_sq_add_cos_sq (thZ3 J zp)
  have c2 := Real.sin_sq_add_cos_sq (thZ3 J zm)
  fin_cases k <;> simp only [X43, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
    nlinarith [sq_nonneg (x1T3 J t), sq_nonneg (x2T3 J t), sq_nonneg (x0P3 J zp), sq_nonneg (x0M3 J zm)]

/-- the frame eigen-equations of the four coordinate vectors -/
theorem X43_eqs {J t zp zm : ℝ}
    (hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0)
    (htfix : phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t)
    (hzpd : zp ≠ dE 3 J) (hzmd : zm ≠ dE 3 J)
    (hQp : 0 < sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
    (hQm : 0 < sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
    (hzpfix : lamP (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
      (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp) = zp)
    (hzmfix : lamM (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
      (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm) = zm) (k i : Fin 4) :
    ∑ j, Ef 3 J i j * X43 J t zp zm k j = ![t, zp, kapE 3 J * hME 3 J, zm] k * X43 J t zp zm k i := by
  have ctp := cramer_top (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t
    hD htfix
  obtain ⟨ep1, ep2, -, -⟩ := eig2 (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp)
    (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp) (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp) hQp
  obtain ⟨-, -, em1, em2⟩ := eig2 (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm)
    (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm) (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm) hQm
  rw [hzpfix] at ep1 ep2
  rw [hzmfix] at em1 em2
  have slp := schur_lift (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) zp
    (Real.cos (thZ3 J zp)) (Real.sin (thZ3 J zp)) hzpd ep1 ep2
  have slm := schur_lift (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) zm
    (Real.sin (thZ3 J zm)) (-Real.cos (thZ3 J zm)) hzmd (by rw [mul_neg, ← sub_eq_add_neg]; exact em1)
    (by rw [mul_neg, ← sub_eq_add_neg]; exact em2)
  obtain ⟨r0, r1, r2, r3⟩ := Ef_sum 3 J (X43 J t zp zm k)
  fin_cases k <;> fin_cases i <;>
    simp only [X43, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at r0 r1 r2 r3 ⊢ <;>
    first
      | (rw [r0]; simpa [x1T3, x2T3] using ctp.1) | (rw [r1]; simpa [x1T3, x2T3] using ctp.2.1)
      | (rw [r2]; simpa [x1T3, x2T3] using ctp.2.2)
      | (rw [r0]; simpa [x0P3, thZ3] using slp.1) | (rw [r1]; simpa [x0P3, thZ3] using slp.2.1)
      | (rw [r2]; simpa [x0P3, thZ3] using slp.2.2)
      | (rw [r0]; simpa [x0M3, thZ3] using slm.1) | (rw [r1]; simpa [x0M3, thZ3] using slm.2.1)
      | (rw [r2]; simpa [x0M3, thZ3] using slm.2.2)
      | (rw [r0] <;> ring) | (rw [r1] <;> ring) | (rw [r2] <;> ring) | (rw [r3] <;> ring)

/-- the strict order μ_4 < μ_3 = κ h_- < μ_2 < μ_1 -/
theorem order3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t zp zm : ℝ}
    (ht : t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)))
    (hzp : zp ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)))
    (hzpfix : lamP (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
      (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp) = zp)
    (hzm : zm ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)))
    (hzmfix : lamM (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
      (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm) = zm) :
    kapE 3 J * hME 3 J < zp ∧ zp < t ∧ zm < kapE 3 J * hME 3 J := by
  have h := rg3 hJ hJ1
  have hk := h.kpos
  obtain ⟨tl, -⟩ := h.t_bounds ht
  obtain ⟨zpl, zph⟩ := h.zp_bounds hzp hzpfix
  obtain ⟨-, zmh⟩ := h.zm_bounds hzm hzmfix
  have hkJ := mul_pos hk hJ
  have hkJJ : kapE 3 J * J * J ≤ kapE 3 J * J * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 hkJ.le
  have hkJ' : kapE 3 J ≤ 12 / 1000000 := by nlinarith [h.k_hi, h.J2]
  have hmlo := mul_le_mul_of_nonneg_left h.hm_lo hk.le
  have hmhi := mul_le_mul_of_nonneg_left h.hm_hi hk.le
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · nlinarith
  · linarith

/-- the trace identity μ_1 + μ_2 + μ_3 + μ_4 = d + κ(h_+ + h_101 + h_-) -/
theorem trace_N3 {J : ℝ} (hJ : 0 < J) {ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hon : Orthonormal ℝ ψ) {μ : Fin 4 → ℝ}
    (heig : ∀ k, Mw 3 J (ψ k) = μ k • ψ k) :
    μ 0 + μ 1 + μ 2 + μ 3 = dE 3 J + kapE 3 J * hPE 3 J + kapE 3 J * h1E 3 J + kapE 3 J * hME 3 J := by
  have htr := trace_two (Mw 3 J) ψ fr hon fr_orthonormal
  simp only [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hon.1, Mw_fr_entry (by norm_num : 2 ≤ 3) hJ,
    Fin.sum_univ_four, one_pow, mul_one] at htr
  exact htr.trans rfl

/-- the four eigenpairs of T_4 at N = 4: the fixed points t, z_±, the identification with the sorted eigenvalues,
and the normalized eigenvectors in frame coordinates -/
theorem four_state_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    ∃ t zp zm : ℝ,
      t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)) ∧
      phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t ∧
      zp ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)) ∧
      lamP (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
        (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp) = zp ∧
      zm ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)) ∧
      lamM (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
        (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm) = zm ∧
      (∀ k, hM.eigenvalues finrank_euclideanSpace_fin k = ![t, zp, kapE 3 J * hME 3 J, zm] k) ∧
      ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ ψ ∧
        (∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) ∧
        (∀ k, ψ k = (1 / ‖∑ j, X43 J t zp zm k j • fr j‖) • ∑ j, X43 J t zp zm k j • fr j) := by
  have h := rg3 hJ hJ1
  obtain ⟨t, ht, htfix⟩ := h.mu1_fixed
  obtain ⟨⟨zp, hzp, hzpfix⟩, ⟨zm, hzm, hzmfix⟩⟩ := h.fixed_points
  obtain ⟨o2, o1, o3⟩ := order3 hJ hJ1 ht hzp hzpfix hzm hzmfix
  have hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (h.D_pos ht.1)).ne'
  have hzpd : zp ≠ dE 3 J := (by linarith [h.dz_pos hzp.2] : zp < dE 3 J).ne
  have hzmd : zm ≠ dE 3 J := (by linarith [h.dz_pos hzm.2] : zm < dE 3 J).ne
  have hQp : 0 < sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp :=
    lt_of_lt_of_le (mul_pos h.kpos (mul_pos (by norm_num) hJ)) (h.sQ_bounds hzp.2).1
  have hQm : 0 < sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm :=
    lt_of_lt_of_le (mul_pos h.kpos (mul_pos (by norm_num) hJ)) (h.sQ_bounds hzm.2).1
  have heqs := X43_eqs hD htfix hzpd hzmd hQp hQm hzpfix hzmfix
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4),
      ∀ k, ψ k = (1 / ‖∑ j, X43 J t zp zm k j • fr j‖) • ∑ j, X43 J t zp zm k j • fr j := ⟨_, fun k => rfl⟩
  have heig : ∀ k, Mw 3 J (ψ k) = ![t, zp, kapE 3 J * hME 3 J, zm] k • ψ k := by
    intro k
    rw [hψ k, map_smul, Mw_eig_frame (by norm_num) hJ _ _ (heqs k), smul_comm]
  have hs := vec4_strictAnti o1 o2 o3
  have hon : Orthonormal ℝ ψ := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hψ i]; exact norm_normalize (X43_norm_pos J t zp zm i)
    · intro i j hij
      exact inner_eq_zero_of_eig (Mw_isSymmetric (by norm_num) hJ) (heig i) (heig j) (fun he => hij (hs.injective he))
  have hid := eigenvalues_of_basis hM ψ hon _ hs.antitone heig
  refine ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, fun k => ?_, hψ⟩
  rw [hid k]; exact heig k

/-! ### Lemma A.2 at N = 4 -/

/-- Lemma A.2 (a) -/
theorem lemA2_N3_a {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    1 + 5 / 6 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin 0 ∧
    hM.eigenvalues finrank_euclideanSpace_fin 0 ≤ 1 + 8334 / 10000 * J ^ 2 ∧
    133326 / 1000000 * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin 2 / kapE 3 J - 1 ∧
    hM.eigenvalues finrank_euclideanSpace_fin 2 / kapE 3 J - 1 ≤ 133342 / 1000000 * J ^ 2 := by
  obtain ⟨t, zp, zm, ht, -, -, -, -, -, hid, -⟩ := four_state_N3 hJ hJ1 hM
  have h := rg3 hJ hJ1
  have e0 : hM.eigenvalues finrank_euclideanSpace_fin 0 = t := hid 0
  have e2 : hM.eigenvalues finrank_euclideanSpace_fin 2 = kapE 3 J * hME 3 J := hid 2
  obtain ⟨tl, th⟩ := h.t_bounds ht
  rw [e0, e2, mul_div_cancel_left₀ _ h.kpos.ne']
  exact ⟨tl, th, by linarith [h.hm_lo], by linarith [h.hm_hi]⟩

/-- Lemma A.2 (b) -/
theorem lemA2_N3_b {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    4700 / 10000 * J ≤ (hM.eigenvalues finrank_euclideanSpace_fin 1 - hM.eigenvalues finrank_euclideanSpace_fin 2) / kapE 3 J ∧
    4690 / 10000 * J ≤ (hM.eigenvalues finrank_euclideanSpace_fin 2 - hM.eigenvalues finrank_euclideanSpace_fin 3) / kapE 3 J ∧
    (∀ k : Fin 4, k ≠ 0 → |hM.eigenvalues finrank_euclideanSpace_fin k / kapE 3 J - 1| ≤ 48 / 100 * J) ∧
    1999 / 10000 * kapE 3 J * J ^ 2 ≤ hM.eigenvalues finrank_euclideanSpace_fin 1 + hM.eigenvalues finrank_euclideanSpace_fin 3
      - 2 * hM.eigenvalues finrank_euclideanSpace_fin 2 := by
  obtain ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, -⟩ := four_state_N3 hJ hJ1 hM
  have h := rg3 hJ hJ1
  have hk := h.kpos
  have heig' : ∀ k, Mw 3 J (ψ k) = ![t, zp, kapE 3 J * hME 3 J, zm] k • ψ k := fun k => by rw [heig k, hid k]
  have htr : t + zp + kapE 3 J * hME 3 J + zm
      = dE 3 J + kapE 3 J * hPE 3 J + kapE 3 J * h1E 3 J + kapE 3 J * hME 3 J := trace_N3 hJ hon heig'
  have e1 : hM.eigenvalues finrank_euclideanSpace_fin 1 = zp := hid 1
  have e2 : hM.eigenvalues finrank_euclideanSpace_fin 2 = kapE 3 J * hME 3 J := hid 2
  have e3 : hM.eigenvalues finrank_euclideanSpace_fin 3 = zm := hid 3
  obtain ⟨zpl, zph⟩ := h.zp_bounds hzp hzpfix
  obtain ⟨zml, zmh⟩ := h.zm_bounds hzm hzmfix
  have td := h.t_sub_d ht htfix
  have hkJ := mul_pos hk hJ
  have hkJJ : kapE 3 J * J * J ≤ kapE 3 J * J * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 hkJ.le
  have hkJ2 : 0 ≤ kapE 3 J * J ^ 2 := by positivity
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
    · show |zp / kapE 3 J - 1| ≤ 48 / 100 * J
      exact abs_div_sub_one_le hk (by linarith) zph
    · show |kapE 3 J * hME 3 J / kapE 3 J - 1| ≤ 48 / 100 * J
      exact abs_div_sub_one_le hk (by linarith) (by linarith)
    · show |zm / kapE 3 J - 1| ≤ 48 / 100 * J
      exact abs_div_sub_one_le hk zml (by linarith)
  · linarith

end G2S1W
