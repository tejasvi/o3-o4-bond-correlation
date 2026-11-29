/-
G2S1.W2cA3Env (W2c part 2;: the four-state eigen-data of T_4 at N = 4 with explicit parameters,
and the values of the named box formulas of G2S1.W2cPyN4 at the inputs [J, J², K0r, K1r, K1rr, M2r, M3r, z, z', m, ...] in terms of
the entries of E_3 (G2S1.W2cData).
-/
import G2S1.W2cA3Def
import G2S1.W2cPyN4

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-! ### The eigen-data with explicit parameters -/

theorem four_state_forms_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 4 J).IsSymmetric) :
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
        ψ 0 = (1 + 2 * (x1T J t / Real.sqrt 2) ^ 2 + x2T J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T J t / Real.sqrt 2) (x2T J t) (x1T J t / Real.sqrt 2) ∧
        ψ 2 = v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) ∧
        ψ 1 = v4 (x0P J zp / Real.sqrt (1 + x0P J zp ^ 2))
          (1 / Real.sqrt (1 + x0P J zp ^ 2) * Real.cos (thZ J zp) / Real.sqrt 2)
          (1 / Real.sqrt (1 + x0P J zp ^ 2) * Real.sin (thZ J zp))
          (1 / Real.sqrt (1 + x0P J zp ^ 2) * Real.cos (thZ J zp) / Real.sqrt 2) ∧
        ψ 3 = v4 (x0M J zm / Real.sqrt (1 + x0M J zm ^ 2))
          (1 / Real.sqrt (1 + x0M J zm ^ 2) * Real.sin (thZ J zm) / Real.sqrt 2)
          (-(1 / Real.sqrt (1 + x0M J zm ^ 2) * Real.cos (thZ J zm)))
          (1 / Real.sqrt (1 + x0M J zm ^ 2) * Real.sin (thZ J zm) / Real.sqrt 2) := by
  obtain ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, hψ⟩ := four_state_N4 hJ hJ1 hM
  have c1 := Real.cos_sq_add_sin_sq (thZ J zp)
  have c2 : Real.sin (thZ J zm) ^ 2 + (-Real.cos (thZ J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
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
  refine ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, ?_, ?_, ?_, ?_⟩
  · rw [hψ 0, norm_frv, s0, frv_eq, rpow_neg_half (by positivity)]
    simp only [v4_smul, X4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 2, e2, fr_orthonormal.1 3, div_one, one_smul]
    rfl
  · rw [hψ 1, norm_frv, s1, frv_eq]
    simp only [v4_smul, X4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 3, norm_frv, s3, frv_eq]
    simp only [v4_smul, X4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring

/-! ### The inputs and the values of the named formulas -/

/-- the first ten inputs of W2c boxes: J, J², the series remainders, the Schur point z, z', m = (μ_1 - 1)/J² -/
structure EnvOK4 (ρ : List ℝ) (J z m : ℝ) : Prop where
  e0 : nthR ρ 0 = J
  e1 : nthR ρ 1 = J ^ 2
  e2 : nthR ρ 2 = K0r 4 J
  e3 : nthR ρ 3 = K1r 4 J
  e4 : nthR ρ 4 = K1rr 4 J
  e5 : nthR ρ 5 = M2r 4 J
  e6 : nthR ρ 6 = M3r 4 J
  e7 : nthR ρ 7 = z
  e9 : nthR ρ 9 = m

theorem sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem sqrt4_eq : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

section vals
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK4 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v_k0 : PyN4.k0 ρ = momJ 4 0 J := by
  rw [PyN4.k0, h.e1, h.e2, (momJ4_ser hJ hJ1).1]; simp only [PyN4.cq]; push_cast; ring

theorem v_m2 : PyN4.m2 ρ = momJ 4 2 J := by
  rw [PyN4.m2, h.e1, h.e5, (momJ4_ser hJ hJ1).2.2]; simp only [PyN4.cq]; push_cast; ring

theorem v_k1 : momJ 4 1 J = J * nthR ρ 3 := by rw [h.e3, (momJ4_ser hJ hJ1).2.1]

theorem v_k1w : kapE 4 J = J ^ 2 * PyN4.k1w ρ := by
  rw [PyN4.k1w, v_k0 h hJ hJ1, kapE, v_k1 h hJ hJ1]; ring

theorem v_k1_ : PyN4.k1_ ρ = kapE 4 J := by
  rw [PyN4.k1_, h.e1, v_k1w h hJ hJ1]

theorem v_e_hp : hPE 4 J = 1 + J ^ 2 * PyN4.e_hp ρ := by
  rw [PyN4.e_hp, h.e1, h.e2, h.e3, h.e5, hPE, (momJ4_ser hJ hJ1).1, (momJ4_ser hJ hJ1).2.1, (momJ4_ser hJ hJ1).2.2]
  simp only [PyN4.cq]; push_cast; ring

theorem v_hp : PyN4.hp ρ = hPE 4 J := by
  rw [PyN4.hp, h.e1, v_e_hp h hJ hJ1]; simp only [PyN4.cq]; push_cast; ring

theorem v_e_h1 : h1E 4 J = 1 + J ^ 2 * PyN4.e_h1 ρ := by
  rw [PyN4.e_h1, PyN4.Ar, PyN4.Br, h.e1, h.e2, h.e5, h1E, AJ, BJ, (momJ4_ser hJ hJ1).1, (momJ4_ser hJ hJ1).2.2]
  simp only [PyN4.cq]; push_cast; ring

theorem v_h1 : PyN4.h1 ρ = h1E 4 J := by
  rw [PyN4.h1, h.e1, v_e_h1 h hJ hJ1]; simp only [PyN4.cq]; push_cast; ring

theorem v_aw : aE 4 J = J ^ 2 * PyN4.aw ρ := by
  rw [PyN4.aw, v_k0 h hJ hJ1, aE, v_k1 h hJ hJ1]; simp only [PyN4.cq]; push_cast; norm_num; ring

theorem v_bJ3 : bE 4 J = J ^ 3 * PyN4.bJ3 ρ := by
  rw [PyN4.bJ3, PyN4.sN, v_k0 h hJ hJ1, bE, v_k1 h hJ hJ1]; simp only [PyN4.cq]; push_cast; ring

theorem v_omJ : omE 4 J = J * PyN4.omJ ρ := by
  rw [PyN4.omJ, PyN4.s2, v_m2 h hJ hJ1, omE, v_k1 h hJ hJ1]; simp only [PyN4.cq]; push_cast; ring

theorem v_om : PyN4.om ρ = omE 4 J := by
  rw [PyN4.om, h.e0, v_omJ h hJ hJ1]

theorem v_mu1 : PyN4.mu1 ρ = 1 + J ^ 2 * m := by
  rw [PyN4.mu1, h.e1, h.e9]; simp only [PyN4.cq]; push_cast; ring

theorem v_den : PyN4.den ρ = dE 4 J - kapE 4 J * (1 + 3 / 5 * J * z) := by
  rw [PyN4.den, PyN4.Z, v_k0 h hJ hJ1, h.e1, h.e0, h.e7, v_k1w h hJ hJ1, dE]; simp only [PyN4.cq]; push_cast; ring

theorem v_a2kw : PyN4.a2kw ρ * (kapE 4 J * J ^ 2) = aE 4 J ^ 2 := by
  rw [v_aw h hJ hJ1, v_k1w h hJ hJ1, PyN4.a2kw, PyN4.aw, PyN4.k1w]
  simp only [PyN4.cq]; push_cast
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  norm_num
  linear_combination (-(J ^ 4 * PyN4.k0 ρ ^ 6 * nthR ρ 3 ^ 4)) * h8

theorem v_b2kw2 : PyN4.b2kw2 ρ * (kapE 4 J * J ^ 4) = bE 4 J ^ 2 := by
  rw [v_bJ3 h hJ hJ1, v_k1w h hJ hJ1, PyN4.b2kw2, PyN4.bJ3, PyN4.k1w, PyN4.sN]
  simp only [PyN4.cq]; push_cast
  norm_num <;> ring

theorem v_abkJ3 : PyN4.abkJ3 ρ * (kapE 4 J * J ^ 3) = aE 4 J * bE 4 J := by
  rw [v_aw h hJ hJ1, v_bJ3 h hJ hJ1, v_k1w h hJ hJ1, PyN4.abkJ3, PyN4.aw, PyN4.bJ3, PyN4.k1w, PyN4.sN, PyN4.s2]
  simp only [PyN4.cq]; push_cast
  norm_num
  rw [sqrt8_eq]; ring

end vals

/-! ### The Schur entries and the angle step through the boxes -/

section schur
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK4 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v_sP {x : ℝ} (hx : x = kapE 4 J * (1 + 3 / 5 * J * z)) (hd : dE 4 J - x ≠ 0) :
    sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) x = kapE 4 J * (1 + J ^ 2 * PyN4.pw ρ) := by
  have hden := v_den h hJ hJ1
  rw [← hx] at hden
  rw [sP, PyN4.pw, hden, v_e_hp h hJ hJ1, ← v_a2kw h hJ hJ1]
  field_simp
  ring

theorem v_sS {x : ℝ} (hx : x = kapE 4 J * (1 + 3 / 5 * J * z)) (hd : dE 4 J - x ≠ 0) :
    sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) x = kapE 4 J * (1 + J ^ 2 * PyN4.sw ρ) := by
  have hden := v_den h hJ hJ1
  rw [← hx] at hden
  rw [sS, PyN4.sw, hden, v_e_h1 h hJ hJ1, ← v_b2kw2 h hJ hJ1, h.e1]
  field_simp
  ring

theorem v_sQ {x : ℝ} (hx : x = kapE 4 J * (1 + 3 / 5 * J * z)) (hd : dE 4 J - x ≠ 0) :
    sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x = kapE 4 J * J * PyN4.qJ ρ := by
  have hden := v_den h hJ hJ1
  rw [← hx] at hden
  rw [sQ, PyN4.qJ, hden, v_omJ h hJ hJ1, ← v_abkJ3 h hJ hJ1, h.e1]
  field_simp

/-- tan(2ε)/J is the box formula t2e -/
theorem v_t2e {x : ℝ} (hx : x = kapE 4 J * (1 + 3 / 5 * J * z)) (hd : dE 4 J - x ≠ 0)
    (hq : sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x ≠ 0) :
    (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) x - sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) x) /
      (2 * sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x) = J * PyN4.bx_t2e ρ := by
  have hk : kapE 4 J ≠ 0 := (rg4 hJ hJ1).kpos.ne'
  have hq' : PyN4.qJ ρ ≠ 0 := by
    intro h0; apply hq; rw [v_sQ h hJ hJ1 hx hd, h0, mul_zero]
  rw [v_sP h hJ hJ1 hx hd, v_sS h hJ hJ1 hx hd, v_sQ h hJ hJ1 hx hd, PyN4.bx_t2e]
  simp only [PyN4.cq]; push_cast
  field_simp
  ring

end schur

/-- the angle offsets ε at every Schur point of the z-range, through box_t2e and the arctan step -/
theorem eps_box {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {x : ℝ}
    (hx : x ∈ Set.Icc (kapE 4 J * (1 - 3 / 5 * J)) (kapE 4 J * (1 + 3 / 5 * J))) :
    ((((8835480469 : ℚ) / 100000000000) : ℚ) : ℝ) ≤
        epsA (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) x) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x)
          (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) x) / J ∧
      epsA (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) x) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x)
          (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) x) / J ≤ ((((11052980177 : ℚ) / 125000000000) : ℚ) : ℝ) := by
  have h := rg4 hJ hJ1
  have hk := h.kpos
  have hJ35 : 0 < 3 / 5 * J := by positivity
  set ζ := (x / kapE 4 J - 1) / (3 / 5 * J) with hζ
  have hxζ : x = kapE 4 J * (1 + 3 / 5 * J * ζ) := by rw [hζ]; field_simp; ring
  have hζ1 : -1 ≤ ζ ∧ ζ ≤ 1 := by
    obtain ⟨hl, hu⟩ := hx
    rw [hxζ] at hl hu
    constructor
    · nlinarith [mul_pos hk hJ35]
    · nlinarith [mul_pos hk hJ35]
  have hρ : EnvOK4 [J, J ^ 2, K0r 4 J, K1r 4 J, K1rr 4 J, M2r 4 J, M3r 4 J, ζ, 0, 5 / 8] J ζ (5 / 8) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb := G2Num.WeakW2cN4.box_t2e (z' := 0) (m := 5 / 8) hJ.le hJ1 hζ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [PyN4.eval_t2e] at hb
  have hd : dE 4 J - x ≠ 0 := (h.dz_pos hx.2).ne'
  have hq : sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x ≠ 0 :=
    (lt_of_lt_of_le (mul_pos hk (mul_pos (by norm_num) hJ)) (h.sQ_bounds hx.2).1).ne'
  have ht := v_t2e hρ hJ hJ1 hxζ hd hq
  have heps : epsA (sP (dE 4 J) (aE 4 J) (kapE 4 J) (hPE 4 J) x) (sQ (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J) (omE 4 J) x)
      (sS (dE 4 J) (bE 4 J) (kapE 4 J) (h1E 4 J) x) / J =
      Real.arctan (J * PyN4.bx_t2e [J, J ^ 2, K0r 4 J, K1r 4 J, K1rr 4 J, M2r 4 J, M3r 4 J, ζ, 0, 5 / 8]) / (2 * J) := by
    rw [epsA, ht]; ring
  rw [heps]
  exact G2Num.WeakW2cN4.eps_of_t2e hJ hJ1 hb

/-- μ_1 inside the m-range of the boxes: (μ_1 - 1)/J² ∈ [5/8, 312511/500000] -/
theorem mu1_box {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t : ℝ}
    (ht : t ∈ Set.Icc (dE 4 J) (dE 4 J + 2 * (aE 4 J ^ 2 + bE 4 J ^ 2)))
    (htfix : phi1 (dE 4 J) (aE 4 J) (bE 4 J) (kapE 4 J * hPE 4 J) (kapE 4 J * omE 4 J) (kapE 4 J * h1E 4 J) t = t) :
    5 / 8 ≤ (t - 1) / J ^ 2 ∧ (t - 1) / J ^ 2 ≤ 312511 / 500000 := by
  have h := rg4 hJ hJ1
  have hJ2 : 0 < J ^ 2 := by positivity
  have hJ2' := h.J2
  obtain ⟨tl, -⟩ := h.t_bounds ht
  have td := h.t_sub_d ht htfix
  obtain ⟨-, hU⟩ := G2Num.WeakN4.K0r_encl hJ.le hJ1
  have hK0 : 0 ≤ K0r 4 J := le_trans (by norm_num) (G2Num.WeakN4.K0r_encl hJ.le hJ1).1
  have hdE : dE 4 J = (1 + J ^ 2 * K0r 4 J) ^ 5 := by rw [dE, (momJ4_ser hJ hJ1).1]
  set a := J ^ 2 * K0r 4 J with ha
  have ha0 : 0 ≤ a := by positivity
  have hU' : K0r 4 J ≤ 12500053 / 100000000 := le_trans hU (by norm_num)
  have ha1 : a ≤ J ^ 2 * (12500053 / 100000000) := mul_le_mul_of_nonneg_left hU' hJ2.le
  have ha2 : a ≤ 13 / 1000000 := by nlinarith
  have hpoly : (1 + a) ^ 5 - (1 + 5 * a + 100002 / 10000 * a ^ 2) = a ^ 2 * (10 * a + 5 * a ^ 2 + a ^ 3 - 2 / 10000) := by
    ring
  have hneg : 10 * a + 5 * a ^ 2 + a ^ 3 - 2 / 10000 ≤ 0 := by nlinarith
  have hd5 : dE 4 J ≤ 1 + 5 * a + 100002 / 10000 * a ^ 2 := by
    rw [hdE]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hneg]
  have hdJ : dE 4 J ≤ 1 + J ^ 2 * (6250183 / 10000000) := by
    have h5 : 5 * a + 100002 / 10000 * a ^ 2 ≤ J ^ 2 * (6250183 / 10000000) := by
      have hsq : a ^ 2 ≤ (J ^ 2 * (12500053 / 100000000)) * (13 / 1000000 * 0 + J ^ 2 * (12500053 / 100000000)) := by
        nlinarith
      nlinarith
    linarith
  have hkJ : 5001 / 10000 * kapE 4 J * J ^ 2 ≤ J ^ 2 * (32 / 10000000) := by nlinarith [h.k_hi]
  constructor
  · rw [le_div_iff₀ hJ2]; linarith
  · rw [div_le_iff₀ hJ2]; nlinarith

/-- the box inputs sin ε/J, (cos ε - 1)/J² from eps_box -/
theorem sc_box {J e : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (he : ((((8835480469 : ℚ) / 100000000000) : ℚ) : ℝ) ≤ e / J ∧ e / J ≤ ((((11052980177 : ℚ) / 125000000000) : ℚ) : ℝ)) :
    (((11044349147 : ℚ) / 125000000000 : ℚ) : ℝ) ≤ Real.sin e / J ∧ Real.sin e / J ≤ (((11052980177 : ℚ) / 125000000000 : ℚ) : ℝ) ∧
    (((-1954693933 : ℚ) / 500000000000 : ℚ) : ℝ) ≤ (Real.cos e - 1) / J ^ 2 ∧ (Real.cos e - 1) / J ^ 2 ≤ ((0 : ℚ) : ℝ) := by
  obtain ⟨s1, s2⟩ := G2Num.WeakW2cN4.sinJ_range hJ hJ1 he
  have hab : |e / J| ≤ ((((11052980177 : ℚ) / 125000000000) : ℚ) : ℝ) := by
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ ((((8835480469 : ℚ) / 100000000000) : ℚ) : ℝ) := by norm_num
      linarith [he.1]
    · exact he.2
  obtain ⟨c1, c2⟩ := G2Num.WeakW2cN4.cosJ_range hJ hab
  exact ⟨s1, s2, c1, c2⟩

end G2S1W
