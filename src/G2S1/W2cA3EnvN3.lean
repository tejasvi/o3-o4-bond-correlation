/-
G2S1.W2cA3Env (W2c part 2;: the four-state eigen-data of T_4 at N = 4 with explicit parameters,
and the values of the named box formulas of G2S1.W2cPyN4 at the inputs [J, J², K0r, K1r, K1rr, M2r, M3r, z, z', m, ...] in terms of
the entries of E_3 (G2S1.W2cData).
-/
import G2S1.W2cA3Def
import G2S1.W2cA2N3
import G2S1.W2cPyN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-! ### The eigen-data with explicit parameters -/

theorem four_state_forms_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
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
        ψ 0 = (1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2) ∧
        ψ 2 = v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) ∧
        ψ 1 = v4 (x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2))
          (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2)
          (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.sin (thZ3 J zp))
          (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2) ∧
        ψ 3 = v4 (x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2))
          (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2)
          (-(1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.cos (thZ3 J zm)))
          (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2) := by
  obtain ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, hψ⟩ := four_state_N3 hJ hJ1 hM
  have c1 := Real.cos_sq_add_sin_sq (thZ3 J zp)
  have c2 : Real.sin (thZ3 J zm) ^ 2 + (-Real.cos (thZ3 J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  have s0 : Real.sqrt (∑ j, X43 J t zp zm 0 j ^ 2) =
      Real.sqrt (1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) := by
    congr 1
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have s1 : Real.sqrt (∑ j, X43 J t zp zm 1 j ^ 2) = Real.sqrt (1 + x0P3 J zp ^ 2) := by
    congr 1
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination c1
  have s3 : Real.sqrt (∑ j, X43 J t zp zm 3 j ^ 2) = Real.sqrt (1 + x0M3 J zm ^ 2) := by
    congr 1
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination c2
  have e2 : ∑ j, X43 J t zp zm 2 j • fr j = fr 3 := by
    simp only [X43, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_smul, one_smul, zero_add]
  refine ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, ?_, ?_, ?_, ?_⟩
  · rw [hψ 0, norm_frv, s0, frv_eq, rpow_neg_half (by positivity)]
    simp only [v4_smul, X43, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 2, e2, fr_orthonormal.1 3, div_one, one_smul]
    rfl
  · rw [hψ 1, norm_frv, s1, frv_eq]
    simp only [v4_smul, X43, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring
  · rw [hψ 3, norm_frv, s3, frv_eq]
    simp only [v4_smul, X43, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    congr 1 <;> ring

/-! ### The inputs and the values of the named formulas -/

/-- the first ten inputs of W2c boxes: J, J², the series remainders, the Schur point z, z', m = (μ_1 - 1)/J² -/
structure EnvOK3 (ρ : List ℝ) (J z m : ℝ) : Prop where
  e0 : nthR ρ 0 = J
  e1 : nthR ρ 1 = J ^ 2
  e2 : nthR ρ 2 = K0r 3 J
  e3 : nthR ρ 3 = K1r 3 J
  e4 : nthR ρ 4 = K1rr 3 J
  e5 : nthR ρ 5 = M2r 3 J
  e6 : nthR ρ 6 = M3r 3 J
  e7 : nthR ρ 7 = z
  e9 : nthR ρ 9 = m

theorem sqrt6_mul_sqrt3 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
  rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

section vals
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v3_k0 : PyN3.k0 ρ = momJ 3 0 J := by
  rw [PyN3.k0, h.e1, h.e2, (momJ3_ser hJ hJ1).1]; simp only [PyN3.cq]; push_cast; ring

theorem v3_m2 : PyN3.m2 ρ = momJ 3 2 J := by
  rw [PyN3.m2, h.e1, h.e5, (momJ3_ser hJ hJ1).2.2]; simp only [PyN3.cq]; push_cast; ring

theorem v3_k1 : momJ 3 1 J = J * nthR ρ 3 := by rw [h.e3, (momJ3_ser hJ hJ1).2.1]

theorem v3_k1w : kapE 3 J = J ^ 2 * PyN3.k1w ρ := by
  rw [PyN3.k1w, v3_k0 h hJ hJ1, kapE, v3_k1 h hJ hJ1]; ring

theorem v3_k1_ : PyN3.k1_ ρ = kapE 3 J := by
  rw [PyN3.k1_, h.e1, v3_k1w h hJ hJ1]

theorem v3_e_hp : hPE 3 J = 1 + J ^ 2 * PyN3.e_hp ρ := by
  rw [PyN3.e_hp, h.e1, h.e2, h.e3, h.e5, hPE, (momJ3_ser hJ hJ1).1, (momJ3_ser hJ hJ1).2.1, (momJ3_ser hJ hJ1).2.2]
  simp only [PyN3.cq]; push_cast; ring

theorem v3_hp : PyN3.hp ρ = hPE 3 J := by
  rw [PyN3.hp, h.e1, v3_e_hp h hJ hJ1]; simp only [PyN3.cq]; push_cast; ring

theorem v3_e_h1 : h1E 3 J = 1 + J ^ 2 * PyN3.e_h1 ρ := by
  rw [PyN3.e_h1, PyN3.Ar, PyN3.Br, h.e1, h.e2, h.e5, h1E, AJ, BJ, (momJ3_ser hJ hJ1).1, (momJ3_ser hJ hJ1).2.2]
  simp only [PyN3.cq]; push_cast; ring

theorem v3_h1 : PyN3.h1 ρ = h1E 3 J := by
  rw [PyN3.h1, h.e1, v3_e_h1 h hJ hJ1]; simp only [PyN3.cq]; push_cast; ring

theorem v3_aw : aE 3 J = J ^ 2 * PyN3.aw ρ := by
  rw [PyN3.aw, v3_k0 h hJ hJ1, aE, v3_k1 h hJ hJ1]; simp only [PyN3.cq]; push_cast; norm_num; ring

theorem v3_bJ3 : bE 3 J = J ^ 3 * PyN3.bJ3 ρ := by
  rw [PyN3.bJ3, PyN3.sN, v3_k0 h hJ hJ1, bE, v3_k1 h hJ hJ1]; simp only [PyN3.cq]; push_cast; ring

theorem v3_omJ : omE 3 J = J * PyN3.omJ ρ := by
  rw [PyN3.omJ, PyN3.s2, v3_m2 h hJ hJ1, omE, v3_k1 h hJ hJ1]; simp only [PyN3.cq]; push_cast; ring

theorem v3_om : PyN3.om ρ = omE 3 J := by
  rw [PyN3.om, h.e0, v3_omJ h hJ hJ1]

theorem v3_mu1 : PyN3.mu1 ρ = 1 + J ^ 2 * m := by
  rw [PyN3.mu1, h.e1, h.e9]; simp only [PyN3.cq]; push_cast; ring

theorem v3_den : PyN3.den ρ = dE 3 J - kapE 3 J * (1 + 3 / 5 * J * z) := by
  rw [PyN3.den, PyN3.Z, v3_k0 h hJ hJ1, h.e1, h.e0, h.e7, v3_k1w h hJ hJ1, dE]; simp only [PyN3.cq]; push_cast; ring

theorem v3_a2kw : PyN3.a2kw ρ * (kapE 3 J * J ^ 2) = aE 3 J ^ 2 := by
  rw [v3_aw h hJ hJ1, v3_k1w h hJ hJ1, PyN3.a2kw, PyN3.aw, PyN3.k1w]
  simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  linear_combination (-(J ^ 4 * PyN3.k0 ρ ^ 6 * nthR ρ 3 ^ 4)) * sqrt6_sq

theorem v3_b2kw2 : PyN3.b2kw2 ρ * (kapE 3 J * J ^ 4) = bE 3 J ^ 2 := by
  rw [v3_bJ3 h hJ hJ1, v3_k1w h hJ hJ1, PyN3.b2kw2, PyN3.bJ3, PyN3.k1w, PyN3.sN]
  simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  linear_combination (-(J ^ 6 * PyN3.k0 ρ ^ 4 * nthR ρ 3 ^ 6)) * sqrt3_sq

theorem v3_abkJ3 : PyN3.abkJ3 ρ * (kapE 3 J * J ^ 3) = aE 3 J * bE 3 J := by
  rw [v3_aw h hJ hJ1, v3_bJ3 h hJ hJ1, v3_k1w h hJ hJ1, PyN3.abkJ3, PyN3.aw, PyN3.bJ3, PyN3.k1w, PyN3.sN, PyN3.s2]
  simp only [PyN3.cq, Int.cast_ofNat, Nat.cast_one, div_one]
  linear_combination (-(J ^ 5 * PyN3.k0 ρ ^ 5 * nthR ρ 3 ^ 5)) * sqrt6_mul_sqrt3

end vals

/-! ### The Schur entries and the angle step through the boxes -/

section schur
variable {ρ : List ℝ} {J z m : ℝ} (h : EnvOK3 ρ J z m) (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
include h hJ hJ1

theorem v3_sP {x : ℝ} (hx : x = kapE 3 J * (1 + 3 / 5 * J * z)) (hd : dE 3 J - x ≠ 0) :
    sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) x = kapE 3 J * (1 + J ^ 2 * PyN3.pw ρ) := by
  have hden := v3_den h hJ hJ1
  rw [← hx] at hden
  rw [sP, PyN3.pw, hden, v3_e_hp h hJ hJ1, ← v3_a2kw h hJ hJ1]
  field_simp
  ring

theorem v3_sS {x : ℝ} (hx : x = kapE 3 J * (1 + 3 / 5 * J * z)) (hd : dE 3 J - x ≠ 0) :
    sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) x = kapE 3 J * (1 + J ^ 2 * PyN3.sw ρ) := by
  have hden := v3_den h hJ hJ1
  rw [← hx] at hden
  rw [sS, PyN3.sw, hden, v3_e_h1 h hJ hJ1, ← v3_b2kw2 h hJ hJ1, h.e1]
  field_simp
  ring

theorem v3_sQ {x : ℝ} (hx : x = kapE 3 J * (1 + 3 / 5 * J * z)) (hd : dE 3 J - x ≠ 0) :
    sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x = kapE 3 J * J * PyN3.qJ ρ := by
  have hden := v3_den h hJ hJ1
  rw [← hx] at hden
  rw [sQ, PyN3.qJ, hden, v3_omJ h hJ hJ1, ← v3_abkJ3 h hJ hJ1, h.e1]
  field_simp

/-- tan(2ε)/J is the box formula t2e -/
theorem v3_t2e {x : ℝ} (hx : x = kapE 3 J * (1 + 3 / 5 * J * z)) (hd : dE 3 J - x ≠ 0)
    (hq : sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x ≠ 0) :
    (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) x - sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) x) /
      (2 * sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x) = J * PyN3.bx_t2e ρ := by
  have hk : kapE 3 J ≠ 0 := (rg3 hJ hJ1).kpos.ne'
  have hq' : PyN3.qJ ρ ≠ 0 := by
    intro h0; apply hq; rw [v3_sQ h hJ hJ1 hx hd, h0, mul_zero]
  rw [v3_sP h hJ hJ1 hx hd, v3_sS h hJ hJ1 hx hd, v3_sQ h hJ hJ1 hx hd, PyN3.bx_t2e]
  simp only [PyN3.cq]; push_cast
  field_simp
  ring

end schur

/-- the angle offsets ε at every Schur point of the z-range, through box_t2e and the arctan step -/
theorem eps_box3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {x : ℝ}
    (hx : x ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J))) :
    ((((106021226079 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤
        epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) x) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x)
          (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) x) / J ∧
      epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) x) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x)
          (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) x) / J ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ) := by
  have h := rg3 hJ hJ1
  have hk := h.kpos
  have hJ35 : 0 < 3 / 5 * J := by positivity
  set ζ := (x / kapE 3 J - 1) / (3 / 5 * J) with hζ
  have hxζ : x = kapE 3 J * (1 + 3 / 5 * J * ζ) := by rw [hζ]; field_simp; ring
  have hζ1 : -1 ≤ ζ ∧ ζ ≤ 1 := by
    obtain ⟨hl, hu⟩ := hx
    rw [hxζ] at hl hu
    constructor
    · nlinarith [mul_pos hk hJ35]
    · nlinarith [mul_pos hk hJ35]
  have hρ : EnvOK3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, ζ, 0, 833333 / 1000000] J ζ (833333 / 1000000) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb := G2Num.WeakW2cN3.box_t2e (z' := 0) (m := 833333 / 1000000) hJ.le hJ1 hζ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [PyN3.eval_t2e] at hb
  have hd : dE 3 J - x ≠ 0 := (h.dz_pos hx.2).ne'
  have hq : sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x ≠ 0 :=
    (lt_of_lt_of_le (mul_pos hk (mul_pos (by norm_num) hJ)) (h.sQ_bounds hx.2).1).ne'
  have ht := v3_t2e hρ hJ hJ1 hxζ hd hq
  have heps : epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) x) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) x)
      (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) x) / J =
      Real.arctan (J * PyN3.bx_t2e [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, ζ, 0, 833333 / 1000000]) / (2 * J) := by
    rw [epsA, ht]; ring
  rw [heps]
  exact G2Num.WeakW2cN3.eps_of_t2e hJ hJ1 hb

/-- μ_1 inside the m-range of the boxes: (μ_1 - 1)/J² ∈ [5/8, 312511/500000] -/
theorem mu1_box3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t : ℝ}
    (ht : t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)))
    (htfix : phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t) :
    833333 / 1000000 ≤ (t - 1) / J ^ 2 ∧ (t - 1) / J ^ 2 ≤ 833373 / 1000000 := by
  have h := rg3 hJ hJ1
  have hJ2 : 0 < J ^ 2 := by positivity
  have hJ2' := h.J2
  obtain ⟨tl, -⟩ := h.t_bounds ht
  have td := h.t_sub_d ht htfix
  obtain ⟨-, hU⟩ := G2Num.WeakN3.K0r_encl hJ.le hJ1
  have hK0 : 0 ≤ K0r 3 J := le_trans (by norm_num) (G2Num.WeakN3.K0r_encl hJ.le hJ1).1
  have hdE : dE 3 J = (1 + J ^ 2 * K0r 3 J) ^ 5 := by rw [dE, (momJ3_ser hJ hJ1).1]
  set a := J ^ 2 * K0r 3 J with ha
  have ha0 : 0 ≤ a := by positivity
  have hU' : K0r 3 J ≤ 166667505 / 1000000000 := le_trans hU (by norm_num)
  have ha1 : a ≤ J ^ 2 * (166667505 / 1000000000) := mul_le_mul_of_nonneg_left hU' hJ2.le
  have ha2 : a ≤ 17 / 1000000 := by nlinarith
  have hpoly : (1 + a) ^ 5 - (1 + 5 * a + 100002 / 10000 * a ^ 2) = a ^ 2 * (10 * a + 5 * a ^ 2 + a ^ 3 - 2 / 10000) := by
    ring
  have hneg : 10 * a + 5 * a ^ 2 + a ^ 3 - 2 / 10000 ≤ 0 := by nlinarith
  have hd5 : dE 3 J ≤ 1 + 5 * a + 100002 / 10000 * a ^ 2 := by
    rw [hdE]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hneg]
  have hdJ : dE 3 J ≤ 1 + J ^ 2 * (8333654 / 10000000) := by
    have h5 : 5 * a + 100002 / 10000 * a ^ 2 ≤ J ^ 2 * (8333654 / 10000000) := by
      have hsq : a ^ 2 ≤ (J ^ 2 * (166667505 / 1000000000)) * (17 / 1000000 * 0 + J ^ 2 * (166667505 / 1000000000)) := by
        nlinarith
      nlinarith
    linarith
  have hkJ : 6667400 / 10000000 * kapE 3 J * J ^ 2 ≤ J ^ 2 * (75 / 10000000) := by nlinarith [h.k_hi]
  constructor
  · rw [le_div_iff₀ hJ2]; linarith
  · rw [div_le_iff₀ hJ2]; nlinarith

/-- the box inputs sin ε/J, (cos ε - 1)/J² from eps_box3 -/
theorem sc_box3 {J e : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100)
    (he : ((((106021226079 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ e / J ∧ e / J ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) :
    (((106021206181 : ℚ) / 1000000000000 : ℚ) : ℝ) ≤ Real.sin e / J ∧ Real.sin e / J ≤ (((106114260313 : ℚ) / 1000000000000 : ℚ) : ℝ) ∧
    (((-5630118121 : ℚ) / 1000000000000 : ℚ) : ℝ) ≤ (Real.cos e - 1) / J ^ 2 ∧ (Real.cos e - 1) / J ^ 2 ≤ ((0 : ℚ) : ℝ) := by
  obtain ⟨s1, s2⟩ := G2Num.WeakW2cN3.sinJ_range hJ hJ1 he
  have hab : |e / J| ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ) := by
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ ((((106021226079 : ℚ) / 1000000000000) : ℚ) : ℝ) := by norm_num
      linarith [he.1]
    · exact he.2
  obtain ⟨c1, c2⟩ := G2Num.WeakW2cN3.cosJ_range hJ hab
  exact ⟨s1, s2, c1, c2⟩

end G2S1W
