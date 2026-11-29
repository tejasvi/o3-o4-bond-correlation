/-
G2S4a.Char4 (Phase 3 stage B, §3): multiplicity one at N = 4. The S³ moment ∫ (u₀² + u₁²)^k = 1/(k+1)
comes from sphere_moment at N = 4 and N = 2 (averaging the linear form z₀u₀ + z₁u₁ over z ∈ S¹); the Chebyshev product
formula ∫₀¹ U_l(a₀b₀ + a₁b₁(2r-1)) dr = U_l(a₀) U_l(b₀)/(l+1) from T_{l+1}' = (l+1) U_l; with the conjugation to the torus
this gives the character tr(u ↦ a u b̄ | H_l) = U_l(re a) U_l(re b), and Theta4's ∫ U U U = [adm] turns the trace bound of
MOGen into multiplicity one for every label triple.
-/
import G2S4a.Quat

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion

namespace G2S4a

open G2Kernel

/-! ### The S³ moment of u₀² + u₁² -/

theorem muMom_two_four (k : ℕ) : muMom 2 (2 * k) = ((k : ℝ) + 1) * muMom 4 (2 * k) := by
  induction k with
  | zero => simp [muMom_zero (N := 2) (by norm_num), muMom_zero (N := 4) (by norm_num)]
  | succ k ih =>
    have eA := muMom_succ2 (N := 2) (by norm_num) (2 * k)
    have eB := muMom_succ2 (N := 4) (by norm_num) (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    push_cast at eA eB ⊢
    have hne : ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 4)) ≠ 0 := by positivity
    have key : (muMom 2 (2 * k + 2) - ((k : ℝ) + 1 + 1) * muMom 4 (2 * k + 2)) *
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 4)) = 0 := by
      linear_combination (2 * (k : ℝ) + 4) * eA - ((k : ℝ) + 2) * (2 * (k : ℝ) + 2) * eB +
        (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 4) * ih
    have := (mul_eq_zero.mp key).resolve_right hne
    linarith

/-- the coordinate functions of the sphere are continuous -/
theorem continuous_coord {N : ℕ} (i : Fin N) : Continuous fun u : Sph N => (u : Amb N) i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem sum_sq_sph2 (z : Sph 2) : (z : Amb 2) 0 ^ 2 + (z : Amb 2) 1 ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere z
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- ★ ∫_{S³} (u₀² + u₁²)^k = 1/(k+1) -/
theorem sphere4_moment_sq (k : ℕ) :
    ∫ u : Sph 4, ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ^ k ∂(omega 4) = 1 / ((k : ℝ) + 1) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have h2 := omega_isProbabilityMeasure 2 (by norm_num)
  set wz : Sph 2 → Amb 4 := fun z => WithLp.toLp 2 ![(z : Amb 2) 0, (z : Amb 2) 1, 0, 0] with hwz
  set wu : Sph 4 → Amb 2 := fun u => WithLp.toLp 2 ![(u : Amb 4) 0, (u : Amb 4) 1] with hwu
  have hin4 : ∀ (z : Sph 2) (u : Sph 4), @inner ℝ (Amb 4) _ (wz z) (u : Amb 4) =
      (z : Amb 2) 0 * (u : Amb 4) 0 + (z : Amb 2) 1 * (u : Amb 4) 1 := by
    intro z u
    simp [hwz, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  have hin2 : ∀ (z : Sph 2) (u : Sph 4), @inner ℝ (Amb 2) _ (wu u) (z : Amb 2) =
      (z : Amb 2) 0 * (u : Amb 4) 0 + (z : Amb 2) 1 * (u : Amb 4) 1 := by
    intro z u
    simp [hwu, PiLp.inner_apply, Fin.sum_univ_two]
  have hnz : ∀ z : Sph 2, ‖wz z‖ = 1 := by
    intro z
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [hwz, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have := sum_sq_sph2 z
    linarith
  have hnu : ∀ u : Sph 4, ‖wu u‖ ^ (2 * k) = ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ^ k := by
    intro u
    rw [pow_mul, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [hwu, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  -- F(u, z) = (z₀u₀ + z₁u₁)^(2k)
  have hF : Continuous fun p : Sph 4 × Sph 2 =>
      ((p.2 : Amb 2) 0 * (p.1 : Amb 4) 0 + (p.2 : Amb 2) 1 * (p.1 : Amb 4) 1) ^ (2 * k) := by
    have c1 := (continuous_coord (N := 2) 0).comp (continuous_snd : Continuous (Prod.snd : Sph 4 × Sph 2 → Sph 2))
    have c2 := (continuous_coord (N := 4) 0).comp (continuous_fst : Continuous (Prod.fst : Sph 4 × Sph 2 → Sph 4))
    have c3 := (continuous_coord (N := 2) 1).comp (continuous_snd : Continuous (Prod.snd : Sph 4 × Sph 2 → Sph 2))
    have c4 := (continuous_coord (N := 4) 1).comp (continuous_fst : Continuous (Prod.fst : Sph 4 × Sph 2 → Sph 4))
    exact ((c1.mul c2).add (c3.mul c4)).pow _
  have hint : Integrable (Function.uncurry fun (u : Sph 4) (z : Sph 2) =>
      ((z : Amb 2) 0 * (u : Amb 4) 0 + (z : Amb 2) 1 * (u : Amb 4) 1) ^ (2 * k)) ((omega 4).prod (omega 2)) :=
    integrable_of_continuous_compact _ hF
  have hswap := integral_integral_swap hint
  have hL : ∀ u : Sph 4, ∫ z : Sph 2, ((z : Amb 2) 0 * (u : Amb 4) 0 + (z : Amb 2) 1 * (u : Amb 4) 1) ^ (2 * k)
      ∂(omega 2) = ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ^ k * muMom 2 (2 * k) := by
    intro u
    rw [← hnu u, ← sphere_moment (by norm_num) (wu u) (2 * k)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [hin2]
  have hR : ∀ z : Sph 2, ∫ u : Sph 4, ((z : Amb 2) 0 * (u : Amb 4) 0 + (z : Amb 2) 1 * (u : Amb 4) 1) ^ (2 * k)
      ∂(omega 4) = muMom 4 (2 * k) := by
    intro z
    have h := sphere_moment (N := 4) (by norm_num) (wz z) (2 * k)
    rw [hnz z, one_pow, one_mul] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [hin4]
  simp only [hL, hR, integral_mul_const] at hswap
  have hc1 : ∫ _ : Sph 2, muMom 4 (2 * k) ∂(omega 2) = muMom 4 (2 * k) := by simp
  rw [hc1] at hswap
  have hpos : 0 < muMom 4 (2 * k) := muMom_even_pos (by norm_num) k
  rw [muMom_two_four] at hswap
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have key : (∫ u : Sph 4, ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ^ k ∂(omega 4)) * ((k : ℝ) + 1) = 1 := by
    have h1 : ((∫ u : Sph 4, ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ^ k ∂(omega 4)) * ((k : ℝ) + 1) - 1) *
        muMom 4 (2 * k) = 0 := by linear_combination hswap
    have := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hpos)
    linarith
  rw [eq_div_iff hk]
  exact key

/-- ∫_{S³} p(u₀² + u₁²) = ∫₀¹ p for a polynomial p -/
theorem sphere4_poly (p : Polynomial ℝ) :
    ∫ u : Sph 4, p.eval ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ∂(omega 4) = ∫ r in (0 : ℝ)..1, p.eval r := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  simp only [Polynomial.eval_eq_sum_range]
  have hc : ∀ i : ℕ, Continuous fun u : Sph 4 => p.coeff i * ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) ^ i := fun i =>
    continuous_const.mul ((((continuous_coord (N := 4) 0).pow 2).add ((continuous_coord (N := 4) 1).pow 2)).pow i)
  rw [integral_finset_sum _ fun i _ => integrable_of_continuous_compact _ (hc i),
    intervalIntegral.integral_finset_sum fun i _ => Continuous.intervalIntegrable (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, intervalIntegral.integral_const_mul, sphere4_moment_sq, integral_pow]
  simp

/-! ### The Chebyshev product formula -/

theorem Ucheb_eq_U (l : ℕ) (t : ℝ) : Ucheb l t = (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases l with _ | _ | n
    · simp [Ucheb_zero, Polynomial.Chebyshev.U_zero]
    · simp [Ucheb_one, Polynomial.Chebyshev.U_one]
    · rw [Ucheb_succ_succ, ih (n + 1) (by omega), ih n (by omega)]
      have h := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
      have e1 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [e1, e2, h]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]

theorem Ucheb_one_val : ∀ l : ℕ, Ucheb l 1 = (l : ℝ) + 1
  | 0 => by simp [Ucheb_zero]
  | 1 => by norm_num [Ucheb_one]
  | n + 2 => by
    rw [Ucheb_succ_succ, Ucheb_one_val (n + 1), Ucheb_one_val n]
    push_cast
    ring

theorem Ucheb_neg : ∀ (l : ℕ) (t : ℝ), Ucheb l (-t) = (-1) ^ l * Ucheb l t
  | 0, t => by simp [Ucheb_zero]
  | 1, t => by simp [Ucheb_one]
  | n + 2, t => by
    rw [Ucheb_succ_succ, Ucheb_succ_succ, Ucheb_neg (n + 1) t, Ucheb_neg n t]
    ring

theorem exists_angle {a0 a1 : ℝ} (h : a0 ^ 2 + a1 ^ 2 = 1) : ∃ α : ℝ, Real.cos α = a0 ∧ Real.sin α = a1 := by
  have h1 : -1 ≤ a0 := by nlinarith [sq_nonneg a1, sq_nonneg (a0 + 1)]
  have h2 : a0 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg (a0 - 1)]
  have hs : Real.sin (Real.arccos a0) = |a1| := by
    rw [Real.sin_arccos, show 1 - a0 ^ 2 = a1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 a1 with ha | ha
  · exact ⟨Real.arccos a0, Real.cos_arccos h1 h2, by rw [hs, abs_of_nonneg ha]⟩
  · exact ⟨-Real.arccos a0, by rw [Real.cos_neg, Real.cos_arccos h1 h2], by rw [Real.sin_neg, hs, abs_of_neg ha, neg_neg]⟩

/-- ★ ∫₀¹ U_l(a₀b₀ + a₁b₁(2r-1)) dr = U_l(a₀) U_l(b₀)/(l+1) on the unit circle -/
theorem Ucheb_product_integral (l : ℕ) {a0 a1 b0 b1 : ℝ} (ha : a0 ^ 2 + a1 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 = 1) :
    ∫ r in (0 : ℝ)..1, Ucheb l (a0 * b0 + a1 * b1 * (2 * r - 1)) = Ucheb l a0 * Ucheb l b0 / ((l : ℝ) + 1) := by
  obtain ⟨α, hca, hsa⟩ := exists_angle ha
  obtain ⟨β, hcb, hsb⟩ := exists_angle hb
  subst hca hsa hcb hsb
  have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
  by_cases hS : Real.sin α * Real.sin β = 0
  · -- the integrand is constant
    have e : ∀ r : ℝ, Ucheb l (Real.cos α * Real.cos β + Real.sin α * Real.sin β * (2 * r - 1)) =
        Ucheb l (Real.cos α * Real.cos β) := fun r => by rw [hS, zero_mul, add_zero]
    simp only [e, intervalIntegral.integral_const, sub_zero, one_smul]
    rcases mul_eq_zero.mp hS with h | h
    · have hc : Real.cos α = 1 ∨ Real.cos α = -1 := by
        have := Real.sin_sq_add_cos_sq α
        rw [h] at this
        have h' : (Real.cos α - 1) * (Real.cos α + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp h' with h1 | h1
        · left; linarith
        · right; linarith
      rcases hc with hc | hc
      · rw [eq_div_iff hl, hc, one_mul, Ucheb_one_val]
        ring
      · rw [eq_div_iff hl, hc, neg_one_mul, Ucheb_neg, Ucheb_neg, Ucheb_one_val]
        ring
    · have hc : Real.cos β = 1 ∨ Real.cos β = -1 := by
        have := Real.sin_sq_add_cos_sq β
        rw [h] at this
        have h' : (Real.cos β - 1) * (Real.cos β + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp h' with h1 | h1
        · left; linarith
        · right; linarith
      rcases hc with hc | hc
      · rw [eq_div_iff hl, hc, mul_one, Ucheb_one_val]
      · rw [eq_div_iff hl, hc, mul_neg_one, Ucheb_neg, Ucheb_neg, Ucheb_one_val]
        ring
  · -- the fundamental theorem of calculus with T_{l+1}' = (l+1) U_l
    set A := Real.cos α * Real.cos β with hA
    set S := Real.sin α * Real.sin β with hS'
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun r => (Polynomial.Chebyshev.T ℝ ((l : ℤ) + 1)).eval (A + S * (2 * r - 1)) / (2 * S * ((l : ℝ) + 1)))
        (Ucheb l (A + S * (2 * r - 1))) r := by
      intro r _
      have h1 : HasDerivAt (fun r : ℝ => A + S * (2 * r - 1)) (S * 2) r := by
        have := ((hasDerivAt_id r).const_mul 2).sub_const 1
        simpa using (this.const_mul S).const_add A
      have h2 := ((Polynomial.Chebyshev.T ℝ ((l : ℤ) + 1)).hasDerivAt (A + S * (2 * r - 1))).comp r h1
      have h3 := h2.div_const (2 * S * ((l : ℝ) + 1))
      refine h3.congr_deriv ?_
      rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul, Ucheb_eq_U,
        show ((l : ℤ) + 1 - 1) = (l : ℤ) by ring]
      simp only [Polynomial.eval_intCast]
      push_cast
      field_simp
    have hcont : Continuous fun r : ℝ => Ucheb l (A + S * (2 * r - 1)) := by
      simp only [Ucheb_eq_U]
      exact (Polynomial.continuous _).comp (continuous_const.add (continuous_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have e1 : A + S * (2 * 1 - 1) = Real.cos (α - β) := by rw [Real.cos_sub]; ring
    have e0 : A + S * (2 * 0 - 1) = Real.cos (α + β) := by rw [Real.cos_add]; ring
    simp only [e1, e0, Polynomial.Chebyshev.T_real_cos]
    have hUa := Polynomial.Chebyshev.U_real_cos α (l : ℤ)
    have hUb := Polynomial.Chebyshev.U_real_cos β (l : ℤ)
    rw [← Ucheb_eq_U] at hUa hUb
    push_cast at hUa hUb ⊢
    rw [show ((l : ℝ) + 1) * (α - β) = ((l : ℝ) + 1) * α - ((l : ℝ) + 1) * β by ring,
      show ((l : ℝ) + 1) * (α + β) = ((l : ℝ) + 1) * α + ((l : ℝ) + 1) * β by ring, Real.cos_sub, Real.cos_add,
      ← hUa, ← hUb]
    field_simp
    ring

/-! ### The character at N = 4 -/

theorem sum_sq_qOf (a : Sph 4) : (qOf a).re ^ 2 + (qOf a).imI ^ 2 + (qOf a).imJ ^ 2 + (qOf a).imK ^ 2 = 1 := by
  have h : (a : Amb 4) 0 ^ 2 + (a : Amb 4) 1 ^ 2 + (a : Amb 4) 2 ^ 2 + (a : Amb 4) 3 ^ 2 = 1 := by
    have h0 := norm_eq_of_mem_sphere a
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h0
    simpa only [Real.norm_eq_abs, sq_abs] using h0
  exact h

/-- for a, b ∈ ℝ + ℝi -/
theorem trZ_qRot_torus (l : ℕ) (a b : Sph 4) (ha : (qOf a).imJ = 0 ∧ (qOf a).imK = 0)
    (hb : (qOf b).imJ = 0 ∧ (qOf b).imK = 0) : trZ 4 l (qRot a b) = Ucheb l (qOf a).re * Ucheb l (qOf b).re := by
  have hA : (qOf a).re ^ 2 + (qOf a).imI ^ 2 = 1 := by have := sum_sq_qOf a; rw [ha.1, ha.2] at this; linarith
  have hB : (qOf b).re ^ 2 + (qOf b).imI ^ 2 = 1 := by have := sum_sq_qOf b; rw [hb.1, hb.2] at this; linarith
  set A := (qOf a).re * (qOf b).re
  set B := (qOf a).imI * (qOf b).imI
  set p : Polynomial ℝ := Polynomial.C ((l : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (l : ℤ)).comp
    (Polynomial.C (A - B) + Polynomial.C (2 * B) * Polynomial.X) with hp
  have hpe : ∀ r : ℝ, p.eval r = ((l : ℝ) + 1) * Ucheb l (A + B * (2 * r - 1)) := by
    intro r
    rw [hp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Ucheb_eq_U]
    congr 2
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have e : ∀ u : Sph 4, zonal 4 l u (rotS (qRot a b) u) = p.eval ((u : Amb 4) 0 ^ 2 + (u : Amb 4) 1 ^ 2) := by
    intro u
    rw [zonal_four, dot_qRot_torus a b ha hb u, hpe]
  unfold trZ
  simp only [e]
  rw [sphere4_poly]
  simp only [hpe]
  rw [intervalIntegral.integral_const_mul, Ucheb_product_integral l hA hB]
  have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- ★ tr(u ↦ a u b̄ | H_l(S³)) = U_l(re a) U_l(re b) -/
theorem trZ_qRot (l : ℕ) (a b : Sph 4) : trZ 4 l (qRot a b) = Ucheb l ((a : Amb 4) 0) * Ucheb l ((b : Amb 4) 0) := by
  obtain ⟨c, hc, hcJ, hcK⟩ := exists_conj_torus (qOf a)
  obtain ⟨d, hd, hdJ, hdK⟩ := exists_conj_torus (qOf b)
  have hconj := qRot_conj a b (sOf c hc) (sOf d hd)
  rw [← trZ_conj 4 l (qRot a b) (qRot (sOf c hc) (sOf d hd)), hconj, trZ_qRot_torus]
  · rw [qOf_sOf, qOf_sOf, qOf_sOf, qOf_sOf, re_conj c _ hc, re_conj d _ hd]
    rfl
  · rw [qOf_sOf, qOf_sOf]
    exact ⟨hcJ, hcK⟩
  · rw [qOf_sOf, qOf_sOf]
    exact ⟨hdJ, hdK⟩

/-- ∫_{S³} Π_τ U_{s τ}(re a) = [adm s] -/
theorem int_prod_Ucheb (s : Fin 3 → ℕ) :
    ∫ a : Sph 4, ∏ τ, Ucheb (s τ) ((a : Amb 4) 0) ∂(omega 4) = if adm (s 0) (s 1) (s 2) then 1 else 0 := by
  have h := inner_four_adm (s 0) (s 1) (s 2) one4
  have hdot : ∀ a : Sph 4, dot one4 a = (a : Amb 4) 0 := by
    intro a
    show @inner ℝ (Amb 4) _ (qE 1) (a : Amb 4) = _
    rw [show (a : Amb 4) = qE (qOf a) from (qE.apply_symm_apply _).symm, LinearIsometryEquiv.inner_map_map,
      Quaternion.inner_def]
    simp only [one_mul, Quaternion.re_star, qE_apply_zero]
  have e : ∀ a : Sph 4, zonal 4 (s 0) one4 a * zonal 4 (s 1) one4 a * zonal 4 (s 2) one4 a =
      (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) * ∏ τ, Ucheb (s τ) ((a : Amb 4) 0) := by
    intro a
    rw [zonal_four, zonal_four, zonal_four, hdot, Fin.prod_univ_three]
    ring
  simp only [e, integral_const_mul] at h
  have hpos : (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) ≠ 0 := by positivity
  split_ifs at h ⊢ with hadm
  · field_simp at h
    nlinarith [h]
  · exact (mul_eq_zero.mp h).resolve_left hpos

theorem int_trS_qRot (s : Fin 3 → ℕ) :
    ∫ p, trS 4 s (qRot p.1 p.2) ∂((omega 4).prod (omega 4)) = if adm (s 0) (s 1) (s 2) then 1 else 0 := by
  have e : ∀ p : Sph 4 × Sph 4, trS 4 s (qRot p.1 p.2) =
      (∏ τ, Ucheb (s τ) ((p.1 : Amb 4) 0)) * ∏ τ, Ucheb (s τ) ((p.2 : Amb 4) 0) := by
    intro p
    rw [trS_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ => trZ_qRot (s τ) p.1 p.2
  simp only [e]
  rw [integral_prod_mul (fun a : Sph 4 => ∏ τ, Ucheb (s τ) ((a : Amb 4) 0))
    (fun b : Sph 4 => ∏ τ, Ucheb (s τ) ((b : Amb 4) 0)), int_prod_Ucheb]
  split_ifs <;> simp

/-! ### Multiplicity one at N = 4 -/

theorem card_bound4 (s : Fin 3 → ℕ) {n : ℕ} (F : Fin n → Lp ℝ 2 (mu3 4)) (hF : Orthonormal ℝ F)
    (hW : ∀ j, F j ∈ Hinv 4 ∧ PiS 4 s (F j) = F j) : (n : ℝ) ≤ if adm (s 0) (s 1) (s 2) then 1 else 0 := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have h := card_le_int_trS ((omega 4).prod (omega 4)) (by norm_num) s (fun g => qRot g.1 g.2) continuous_qRot
    (fun g h => (qDiv g.1 h.1, qDiv g.2 h.2)) (fun g h u => qRot_symm_qRot g.1 g.2 h.1 h.2 u)
    (fun g => (mp_qDiv g.1).prod (mp_qDiv g.2)) F hF hW
  rwa [int_trS_qRot] at h

theorem Theta4_eq_zero_of_not_adm (s : Fin 3 → ℕ) (h : ¬ adm (s 0) (s 1) (s 2)) : Theta 4 s = 0 := by
  have e : s = ![s 0, s 1, s 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e, Theta_N4, if_neg h]

/-- ★ T4 at N = 4: the O(4)-invariant vectors of H_s lie on the line through e_s -/
theorem MO4 (s : Fin 3 → ℕ) {F : Lp ℝ 2 (mu3 4)} (hF : F ∈ Hinv 4) (hPF : PiS 4 s F = F) :
    F = ⟪eS 4 s, F⟫_ℝ • eS 4 s := by
  by_cases hadm : adm (s 0) (s 1) (s 2)
  · refine eq_smul_eS_of_card (by norm_num) s (Theta4_pos_of_adm s hadm).ne' (fun n F hF hW => ?_) hF hPF
    have := card_bound4 s F hF hW
    rw [if_pos hadm] at this
    exact_mod_cast this
  · have h0 : F = 0 := by
      refine eq_zero_of_card s (fun n F hF hW => ?_) hF hPF
      have := card_bound4 s F hF hW
      rw [if_neg hadm] at this
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg n) : (n : ℝ) = 0)
    rw [h0, inner_zero_right, zero_smul]

theorem hRec4_i_holds (L : ℕ) : hRec4_i L :=
  PL_eq_sum_of_MO (by norm_num) (fun s _ hF hPF => MO4 s hF hPF) Theta4_eq_zero_of_not_adm L

theorem hAdmVanish4_holds : hAdmVanish 4 :=
  hAdmVanish_of_MO (by norm_num) (fun s _ hF hPF => MO4 s hF hPF) Theta4_eq_zero_of_not_adm

end G2S4a
