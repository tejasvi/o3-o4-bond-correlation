/-
G2S4a.RecD (Phase 3 stage D, §3, D7): T8, part (ii) of hRecoupling3 from T7. The vertical matrix
element between e_s and e_s' is the hub expansion of Hub3 with s and s' exchanged (hub (s0, b2, s'2), as in the replay);
by T7 each hub term is a product of two tetrahedra at N = 3. The 3j(000) of the hub appears squared and cancels Θ of the
hub; those of s and s' cancel the norms of I_s, I_s' together with the signs of eS3; the four outer ones and the two 6j
symbols (tetrahedral symmetries of sixjInt) are the replay's g3 and sixj factors; the signs agree by the parities of
the nonzero 3j(000).
-/
import G2S4a.Hub3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-! ### Symmetries of the 3j(000) and of the 6j symbol -/

theorem three0Sq_swap12 (p q r : ℕ) : G2Num.SixJ.three0Sq q p r = G2Num.SixJ.three0Sq p q r := by
  unfold G2Num.SixJ.three0Sq
  rw [show q + p + r = p + q + r by ring]
  by_cases h : (p + q + r) % 2 = 0 ∧ p ≤ q + r ∧ q ≤ p + r ∧ r ≤ p + q
  · rw [if_pos h, if_pos ⟨h.1, by omega, by omega, by omega⟩]
    ring
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by omega, by omega, by omega⟩)]

theorem three0R_swap12 (x y z : ℕ) : three0R y x z = three0R x y z := by
  unfold three0R
  rw [three0Sq_swap12, show y + x + z = x + y + z by ring]

theorem three0R_swap23 (x y z : ℕ) : three0R x z y = three0R x y z := by
  unfold three0R
  rw [← three0Sq_swap23, show x + z + y = x + y + z by ring]

theorem three0R_ne_zero {x y z : ℕ} (h : three0R x y z ≠ 0) :
    (x + y + z) % 2 = 0 ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y := by
  by_contra hc
  apply h
  unfold three0R G2Num.SixJ.three0Sq
  rw [if_neg hc]
  simp

theorem sixj_T1 (p a0 a1 a2 b0 g : ℕ) :
    G2Num.SixJ.sixjInt p a0 b0 a2 g a1 = G2Num.SixJ.sixjInt a0 a1 a2 g b0 p := by
  conv_lhs => rw [G2Num.SixJ.sixjInt_swap23, G2Num.SixJ.sixjInt_swap13, G2Num.SixJ.sixjInt_flip23]

theorem sixj_T2 (q b1 g b0 a2 b2 : ℕ) :
    G2Num.SixJ.sixjInt q b1 g b0 a2 b2 = G2Num.SixJ.sixjInt g a2 b0 b2 b1 q := by
  conv_lhs => rw [G2Num.SixJ.sixjInt_swap13, G2Num.SixJ.sixjInt_flip23]

/-! ### One hub term -/

theorem hub3_alg (rp rq rg ra0 ra1 ra2 rb0 rb1 rb2 As As' Ah σs σs' σh ε1 ε2 ε3 ε4 t1 t2 t3 t4 X1 X2
    sqs sqs' Th T1 T2 g3a g3b g3c g3d : ℝ)
    (hrp : rp ≠ 0) (hrq : rq ≠ 0) (hrg : rg ≠ 0) (hra0 : ra0 ≠ 0) (hra1 : ra1 ≠ 0) (hra2 : ra2 ≠ 0)
    (hrb0 : rb0 ≠ 0) (hrb1 : rb1 ≠ 0) (hrb2 : rb2 ≠ 0) (hAs : As ≠ 0) (hAs' : As' ≠ 0) (hAh : Ah ≠ 0)
    (hsqs : sqs = rb0 * rb1 * rb2 * As) (hsqs' : sqs' = ra0 * ra1 * ra2 * As')
    (hTh : Th = rb0 ^ 2 * rg ^ 2 * ra2 ^ 2 * Ah ^ 2)
    (hT1 : T1 = ε1 * (rp ^ 2 * ra0 ^ 2 * rb0 ^ 2 * ra2 ^ 2 * rg ^ 2 * ra1 ^ 2) *
      (t1 * t2 * (σs' * As') * (σh * Ah)) * X1)
    (hT2 : T2 = ε2 * (rq ^ 2 * rb1 ^ 2 * rg ^ 2 * rb0 ^ 2 * ra2 ^ 2 * rb2 ^ 2) *
      (t3 * t4 * (σs * As) * (σh * Ah)) * X2)
    (ha : g3a = ra0 * rp * rb0 * t1) (hb : g3b = ra1 * rp * rg * t2) (hc : g3c = rg * rq * rb1 * t3)
    (hd : g3d = ra2 * rq * rb2 * t4)
    (hσ : σs * σs' * (σs' * σs) * (σh * σh) * (ε1 * ε2) = ε3 * ε4) :
    σs * σs' * ((sqs')⁻¹ * (sqs)⁻¹ * (T1 * T2 / Th)) = (ε3 * g3a * g3b * X1) * (ε4 * g3c * g3d * X2) := by
  have hsq_ne : sqs ≠ 0 := by rw [hsqs]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hrb0 hrb1) hrb2) hAs
  have hsq'_ne : sqs' ≠ 0 := by rw [hsqs']; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hra0 hra1) hra2) hAs'
  have hTh_ne : Th ≠ 0 := by
    rw [hTh]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hrb0) (pow_ne_zero 2 hrg)) (pow_ne_zero 2 hra2))
      (pow_ne_zero 2 hAh)
  rw [show σs * σs' * ((sqs')⁻¹ * (sqs)⁻¹ * (T1 * T2 / Th)) = σs * σs' * (T1 * T2) / (sqs' * sqs * Th) by
    field_simp, div_eq_iff (mul_ne_zero (mul_ne_zero hsq'_ne hsq_ne) hTh_ne)]
  subst hsqs hsqs' hTh hT1 hT2 ha hb hc hd
  linear_combination ((rp ^ 2 * ra0 ^ 2 * rb0 ^ 2 * ra2 ^ 2 * rg ^ 2 * ra1 ^ 2) *
    (rq ^ 2 * rb1 ^ 2 * rg ^ 2 * rb0 ^ 2 * ra2 ^ 2 * rb2 ^ 2) * (t1 * t2 * t3 * t4) * (X1 * X2) * (As' * As * Ah ^ 2)) * hσ

theorem sqrt_two_mul_add_one_pos (x : ℕ) : 0 < Real.sqrt (2 * (x : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)

theorem sq_sqrt_two (x : ℕ) : Real.sqrt (2 * (x : ℝ) + 1) ^ 2 = 2 * (x : ℝ) + 1 := Real.sq_sqrt (by positivity)

theorem g3_eq (x y z : ℕ) : g3 three0R x y z =
    Real.sqrt (2 * (x : ℝ) + 1) * Real.sqrt (2 * (y : ℝ) + 1) * Real.sqrt (2 * (z : ℝ) + 1) * three0R x y z := by
  unfold g3
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]

theorem sqrt_Theta3 (s : Fin 3 → ℕ) : Real.sqrt (Theta 3 s) =
    Real.sqrt (2 * (s 0 : ℝ) + 1) * Real.sqrt (2 * (s 1 : ℝ) + 1) * Real.sqrt (2 * (s 2 : ℝ) + 1) *
      Real.sqrt (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ) := by
  rw [Theta_N3, Real.sqrt_mul (by have := three0Sq_nonneg_real (s 0) (s 1) (s 2); positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]

theorem three0R_eq_sign (x y z : ℕ) :
    three0R x y z = (-1) ^ ((x + y + z) / 2) * Real.sqrt (G2Num.SixJ.three0Sq x y z : ℝ) := rfl

theorem sixjInt_hub_zero {a0 a1 a2 g b0 p : ℕ} (h : ¬ (g ≤ b0 + a2 ∧ b0 ≤ g + a2 ∧ a2 ≤ g + b0)) :
    G2Num.SixJ.sixjInt a0 a1 a2 g b0 p = 0 := by
  unfold G2Num.SixJ.sixjInt
  rw [if_neg]
  rintro ⟨_, _, _, ⟨_, h1, h2, h3⟩⟩
  exact h ⟨by omega, by omega, by omega⟩

/-- ★ one hub term of the vertical matrix element at N = 3, under T7 -/
theorem hub3_term (hT : ∀ j1 j2 j3 j4 j5 j6 : ℕ, tet 3 j1 j2 j3 j4 j5 j6 = rhs7 j1 j2 j3 j4 j5 j6)
    {s s' : Fin 3 → ℕ} (hs : adm (s 0) (s 1) (s 2)) (hs' : adm (s' 0) (s' 1) (s' 2)) (p q g : ℕ) :
    (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
      ((Real.sqrt (Theta 3 s'))⁻¹ * (Real.sqrt (Theta 3 s))⁻¹ *
        (tet 3 p (s' 0) (s 0) (s' 2) g (s' 1) * tet 3 q (s 1) g (s 0) (s' 2) (s 2) / Theta 3 ![s 0, g, s' 2])) =
    ((-1) ^ (s 0 + s' 1) * g3 three0R (s' 0) p (s 0) * g3 three0R (s' 1) p g *
        G2Num.SixJ.sixjInt (s' 0) (s' 1) (s' 2) g (s 0) p) *
      ((-1) ^ (s 0 + s 2 + s' 2) * g3 three0R g q (s 1) * g3 three0R (s' 2) q (s 2) *
        G2Num.SixJ.sixjInt g (s' 2) (s 0) (s 2) (s 1) q) := by
  -- the permuted 3j(000)
  have e1 : three0R p (s' 0) (s 0) = three0R (s' 0) p (s 0) := three0R_swap12 _ _ _
  have e2 : three0R p g (s' 1) = three0R (s' 1) p g := by rw [three0R_swap23, three0R_swap12]
  have e3 : three0R (s' 2) (s' 0) (s' 1) = three0R (s' 0) (s' 1) (s' 2) := by rw [three0R_swap12, three0R_swap23]
  have e4 : three0R (s' 2) g (s 0) = three0R (s 0) g (s' 2) := by
    rw [three0R_swap23, three0R_swap12, three0R_swap23]
  have e5 : three0R q (s 1) g = three0R g q (s 1) := by rw [three0R_swap23, three0R_swap12]
  have e6 : three0R q (s' 2) (s 2) = three0R (s' 2) q (s 2) := three0R_swap12 _ _ _
  have e7 : three0R (s 0) (s' 2) g = three0R (s 0) g (s' 2) := three0R_swap23 _ _ _
  rw [g3_eq, g3_eq, g3_eq, g3_eq]
  have hT1 := hT p (s' 0) (s 0) (s' 2) g (s' 1)
  have hT2 := hT q (s 1) g (s 0) (s' 2) (s 2)
  unfold rhs7 at hT1 hT2
  rw [e1, e2, e3, e4, sixj_T1] at hT1
  rw [e5, e6, e7, sixj_T2] at hT2
  set t1 := three0R (s' 0) p (s 0) with ht1
  set t2 := three0R (s' 1) p g with ht2
  set t3 := three0R g q (s 1) with ht3
  set t4 := three0R (s' 2) q (s 2) with ht4
  set X1 := G2Num.SixJ.sixjInt (s' 0) (s' 1) (s' 2) g (s 0) p with hX1
  set X2 := G2Num.SixJ.sixjInt g (s' 2) (s 0) (s 2) (s 1) q with hX2
  rw [hT1, hT2]
  -- the zero cases
  by_cases hz : t1 = 0 ∨ t2 = 0 ∨ t3 = 0 ∨ t4 = 0
  · rcases hz with h | h | h | h <;> rw [h] <;> ring
  push_neg at hz
  obtain ⟨n1, n2, n3, n4⟩ := hz
  have p1 := three0R_ne_zero n1
  have p2 := three0R_ne_zero n2
  have p3 := three0R_ne_zero n3
  have p4 := three0R_ne_zero n4
  obtain ⟨⟨k, hk⟩, s1a, s1b, s1c⟩ := hs
  obtain ⟨⟨k', hk'⟩, s2a, s2b, s2c⟩ := hs'
  have hpar : (s 0 + g + s' 2) % 2 = 0 := by omega
  by_cases htri : g ≤ s 0 + s' 2 ∧ s 0 ≤ g + s' 2 ∧ s' 2 ≤ g + s 0
  · -- the main case
    have hAh : 0 < G2Num.SixJ.three0Sq (s 0) g (s' 2) := three0Sq_pos ⟨Nat.even_iff.mpr hpar, by omega, by omega, by omega⟩
    have hAs : 0 < G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) := three0Sq_pos ⟨⟨k, hk⟩, s1a, s1b, s1c⟩
    have hAs' : 0 < G2Num.SixJ.three0Sq (s' 0) (s' 1) (s' 2) := three0Sq_pos ⟨⟨k', hk'⟩, s2a, s2b, s2c⟩
    have hsq0 := sq_sqrt_two (s 0); have hsq1 := sq_sqrt_two (s 1); have hsq2 := sq_sqrt_two (s 2)
    have hsq3 := sq_sqrt_two (s' 0); have hsq4 := sq_sqrt_two (s' 1); have hsq5 := sq_sqrt_two (s' 2)
    have hsq6 := sq_sqrt_two p; have hsq7 := sq_sqrt_two q; have hsq8 := sq_sqrt_two g
    have hAh2 : Real.sqrt (G2Num.SixJ.three0Sq (s 0) g (s' 2) : ℝ) ^ 2 = (G2Num.SixJ.three0Sq (s 0) g (s' 2) : ℝ) :=
      Real.sq_sqrt (three0Sq_nonneg_real _ _ _)
    refine hub3_alg (Real.sqrt (2 * (p : ℝ) + 1)) (Real.sqrt (2 * (q : ℝ) + 1)) (Real.sqrt (2 * (g : ℝ) + 1))
      (Real.sqrt (2 * (s' 0 : ℝ) + 1)) (Real.sqrt (2 * (s' 1 : ℝ) + 1)) (Real.sqrt (2 * (s' 2 : ℝ) + 1))
      (Real.sqrt (2 * (s 0 : ℝ) + 1)) (Real.sqrt (2 * (s 1 : ℝ) + 1)) (Real.sqrt (2 * (s 2 : ℝ) + 1))
      (Real.sqrt (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ)) (Real.sqrt (G2Num.SixJ.three0Sq (s' 0) (s' 1) (s' 2) : ℝ))
      (Real.sqrt (G2Num.SixJ.three0Sq (s 0) g (s' 2) : ℝ))
      _ _ ((-1 : ℝ) ^ ((s 0 + g + s' 2) / 2)) ((-1 : ℝ) ^ (p + s' 0 + s 0 + s' 2 + g + s' 1))
      ((-1 : ℝ) ^ (q + s 1 + g + s 0 + s' 2 + s 2)) _ _ t1 t2 t3 t4 X1 X2 _ _ _ _ _ _ _ _ _
      (sqrt_two_mul_add_one_pos p).ne' (sqrt_two_mul_add_one_pos q).ne' (sqrt_two_mul_add_one_pos g).ne'
      (sqrt_two_mul_add_one_pos _).ne' (sqrt_two_mul_add_one_pos _).ne' (sqrt_two_mul_add_one_pos _).ne'
      (sqrt_two_mul_add_one_pos _).ne' (sqrt_two_mul_add_one_pos _).ne' (sqrt_two_mul_add_one_pos _).ne'
      (Real.sqrt_pos.mpr (by exact_mod_cast hAs)).ne' (Real.sqrt_pos.mpr (by exact_mod_cast hAs')).ne'
      (Real.sqrt_pos.mpr (by exact_mod_cast hAh)).ne' (sqrt_Theta3 s) (sqrt_Theta3 s') ?_ ?_ ?_ rfl rfl rfl rfl ?_
    · rw [Theta_N3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hsq0, hsq8, hsq5, hAh2]
    · rw [three0R_eq_sign (s' 0) (s' 1) (s' 2), three0R_eq_sign (s 0) g (s' 2), hsq6, hsq3, hsq0, hsq5, hsq8, hsq4]
      ring
    · rw [three0R_eq_sign (s 0) (s 1) (s 2), three0R_eq_sign (s 0) g (s' 2), hsq7, hsq1, hsq8, hsq0, hsq5, hsq2]
      ring
    · set σs := (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) with hσs
      set σs' := (-1 : ℝ) ^ ((s' 0 + s' 1 + s' 2) / 2) with hσs'
      set σh := (-1 : ℝ) ^ ((s 0 + g + s' 2) / 2) with hσh
      set ε1 := (-1 : ℝ) ^ (p + s' 0 + s 0 + s' 2 + g + s' 1) with hε1
      set ε2 := (-1 : ℝ) ^ (q + s 1 + g + s 0 + s' 2 + s 2) with hε2
      have m1 : σs * σs = 1 := by rw [hσs, ← mul_pow]; norm_num
      have m2 : σs' * σs' = 1 := by rw [hσs', ← mul_pow]; norm_num
      have m3 : σh * σh = 1 := by rw [hσh, ← mul_pow]; norm_num
      have hpe : ε1 * ε2 = (-1) ^ (s 0 + s' 1) * (-1) ^ (s 0 + s 2 + s' 2) := by
        rw [hε1, hε2, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
          neg_one_pow_eq_pow_mod_two (n := s 0 + s' 1 + (s 0 + s 2 + s' 2))]
        congr 1
        omega
      linear_combination (σs' * σs' * (σh * σh) * (ε1 * ε2)) * m1 + (σh * σh * (ε1 * ε2)) * m2 + (ε1 * ε2) * m3 + hpe
  · -- the hub triangle fails: both sides vanish
    have hX : X1 = 0 := sixjInt_hub_zero (fun h => htri ⟨h.1, h.2.1, h.2.2⟩)
    have h0 : three0R (s 0) g (s' 2) = 0 := by
      by_contra hne
      have := three0R_ne_zero hne
      exact htri ⟨by omega, by omega, by omega⟩
    rw [hX, h0]
    ring

/-! ### Part (ii) of hRecoupling3 -/

/-- ⟪e_s', Π_p Π_q e_s⟫ at N = 3 through the hub (s0, b2, s'2), under T7 -/
theorem inner_eS3_Zpq (hT : ∀ j1 j2 j3 j4 j5 j6 : ℕ, tet 3 j1 j2 j3 j4 j5 j6 = rhs7 j1 j2 j3 j4 j5 j6)
    {A p q : ℕ} (hp : p ≤ A) (hq : q ≤ A) {s s' : Fin 3 → ℕ} (hs : adm (s 0) (s 1) (s 2))
    (hs' : adm (s' 0) (s' 1) (s' 2)) :
    (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
      ⟪eS 3 s', mop (mu3 3) (Zpq 3 A p q) (eS 3 s)⟫_ℝ =
    ∑ g ∈ Finset.range (p + s' 1 + 1),
      ((-1) ^ (s 0 + s' 1) * g3 three0R (s' 0) p (s 0) * g3 three0R (s' 1) p g *
          G2Num.SixJ.sixjInt (s' 0) (s' 1) (s' 2) g (s 0) p) *
        ((-1) ^ (s 0 + s 2 + s' 2) * g3 three0R g q (s 1) * g3 three0R (s' 2) q (s 2) *
          G2Num.SixJ.sixjInt g (s' 2) (s 0) (s 2) (s 1) q) := by
  have hX : ⟪thetaFn 3 s', mop (mu3 3) (Zpq 3 A p q) (thetaFn 3 s)⟫_ℝ =
      ∫ x, thetaC 3 s' x * (zonal 3 p (x 0) (x 1) * zonal 3 q (x 1) (x 2) * thetaC 3 s x) ∂(mu3 3) := by
    rw [thetaFn, thetaFn, mop_toL2, inner_toL2_left]
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 3) (Zpq 3 A p q * thetaC 3 s)] with x hx
    rw [hx, ContinuousMap.mul_apply, Zpq_apply 3 A p q hp hq]
  have hsw : ∫ x, thetaC 3 s' x * (zonal 3 p (x 0) (x 1) * zonal 3 q (x 1) (x 2) * thetaC 3 s x) ∂(mu3 3) =
      ∫ x, thetaC 3 s x * (zonal 3 p (x 0) (x 1) * zonal 3 q (x 1) (x 2) * thetaC 3 s' x) ∂(mu3 3) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [eS, eS, map_smul, real_inner_smul_left, real_inner_smul_right, hX, hsw, integral_theta_Zpq_hub3 p q s' s]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hub3_term hT hs hs' p q g]
  ring

/-- ★ T8 from T7: part (ii) of hRecoupling3 -/
theorem hRec3_ii_of_tet3 (hT : ∀ j1 j2 j3 j4 j5 j6 : ℕ, tet 3 j1 j2 j3 j4 j5 j6 =
      (-1) ^ (j1 + j2 + j3 + j4 + j5 + j6) * ((2 * (j1 : ℝ) + 1) * (2 * (j2 : ℝ) + 1) * (2 * (j3 : ℝ) + 1) *
        (2 * (j4 : ℝ) + 1) * (2 * (j5 : ℝ) + 1) * (2 * (j6 : ℝ) + 1)) *
        three0R j1 j2 j3 * three0R j1 j5 j6 * three0R j4 j2 j6 * three0R j4 j5 j3 * G2Num.SixJ.sixjInt j1 j2 j3 j4 j5 j6)
    (L : ℕ) : hRec3_ii G2Num.SixJ.sixjInt three0R L := by
  have hT' : ∀ j1 j2 j3 j4 j5 j6 : ℕ, tet 3 j1 j2 j3 j4 j5 j6 = rhs7 j1 j2 j3 j4 j5 j6 := hT
  intro J hJ Lv cP cQ s hs s' hs'
  have hsa := (Finset.mem_filter.mp hs).2
  have hsa' := (Finset.mem_filter.mp hs').2
  have hb : ∀ τ, s τ ≤ L := fun τ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
    (Finset.mem_filter.mp hs).1 τ))
  have hb' : ∀ τ, s' τ ≤ L := fun τ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
    (Finset.mem_filter.mp hs').1 τ))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ → ℕ → ℝ, ∀ g p q, φ g p q =
      ((-1 : ℝ) ^ (s 0 + s' 1) * g3 three0R (s' 0) p (s 0) * g3 three0R (s' 1) p g *
          G2Num.SixJ.sixjInt (s' 0) (s' 1) (s' 2) g (s 0) p * cP p) *
        ((-1 : ℝ) ^ (s 0 + s 2 + s' 2) * g3 three0R g q (s 1) * g3 three0R (s' 2) q (s 2) *
          G2Num.SixJ.sixjInt g (s' 2) (s 0) (s 2) (s 1) q * cQ q) := ⟨_, fun _ _ _ => rfl⟩
  have hφA : ∀ g p q, p + s' 1 < g → φ g p q = 0 := by
    intro g p q hg
    have hz : three0R (s' 1) p g = 0 := by
      by_contra hne
      have := three0R_ne_zero hne
      omega
    rw [hφ, g3_eq (s' 1) p g, hz]
    ring
  have hφB : ∀ g p q, 2 * L < g → φ g p q = 0 := by
    intro g p q hg
    have hz : G2Num.SixJ.sixjInt (s' 0) (s' 1) (s' 2) g (s 0) p = 0 :=
      sixjInt_hub_zero (fun h => by have := hb 0; have := hb' 2; omega)
    rw [hφ, hz]
    ring
  have hL : ⟪eS3 s', (Khalf 3 J ∘L mop (mu3 3) (vertC 3 Lv cP cQ) ∘L Khalf 3 J) (eS3 s)⟫_ℝ =
      Real.sqrt (kS 3 J s') * Real.sqrt (kS 3 J s) *
        ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1), ∑ g ∈ Finset.range (Lv + 2 * L + 1), φ g p q := by
    have h1 : ⟪eS3 s', (Khalf 3 J ∘L mop (mu3 3) (vertC 3 Lv cP cQ) ∘L Khalf 3 J) (eS3 s)⟫_ℝ =
        (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) * vertMat 3 J Lv cP cQ s' s := by
      unfold eS3 vertMat
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h1, vertMat_eqN (by norm_num) hJ, inner_eS_mop_vertC]
    have h2 : ∀ p ∈ Finset.range (Lv + 1), ∀ q ∈ Finset.range (Lv + 1),
        (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
          ((cP p * cQ q) * ⟪eS 3 s', mop (mu3 3) (Zpq 3 Lv p q) (eS 3 s)⟫_ℝ) =
        ∑ g ∈ Finset.range (Lv + 2 * L + 1), φ g p q := by
      intro p hp q hq
      have hp' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hq' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hsub : Finset.range (p + s' 1 + 1) ⊆ Finset.range (Lv + 2 * L + 1) := fun g hg => by
        simp only [Finset.mem_range] at hg ⊢
        have := hb' 1
        omega
      rw [← Finset.sum_subset hsub fun g _ hg => hφA g p q (by simp only [Finset.mem_range] at hg; omega)]
      have e := inner_eS3_Zpq hT' hp' hq' hsa hsa'
      rw [show (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
          ((cP p * cQ q) * ⟪eS 3 s', mop (mu3 3) (Zpq 3 Lv p q) (eS 3 s)⟫_ℝ) =
          (cP p * cQ q) * ((-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
            ⟪eS 3 s', mop (mu3 3) (Zpq 3 Lv p q) (eS 3 s)⟫_ℝ) by ring, e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hφ]
      ring
    rw [show (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
        (Real.sqrt (kS 3 J s') * Real.sqrt (kS 3 J s) * ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1),
          (cP p * cQ q) * ⟪eS 3 s', mop (mu3 3) (Zpq 3 Lv p q) (eS 3 s)⟫_ℝ) =
        Real.sqrt (kS 3 J s') * Real.sqrt (kS 3 J s) * ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1),
          (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1) ^ ((s' 0 + s' 1 + s' 2) / 2) *
            ((cP p * cQ q) * ⟪eS 3 s', mop (mu3 3) (Zpq 3 Lv p q) (eS 3 s)⟫_ℝ) by
      simp only [Finset.mul_sum]
      ring_nf]
    congr 1
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h2 p hp q hq
  have hR : replayM3 G2Num.SixJ.sixjInt three0R J L Lv cP cQ s' s =
      Real.sqrt (kS 3 J s') * Real.sqrt (kS 3 J s) *
        ∑ g ∈ Finset.range (Lv + 2 * L + 1), ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1), φ g p q := by
    have hk : ∀ t : Fin 3 → ℕ, kConc 3 (t 0) J * kConc 3 (t 1) J * kConc 3 (t 2) J = kS 3 J t := fun t => by
      simp only [kS, Fin.prod_univ_three]
    have hsub : Finset.range (2 * L + 1) ⊆ Finset.range (Lv + 2 * L + 1) := fun g hg => by
      simp only [Finset.mem_range] at hg ⊢
      omega
    unfold replayM3
    rw [hk s', hk s, ← Finset.sum_subset hsub fun g _ hg => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero
      fun q _ => hφB g p q (by simp only [Finset.mem_range] at hg; omega)]
    congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hφ]
  have e : ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1), ∑ g ∈ Finset.range (Lv + 2 * L + 1), φ g p q =
      ∑ g ∈ Finset.range (Lv + 2 * L + 1), ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1), φ g p q := by
    calc _ = ∑ p ∈ Finset.range (Lv + 1), ∑ g ∈ Finset.range (Lv + 2 * L + 1), ∑ q ∈ Finset.range (Lv + 1), φ g p q :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hL, hR, e]

/-- ★ T8 -/
theorem hRec3_ii_holds (L : ℕ) : hRec3_ii G2Num.SixJ.sixjInt three0R L :=
  hRec3_ii_of_tet3 tet3_eq L

theorem hRecoupling3_holds (L : ℕ) : hRecoupling3 G2Num.SixJ.sixjInt three0R L :=
  hRecoupling3_of_ii (hRec3_ii_holds L)

end G2S4a
