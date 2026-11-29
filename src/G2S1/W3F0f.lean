/-
G2S1.W3F0f (W3d;: F0_lower, (C4) and (C5) with m0 = 0. (C4): p_4 ≤ p_2 from the gap of (E5)
and F(0) > 0 from F0_lower. (C5): λ_5 ≤ λ_4 ≤ λ_3 and λ_2² ≤ λ_1λ_4 bound the tail by (λ_4/λ_1)^m (‖Q_5ũ‖‖Q_5ũ'‖ + ‖ũ‖‖ε‖‖ũ'‖‖ε'‖)
≤ (λ_4/λ_1)^m J⁶, below (λ_3/λ_1)^m cF0 J⁴ (top-bottom pairs) and (λ_4/λ_1)^m (p_2 + p_4) ≥ (λ_4/λ_1)^m J²/130 (other pairs).
-/
import G2S1.W3F0e

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

/-- **F(0) ≥ cF0 J⁴ for every top-bottom pair** -/
theorem F0_lower (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ d : PairD, d.topBottom → cF0 N * J ^ 4 ≤ pl N J d 2 + pl N J d 4 + pl N J d 3 := by
  rcases hN with rfl | rfl
  · exact F0_N3 hJ hJ1
  · exact F0_N4 hJ hJ1

theorem unitN_ge (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) : J / 16 ≤ unitN N J := by
  rcases hN with rfl | rfl
  · rw [show unitN 3 J = Real.sqrt 3 * J / 18 from if_pos rfl]
    have h := mul_le_mul_of_nonneg_right sqrt3_bounds.1 hJ.le
    linarith
  · exact le_of_eq (if_neg (by norm_num)).symm

theorem sq_split {u : ℝ} (hu : 0 < u) (x y s : ℝ) (hs : s = 1 ∨ s = -1) :
    x * y = u ^ 2 * (s * x / u * (s * y / u)) := by
  have hu0 := hu.ne'
  have e : s * x / u * (s * y / u) = s * s * (x * y) / u ^ 2 := by ring
  rw [e, sign_sq s hs, one_mul, mul_div_assoc', mul_comm (u ^ 2) (x * y), mul_div_assoc, div_self (pow_ne_zero 2 hu0),
    mul_one]

/-- the coordinates s_2 â_2 and s_4 â_4 are ≥ (1 - 0.4J) units for every type, with the gap of (E5) for the top and bottom
types -/
theorem e5_lower (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∃ s2 s4 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧ ∀ (ty : EType) (i : ℕ),
      1 - 4 / 10 * J ≤ s2 * ahat N J ty i 2 / unitN N J ∧ 1 - 4 / 10 * J ≤ s4 * ahat N J ty i 4 / unitN N J ∧
      ((ty.isTop ∨ ty.isBot) → s4 * ahat N J ty i 4 / unitN N J ≤ s2 * ahat N J ty i 2 / unitN N J) := by
  obtain ⟨s2, s3, s4, hs2, hs3, hs4, hE⟩ := errE5 hN hJ hJ1
  have hcD : cDel N * J ≤ 4 / 10 * J := mul_le_mul_of_nonneg_right (by rcases hN with rfl | rfl <;> norm_num [cDel]) hJ.le
  have hcH : cDelH N * J ≤ 24 / 100 * J :=
    mul_le_mul_of_nonneg_right (by rcases hN with rfl | rfl <;> norm_num [cDelH]) hJ.le
  have hcM : 0 ≤ cDmd N * J := mul_nonneg (by rcases hN with rfl | rfl <;> norm_num [cDmd]) hJ.le
  refine ⟨s2, s4, hs2, hs4, fun ty i => ?_⟩
  obtain ⟨h1, -, -, h4⟩ := hE ty i
  rcases EType_cases_tb ty with ht | ht | ht
  · obtain ⟨a, b, c⟩ := h1 (Or.inl ht)
    rw [abs_le] at a b
    obtain ⟨a1, -⟩ := a
    obtain ⟨b1, -⟩ := b
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  · obtain ⟨a, b, c⟩ := h1 (Or.inr ht)
    rw [abs_le] at a b
    obtain ⟨a1, -⟩ := a
    obtain ⟨b1, -⟩ := b
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  · obtain ⟨a, b, -⟩ := h4 ht
    rw [abs_le] at a b
    obtain ⟨a1, -⟩ := a
    obtain ⟨b1, -⟩ := b
    refine ⟨by linarith, by linarith, fun h => ?_⟩
    subst ht
    rcases h with h | h <;> exact (h : False).elim

/-- **(C4)** -/
theorem pair_C4 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C4 N J := by
  obtain ⟨s2, s4, hs2, hs4, hx⟩ := e5_lower hN hJ hJ1
  have hu : 0 < unitN N J := lt_of_lt_of_le (by positivity) (unitN_ge hN hJ)
  have hc0 : 0 < cF0 N * J ^ 4 := mul_pos (by rcases hN with rfl | rfl <;> norm_num [cF0]) (by positivity)
  intro d hd
  refine ⟨?_, lt_of_lt_of_le hc0 (F0_lower hN hJ hJ1 d hd)⟩
  have hL : d.tyL.isTop ∨ d.tyL.isBot := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩; exacts [Or.inl h, Or.inr h]
  have hR : d.tyR.isTop ∨ d.tyR.isBot := by rcases hd with ⟨-, h⟩ | ⟨-, h⟩; exacts [Or.inr h, Or.inl h]
  obtain ⟨-, aL, dL⟩ := hx d.tyL d.iL
  obtain ⟨-, aR, dR⟩ := hx d.tyR d.iR
  show ahat N J d.tyL d.iL 4 * ahat N J d.tyR d.iR 4 ≤ ahat N J d.tyL d.iL 2 * ahat N J d.tyR d.iR 2
  rw [sq_split hu (ahat N J d.tyL d.iL 4) (ahat N J d.tyR d.iR 4) s4 hs4,
    sq_split hu (ahat N J d.tyL d.iL 2) (ahat N J d.tyR d.iR 2) s2 hs2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (dL hL) (dR hR) (by linarith) (by linarith [dL hL])) (sq_nonneg _)

/-! ### (C5) with m0 = 0 -/

theorem C5_gen (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hl1 : 1 ≤ lam N J 1)
    (hl24 : lam N J 2 ^ 2 ≤ lam N J 1 * lam N J 4) : C5 N J 0 := by
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> norm_num
  have hg := S0op_good hN2 hJ
  have hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m := by
    rcases hN with rfl | rfl
    · exact lam_dec3 hJ hJ1
    · exact lam_dec4 hJ hJ1
  have l54 : lam N J 5 < lam N J 4 := hdec 3 (by norm_num)
  have l43 : lam N J 4 < lam N J 3 := hdec 2 (by norm_num)
  have l21 : lam N J 2 < lam N J 1 := hdec 0 (by norm_num)
  have l5 : 0 ≤ lam N J 5 := dLam_nonneg _ hg 4
  have l2 : 0 ≤ lam N J 2 := dLam_nonneg _ hg 1
  have hp : 0 < lam N J 1 := by linarith
  have q54 : lam N J 5 / lam N J 1 ≤ lam N J 4 / lam N J 1 := by
    rw [div_le_div_iff₀ hp hp]; exact mul_le_mul_of_nonneg_right l54.le hp.le
  have q43 : lam N J 4 / lam N J 1 ≤ lam N J 3 / lam N J 1 := by
    rw [div_le_div_iff₀ hp hp]; exact mul_le_mul_of_nonneg_right l43.le hp.le
  have q2 : (lam N J 2 / lam N J 1) ^ 2 ≤ lam N J 4 / lam N J 1 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hp 2) hp]
    have := mul_le_mul_of_nonneg_right hl24 hp.le
    nlinarith
  have q4 : 0 < lam N J 4 / lam N J 1 := div_pos (by linarith) hp
  have q21 : lam N J 2 / lam N J 1 ≤ 1 := by rw [div_le_one hp]; exact l21.le
  -- the constants
  have hcq : 0 ≤ cQ5 N ∧ cQ5 N ≤ 78 / 100 := by rcases hN with rfl | rfl <;> norm_num [cQ5]
  have hcu : 0 ≤ cU N ∧ cU N ≤ 28 / 100 := by rcases hN with rfl | rfl <;> norm_num [cU]
  have hce : 0 ≤ cEps N ∧ cEps N ≤ 215 / 1000 := by rcases hN with rfl | rfl <;> norm_num [cEps]
  have hcF : 93 / 100000 ≤ cF0 N := by rcases hN with rfl | rfl <;> norm_num [cF0]
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have k8 : J ^ 8 ≤ 1 / 10000 * J ^ 6 := jstep hJ hJ1 6
  have k10 : J ^ 10 ≤ 1 / 10000 * J ^ 8 := jstep hJ hJ1 8
  have p2 : 0 < J ^ 2 := by positivity
  have p6 : 0 ≤ J ^ 6 := by positivity
  -- the edges
  have hQ5 := errE4 hN hJ hJ1
  have hU := errE3 hN hJ hJ1
  obtain ⟨-, heps⟩ := errE1 hN hJ hJ1
  have hE : ∀ ty i, ‖epsL N J ty i‖ ≤ cEps N * J ^ 4 := fun ty i =>
    (heps ty i).trans (mul_le_of_le_one_left (mul_nonneg hce.1 (by positivity))
      (pow_le_one₀ (div_nonneg l2 hp.le) q21))
  have hQ0 : 0 ≤ cQ5 N * J ^ 3 := mul_nonneg hcq.1 (by positivity)
  have hU0 : 0 ≤ cU N * J := mul_nonneg hcu.1 hJ.le
  have hE0 : 0 ≤ cEps N * J ^ 4 := mul_nonneg hce.1 (by positivity)
  have hQ' : cQ5 N * J ^ 3 ≤ 78 / 100 * J ^ 3 := mul_le_mul_of_nonneg_right hcq.2 (by positivity)
  have hU' : cU N * J ≤ 28 / 100 * J := mul_le_mul_of_nonneg_right hcu.2 hJ.le
  have hE' : cEps N * J ^ 4 ≤ 215 / 1000 * J ^ 4 := mul_le_mul_of_nonneg_right hce.2 (by positivity)
  obtain ⟨s2, s4, hs2, hs4, hx⟩ := e5_lower hN hJ hJ1
  have hu : 0 < unitN N J := lt_of_lt_of_le (by positivity) (unitN_ge hN hJ)
  have hu2 : J ^ 2 / 256 ≤ unitN N J ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (unitN_ge hN hJ) 2
    linarith [show (J / 16) ^ 2 = J ^ 2 / 256 by ring]
  intro d _ _
  -- the tail
  have t1 : ‖Q5 N J (uTil N J d.tyL d.iL)‖ * ‖Q5 N J (uTil N J d.tyR d.iR)‖ ≤ 78 / 100 * J ^ 3 * (78 / 100 * J ^ 3) :=
    mul_le_mul ((hQ5 _ _).trans hQ') ((hQ5 _ _).trans hQ') (norm_nonneg _) (by positivity)
  have t2 : ‖uTil N J d.tyL d.iL‖ * ‖epsL N J d.tyL d.iL‖ * ‖uTil N J d.tyR d.iR‖ * ‖epsL N J d.tyR d.iR‖ ≤
      28 / 100 * J * (215 / 1000 * J ^ 4) * (28 / 100 * J) * (215 / 1000 * J ^ 4) :=
    mul_le_mul (mul_le_mul (mul_le_mul ((hU _ _).trans hU') ((hE _ _).trans hE') (norm_nonneg _) (by positivity))
      ((hU _ _).trans hU') (norm_nonneg _) (by positivity)) ((hE _ _).trans hE') (norm_nonneg _) (by positivity)
  have hT : ‖Q5 N J (uTil N J d.tyL d.iL)‖ * ‖Q5 N J (uTil N J d.tyR d.iR)‖ +
      ‖uTil N J d.tyL d.iL‖ * ‖epsL N J d.tyL d.iL‖ * ‖uTil N J d.tyR d.iR‖ * ‖epsL N J d.tyR d.iR‖ ≤ J ^ 6 := by
    linarith
  have r5 := pow_le_pow_left₀ (div_nonneg l5 hp.le) q54 d.m
  have r2 : (lam N J 2 / lam N J 1) ^ (2 * d.m) ≤ (lam N J 4 / lam N J 1) ^ d.m := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) q2 d.m
  have r4 : 0 < (lam N J 4 / lam N J 1) ^ d.m := pow_pos q4 d.m
  have htail : tailB N J d ≤ (lam N J 4 / lam N J 1) ^ d.m * J ^ 6 := by
    unfold tailB
    have a1 := mul_le_mul_of_nonneg_right r5 (mul_nonneg (norm_nonneg (Q5 N J (uTil N J d.tyL d.iL)))
      (norm_nonneg (Q5 N J (uTil N J d.tyR d.iR))))
    have a2 := mul_le_mul_of_nonneg_right r2 (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (uTil N J d.tyL d.iL))
      (norm_nonneg (epsL N J d.tyL d.iL))) (norm_nonneg (uTil N J d.tyR d.iR))) (norm_nonneg (epsL N J d.tyR d.iR)))
    have a3 := mul_le_mul_of_nonneg_left hT r4.le
    linarith
  unfold Bm
  split_ifs with htb
  · have hF := F0_lower hN hJ hJ1 d htb
    have r3 := pow_le_pow_left₀ q4.le q43 d.m
    have hc4 := mul_le_mul_of_nonneg_right hcF (pow_nonneg hJ.le 4)
    have p4 : 0 < J ^ 4 := by positivity
    have hF0 : J ^ 6 < pl N J d 2 + pl N J d 4 + pl N J d 3 := by linarith
    have b1 := mul_lt_mul_of_pos_left hF0 r4
    have b2 := mul_le_mul_of_nonneg_right r3 (by linarith : (0 : ℝ) ≤ pl N J d 2 + pl N J d 4 + pl N J d 3)
    linarith
  · obtain ⟨xL2, xL4, -⟩ := hx d.tyL d.iL
    obtain ⟨xR2, xR4, -⟩ := hx d.tyR d.iR
    have e2 : pl N J d 2 = unitN N J ^ 2 * (s2 * ahat N J d.tyL d.iL 2 / unitN N J *
        (s2 * ahat N J d.tyR d.iR 2 / unitN N J)) := sq_split hu (ahat N J d.tyL d.iL 2) (ahat N J d.tyR d.iR 2) s2 hs2
    have e4 : pl N J d 4 = unitN N J ^ 2 * (s4 * ahat N J d.tyL d.iL 4 / unitN N J *
        (s4 * ahat N J d.tyR d.iR 4 / unitN N J)) := sq_split hu (ahat N J d.tyL d.iL 4) (ahat N J d.tyR d.iR 4) s4 hs4
    have hJ4 : (99 / 100 : ℝ) ≤ 1 - 4 / 10 * J := by linarith
    have m2 := mul_le_mul (hJ4.trans xL2) (hJ4.trans xR2) (by norm_num) (by linarith)
    have m4 := mul_le_mul (hJ4.trans xL4) (hJ4.trans xR4) (by norm_num) (by linarith)
    have n2 := mul_le_mul_of_nonneg_left m2 (sq_nonneg (unitN N J))
    have n4 := mul_le_mul_of_nonneg_left m4 (sq_nonneg (unitN N J))
    have hp24 : J ^ 6 < pl N J d 2 + pl N J d 4 := by rw [e2, e4]; nlinarith
    have b1 := mul_lt_mul_of_pos_left hp24 r4
    linarith

theorem lam24_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ lam 4 J 1 ∧ lam 4 J 2 ^ 2 ≤ lam 4 J 1 * lam 4 J 4 := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨-, -, -, -, -, hl⟩ := vfacts4 hJ hJ1 hM
  obtain ⟨-, hL, -⟩ := spec4 hJ hJ1 hM
  obtain ⟨-, -, hb3, -⟩ := lemA2_b hJ hJ1 hM
  obtain ⟨kE1, kE2⟩ := kapE_bounds hJ hJ1
  obtain ⟨-, lk, -⟩ := errE0_lam (N := 4) (Or.inr rfl) hJ hJ1 hM
  have e1 : |lam 4 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 4 * J ^ 6 := lk 1 (by decide)
  have e3 : |lam 4 J 4 - hM.eigenvalues finrank_euclideanSpace_fin 3| ≤ cLam 4 * J ^ 6 := lk 3 (by decide)
  rw [cLam_4, abs_le] at e1 e3
  obtain ⟨-, e1b⟩ := e1
  obtain ⟨e3a, -⟩ := e3
  have h1 := hb3 1 (by decide)
  rw [abs_le] at h1
  have hk : 0 < kapE 4 J := lt_of_lt_of_le (by positivity) kE1
  have hu := (div_le_iff₀ hk).mp (by linarith [h1.2] :
    hM.eigenvalues finrank_euclideanSpace_fin 1 / kapE 4 J ≤ 1 + 36 / 100 * J)
  have f1 : (1 + 36 / 100 * J) * kapE 4 J ≤ 101 / 100 * (31251 / 500000 * J ^ 2) :=
    mul_le_mul (by linarith) kE2 hk.le (by norm_num)
  have h3 := hL 3 (by decide)
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have p4 : 0 ≤ J ^ 4 := by positivity
  have hl2 : lam 4 J 2 ≤ 7 / 100 * J ^ 2 := by linarith
  have hl4 : 6 / 100 * J ^ 2 ≤ lam 4 J 4 := by linarith
  have hl20 : 0 ≤ lam 4 J 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  refine ⟨hl, ?_⟩
  have s := pow_le_pow_left₀ hl20 hl2 2
  have := mul_le_mul_of_nonneg_right hl (by linarith : (0 : ℝ) ≤ lam 4 J 4)
  nlinarith

theorem lam24_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ lam 3 J 1 ∧ lam 3 J 2 ^ 2 ≤ lam 3 J 1 * lam 3 J 4 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨-, -, -, -, -, hl⟩ := vfacts3 hJ hJ1 hM
  obtain ⟨-, hL, -⟩ := spec3 hJ hJ1 hM
  obtain ⟨-, -, hb3, -⟩ := lemA2_N3_b hJ hJ1 hM
  obtain ⟨kE1, kE2⟩ := kapE_bounds3 hJ hJ1
  obtain ⟨-, lk, -⟩ := errE0_lam (N := 3) (Or.inl rfl) hJ hJ1 hM
  have e1 : |lam 3 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 3 * J ^ 6 := lk 1 (by decide)
  have e3 : |lam 3 J 4 - hM.eigenvalues finrank_euclideanSpace_fin 3| ≤ cLam 3 * J ^ 6 := lk 3 (by decide)
  rw [cLam_3, abs_le] at e1 e3
  obtain ⟨-, e1b⟩ := e1
  obtain ⟨e3a, -⟩ := e3
  have h1 := hb3 1 (by decide)
  rw [abs_le] at h1
  have hk : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) kE1
  have hu := (div_le_iff₀ hk).mp (by linarith [h1.2] :
    hM.eigenvalues finrank_euclideanSpace_fin 1 / kapE 3 J ≤ 1 + 48 / 100 * J)
  have f1 : (1 + 48 / 100 * J) * kapE 3 J ≤ 101 / 100 * (27779 / 250000 * J ^ 2) :=
    mul_le_mul (by linarith) kE2 hk.le (by norm_num)
  have h3 := hL 3 (by decide)
  have k4 : J ^ 4 ≤ 1 / 10000 * J ^ 2 := jstep hJ hJ1 2
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have p4 : 0 ≤ J ^ 4 := by positivity
  have hl2 : lam 3 J 2 ≤ 12 / 100 * J ^ 2 := by linarith
  have hl4 : 11 / 100 * J ^ 2 ≤ lam 3 J 4 := by linarith
  have hl20 : 0 ≤ lam 3 J 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  refine ⟨hl, ?_⟩
  have s := pow_le_pow_left₀ hl20 hl2 2
  have := mul_le_mul_of_nonneg_right hl (by linarith : (0 : ℝ) ≤ lam 3 J 4)
  nlinarith

/-- **(C5) with m0 = 0** -/
theorem pair_C5 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C5 N J 0 := by
  rcases hN with rfl | rfl
  · obtain ⟨h1, h2⟩ := lam24_N3 hJ hJ1; exact C5_gen (Or.inl rfl) hJ hJ1 h1 h2
  · obtain ⟨h1, h2⟩ := lam24_N4 hJ hJ1; exact C5_gen (Or.inr rfl) hJ hJ1 h1 h2

end G2S1W
