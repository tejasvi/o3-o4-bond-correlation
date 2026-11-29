/-
G2S1.W2Lev (W2b of the Theorem 6.5 assembly;: the level selection of Appendix A §A.2
(tex l.2771-2789). The components PiS_s q of q ∈ H ∩ H_4^⊥ vanish for every s of degree ≤ 3, k_s ≤ κ_2 = k_1² k_2 for every
s of degree ≥ 4, and with K^{1/2} = Σ_s √k_s PiS_s this gives ‖K^{1/2} q‖² ≤ κ_2 ‖q‖².
-/
import G2S1.W2Inv

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- κ_0 = k_0³, κ_1 = k_1² k_0, κ_2 = k_1² k_2 (l.2783-2788) -/
def kap0 (N : ℕ) (J : ℝ) : ℝ := kConc N 0 J ^ 3
def kap1 (N : ℕ) (J : ℝ) : ℝ := kConc N 1 J ^ 2 * kConc N 0 J
def kap2 (N : ℕ) (J : ℝ) : ℝ := kConc N 1 J ^ 2 * kConc N 2 J

/-! ### Vanishing of the components of degree ≤ 3 -/

theorem PiS_eq_zero_of (s : Fin 3 → ℕ) (q : Lp ℝ 2 (mu3 N))
    (h : ∀ x, ∫ y, zonalSC N s (x, y) * q y ∂(mu3 N) = 0) : PiS N s q = 0 := by
  have hk : kint (mu3 N) (zonalSC N s) q = 0 := by
    ext x
    rw [kint_apply, h x, ContinuousMap.zero_apply]
  show kop (mu3 N) (zonalSC N s) q = 0
  rw [kop_apply, hk, map_zero]

theorem zonalSC_apply (s : Fin 3 → ℕ) (x y : Col N) :
    zonalSC N s (x, y) = zon N (s 0) (dot (x 0) (y 0)) * zon N (s 1) (dot (x 1) (y 1)) * zon N (s 2) (dot (x 2) (y 2)) := by
  show ∏ τ, zonal N (s τ) (x τ) (y τ) = _
  rw [Fin.prod_univ_three]
  rfl

theorem zonalSC_single (s : Fin 3 → ℕ) (a : Fin 3) (hb : ∀ b, b ≠ a → s b = 0) (x y : Col N) :
    zonalSC N s (x, y) = zon N (s a) (dot (x a) (y a)) := by
  show ∏ τ, zonal N (s τ) (x τ) (y τ) = _
  rw [Finset.prod_eq_single a (fun b _ hba => by rw [hb b hba]; exact zon_zero N _)
    (fun h => absurd (Finset.mem_univ a) h)]
  rfl

/-- odd degree: invariance under x ↦ -x -/
theorem PiS_odd (hN : 2 ≤ N) (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (s : Fin 3 → ℕ)
    (hs : Odd (s 0 + s 1 + s 2)) : PiS N s q = 0 := by
  apply PiS_eq_zero_of
  intro x
  have h := int_rot q hq ((zonalSC N s).curry x) (LinearIsometryEquiv.neg ℝ)
  have hd : ∀ u w : Sph N, dot u (rotS (LinearIsometryEquiv.neg ℝ) w) = -dot u w := by
    intro u w
    show ⟪(u : Amb N), -(w : Amb N)⟫_ℝ = -⟪(u : Amb N), (w : Amb N)⟫_ℝ
    exact inner_neg_right _ _
  have e : ∀ y, (zonalSC N s).curry x (rotC (LinearIsometryEquiv.neg ℝ) y) = -((zonalSC N s).curry x y) := by
    intro y
    rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply, zonalSC_apply, zonalSC_apply]
    simp only [rotC, hd, zon_neg hN]
    have hp : ((-1 : ℝ) ^ s 0 * (-1) ^ s 1 * (-1) ^ s 2) = -1 := by
      rw [← pow_add, ← pow_add]; exact hs.neg_one_pow
    linear_combination (zon N (s 0) (dot (x 0) (y 0)) * zon N (s 1) (dot (x 1) (y 1)) *
      zon N (s 2) (dot (x 2) (y 2))) * hp
  simp only [e, neg_mul, integral_neg] at h
  have h0 : ∫ y, (zonalSC N s).curry x y * q y ∂(mu3 N) = 0 := by linarith
  exact h0

/-- degree 0: q ⊥ e_0 -/
theorem PiS_deg0 (q : Lp ℝ 2 (mu3 N)) (hq0 : ⟪eL N 0, q⟫_ℝ = 0) (s : Fin 3 → ℕ) (h0 : s 0 = 0) (h1 : s 1 = 0)
    (h2 : s 2 = 0) : PiS N s q = 0 := by
  apply PiS_eq_zero_of
  intro x
  simp only [zonalSC_apply, h0, h1, h2, zon_zero, one_mul]
  rw [← hq0]
  show ∫ y, q y ∂(mu3 N) = ⟪toL2 (mu3 N) (eFn N 0), q⟫_ℝ
  rw [inner_toL2_left]
  simp [eFn]

/-- ∫ (y_a · y_b) q = 0 when ⟨e_i, q⟩ = 0 and e_i = √N (y_a · y_b) -/
theorem int_dot_zero (hN : 2 ≤ N) (q : Lp ℝ 2 (mu3 N)) (i : Fin 4) (a b : Fin 3)
    (hab : ∀ y : Col N, eFn N i y = Real.sqrt N * dot (y a) (y b)) (hqi : ⟪eL N i, q⟫_ℝ = 0) :
    ∫ y, dot (y a) (y b) * q y ∂(mu3 N) = 0 := by
  have h : ⟪eL N i, q⟫_ℝ = Real.sqrt N * ∫ y, dot (y a) (y b) * q y ∂(mu3 N) := by
    show ⟪toL2 (mu3 N) (eFn N i), q⟫_ℝ = _
    rw [inner_toL2_left, ← integral_const_mul]
    congr 1
    funext y
    rw [hab]
    ring
  rw [hqi] at h
  have hs : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast (show 0 < N by omega))
  exact (mul_eq_zero.mp h.symm).resolve_left hs

/-- degree 2, the pair types (1,1,0), (1,0,1), (0,1,1): multiples of ⟨e_110, q⟩, ⟨e_101, q⟩, ⟨e_011, q⟩ -/
theorem PiS_pair (hN : 2 ≤ N) (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (s : Fin 3 → ℕ) (a b : Fin 3)
    (hz : ∫ y, dot (y a) (y b) * q y ∂(mu3 N) = 0)
    (hk : ∀ x y : Col N, zonalSC N s (x, y) = zon N 1 (dot (x a) (y a)) * zon N 1 (dot (x b) (y b))) :
    PiS N s q = 0 := by
  apply PiS_eq_zero_of
  intro x
  have hq' := int_quad hN q hq a b (x a : Amb N) (x b : Amb N)
  rw [hz, mul_zero, mul_zero] at hq'
  have e : ∀ y : Col N, zonalSC N s (x, y) * q y
      = (N : ℝ) ^ 2 * (⟪(x a : Amb N), (y a : Amb N)⟫_ℝ * ⟪(x b : Amb N), (y b : Amb N)⟫_ℝ * q y) := by
    intro y
    rw [hk, zon_one hN, zon_one hN]
    simp only [dot]
    ring
  simp only [e, integral_const_mul, hq', mul_zero]

/-- degree 2, the square types (2,0,0), (0,2,0), (0,0,2): zero for every invariant q -/
theorem PiS_sq (hN : 2 ≤ N) (q : Lp ℝ 2 (mu3 N)) (hq : q ∈ Hinv N) (s : Fin 3 → ℕ) (a : Fin 3) (ha : s a = 2)
    (hb : ∀ b, b ≠ a → s b = 0) : PiS N s q = 0 := by
  apply PiS_eq_zero_of
  intro x
  have hu : ⟪(x a : Amb N), (x a : Amb N)⟫_ℝ = 1 := w1_inner_self (x a)
  have hq' := int_quad hN q hq a a (x a : Amb N) (x a : Amb N)
  have hdd : ∀ y : Col N, dot (y a) (y a) * q y = q y := fun y => by rw [dot_self, one_mul]
  simp only [hdd, hu, one_mul] at hq'
  have e : ∀ y : Col N, zonalSC N s (x, y) * q y
      = ((N : ℝ) + 2) / 2 * ((N : ℝ) * (⟪(x a : Amb N), (y a : Amb N)⟫_ℝ * ⟪(x a : Amb N), (y a : Amb N)⟫_ℝ * q y)
        - q y) := by
    intro y
    rw [zonalSC_single s a hb, ha, zon_two hN]
    simp only [dot]
    ring
  have hi : Integrable (fun y => (N : ℝ) * (⟪(x a : Amb N), (y a : Amb N)⟫_ℝ * ⟪(x a : Amb N), (y a : Amb N)⟫_ℝ * q y))
      (mu3 N) := (integ (quadC N a a (x a : Amb N) (x a : Amb N)) q).const_mul _
  simp only [e]
  rw [integral_const_mul, integral_sub hi (L2_integrable (mu3 N) q), integral_const_mul, hq']
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul, sub_self, mul_zero]

/-- the components of degree ≤ 3 of q ∈ H ∩ H_4^⊥ vanish -/
theorem PiS_small_eq_zero (hN : 2 ≤ N) (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N) (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0)
    (s : Fin 3 → ℕ) (hs : s 0 + s 1 + s 2 ≤ 3) : PiS N s q = 0 := by
  by_cases hodd : Odd (s 0 + s 1 + s 2)
  · exact PiS_odd hN q hqH s hodd
  have hev : (s 0 + s 1 + s 2) % 2 = 0 := by
    rcases Nat.even_or_odd (s 0 + s 1 + s 2) with h | h
    · exact Nat.even_iff.mp h
    · exact absurd h hodd
  have z01 := int_dot_zero hN q 1 0 1 (fun y => rfl) (hqe 1)
  have z02 := int_dot_zero hN q 2 0 2 (fun y => rfl) (hqe 2)
  have z12 := int_dot_zero hN q 3 1 2 (fun y => rfl) (hqe 3)
  have h0 : s 0 ≤ 3 := by omega
  have h1 : s 1 ≤ 3 := by omega
  have h2 : s 2 ≤ 3 := by omega
  interval_cases e0 : s 0 <;> interval_cases e1 : s 1 <;> interval_cases e2 : s 2 <;> (try omega)
  · exact PiS_deg0 q (hqe 0) s e0 e1 e2
  · exact PiS_sq hN q hqH s 2 e2 (fun b hb => by fin_cases b <;> simp_all)
  · exact PiS_pair hN q hqH s 1 2 z12 (fun x y => by rw [zonalSC_apply, e0, e1, e2, zon_zero, one_mul])
  · exact PiS_sq hN q hqH s 1 e1 (fun b hb => by fin_cases b <;> simp_all)
  · exact PiS_pair hN q hqH s 0 2 z02 (fun x y => by rw [zonalSC_apply, e0, e1, e2, zon_zero, mul_one])
  · exact PiS_pair hN q hqH s 0 1 z01 (fun x y => by rw [zonalSC_apply, e0, e1, e2, zon_zero, mul_one])
  · exact PiS_sq hN q hqH s 0 e0 (fun b hb => by fin_cases b <;> simp_all)

/-! ### k_s ≤ κ_2 for degree ≥ 4 -/

/-- k_{l+1} (2l + N - 1) ≤ k_l J (S2's Bessel ratio bound) -/
theorem kConc_succ_mul_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (l : ℕ) :
    kConc N (l + 1) J * (2 * (l : ℝ) + N - 1) ≤ kConc N l J * J := by
  have h := kConc_ratio_lt N hN l hJ
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a : ℝ := (l : ℝ) + (N : ℝ) / 2 - 1 / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hsq : a ≤ Real.sqrt (a ^ 2 + J ^ 2) := by
    have h1 := Real.sqrt_le_sqrt (show a ^ 2 ≤ a ^ 2 + J ^ 2 by nlinarith)
    rwa [Real.sqrt_sq ha.le] at h1
  have hk := kConc_pos hN l hJ
  have h2 : J / (a + Real.sqrt (a ^ 2 + J ^ 2)) ≤ J / (2 * a) :=
    div_le_div_of_nonneg_left hJ.le (by positivity) (by linarith)
  have h3 : kConc N (l + 1) J / kConc N l J < J / (2 * a) := lt_of_lt_of_le h h2
  rw [div_lt_iff₀ hk, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h3
  have e : 2 * a = 2 * (l : ℝ) + N - 1 := by rw [ha_def]; ring
  rw [e] at h3
  linarith

theorem kS_le_kap2 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (s : Fin 3 → ℕ) (hs : 4 ≤ s 0 + s 1 + s 2) :
    kS N J s ≤ kap2 N J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have kp : ∀ l, 0 < kConc N l J := fun l => kConc_pos hN l hJ
  have hk0 := kp 0
  have hk1 := kp 1
  have hk2 := kp 2
  have hk3 := kp 3
  set r := kConc N 2 J / kConc N 1 J with hr
  have hr0 : 0 < r := div_pos hk2 hk1
  have hrk : r * kConc N 1 J = kConc N 2 J := by rw [hr]; field_simp
  have t0 := kConc_three_term N hN 0 J
  have t1 := kConc_three_term N hN 1 J
  have q1 := kConc_succ_mul_le hN hJ 1
  have q2 := kConc_succ_mul_le hN hJ 2
  push_cast at t0 t1 q1 q2
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hk1]; exact (kConc_succ_lt N hN 1 hJ).le
  -- J k_1 ≤ (N + 3) k_2
  have hJk : J * kConc N 1 J ≤ ((N : ℝ) + 3) * kConc N 2 J := by
    have hJ2 : J * J ≤ (N : ℝ) + 3 := by nlinarith
    have : J * kConc N 3 J * ((N : ℝ) + 3) ≤ kConc N 2 J * ((N : ℝ) + 3) := by nlinarith
    have h3 : J * kConc N 3 J ≤ kConc N 2 J := le_of_mul_le_mul_right this (by linarith)
    nlinarith
  -- k_0 k_2 ≤ k_1²
  have hR2' : kConc N 0 J * kConc N 2 J ≤ kConc N 1 J ^ 2 := by
    have hq1 : kConc N 2 J * ((N : ℝ) + 1) ≤ kConc N 1 J * J := by nlinarith
    have hA : (kConc N 2 J * ((N : ℝ) + 1)) ^ 2 ≤ (kConc N 1 J * J) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq1 2
    have hB : (N : ℝ) * kConc N 1 J * (kConc N 2 J * ((N : ℝ) + 1)) ≤ (N : ℝ) * kConc N 1 J * (kConc N 1 J * J) :=
      mul_le_mul_of_nonneg_left hq1 (by positivity)
    have hC : J * kConc N 0 J * kConc N 2 J = J * kConc N 2 J ^ 2 + (N : ℝ) * kConc N 1 J * kConc N 2 J := by
      nlinarith
    have hD : ((N : ℝ) + 1) ^ 2 * (J * kConc N 0 J * kConc N 2 J) ≤ ((N : ℝ) + 1) ^ 2 * (J * kConc N 1 J ^ 2) := by
      rw [hC]
      have hJ2 : J ^ 2 ≤ 1 := by nlinarith
      have hJ3 : J ^ 3 ≤ ((N : ℝ) + 1) * J := by
        calc J ^ 3 = J * J ^ 2 := by ring
          _ ≤ J * 1 := mul_le_mul_of_nonneg_left hJ2 hJ.le
          _ ≤ ((N : ℝ) + 1) * J := by nlinarith
      nlinarith
    have hpos : 0 < ((N : ℝ) + 1) ^ 2 * J := by positivity
    nlinarith
  have hR2 : kConc N 0 J * r ≤ kConc N 1 J := by
    rw [hr, mul_div_assoc', div_le_iff₀ hk1]
    nlinarith
  -- k_{l+1} ≤ r k_l for l ≥ 1
  have hR1 : ∀ l, 1 ≤ l → kConc N (l + 1) J ≤ r * kConc N l J := by
    intro l hl
    rcases Nat.lt_or_ge l 2 with hl2 | hl2
    · obtain rfl : l = 1 := by omega
      rw [hrk]
    · have h1 := kConc_succ_mul_le hN hJ l
      have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      have hkl := kp l
      have hkl1 := kp (l + 1)
      -- k_{l+1} (N+3) ≤ k_l J and J k_1 ≤ (N+3) k_2
      have h2 : kConc N (l + 1) J * ((N : ℝ) + 3) ≤ kConc N l J * J := by nlinarith
      have h3 : kConc N (l + 1) J * ((N : ℝ) + 3) * kConc N 1 J ≤ kConc N l J * ((N : ℝ) + 3) * kConc N 2 J := by
        nlinarith
      have h4 : kConc N (l + 1) J * kConc N 1 J ≤ kConc N l J * kConc N 2 J := by
        have hN3 : (0 : ℝ) < (N : ℝ) + 3 := by linarith
        nlinarith
      rw [hr, div_mul_eq_mul_div, le_div_iff₀ hk1]
      linarith
  -- k_l r ≤ k_1 r^l
  have hb1 : ∀ l, 1 ≤ l → kConc N l J * r ≤ kConc N 1 J * r ^ l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => rw [pow_one]
    | succ l hl ih =>
      calc kConc N (l + 1) J * r ≤ r * kConc N l J * r := mul_le_mul_of_nonneg_right (hR1 l hl) hr0.le
        _ = r * (kConc N l J * r) := by ring
        _ ≤ r * (kConc N 1 J * r ^ l) := mul_le_mul_of_nonneg_left ih hr0.le
        _ = kConc N 1 J * r ^ (l + 1) := by ring
  have hb : ∀ l, kConc N l J * r ≤ kConc N 1 J * r ^ l := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [pow_zero, mul_one]; exact hR2
    · exact hb1 l hl
  -- the product
  have hprod : kS N J s * r ^ 3 ≤ kConc N 1 J ^ 3 * r ^ (s 0 + s 1 + s 2) := by
    have e1 : kS N J s * r ^ 3 = (kConc N (s 0) J * r) * (kConc N (s 1) J * r) * (kConc N (s 2) J * r) := by
      simp only [kS, Fin.prod_univ_three]; ring
    have e2 : kConc N 1 J ^ 3 * r ^ (s 0 + s 1 + s 2)
        = (kConc N 1 J * r ^ s 0) * (kConc N 1 J * r ^ s 1) * (kConc N 1 J * r ^ s 2) := by
      rw [pow_add, pow_add]; ring
    rw [e1, e2]
    have n0 := (kp (s 0)).le
    have n1 := (kp (s 1)).le
    have n2 := (kp (s 2)).le
    apply mul_le_mul (mul_le_mul (hb _) (hb _) (by positivity) (by positivity)) (hb _) (by positivity) (by positivity)
  have hpow : r ^ (s 0 + s 1 + s 2) ≤ r ^ 4 := pow_le_pow_of_le_one hr0.le hr1 hs
  have hfin : kS N J s * r ^ 3 ≤ (kConc N 1 J ^ 3 * r) * r ^ 3 := by
    calc kS N J s * r ^ 3 ≤ kConc N 1 J ^ 3 * r ^ (s 0 + s 1 + s 2) := hprod
      _ ≤ kConc N 1 J ^ 3 * r ^ 4 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (kConc N 1 J ^ 3 * r) * r ^ 3 := by ring
  have h5 : kS N J s ≤ kConc N 1 J ^ 3 * r := le_of_mul_le_mul_right hfin (by positivity)
  calc kS N J s ≤ kConc N 1 J ^ 3 * r := h5
    _ = kConc N 1 J ^ 2 * (r * kConc N 1 J) := by ring
    _ = kap2 N J := by rw [hrk]; rfl

/-! ### The level-2 bound for K^{1/2} -/

theorem kap2_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : 0 ≤ kap2 N J :=
  mul_nonneg (sq_nonneg _) (kConc_pos hN 2 hJ).le

/-- ‖K^{1/2} q‖² ≤ κ_2 ‖q‖² on H ∩ H_4^⊥ -/
theorem Khalf_level2 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N)
    (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) : ‖Khalf N J q‖ ^ 2 ≤ kap2 N J * ‖q‖ ^ 2 := by
  classical
  set S : Finset (Fin 3 → ℕ) := (box 3).filter (fun s => s 0 + s 1 + s 2 ≤ 3) with hSdef
  have hS : ∀ s, s ∈ S ↔ s 0 + s 1 + s 2 ≤ 3 := by
    intro s
    simp only [hSdef, Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun τ => ?_, h⟩
      fin_cases τ <;> simp <;> omega
  set c : (Fin 3 → ℕ) → ℝ := fun s => if s ∈ S then 0 else Real.sqrt (kS N J s) with hcdef
  set A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := Khalf N J - ∑ s ∈ S, Real.sqrt (kS N J s) • PiS N s with hAdef
  have hA : HasSum (fun s => c s • PiS N s) A := by
    have h1 := hasSum_Khalf hN hJ
    have h2 : HasSum (fun s => if s ∈ S then Real.sqrt (kS N J s) • PiS N s else 0)
        (∑ s ∈ S, Real.sqrt (kS N J s) • PiS N s) := by
      have e : (∑ s ∈ S, Real.sqrt (kS N J s) • PiS N s)
          = ∑ s ∈ S, (if s ∈ S then Real.sqrt (kS N J s) • PiS N s else 0) :=
        Finset.sum_congr rfl (fun b hb => (if_pos hb).symm)
      rw [e]
      exact hasSum_sum_of_ne_finset_zero (fun b hb => if_neg hb)
    convert h1.sub h2 using 1
    funext s
    simp only [hcdef]
    by_cases hs : s ∈ S
    · rw [if_pos hs, if_pos hs, sub_self]
      exact zero_smul ℝ (PiS N s)
    · rw [if_neg hs, if_neg hs, sub_zero]
  have hnorm : ‖A‖ ≤ Real.sqrt (kap2 N J) := by
    refine norm_diag_le hN c A hA _ (Real.sqrt_nonneg _) (fun s => ?_)
    simp only [hcdef]
    split_ifs with hs
    · simp [Real.sqrt_nonneg]
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (kS_le_kap2 hN hJ hJ1 s (by rw [hS] at hs; omega))
  have hAq : A q = Khalf N J q := by
    rw [hAdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
    rw [Finset.sum_eq_zero (fun s hs => by
      rw [ContinuousLinearMap.smul_apply, PiS_small_eq_zero hN q hqH hqe s ((hS s).mp hs), smul_zero]), sub_zero]
  have h1 : ‖Khalf N J q‖ ≤ Real.sqrt (kap2 N J) * ‖q‖ := by
    rw [← hAq]
    exact (A.le_opNorm q).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  calc ‖Khalf N J q‖ ^ 2 ≤ (Real.sqrt (kap2 N J) * ‖q‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = kap2 N J * ‖q‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (kap2_nonneg hN hJ)]

theorem norm_Khalf_level2 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N)
    (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) : ‖Khalf N J q‖ ≤ Real.sqrt (kap2 N J) * ‖q‖ := by
  have h := Khalf_level2 hN hJ hJ1 q hqH hqe
  have h2 : ‖Khalf N J q‖ ^ 2 ≤ (Real.sqrt (kap2 N J) * ‖q‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (kap2_nonneg hN hJ)]; exact h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end G2S1W
