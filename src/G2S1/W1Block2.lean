/-
G2S1.W1Block2 (W1 of the Theorem 6.5 assembly): K^{1/2} on the four states, the block entries of T, T_X, T_XY, and
the parity split T_4 = E_3 ⊕ (μ_3), main theorems).
-/
import G2S1.W1Block

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### K^{1/2} on the states -/

theorem cont_gHalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (x : Sph N) : Continuous fun w : Sph N => gHalf N J x w :=
  (continuous_zser hN (sqk N J) (summable_sqk hN hJ)).comp (continuous_const.prodMk continuous_id)

/-- one row factor: g(x, w) w_k or g(x, w) -/
def rowF (N : ℕ) (J : ℝ) (b : Bool) (k : Fin N) (x w : Sph N) : ℝ := gHalf N J x w * (if b then (w : Amb N) k else 1)

theorem int_rowF (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (b : Bool) (k : Fin N) (x : Sph N) :
    ∫ w, rowF N J b k x w ∂(omega N) = if b then Real.sqrt (kConc N 1 J) * (x : Amb N) k else Real.sqrt (kConc N 0 J) := by
  cases b
  · simp only [rowF, Bool.false_eq_true, if_false, mul_one]
    exact int_gHalf0 hN hJ x
  · simp only [rowF, if_true]
    exact int_gHalf1 hN hJ x k

theorem cont_rowF (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (b : Bool) (k : Fin N) (x : Sph N) :
    Continuous fun w : Sph N => rowF N J b k x w := by
  cases b
  · have e : (fun w : Sph N => rowF N J false k x w) = fun w => gHalf N J x w := by
      funext w
      simp [rowF]
    rw [e]
    exact cont_gHalf hN hJ x
  · have e : (fun w : Sph N => rowF N J true k x w) = fun w => gHalf N J x w * (w : Amb N) k := by
      funext w
      simp [rowF]
    rw [e]
    exact (cont_gHalf hN hJ x).mul (w1_coord_cont k)

/-- the three-row integrals behind K^{1/2} e_s -/
theorem int_rows (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (b0 b1 b2 : Bool) (x : Col N) :
    ∫ y, ∑ k : Fin N, rowF N J b0 k (x 0) (y 0) * rowF N J b1 k (x 1) (y 1) * rowF N J b2 k (x 2) (y 2) ∂(mu3 N)
      = ∑ k : Fin N, (∫ w, rowF N J b0 k (x 0) w ∂(omega N)) * (∫ w, rowF N J b1 k (x 1) w ∂(omega N))
          * (∫ w, rowF N J b2 k (x 2) w ∂(omega N)) := by
  have hN0 : 0 < N := by omega
  have := omega_isProbabilityMeasure N hN0
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun k _ => int_prod3 _ _ _
  · intro k _
    refine integrable_of_continuous_compact _ ?_
    exact (((cont_rowF hN hJ b0 k (x 0)).comp (continuous_apply 0)).mul
      ((cont_rowF hN hJ b1 k (x 1)).comp (continuous_apply 1))).mul ((cont_rowF hN hJ b2 k (x 2)).comp (continuous_apply 2))

theorem sqrt_cube {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (a ^ 3) = Real.sqrt a ^ 3 := by
  rw [show a ^ 3 = a ^ 2 * a by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq ha]
  have h := Real.sq_sqrt ha
  rw [show Real.sqrt a ^ 3 = Real.sqrt a ^ 2 * Real.sqrt a by ring, h]

theorem sqrt_k1k0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (b ^ 2 * a) = Real.sqrt b ^ 2 * Real.sqrt a := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb, Real.sq_sqrt hb]

theorem kint_eFn (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : Fin 4) (x : Col N) :
    ∫ y, kerC N J ∅ (x, y) * eFn N i y ∂(mu3 N) = Real.sqrt (kap N J i) * eFn N i x := by
  have hN0 : 0 < N := by omega
  have hJ0 := hJ.le
  have h0 : 0 ≤ kConc N 0 J := kConc_nonneg' hN 0 hJ0
  have h1 : 0 ≤ kConc N 1 J := kConc_nonneg' hN 1 hJ0
  have hk : ∀ y : Col N, kerC N J ∅ (x, y) = gHalf N J (x 0) (y 0) * gHalf N J (x 1) (y 1) * gHalf N J (x 2) (y 2) :=
    fun y => kerC_empty hN hJ x y
  have hdot : ∀ (τ τ' : Fin 3) (y : Col N), dot (y τ) (y τ') = ∑ k : Fin N, (y τ : Amb N) k * (y τ' : Amb N) k :=
    fun τ τ' y => inner_eq_sum _ _
  -- the pair cases through int_rows
  have pair : ∀ (b0 b1 b2 : Bool) (g : Col N → ℝ),
      (∀ y, kerC N J ∅ (x, y) * g y = Real.sqrt N
        * ∑ k : Fin N, rowF N J b0 k (x 0) (y 0) * rowF N J b1 k (x 1) (y 1) * rowF N J b2 k (x 2) (y 2)) →
      ∫ y, kerC N J ∅ (x, y) * g y ∂(mu3 N) = Real.sqrt N * ∑ k : Fin N, (∫ w, rowF N J b0 k (x 0) w ∂(omega N))
          * (∫ w, rowF N J b1 k (x 1) w ∂(omega N)) * (∫ w, rowF N J b2 k (x 2) w ∂(omega N)) := by
    intro b0 b1 b2 g hg
    rw [integral_congr_ae (Filter.Eventually.of_forall hg), integral_const_mul, int_rows hN hJ0]
  fin_cases i
  · -- e_0 = 1
    simp only [eFn, kap, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ContinuousMap.one_apply, mul_one]
    have e : ∀ y : Col N, kerC N J ∅ (x, y) = gHalf N J (x 0) (y 0) * gHalf N J (x 1) (y 1) * gHalf N J (x 2) (y 2) := hk
    rw [integral_congr_ae (Filter.Eventually.of_forall e), int_prod3, int_gHalf0 hN hJ0, int_gHalf0 hN hJ0,
      int_gHalf0 hN hJ0, momJ_zero_eq hN, sqrt_cube h0]
    ring
  · -- e_110 = √N X
    show ∫ y, kerC N J ∅ (x, y) * eFn N 1 y ∂(mu3 N) = Real.sqrt (kap N J 1) * eFn N 1 x
    rw [pair true true false (eFn N 1) (fun y => by
      simp only [eFn, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, ContinuousMap.smul_apply, smul_eq_mul]
      show kerC N J ∅ (x, y) * (Real.sqrt N * dot (y 0) (y 1)) = _
      rw [hk, hdot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowF, if_true, Bool.false_eq_true, if_false]
      ring)]
    simp only [int_rowF hN hJ0, if_true, Bool.false_eq_true, if_false]
    simp only [eFn, kap, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, ContinuousMap.smul_apply, smul_eq_mul]
    show _ = Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) * (Real.sqrt N * dot (x 0) (x 1))
    rw [momJ_zero_eq hN, momJ_one_eq hN, sqrt_k1k0 h0 h1, hdot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · -- e_101 = √N σ_T·σ_B
    show ∫ y, kerC N J ∅ (x, y) * eFn N 2 y ∂(mu3 N) = Real.sqrt (kap N J 2) * eFn N 2 x
    rw [pair true false true (eFn N 2) (fun y => by
      simp only [eFn, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.smul_apply,
        smul_eq_mul]
      show kerC N J ∅ (x, y) * (Real.sqrt N * dot (y 0) (y 2)) = _
      rw [hk, hdot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowF, if_true, Bool.false_eq_true, if_false]
      ring)]
    simp only [int_rowF hN hJ0, if_true, Bool.false_eq_true, if_false]
    simp only [eFn, kap, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.smul_apply,
      smul_eq_mul]
    show _ = Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) * (Real.sqrt N * dot (x 0) (x 2))
    rw [momJ_zero_eq hN, momJ_one_eq hN, sqrt_k1k0 h0 h1, hdot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · -- e_011 = √N Y
    show ∫ y, kerC N J ∅ (x, y) * eFn N 3 y ∂(mu3 N) = Real.sqrt (kap N J 3) * eFn N 3 x
    rw [pair false true true (eFn N 3) (fun y => by
      simp only [eFn, Fin.isValue, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.smul_apply,
        smul_eq_mul]
      show kerC N J ∅ (x, y) * (Real.sqrt N * dot (y 1) (y 2)) = _
      rw [hk, hdot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowF, if_true, Bool.false_eq_true, if_false]
      ring)]
    simp only [int_rowF hN hJ0, if_true, Bool.false_eq_true, if_false]
    simp only [eFn, kap, Fin.isValue, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, ContinuousMap.smul_apply,
      smul_eq_mul]
    show _ = Real.sqrt (momJ N 1 J ^ 2 * momJ N 0 J) * (Real.sqrt N * dot (x 1) (x 2))
    rw [momJ_zero_eq hN, momJ_one_eq hN, sqrt_k1k0 h0 h1, hdot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- K^{1/2} e_s = √κ_s e_s -/
theorem Khalf_eL (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : Fin 4) :
    Khalf N J (eL N i) = Real.sqrt (kap N J i) • eL N i := by
  have hkint : kint (mu3 N) (kerC N J ∅) (eL N i) = Real.sqrt (kap N J i) • eFn N i := by
    ext x
    rw [kint_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_congr_ae ((toL2_ae (mu3 N) (eFn N i)).mono fun y hy => by beta_reduce; rw [eL, hy])]
    exact kint_eFn hN hJ i x
  rw [Khalf, kop_apply, hkint, map_smul]
  rfl

/-! ### The block matrices from the column integrals -/

theorem sqrtN_sq (N : ℕ) : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)

theorem V4_eq (hN : 2 ≤ N) (J : ℝ) (i j : Fin 4) :
    sc N i * sc N j * colVal N J (dX i + dX j + 0) (dY i + dY j + 0) (dZ i + dZ j) = V4 N J i j := by
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hs := sqrtN_sq N
  fin_cases i <;> fin_cases j <;> simp [sc, dX, dY, dZ, colVal, V4, AJ, BJ, hs] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem XV4_eq (hN : 2 ≤ N) (J : ℝ) (i j : Fin 4) :
    sc N i * sc N j * colVal N J (dX i + dX j + 1) (dY i + dY j + 0) (dZ i + dZ j) = XV4 N J i j := by
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hs := sqrtN_sq N
  fin_cases i <;> fin_cases j <;> simp [sc, dX, dY, dZ, colVal, XV4, AJ, BJ, ApJ, BpJ, hs] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem XYV4_eq (hN : 2 ≤ N) (J : ℝ) (i j : Fin 4) :
    sc N i * sc N j * colVal N J (dX i + dX j + 1) (dY i + dY j + 1) (dZ i + dZ j) = XYV4 N J i j := by
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hs := sqrtN_sq N
  fin_cases i <;> fin_cases j <;> simp [sc, dX, dY, dZ, colVal, XYV4, ApJ, BpJ, hs] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

/-! ### The entries of T, T_X and T_XY -/

/-- ⟨e_i, mop w e_j⟩ for the three column weights -/
theorem inner_mop (hN : 2 ≤ N) (J : ℝ) (sX sY : ℕ) (w : C(Col N, ℝ))
    (hw : ∀ x, w x = Real.exp (J * (Xf x + Yf x)) * Xf x ^ sX * Yf x ^ sY) (i j : Fin 4) :
    ⟪eL N i, mop (mu3 N) w (eL N j)⟫_ℝ
      = sc N i * sc N j * colVal N J (dX i + dX j + sX) (dY i + dY j + sY) (dZ i + dZ j) := by
  rw [show eL N j = toL2 (mu3 N) (eFn N j) from rfl, ← toL2_mul, inner_eL_toL2, ← blockInt hN J sX sY i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ContinuousMap.mul_apply, hw]

theorem sandwich (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (i j : Fin 4) :
    ⟪eL N i, (Khalf N J ∘L M ∘L Khalf N J) (eL N j)⟫_ℝ
      = Real.sqrt (kap N J i) * ⟪eL N i, M (eL N j)⟫_ℝ * Real.sqrt (kap N J j) := by
  have hsym := (Khalf_isSelfAdjoint hN hJ).isSymmetric
  have h1 : ⟪eL N i, (Khalf N J ∘L M ∘L Khalf N J) (eL N j)⟫_ℝ = ⟪Khalf N J (eL N i), M (Khalf N J (eL N j))⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply]
    exact (hsym _ _).symm
  rw [h1, Khalf_eL hN hJ i, Khalf_eL hN hJ j, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **T_4 = D^{1/2} V_4 D^{1/2}** -/
theorem T4_entry (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i j : Fin 4) :
    ⟪eL N i, Top N J (eL N j)⟫_ℝ = Real.sqrt (kap N J i) * V4 N J i j * Real.sqrt (kap N J j) := by
  rw [show Top N J = Khalf N J ∘L Vop N J ∘L Khalf N J from rfl, sandwich hN hJ, Vop,
    inner_mop hN J 0 0 (vJ N J) (fun x => by simp [vJ]) i j, V4_eq hN J i j]

/-- **(T_X)_4 = D^{1/2} (XV)_4 D^{1/2}** -/
theorem TX4_entry (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i j : Fin 4) :
    ⟪eL N i, TX N J (eL N j)⟫_ℝ = Real.sqrt (kap N J i) * XV4 N J i j * Real.sqrt (kap N J j) := by
  rw [show TX N J = Khalf N J ∘L XVop N J ∘L Khalf N J from rfl, sandwich hN hJ, XVop,
    inner_mop hN J 1 0 (vJ N J * XC N) (fun x => by simp [vJ, XC]) i j, XV4_eq hN J i j]

/-- **(T_XY)_4 = D^{1/2} (XYV)_4 D^{1/2}** -/
theorem TXY4_entry (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i j : Fin 4) :
    ⟪eL N i, TXY N J (eL N j)⟫_ℝ = Real.sqrt (kap N J i) * XYV4 N J i j * Real.sqrt (kap N J j) := by
  rw [show TXY N J = Khalf N J ∘L XYVop N J ∘L Khalf N J from rfl, sandwich hN hJ, XYVop,
    inner_mop hN J 1 1 (vJ N J * XC N * YC N) (fun x => by simp [vJ, XC, YC]) i j, XYV4_eq hN J i j]

end G2S1W
