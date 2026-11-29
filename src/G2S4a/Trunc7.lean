/-
G2S4a.Trunc7 (Phase 2): the operator form of the vertical tail and the positive-operator bound |PTQ|² ≤ |PTP||QTQ| (proof of
Theorem 6.6, tex l.1865-1868; the certified run `eps_v`, `dTX`, `dTXY` and "T ≥ 0 gives |PTQ| ≤ sqrt(|PTP| |QTQ|)").
- V_A = multiplication by (Σ_{a≤A} c_a Π_a(x_T, x_M)) (Σ_{b≤A} c'_b Π_b(x_M, x_B)) (vertical labels ≤ A);
- ‖K^{1/2}(V - V_A)K^{1/2}‖ ≤ k_0³ τ (2e^J + τ), τ = Σ_{a>A} |k_a| d_a, and the r-weighted versions for T_X, T_Y, T_XY;
- ⟪u, T v⟫² ≤ ⟪u, T u⟫⟪v, T v⟫ for T ≥ 0, hence ‖P T Q‖² ≤ ‖P T P‖ ‖Q T Q‖.
-/
import G2S4a.Trunc4

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### The truncated vertical weight -/

theorem continuous_vertFn (A : ℕ) (cA cB : ℕ → ℝ) :
    Continuous fun x : Col N => (∑ a ∈ Finset.range (A + 1), cA a * zonal N a (x 0) (x 1)) *
      (∑ b ∈ Finset.range (A + 1), cB b * zonal N b (x 1) (x 2)) := by
  have h01 : Continuous fun x : Col N => ((x 0, x 1) : Sph N × Sph N) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have h12 : Continuous fun x : Col N => ((x 1, x 2) : Sph N × Sph N) :=
    (continuous_apply 1).prodMk (continuous_apply 2)
  exact (continuous_finsetSum _ fun a _ => continuous_const.mul ((continuous_zonal N a).comp h01)).mul
    (continuous_finsetSum _ fun b _ => continuous_const.mul ((continuous_zonal N b).comp h12))

/-- the vertical weight with labels ≤ A: (Σ_{a≤A} cA a Π_a(x_T, x_M)) (Σ_{b≤A} cB b Π_b(x_M, x_B)) -/
def vertC (N : ℕ) (A : ℕ) (cA cB : ℕ → ℝ) : C(Col N, ℝ) :=
  ⟨fun x => (∑ a ∈ Finset.range (A + 1), cA a * zonal N a (x 0) (x 1)) *
    (∑ b ∈ Finset.range (A + 1), cB b * zonal N b (x 1) (x 2)), continuous_vertFn A cA cB⟩

/-- τ = Σ_{a > A} |k_a| d_a -/
def ktail (N : ℕ) (J : ℝ) (A : ℕ) : ℝ :=
  ∑' a, if a ∈ Finset.range (A + 1) then 0 else |kConc N a J| * dConc N a

/-- τ' = Σ_{a > A} |k_a'| d_a -/
def dktail (N : ℕ) (J : ℝ) (A : ℕ) : ℝ :=
  ∑' a, if a ∈ Finset.range (A + 1) then 0 else |deriv (kConc N a) J| * dConc N a

theorem ktail_nonneg (hN : 2 ≤ N) (J : ℝ) (A : ℕ) : 0 ≤ ktail N J A :=
  tsum_nonneg fun a => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le

theorem dktail_nonneg (hN : 2 ≤ N) (J : ℝ) (A : ℕ) : 0 ≤ dktail N J A :=
  tsum_nonneg fun a => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le

theorem summable_dk (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Summable fun a => |deriv (kConc N a) J| * dConc N a := by
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le) (fun a => ?_)
    ((summable_scale_kConc_dConc hN 1 hJ.le).mul_left (1 / J + 1))
  obtain ⟨d0, d1⟩ := deriv_kConc_bound hN a hJ
  have hk := kConc_nonneg' hN a hJ.le
  have hd := (dConc_pos_S1 hN a).le
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hJinv : 0 < 1 / J := by positivity
  have h2a : (a : ℝ) + 1 ≤ 2 ^ (1 * a) := by rw [one_mul]; exact_mod_cast Nat.lt_two_pow_self (n := a)
  have hcoef : (a : ℝ) / J + 1 ≤ (1 / J + 1) * 2 ^ (1 * a) := by
    have h1 : (a : ℝ) / J + 1 ≤ (1 / J + 1) * ((a : ℝ) + 1) := by
      rw [div_eq_mul_one_div (a : ℝ) J]
      nlinarith
    calc (a : ℝ) / J + 1 ≤ (1 / J + 1) * ((a : ℝ) + 1) := h1
      _ ≤ (1 / J + 1) * 2 ^ (1 * a) := by gcongr
  rw [abs_of_nonneg d0]
  calc deriv (kConc N a) J * dConc N a ≤ ((a : ℝ) / J + 1) * kConc N a J * dConc N a :=
        mul_le_mul_of_nonneg_right d1 hd
    _ ≤ (1 / J + 1) * 2 ^ (1 * a) * kConc N a J * dConc N a := by gcongr
    _ = (1 / J + 1) * ((2 : ℝ) ^ (1 * a) * kConc N a J * dConc N a) := by ring

/-- |(x·y) e^{J x·y} - Σ_{a ≤ A} k_a' Π_a(x, y)| ≤ τ' -/
theorem abs_xexp_sub_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (A : ℕ) (x y : Sph N) :
    |dot x y * Real.exp (J * dot x y) - ∑ a ∈ Finset.range (A + 1), deriv (kConc N a) J * zonal N a x y| ≤
      dktail N J A := by
  have h1 := deriv_exp_hasSum hN hJ x y
  have h2 : HasSum (fun a => if a ∈ Finset.range (A + 1) then deriv (kConc N a) J * zonal N a x y else 0)
      (∑ a ∈ Finset.range (A + 1), (if a ∈ Finset.range (A + 1) then deriv (kConc N a) J * zonal N a x y else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun a ha => by simp [ha])
  rw [Finset.sum_ite_of_true (fun a ha => ha)] at h2
  have h3 := h1.sub h2
  have hb : Summable fun a => if a ∈ Finset.range (A + 1) then (0 : ℝ) else |deriv (kConc N a) J| * dConc N a := by
    refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (summable_dk hN hJ)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le
    · split_ifs
      · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le
      · exact le_rfl
  have h4 := h3.norm_le_of_bounded hb.hasSum fun a => by
    by_cases ha : a ∈ Finset.range (A + 1)
    · simp [ha]
    · simp only [ha, if_false, sub_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_zonal_le hN a x y) (abs_nonneg _)
  rw [Real.norm_eq_abs] at h4
  exact h4

/-! ### Operator bounds -/

theorem norm_Khalf_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : ‖Khalf N J‖ ≤ Real.sqrt (kConc N 0 J ^ 3) :=
  norm_diag_le hN _ _ (hasSum_Khalf hN hJ) _ (Real.sqrt_nonneg _) fun s => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (kS_le_kapP hN hJ s)

theorem norm_sandwich_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) :
    ‖Khalf N J ∘L M ∘L Khalf N J‖ ≤ kConc N 0 J ^ 3 * ‖M‖ := by
  have hK := norm_Khalf_le hN hJ (N := N)
  have hk3 : 0 ≤ kConc N 0 J ^ 3 := pow_nonneg (kConc_nonneg' hN 0 hJ.le) 3
  calc ‖Khalf N J ∘L M ∘L Khalf N J‖ ≤ ‖Khalf N J‖ * (‖M‖ * ‖Khalf N J‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt (kConc N 0 J ^ 3) * (‖M‖ * Real.sqrt (kConc N 0 J ^ 3)) := by gcongr
    _ = kConc N 0 J ^ 3 * ‖M‖ := by
        rw [show Real.sqrt (kConc N 0 J ^ 3) * (‖M‖ * Real.sqrt (kConc N 0 J ^ 3)) =
          ‖M‖ * (Real.sqrt (kConc N 0 J ^ 3) * Real.sqrt (kConc N 0 J ^ 3)) by ring, Real.mul_self_sqrt hk3]
        ring

theorem mop_sub (v w : C(Col N, ℝ)) : mop (mu3 N) (v - w) = mop (mu3 N) v - mop (mu3 N) w := by
  ext1 f
  rw [ContinuousLinearMap.sub_apply]
  apply Lp.ext
  filter_upwards [mop_ae (mu3 N) (v - w) f, mop_ae (mu3 N) v f, mop_ae (mu3 N) w f,
    Lp.coeFn_sub (mop (mu3 N) v f) (mop (mu3 N) w f)] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3, ContinuousMap.sub_apply]
  ring

/-- |F G - F' G'| ≤ e_F M + (M + e_F) e_G -/
theorem abs_mul_sub_mul_le {F G F' G' eF eG M : ℝ} (hF : |F - F'| ≤ eF) (hG : |G - G'| ≤ eG) (hFM : |F| ≤ M)
    (hGM : |G| ≤ M) : |F * G - F' * G'| ≤ eF * M + (M + eF) * eG := by
  have h1 : F * G - F' * G' = (F - F') * G + F' * (G - G') := by ring
  have hF' : |F'| ≤ M + eF := by
    have e : F' = F + (F' - F) := by ring
    calc |F'| = |F + (F' - F)| := by rw [← e]
      _ ≤ |F| + |F' - F| := abs_add_le _ _
      _ = |F| + |F - F'| := by rw [abs_sub_comm]
      _ ≤ M + eF := add_le_add hFM hF
  rw [h1]
  calc |(F - F') * G + F' * (G - G')| ≤ |(F - F') * G| + |F' * (G - G')| := abs_add_le _ _
    _ = |F - F'| * |G| + |F'| * |G - G'| := by rw [abs_mul, abs_mul]
    _ ≤ eF * M + (M + eF) * eG :=
        add_le_add (mul_le_mul hF hGM (abs_nonneg _) ((abs_nonneg _).trans hF))
          (mul_le_mul hF' hG (abs_nonneg _) ((abs_nonneg _).trans hF'))

theorem abs_exp_dot_le {J : ℝ} (hJ : 0 ≤ J) (u w : Sph N) : |Real.exp (J * dot u w)| ≤ Real.exp J := by
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h := abs_le.mp (abs_dot_le u w)
  nlinarith [h.1, h.2]

theorem abs_dot_exp_dot_le {J : ℝ} (hJ : 0 ≤ J) (u w : Sph N) : |dot u w * Real.exp (J * dot u w)| ≤ Real.exp J := by
  rw [abs_mul]
  calc |dot u w| * |Real.exp (J * dot u w)| ≤ 1 * Real.exp J :=
        mul_le_mul (abs_dot_le u w) (abs_exp_dot_le hJ u w) (abs_nonneg _) zero_le_one
    _ = Real.exp J := one_mul _

theorem vJ_apply_split (J : ℝ) (x : Col N) :
    vJ N J x = Real.exp (J * dot (x 0) (x 1)) * Real.exp (J * dot (x 1) (x 2)) := by
  simp only [vJ, ContinuousMap.coe_mk, Xf, Yf, mul_add, Real.exp_add]

theorem vertC_apply (A : ℕ) (cA cB : ℕ → ℝ) (x : Col N) :
    vertC N A cA cB x = (∑ a ∈ Finset.range (A + 1), cA a * zonal N a (x 0) (x 1)) *
      (∑ b ∈ Finset.range (A + 1), cB b * zonal N b (x 1) (x 2)) := rfl

/-- K^{1/2} M_1 K^{1/2} - K^{1/2} mop(w) K^{1/2} = K^{1/2} mop(v - w) K^{1/2} for M_1 = mop v -/
theorem sandwich_sub (J : ℝ) (v w : C(Col N, ℝ)) :
    Khalf N J ∘L mop (mu3 N) v ∘L Khalf N J - Khalf N J ∘L mop (mu3 N) w ∘L Khalf N J =
      Khalf N J ∘L mop (mu3 N) (v - w) ∘L Khalf N J := by
  rw [mop_sub]
  ext1 x
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]

/-- the sup bound turns into the operator bound -/
theorem norm_sandwich_mop_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (v : C(Col N, ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ x, |v x| ≤ B) : ‖Khalf N J ∘L mop (mu3 N) v ∘L Khalf N J‖ ≤ kConc N 0 J ^ 3 * B := by
  refine (norm_sandwich_le hN hJ _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (kConc_nonneg' hN 0 hJ.le) 3))
  refine (norm_mop_le _).trans ((ContinuousMap.norm_le _ hB).mpr fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hv x

/-- ★ the certified run eps_v: ‖T - K^{1/2} V_A K^{1/2}‖ ≤ k_0³ τ (2e^J + τ) -/
theorem norm_Top_sub_vert_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (A : ℕ) :
    ‖Top N J - Khalf N J ∘L mop (mu3 N) (vertC N A (fun a => kConc N a J) (fun a => kConc N a J)) ∘L Khalf N J‖ ≤
      kConc N 0 J ^ 3 * (ktail N J A * (2 * Real.exp J + ktail N J A)) := by
  have ht := ktail_nonneg hN J A
  rw [show Top N J = Khalf N J ∘L mop (mu3 N) (vJ N J) ∘L Khalf N J from rfl, sandwich_sub]
  refine norm_sandwich_mop_le hN hJ _ _ (by positivity) fun x => ?_
  rw [ContinuousMap.sub_apply, vJ_apply_split, vertC_apply]
  refine (abs_mul_sub_mul_le (vertical_tail hN J A (x 0) (x 1)) (vertical_tail hN J A (x 1) (x 2))
    (abs_exp_dot_le hJ.le _ _) (abs_exp_dot_le hJ.le _ _)).trans (le_of_eq ?_)
  simp only [ktail]
  ring

/-- ★ the certified run dTX: ‖T_X - K^{1/2} V^X_A K^{1/2}‖ ≤ k_0³ (τ' (e^J + τ) + e^J τ) -/
theorem norm_TX_sub_vert_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (A : ℕ) :
    ‖TX N J - Khalf N J ∘L mop (mu3 N) (vertC N A (fun a => deriv (kConc N a) J) (fun a => kConc N a J)) ∘L
      Khalf N J‖ ≤ kConc N 0 J ^ 3 * (dktail N J A * (Real.exp J + ktail N J A) + Real.exp J * ktail N J A) := by
  have ht := ktail_nonneg hN J A
  have ht' := dktail_nonneg hN J A
  rw [show TX N J = Khalf N J ∘L mop (mu3 N) (vJ N J * XC N) ∘L Khalf N J from rfl, sandwich_sub]
  refine norm_sandwich_mop_le hN hJ _ _ (by positivity) fun x => ?_
  have e : (vJ N J * XC N) x = (dot (x 0) (x 1) * Real.exp (J * dot (x 0) (x 1))) * Real.exp (J * dot (x 1) (x 2)) := by
    rw [ContinuousMap.mul_apply, vJ_apply_split]
    show Real.exp (J * dot (x 0) (x 1)) * Real.exp (J * dot (x 1) (x 2)) * dot (x 0) (x 1) = _
    ring
  rw [ContinuousMap.sub_apply, e, vertC_apply]
  refine (abs_mul_sub_mul_le (abs_xexp_sub_le hN hJ A (x 0) (x 1)) (vertical_tail hN J A (x 1) (x 2))
    (abs_dot_exp_dot_le hJ.le _ _) (abs_exp_dot_le hJ.le _ _)).trans (le_of_eq ?_)
  simp only [ktail]
  ring

/-- the certified run dTY: the same bound for T_Y -/
theorem norm_TY_sub_vert_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (A : ℕ) :
    ‖TY N J - Khalf N J ∘L mop (mu3 N) (vertC N A (fun a => kConc N a J) (fun a => deriv (kConc N a) J)) ∘L
      Khalf N J‖ ≤ kConc N 0 J ^ 3 * (dktail N J A * (Real.exp J + ktail N J A) + Real.exp J * ktail N J A) := by
  have ht := ktail_nonneg hN J A
  have ht' := dktail_nonneg hN J A
  rw [show TY N J = Khalf N J ∘L mop (mu3 N) (vJ N J * YC N) ∘L Khalf N J from rfl, sandwich_sub]
  refine norm_sandwich_mop_le hN hJ _ _ (by positivity) fun x => ?_
  have e : (vJ N J * YC N) x = Real.exp (J * dot (x 0) (x 1)) * (dot (x 1) (x 2) * Real.exp (J * dot (x 1) (x 2))) := by
    rw [ContinuousMap.mul_apply, vJ_apply_split]
    show Real.exp (J * dot (x 0) (x 1)) * Real.exp (J * dot (x 1) (x 2)) * dot (x 1) (x 2) = _
    ring
  rw [ContinuousMap.sub_apply, e, vertC_apply]
  refine (abs_mul_sub_mul_le (vertical_tail hN J A (x 0) (x 1)) (abs_xexp_sub_le hN hJ A (x 1) (x 2))
    (abs_exp_dot_le hJ.le _ _) (abs_dot_exp_dot_le hJ.le _ _)).trans (le_of_eq ?_)
  simp only [ktail]
  ring

/-- ★ the certified run dTXY: ‖T_XY - K^{1/2} V^{XY}_A K^{1/2}‖ ≤ k_0³ τ' (2e^J + τ') -/
theorem norm_TXY_sub_vert_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (A : ℕ) :
    ‖TXY N J - Khalf N J ∘L mop (mu3 N) (vertC N A (fun a => deriv (kConc N a) J) (fun a => deriv (kConc N a) J)) ∘L
      Khalf N J‖ ≤ kConc N 0 J ^ 3 * (dktail N J A * (2 * Real.exp J + dktail N J A)) := by
  have ht' := dktail_nonneg hN J A
  rw [show TXY N J = Khalf N J ∘L mop (mu3 N) (vJ N J * XC N * YC N) ∘L Khalf N J from rfl, sandwich_sub]
  refine norm_sandwich_mop_le hN hJ _ _ (by positivity) fun x => ?_
  have e : (vJ N J * XC N * YC N) x = (dot (x 0) (x 1) * Real.exp (J * dot (x 0) (x 1))) *
      (dot (x 1) (x 2) * Real.exp (J * dot (x 1) (x 2))) := by
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, vJ_apply_split]
    show Real.exp (J * dot (x 0) (x 1)) * Real.exp (J * dot (x 1) (x 2)) * dot (x 0) (x 1) * dot (x 1) (x 2) = _
    ring
  rw [ContinuousMap.sub_apply, e, vertC_apply]
  refine (abs_mul_sub_mul_le (abs_xexp_sub_le hN hJ A (x 0) (x 1)) (abs_xexp_sub_le hN hJ A (x 1) (x 2))
    (abs_dot_exp_dot_le hJ.le _ _) (abs_dot_exp_dot_le hJ.le _ _)).trans (le_of_eq ?_)
  ring

/-! ### |P T Q|² ≤ |P T P| |Q T Q| for T ≥ 0 -/

/-- Cauchy–Schwarz for the form ⟪u, T v⟫ of a positive self-adjoint T -/
theorem inner_sq_le_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsSelfAdjoint T) (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (u v : E) :
    ⟪u, T v⟫_ℝ ^ 2 ≤ ⟪u, T u⟫_ℝ * ⟪v, T v⟫_ℝ := by
  have hsym : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := by rw [real_inner_comm, sa_inner T hT]
  have key : ∀ t : ℝ, 0 ≤ ⟪v, T v⟫_ℝ * (t * t) + 2 * ⟪u, T v⟫_ℝ * t + ⟪u, T u⟫_ℝ := by
    intro t
    have h := hpos (u + t • v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hsym] at h
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- ★ the certified run: ‖P T Q‖² ≤ ‖P T P‖ ‖Q T Q‖ for T ≥ 0 and self-adjoint P, Q -/
theorem norm_sq_comp_le_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T P Q : E →L[ℝ] E) (hT : IsSelfAdjoint T) (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hP : IsSelfAdjoint P)
    (hQ : IsSelfAdjoint Q) : ‖P ∘L T ∘L Q‖ ^ 2 ≤ ‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖ := by
  have ha := norm_nonneg (P ∘L T ∘L P)
  have hb := norm_nonneg (Q ∘L T ∘L Q)
  have hab : 0 ≤ ‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖ := mul_nonneg ha hb
  have hR : ∀ (R : E →L[ℝ] E), IsSelfAdjoint R → ∀ x, ⟪R x, T (R x)⟫_ℝ ≤ ‖R ∘L T ∘L R‖ * ‖x‖ ^ 2 := by
    intro R hR x
    have h1 : ⟪R x, T (R x)⟫_ℝ = ⟪x, (R ∘L T ∘L R) x⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← sa_inner R hR]
    rw [h1]
    calc ⟪x, (R ∘L T ∘L R) x⟫_ℝ ≤ ‖x‖ * ‖(R ∘L T ∘L R) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖R ∘L T ∘L R‖ * ‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖R ∘L T ∘L R‖ * ‖x‖ ^ 2 := by ring
  have hkey : ∀ y, ‖(P ∘L T ∘L Q) y‖ ≤ Real.sqrt (‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖) * ‖y‖ := by
    intro y
    set z := (P ∘L T ∘L Q) y with hzdef
    have hz : ‖z‖ ^ 2 = ⟪P z, T (Q y)⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, sa_inner P hP]
      rfl
    have h4 : (‖z‖ ^ 2) ^ 2 ≤ (‖P ∘L T ∘L P‖ * ‖z‖ ^ 2) * (‖Q ∘L T ∘L Q‖ * ‖y‖ ^ 2) := by
      calc (‖z‖ ^ 2) ^ 2 = ⟪P z, T (Q y)⟫_ℝ ^ 2 := by rw [hz]
        _ ≤ ⟪P z, T (P z)⟫_ℝ * ⟪Q y, T (Q y)⟫_ℝ := inner_sq_le_of_pos T hT hpos (P z) (Q y)
        _ ≤ (‖P ∘L T ∘L P‖ * ‖z‖ ^ 2) * (‖Q ∘L T ∘L Q‖ * ‖y‖ ^ 2) :=
            mul_le_mul (hR P hP z) (hR Q hQ y) (hpos _) (mul_nonneg ha (sq_nonneg _))
    have h5 : ‖z‖ ^ 2 ≤ ‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖ * ‖y‖ ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg ‖z‖) with h0 | hz0
      · rw [← h0]
        exact mul_nonneg hab (sq_nonneg _)
      · nlinarith [h4]
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖ * ‖y‖ ^ 2) := Real.sqrt_le_sqrt h5
      _ = Real.sqrt (‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖) * ‖y‖ := by
          rw [Real.sqrt_mul hab, Real.sqrt_sq (norm_nonneg _)]
  have hop := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hkey
  calc ‖P ∘L T ∘L Q‖ ^ 2 ≤ Real.sqrt (‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = ‖P ∘L T ∘L P‖ * ‖Q ∘L T ∘L Q‖ := Real.sq_sqrt hab

end G2S4a
