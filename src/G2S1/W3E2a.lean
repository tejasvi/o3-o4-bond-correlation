/-
G2S1.W3E2a (W3c;: R_τK^{1/2} on the zonal decomposition, for (E2) of Lemma A.4.
Row integrals of a zonal series; a product of zonal series acts on the four states e_i by the product of its coefficients at the
degrees s_i of e_i (so Π_s e_i = [s = s_i] e_i and R_τK^{1/2} e_i = c e_i); hence R_τK^{1/2} and K^{1/2} commute with P_w and
Q_w on H. The expansion R_τK^{1/2} = Σ_s c_τ(s) Π_s gives ‖R_τK^{1/2} q‖ ≤ C‖q‖ on H ∩ H_4^⊥ when |c_τ(s)| ≤ C for |s| ≥ 4.
-/
import G2S1.W3E1b

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem zonal_zero_eq (u v : Sph N) : zonal N 0 u v = 1 := by simp [zonal, dConc_zero, CConc]

theorem summable_single (hN : 2 ≤ N) (a : ℕ) :
    Summable fun b => |(Pi.single a (1 : ℝ) : ℕ → ℝ) b| * dConc N b := by
  refine summable_of_ne_finset_zero (s := {a}) fun b hb => ?_
  simp only [Finset.mem_singleton] at hb
  simp [Pi.single_apply, hb]

theorem int_zser_zonal (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (a : ℕ)
    (x y : Sph N) : ∫ w, zser N c x w * zonal N a w y ∂(omega N) = c a * zonal N a x y := by
  have h := zser_comp hN c (Pi.single a 1) hc (summable_single hN a) x y
  simp only [zser_single hN] at h
  rw [← h.tsum_eq, tsum_eq_single a]
  · simp
  · intro b hb; simp [Pi.single_apply, hb]

theorem int_zser0 (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (x : Sph N) :
    ∫ w, zser N c x w ∂(omega N) = c 0 := by
  have h := int_zser_zonal hN c hc 0 x x
  simp only [zonal_zero_eq, mul_one] at h
  exact h

theorem int_zser1 (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (x : Sph N) (k : Fin N) :
    ∫ w, zser N c x w * (w : Amb N) k ∂(omega N) = c 1 * (x : Amb N) k := by
  set ek : Sph N := ⟨EuclideanSpace.single k 1, by simp⟩
  have h := int_zser_zonal hN c hc 1 x ek
  have hd : ∀ v : Sph N, dot v ek = (v : Amb N) k := by
    intro v
    simp [dot, ek, EuclideanSpace.inner_single_right]
  have hz : ∀ v : Sph N, zonal N 1 v ek = (N : ℝ) * (v : Amb N) k := by
    intro v
    simp only [zonal, dConc_one hN, hd]
    rfl
  simp only [hz] at h
  have hN' : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2 : ∫ w, zser N c x w * ((N : ℝ) * (w : Amb N) k) ∂(omega N) =
      (N : ℝ) * ∫ w, zser N c x w * (w : Amb N) k ∂(omega N) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    ring
  rw [h2] at h
  exact mul_left_cancel₀ hN' (h.trans (by ring))

/-- one row factor of a product of zonal series: c(x, w) w_k or c(x, w) -/
def rowG (c : ℕ → ℝ) (b : Bool) (k : Fin N) (x w : Sph N) : ℝ := zser N c x w * (if b then (w : Amb N) k else 1)

theorem int_rowG (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (b : Bool) (k : Fin N)
    (x : Sph N) : ∫ w, rowG c b k x w ∂(omega N) = if b then c 1 * (x : Amb N) k else c 0 := by
  cases b
  · simp only [rowG, Bool.false_eq_true, ↓reduceIte, mul_one]; exact int_zser0 hN c hc x
  · simp only [rowG, ↓reduceIte]; exact int_zser1 hN c hc x k

theorem cont_zser (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (x : Sph N) :
    Continuous fun w : Sph N => zser N c x w :=
  (continuous_zser hN c hc).comp (continuous_const.prodMk continuous_id)

theorem cont_rowG (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (b : Bool) (k : Fin N)
    (x : Sph N) : Continuous fun w : Sph N => rowG c b k x w := by
  cases b
  · simp only [rowG, Bool.false_eq_true, ↓reduceIte, mul_one]; exact cont_zser hN c hc x
  · simp only [rowG, ↓reduceIte]; exact (cont_zser hN c hc x).mul (w1_coord_cont k)

theorem int_rowsG (hN : 2 ≤ N) (c : Fin 3 → ℕ → ℝ) (hc : ∀ r, Summable fun a => |c r a| * dConc N a)
    (b0 b1 b2 : Bool) (x : Col N) :
    ∫ y, ∑ k : Fin N, rowG (c 0) b0 k (x 0) (y 0) * rowG (c 1) b1 k (x 1) (y 1) * rowG (c 2) b2 k (x 2) (y 2) ∂(mu3 N)
      = ∑ k : Fin N, (∫ w, rowG (c 0) b0 k (x 0) w ∂(omega N)) * (∫ w, rowG (c 1) b1 k (x 1) w ∂(omega N))
          * (∫ w, rowG (c 2) b2 k (x 2) w ∂(omega N)) := by
  have hN0 : 0 < N := by omega
  have := omega_isProbabilityMeasure N hN0
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun k _ => int_prod3 _ _ _
  · intro k _
    refine integrable_of_continuous_compact _ ?_
    exact (((cont_rowG hN _ (hc 0) b0 k (x 0)).comp (continuous_apply 0)).mul
      ((cont_rowG hN _ (hc 1) b1 k (x 1)).comp (continuous_apply 1))).mul
      ((cont_rowG hN _ (hc 2) b2 k (x 2)).comp (continuous_apply 2))

/-- the degrees of the four states: e_0 ↦ (0,0,0), e_1 = √N X ↦ (1,1,0), e_2 = √N Z ↦ (1,0,1), e_3 = √N Y ↦ (0,1,1) -/
def sIdx : Fin 4 → Fin 3 → ℕ := ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

theorem kint_zprod_eFn (hN : 2 ≤ N) (c : Fin 3 → ℕ → ℝ) (hc : ∀ r, Summable fun a => |c r a| * dConc N a)
    (i : Fin 4) (x : Col N) :
    ∫ y, (∏ r, zser N (c r) (x r) (y r)) * eFn N i y ∂(mu3 N) = (∏ r, c r (sIdx i r)) * eFn N i x := by
  have hdot : ∀ (τ τ' : Fin 3) (y : Col N), dot (y τ) (y τ') = ∑ k : Fin N, (y τ : Amb N) k * (y τ' : Amb N) k :=
    fun τ τ' y => inner_eq_sum _ _
  have pair : ∀ (b0 b1 b2 : Bool) (g : Col N → ℝ),
      (∀ y, (∏ r, zser N (c r) (x r) (y r)) * g y = Real.sqrt N
        * ∑ k : Fin N, rowG (c 0) b0 k (x 0) (y 0) * rowG (c 1) b1 k (x 1) (y 1) * rowG (c 2) b2 k (x 2) (y 2)) →
      ∫ y, (∏ r, zser N (c r) (x r) (y r)) * g y ∂(mu3 N) = Real.sqrt N * ∑ k : Fin N,
        (∫ w, rowG (c 0) b0 k (x 0) w ∂(omega N)) * (∫ w, rowG (c 1) b1 k (x 1) w ∂(omega N))
          * (∫ w, rowG (c 2) b2 k (x 2) w ∂(omega N)) := by
    intro b0 b1 b2 g hg
    rw [integral_congr_ae (Filter.Eventually.of_forall hg), integral_const_mul, int_rowsG hN c hc]
  have i0 := int_rowG hN _ (hc 0)
  have i1 := int_rowG hN _ (hc 1)
  have i2 := int_rowG hN _ (hc 2)
  fin_cases i
  · show ∫ y, (∏ r, zser N (c r) (x r) (y r)) * eFn N 0 y ∂(mu3 N) = (∏ r, c r (sIdx 0 r)) * eFn N 0 x
    have e0 : ∀ y : Col N, eFn N 0 y = 1 := fun y => rfl
    simp only [e0, mul_one, Fin.prod_univ_three]
    rw [int_prod3 (fun w => zser N (c 0) (x 0) w) (fun w => zser N (c 1) (x 1) w) (fun w => zser N (c 2) (x 2) w),
      int_zser0 hN _ (hc 0), int_zser0 hN _ (hc 1), int_zser0 hN _ (hc 2)]
    rfl
  · show ∫ y, (∏ r, zser N (c r) (x r) (y r)) * eFn N 1 y ∂(mu3 N) = (∏ r, c r (sIdx 1 r)) * eFn N 1 x
    rw [pair true true false (eFn N 1) (fun y => by
      show (∏ r, zser N (c r) (x r) (y r)) * (Real.sqrt N * dot (y 0) (y 1)) = _
      rw [Fin.prod_univ_three, hdot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowG, ↓reduceIte, Bool.false_eq_true]
      ring)]
    simp only [i0, i1, i2, ↓reduceIte, Bool.false_eq_true]
    rw [Fin.prod_univ_three]
    show _ = c 0 1 * c 1 1 * c 2 0 * (Real.sqrt N * dot (x 0) (x 1))
    rw [hdot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · show ∫ y, (∏ r, zser N (c r) (x r) (y r)) * eFn N 2 y ∂(mu3 N) = (∏ r, c r (sIdx 2 r)) * eFn N 2 x
    rw [pair true false true (eFn N 2) (fun y => by
      show (∏ r, zser N (c r) (x r) (y r)) * (Real.sqrt N * dot (y 0) (y 2)) = _
      rw [Fin.prod_univ_three, hdot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowG, ↓reduceIte, Bool.false_eq_true]
      ring)]
    simp only [i0, i1, i2, ↓reduceIte, Bool.false_eq_true]
    rw [Fin.prod_univ_three]
    show _ = c 0 1 * c 1 0 * c 2 1 * (Real.sqrt N * dot (x 0) (x 2))
    rw [hdot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · show ∫ y, (∏ r, zser N (c r) (x r) (y r)) * eFn N 3 y ∂(mu3 N) = (∏ r, c r (sIdx 3 r)) * eFn N 3 x
    rw [pair false true true (eFn N 3) (fun y => by
      show (∏ r, zser N (c r) (x r) (y r)) * (Real.sqrt N * dot (y 1) (y 2)) = _
      rw [Fin.prod_univ_three, hdot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rowG, ↓reduceIte, Bool.false_eq_true]
      ring)]
    simp only [i0, i1, i2, ↓reduceIte, Bool.false_eq_true]
    rw [Fin.prod_univ_three]
    show _ = c 0 0 * c 1 1 * c 2 1 * (Real.sqrt N * dot (x 1) (x 2))
    rw [hdot]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- a product of zonal series acts on e_i by the product of its coefficients at the degrees of e_i -/
theorem kop_zprod_eL (hN : 2 ≤ N) (c : Fin 3 → ℕ → ℝ) (hc : ∀ r, Summable fun a => |c r a| * dConc N a)
    (K : C(Col N × Col N, ℝ)) (hK : ∀ x y : Col N, K (x, y) = ∏ r, zser N (c r) (x r) (y r)) (i : Fin 4) :
    kop (mu3 N) K (eL N i) = (∏ r, c r (sIdx i r)) • eL N i := by
  have hkint : kint (mu3 N) K (eL N i) = (∏ r, c r (sIdx i r)) • eFn N i := by
    ext x
    rw [kint_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_congr_ae ((toL2_ae (mu3 N) (eFn N i)).mono fun y hy => by beta_reduce; rw [eL, hy])]
    simp only [hK]
    exact kint_zprod_eFn hN c hc i x
  rw [kop_apply, hkint, map_smul]
  rfl

/-- the coefficients of R_τK^{1/2}: r_l √k_l in row τ, √k_l in the other rows -/
def cRow (N : ℕ) (J : ℝ) (τ r : Fin 3) : ℕ → ℝ := if r = τ then rsk N J else sqk N J

def cR (N : ℕ) (J : ℝ) (τ : Fin 3) (s : Fin 3 → ℕ) : ℝ := ∏ r, cRow N J τ r (s r)

theorem summable_cRow (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ r : Fin 3) :
    Summable fun a => |cRow N J τ r a| * dConc N a := by
  unfold cRow
  split_ifs
  · exact summable_rsk hN hJ
  · exact summable_sqk hN hJ.le

theorem kerC_single_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (x y : Col N) :
    kerC N J {τ} (x, y) = ∏ r, zser N (cRow N J τ r) (x r) (y r) := by
  rw [kerC_apply hN hJ]
  simp only [kerFn]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases h : r = τ
  · simp [rowK, cRow, h, gRate]
  · simp [rowK, cRow, h, gHalf]

theorem RKhalf_eL (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (i : Fin 4) :
    RKhalf N J τ (eL N i) = cR N J τ (sIdx i) • eL N i :=
  kop_zprod_eL hN (cRow N J τ) (summable_cRow hN hJ τ) _ (kerC_single_eq hN hJ τ) i

theorem PiS_eL (hN : 2 ≤ N) (s : Fin 3 → ℕ) (i : Fin 4) :
    PiS N s (eL N i) = (∏ r, (Pi.single (s r) (1 : ℝ) : ℕ → ℝ) (sIdx i r)) • eL N i :=
  kop_zprod_eL hN (fun r => Pi.single (s r) 1) (fun r => summable_single hN (s r)) (zonalSC N s)
    (fun x y => by simp only [zonalSC, ContinuousMap.coe_mk, zser_single hN]) i

/-- R_τK^{1/2} commutes with P_w -/
theorem Pw_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (x : Lp ℝ 2 (mu3 N)) :
    Pw N (RKhalf N J τ x) = RKhalf N J τ (Pw N x) := by
  rw [Pw_apply, Pw_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sa_inner _ (RKhalf_isSelfAdjoint hN hJ τ), RKhalf_eL hN hJ τ i, real_inner_smul_left, map_smul,
    RKhalf_eL hN hJ τ i, smul_smul, mul_comm]

/-- on H, R_τK^{1/2} commutes with Q_w -/
theorem Qw_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    Qw N (RKhalf N J τ x) = RKhalf N J τ (Qw N x) := by
  rw [Qw_apply, Qw_apply, PH_of_mem _ (RKhalf_mem hN hJ τ x hx), PH_of_mem _ hx, Pw_RKhalf hN hJ τ, map_sub]

/-- on H, K^{1/2} commutes with Q_w -/
theorem Qw_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ Hinv N) :
    Qw N (Khalf N J x) = Khalf N J (Qw N x) := by
  have hPK : Pw N (Khalf N J x) = Khalf N J (Pw N x) := by
    rw [Pw_apply, Pw_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sa_inner _ (Khalf_isSelfAdjoint hN hJ), Khalf_eL hN hJ i, real_inner_smul_left, map_smul,
      Khalf_eL hN hJ i, smul_smul, mul_comm]
  rw [Qw_apply, Qw_apply, PH_of_mem _ (Khalf_mem hN hJ x hx), PH_of_mem _ hx, hPK, map_sub]

/-- **R_τK^{1/2} = Σ_s c_τ(s) Π_s** (norm-convergent), as K^{1/2} = Σ_s √k_s Π_s -/
theorem hasSum_zprod (hN : 2 ≤ N) (c : Fin 3 → ℕ → ℝ) (hc : ∀ r, Summable fun a => |c r a| * dConc N a)
    (K : C(Col N × Col N, ℝ)) (hK : ∀ x y : Col N, K (x, y) = ∏ r, zser N (c r) (x r) (y r)) :
    HasSum (fun s : Fin 3 → ℕ => (∏ r, c r (s r)) • PiS N s) (kop (mu3 N) K) := by
  have hnorm : Summable fun s : Fin 3 → ℕ => ‖(∏ r, c r (s r)) • zonalSC N s‖ := by
    have hp := hasSum_prod_three (fun r l => |c r l| * dConc N l)
      (fun r => (hc r).congr fun l => by
        rw [Real.norm_eq_abs (|c r l| * dConc N l), abs_of_nonneg (mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN l).le)])
    refine Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => ?_) hp.summable
    rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    calc (∏ r, |c r (s r)|) * ‖zonalSC N s‖ ≤ (∏ r, |c r (s r)|) * ∏ r, dConc N (s r) :=
          mul_le_mul_of_nonneg_left (norm_zonalSC_le hN s) (Finset.prod_nonneg fun r _ => abs_nonneg _)
      _ = ∏ r, |c r (s r)| * dConc N (s r) := by rw [← Finset.prod_mul_distrib]
  obtain ⟨F, hF⟩ := hnorm.of_norm
  have hFk : F = K := by
    ext ⟨x, y⟩
    have hp := hF.map (ContinuousMap.evalCLM ℝ (x, y)) (ContinuousMap.evalCLM ℝ (x, y)).continuous
    have hp2 := hasSum_prod_three (fun r l => c r l * zonal N l (x r) (y r))
      (fun r => by
        refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) (hc r)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_zonal_le hN _ _ _) (abs_nonneg _))
    rw [hK]
    simp only [zser]
    refine hp.unique (hp2.congr_fun fun s => ?_)
    simp only [Function.comp, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, zonalSC,
      ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  rw [hFk] at hF
  have h := hF.map (kopL (mu3 N)) (kopL (mu3 N)).continuous
  have e2 : (⇑(kopL (mu3 N)) ∘ fun s => (∏ r, c r (s r)) • zonalSC N s) =
      fun s => (∏ r, c r (s r)) • PiS N s := by
    funext s
    simp only [Function.comp_apply, map_smul, kopL_apply, PiS]
  rw [e2, kopL_apply] at h
  exact h

theorem hasSum_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) :
    HasSum (fun s : Fin 3 → ℕ => cR N J τ s • PiS N s) (RKhalf N J τ) :=
  hasSum_zprod hN (cRow N J τ) (summable_cRow hN hJ τ) _ (kerC_single_eq hN hJ τ)

/-- **the level-≥2 bound for R_τK^{1/2}** from a bound on its coefficients at |s| ≥ 4 -/
theorem RKhalf_level2 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (C : ℝ) (hC0 : 0 ≤ C)
    (hcoef : ∀ s : Fin 3 → ℕ, 4 ≤ s 0 + s 1 + s 2 → |cR N J τ s| ≤ C)
    (q : Lp ℝ 2 (mu3 N)) (hqH : q ∈ Hinv N) (hqe : ∀ i, ⟪eL N i, q⟫_ℝ = 0) : ‖RKhalf N J τ q‖ ≤ C * ‖q‖ := by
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
  set c : (Fin 3 → ℕ) → ℝ := fun s => if s ∈ S then 0 else cR N J τ s with hcdef
  set A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := RKhalf N J τ - ∑ s ∈ S, cR N J τ s • PiS N s with hAdef
  have hA : HasSum (fun s => c s • PiS N s) A := by
    have h1 := hasSum_RKhalf hN hJ τ
    have h2 : HasSum (fun s => if s ∈ S then cR N J τ s • PiS N s else 0) (∑ s ∈ S, cR N J τ s • PiS N s) := by
      have e : (∑ s ∈ S, cR N J τ s • PiS N s) = ∑ s ∈ S, (if s ∈ S then cR N J τ s • PiS N s else 0) :=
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
  have hnorm : ‖A‖ ≤ C := by
    refine norm_diag_le hN c A hA _ hC0 (fun s => ?_)
    simp only [hcdef]
    split_ifs with hs
    · simp [hC0]
    · exact hcoef s (by rw [hS] at hs; omega)
  have hAq : A q = RKhalf N J τ q := by
    rw [hAdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
    rw [Finset.sum_eq_zero (fun s hs => by
      rw [ContinuousLinearMap.smul_apply, PiS_small_eq_zero hN q hqH hqe s ((hS s).mp hs), smul_zero]), sub_zero]
  rw [← hAq]
  exact (A.le_opNorm q).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

end G2S1W
