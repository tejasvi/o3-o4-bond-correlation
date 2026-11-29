/-
G2S4a.ZonalOps: the operators of Section 6.3 on L²(ω^{⊗3}).
- one-spin kernels g = Σ_ℓ √k_ℓ Π_ℓ (K_1^{1/2}) and gr = Σ_ℓ r_ℓ √k_ℓ Π_ℓ (R K_1^{1/2});
- ∫ g(x,z) g(z,y) dω(z) = e^{J x·y} and ∫ g(x,z) gr(z,y) dω(z) = (x·y) e^{J x·y} (display (2) and (3));
- the column kernels: row τ carries gr if τ ∈ S, else g; their compositions give the bond kernel K with the rows of
  S ∪ S' multiplied by σ_τ·σ'_τ (the horizontal-bond insertions);
- K^{1/2} = `Khalf`, R_τ K^{1/2} = `RKhalf τ`, K = `Kop`, V = `Vop`, T = K^{1/2} V K^{1/2} = `Top`.
-/
import G2S4a.ZonalSum

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### One-spin series -/

/-- Σ_a c_a Π_a(x, y) -/
def zser (N : ℕ) (c : ℕ → ℝ) (x y : Sph N) : ℝ := ∑' a, c a * zonal N a x y

theorem zser_symm (c : ℕ → ℝ) (x y : Sph N) : zser N c x y = zser N c y x := by
  unfold zser
  congr 1
  funext a
  rw [zonal_symm]

theorem zser_hasSum (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) (x y : Sph N) :
    HasSum (fun a => c a * zonal N a x y) (zser N c x y) := by
  refine (Summable.of_norm_bounded hc fun a => ?_).hasSum
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_zonal_le hN a x y) (abs_nonneg _)

theorem continuous_zser (hN : 2 ≤ N) (c : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a) :
    Continuous fun p : Sph N × Sph N => zser N c p.1 p.2 := by
  unfold zser
  refine continuous_tsum (fun a => continuous_const.mul (continuous_zonal N a)) hc fun a p => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_zonal_le hN a p.1 p.2) (abs_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **one-spin composition**: ∫ (Σ_a c_a Π_a(x,z)) (Σ_b e_b Π_b(z,y)) dω(z) = Σ_a c_a e_a Π_a(x,y) -/
theorem zser_comp (hN : 2 ≤ N) (c e : ℕ → ℝ) (hc : Summable fun a => |c a| * dConc N a)
    (he : Summable fun b => |e b| * dConc N b) (x y : Sph N) :
    HasSum (fun a => c a * e a * zonal N a x y) (∫ z, zser N c x z * zser N e z y ∂(omega N)) := by
  have := omega_isProbabilityMeasure N (by omega)
  have hnn : ∀ (f : ℕ → ℝ) a, 0 ≤ |f a| * dConc N a := fun f a => mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le
  have hS := hasSum_integral_of_bound (μ := omega N)
    (fun p : ℕ × ℕ => fun z => (c p.1 * zonal N p.1 x z) * (e p.2 * zonal N p.2 z y))
    (fun z => zser N c x z * zser N e z y)
    (fun p => (|c p.1| * dConc N p.1) * (|e p.2| * dConc N p.2))
    (fun p => ((continuous_const.mul (continuous_zonal_right N p.1 x)).mul
      (continuous_const.mul (continuous_zonal_left N p.2 y))).aestronglyMeasurable)
    (fun p z => by
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_zonal_le hN _ x z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_zonal_le hN _ z y) (abs_nonneg _)) (by positivity) (hnn c _))
    (hc.mul_of_nonneg he (hnn c) (hnn e))
    (fun z => (zser_hasSum hN c hc x z).mul (zser_hasSum hN e he z y)
      (summable_mul_of_summable_norm (zser_hasSum hN c hc x z).summable.norm
        (zser_hasSum hN e he z y).summable.norm))
  have hS' : HasSum (fun p : ℕ × ℕ => if p.1 = p.2 then c p.1 * e p.1 * zonal N p.1 x y else 0)
      (∫ z, zser N c x z * zser N e z y ∂(omega N)) := by
    refine hS.congr_fun fun p => ?_
    have h : ∀ z, (c p.1 * zonal N p.1 x z) * (e p.2 * zonal N p.2 z y)
        = (c p.1 * e p.2) * (zonal N p.1 x z * zonal N p.2 z y) := fun z => by ring
    simp only [h]
    rw [integral_const_mul, zonal_proj hN]
    split_ifs with h1
    · rw [h1]
    · rw [mul_zero]
  have hinj : Function.Injective (fun a : ℕ => (a, a)) := fun a b h => by simpa using h
  have hzero : ∀ p ∉ Set.range (fun a : ℕ => (a, a)),
      (if p.1 = p.2 then c p.1 * e p.1 * zonal N p.1 x y else 0) = 0 := by
    intro p hp
    rw [if_neg]
    intro h
    exact hp ⟨p.1, by ext <;> simp [h]⟩
  exact ((hinj.hasSum_iff hzero).mpr hS').congr_fun fun a => by simp

/-- √k_ℓ(J) -/
def sqk (N : ℕ) (J : ℝ) (l : ℕ) : ℝ := Real.sqrt (kConc N l J)
/-- r_ℓ(J) √k_ℓ(J) -/
def rsk (N : ℕ) (J : ℝ) (l : ℕ) : ℝ := rate N l J * Real.sqrt (kConc N l J)

theorem summable_sqk (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) : Summable fun a => |sqk N J a| * dConc N a := by
  refine (summable_scale_sqrt_kConc hN 0 hJ).congr fun a => ?_
  simp [sqk, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem summable_rsk (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Summable fun a => |rsk N J a| * dConc N a :=
  summable_rate_sqrt hN hJ

/-- the kernel of K_1^{1/2} -/
def gHalf (N : ℕ) (J : ℝ) (x y : Sph N) : ℝ := zser N (sqk N J) x y
/-- the kernel of R K_1^{1/2} -/
def gRate (N : ℕ) (J : ℝ) (x y : Sph N) : ℝ := zser N (rsk N J) x y

theorem gHalf_gHalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (x y : Sph N) :
    ∫ z, gHalf N J x z * gHalf N J z y ∂(omega N) = Real.exp (J * dot x y) := by
  have h := zser_comp hN (sqk N J) (sqk N J) (summable_sqk hN hJ) (summable_sqk hN hJ) x y
  have h2 : (fun a => sqk N J a * sqk N J a * zonal N a x y) = fun a => kConc N a J * zonal N a x y := by
    funext a
    simp only [sqk]
    rw [Real.mul_self_sqrt (kConc_nonneg' hN a hJ)]
  rw [h2] at h
  exact h.unique (exp_dot_hasSum hN J x y)

theorem gHalf_gRate (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Sph N) :
    ∫ z, gHalf N J x z * gRate N J z y ∂(omega N) = dot x y * Real.exp (J * dot x y) := by
  have h := zser_comp hN (sqk N J) (rsk N J) (summable_sqk hN hJ.le) (summable_rsk hN hJ) x y
  have h2 : (fun a => sqk N J a * rsk N J a * zonal N a x y) = fun a => deriv (kConc N a) J * zonal N a x y := by
    funext a
    have hk := kConc_pos hN a hJ
    simp only [sqk, rsk, rate]
    congr 1
    rw [show Real.sqrt (kConc N a J) * (deriv (kConc N a) J / kConc N a J * Real.sqrt (kConc N a J)) =
        deriv (kConc N a) J / kConc N a J * (Real.sqrt (kConc N a J) * Real.sqrt (kConc N a J)) by ring,
      Real.mul_self_sqrt hk.le, div_mul_cancel₀ _ hk.ne']
  rw [h2] at h
  exact h.unique (deriv_exp_hasSum hN hJ x y)

theorem gRate_gHalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Sph N) :
    ∫ z, gRate N J x z * gHalf N J z y ∂(omega N) = dot x y * Real.exp (J * dot x y) := by
  have h := zser_comp hN (rsk N J) (sqk N J) (summable_rsk hN hJ) (summable_sqk hN hJ.le) x y
  have h' := zser_comp hN (sqk N J) (rsk N J) (summable_sqk hN hJ.le) (summable_rsk hN hJ) x y
  have hc : (fun a => rsk N J a * sqk N J a * zonal N a x y) = fun a => sqk N J a * rsk N J a * zonal N a x y := by
    funext a; ring
  rw [hc] at h
  rw [show ∫ z, gRate N J x z * gHalf N J z y ∂(omega N) = ∫ z, zser N (rsk N J) x z * zser N (sqk N J) z y ∂(omega N)
    from rfl, h.unique h']
  exact gHalf_gRate hN hJ x y

/-! ### Column kernels -/

/-- a continuous function from a function, 0 if the function is not continuous -/
def mkC {Y : Type*} [TopologicalSpace Y] (f : Y → ℝ) : C(Y, ℝ) := by
  classical exact if h : Continuous f then ⟨f, h⟩ else 0

theorem mkC_apply {Y : Type*} [TopologicalSpace Y] (f : Y → ℝ) (h : Continuous f) (y : Y) : mkC f y = f y := by
  unfold mkC
  rw [dif_pos h]
  rfl

/-- the row kernel: gr in the rows of S, g in the other rows -/
def rowK (N : ℕ) (J : ℝ) (S : Finset (Fin 3)) (τ : Fin 3) (x y : Sph N) : ℝ :=
  if τ ∈ S then gRate N J x y else gHalf N J x y

/-- the column kernel ∏_τ rowK -/
def kerFn (N : ℕ) (J : ℝ) (S : Finset (Fin 3)) (p : Col N × Col N) : ℝ := ∏ τ, rowK N J S τ (p.1 τ) (p.2 τ)

theorem continuous_rowK (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S : Finset (Fin 3)) (τ : Fin 3) :
    Continuous fun p : Sph N × Sph N => rowK N J S τ p.1 p.2 := by
  unfold rowK
  split_ifs
  · exact continuous_zser hN _ (summable_rsk hN hJ)
  · exact continuous_zser hN _ (summable_sqk hN hJ.le)

theorem continuous_kerFn (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S : Finset (Fin 3)) :
    Continuous (kerFn N J S) := by
  show Continuous fun p : Col N × Col N => ∏ τ, rowK N J S τ (p.1 τ) (p.2 τ)
  refine continuous_finsetProd _ fun τ _ => ?_
  have h1 : Continuous fun p : Col N × Col N => ((p.1 τ, p.2 τ) : Sph N × Sph N) :=
    ((continuous_apply τ).comp continuous_fst).prodMk ((continuous_apply τ).comp continuous_snd)
  exact (continuous_rowK hN hJ S τ).comp h1

def kerC (N : ℕ) (J : ℝ) (S : Finset (Fin 3)) : C(Col N × Col N, ℝ) := mkC (kerFn N J S)

theorem kerC_apply (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S : Finset (Fin 3)) (p : Col N × Col N) :
    kerC N J S p = kerFn N J S p := mkC_apply _ (continuous_kerFn hN hJ S) p

/-- the row factor σ_τ · σ'_τ -/
def rowDotC (N : ℕ) (τ : Fin 3) : C(Col N × Col N, ℝ) := ⟨fun p => dot (p.1 τ) (p.2 τ), continuous_rowDot τ⟩

/-- the bond kernel with the rows of S multiplied by σ_τ · σ'_τ -/
def insC (N : ℕ) (J : ℝ) (S : Finset (Fin 3)) : C(Col N × Col N, ℝ) :=
  ⟨fun p => ∏ τ, (if τ ∈ S then dot (p.1 τ) (p.2 τ) else 1) * rowExp J τ p, by
    refine continuous_finset_prod _ fun τ _ => ?_
    refine Continuous.mul ?_ (Real.continuous_exp.comp (continuous_const.mul (continuous_rowDot τ)))
    split_ifs
    · exact continuous_rowDot τ
    · exact continuous_const⟩

theorem insC_empty (J : ℝ) : insC N J ∅ = κJ N J := by
  ext p
  simp [insC, κJ]

theorem insC_single (J : ℝ) (τ : Fin 3) : insC N J {τ} = κJ N J * rowDotC N τ := by
  ext p
  simp only [insC, κJ, rowDotC, ContinuousMap.coe_mk, ContinuousMap.mul_apply, Finset.mem_singleton]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ τ, if_pos (Finset.mem_univ τ)]
  ring

theorem insC_pair (J : ℝ) (τ τ' : Fin 3) (h : τ ≠ τ') :
    insC N J {τ, τ'} = κJ N J * rowDotC N τ * rowDotC N τ' := by
  ext p
  simp only [insC, κJ, rowDotC, ContinuousMap.coe_mk, ContinuousMap.mul_apply]
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ x : Fin 3, (if x ∈ ({τ, τ'} : Finset (Fin 3)) then dot (p.1 x) (p.2 x) else 1) =
      dot (p.1 τ) (p.2 τ) * dot (p.1 τ') (p.2 τ') := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair h]
  rw [h1]
  ring

/-- **composition of column kernels**: for disjoint S, S', ∫ ker_S(x, z) ker_{S'}(z, y) = ins_{S ∪ S'}(x, y) -/
theorem kcomp_kerC (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S S' : Finset (Fin 3)) (hd : Disjoint S S') :
    kcomp (mu3 N) (kerC N J S) (kerC N J S') = insC N J (S ∪ S') := by
  ext ⟨x, y⟩
  rw [kcomp_apply]
  simp only [kerC_apply hN hJ, kerFn]
  have e1 : (fun z : Col N => (∏ τ, rowK N J S τ (x τ) (z τ)) * ∏ τ, rowK N J S' τ (z τ) (y τ)) =
      fun z => ∏ τ, (fun τ w => rowK N J S τ (x τ) w * rowK N J S' τ w (y τ)) τ (z τ) := by
    funext z
    rw [← Finset.prod_mul_distrib]
  rw [e1]
  have hprod := integral_fintype_prod_eq_prod (ι := Fin 3) (E := fun _ => Sph N) (μ := fun _ : Fin 3 => omega N)
    (fun τ w => rowK N J S τ (x τ) w * rowK N J S' τ w (y τ))
  refine hprod.trans ?_
  simp only [insC, ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun τ _ => ?_
  simp only [rowK, rowExp, Finset.mem_union]
  by_cases h1 : τ ∈ S
  · have h2 : τ ∉ S' := Finset.disjoint_left.mp hd h1
    simp only [h1, h2, if_true, if_false, true_or]
    exact gRate_gHalf hN hJ (x τ) (y τ)
  · by_cases h2 : τ ∈ S'
    · simp only [h1, h2, if_true, if_false, or_true]
      exact gHalf_gRate hN hJ (x τ) (y τ)
    · simp only [h1, h2, if_false, or_false, one_mul]
      exact gHalf_gHalf hN hJ.le (x τ) (y τ)

theorem kerC_symm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S : Finset (Fin 3)) (x y : Col N) :
    kerC N J S (x, y) = kerC N J S (y, x) := by
  rw [kerC_apply hN hJ, kerC_apply hN hJ]
  unfold kerFn rowK gHalf gRate
  refine Finset.prod_congr rfl fun τ _ => ?_
  split_ifs <;> exact zser_symm _ _ _

/-! ### The operators -/

/-- K^{1/2}: kernel ∏_τ g(x_τ, y_τ) -/
def Khalf (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := kop (mu3 N) (kerC N J ∅)
/-- R_τ K^{1/2}: kernel gr in row τ, g in the other rows -/
def RKhalf (N : ℕ) (J : ℝ) (τ : Fin 3) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := kop (mu3 N) (kerC N J {τ})
/-- K = K_1^{⊗3}: kernel ∏_τ e^{J x_τ·y_τ} -/
def Kop (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := kop (mu3 N) (κJ N J)
/-- V: multiplication by e^{J(X+Y)} -/
def Vop (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := mop (mu3 N) (vJ N J)
/-- T = K^{1/2} V K^{1/2} -/
def Top (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := Khalf N J ∘L Vop N J ∘L Khalf N J

theorem Khalf_comp_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Khalf N J ∘L Khalf N J = Kop N J := by
  rw [Khalf, kop_comp, kcomp_kerC hN hJ ∅ ∅ (Finset.disjoint_empty_left _), Finset.empty_union, insC_empty]
  rfl

theorem Khalf_comp_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) :
    Khalf N J ∘L RKhalf N J τ = kop (mu3 N) (κJ N J * rowDotC N τ) := by
  rw [Khalf, RKhalf, kop_comp, kcomp_kerC hN hJ ∅ {τ} (Finset.disjoint_empty_left _), Finset.empty_union,
    insC_single]

theorem RKhalf_comp_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) :
    RKhalf N J τ ∘L Khalf N J = kop (mu3 N) (κJ N J * rowDotC N τ) := by
  rw [Khalf, RKhalf, kop_comp, kcomp_kerC hN hJ {τ} ∅ (Finset.disjoint_empty_right _), Finset.union_empty,
    insC_single]

theorem RKhalf_comp_RKhalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ τ' : Fin 3) (h : τ ≠ τ') :
    RKhalf N J τ ∘L RKhalf N J τ' = kop (mu3 N) (κJ N J * rowDotC N τ * rowDotC N τ') := by
  rw [RKhalf, RKhalf, kop_comp, kcomp_kerC hN hJ {τ} {τ'} (Finset.disjoint_singleton.mpr h),
    show ({τ} : Finset (Fin 3)) ∪ {τ'} = {τ, τ'} from rfl, insC_pair J τ τ' h]

theorem Khalf_isSelfAdjoint (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : IsSelfAdjoint (Khalf N J) :=
  kop_isSelfAdjoint _ _ (kerC_symm hN hJ ∅)

theorem RKhalf_isSelfAdjoint (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) : IsSelfAdjoint (RKhalf N J τ) :=
  kop_isSelfAdjoint _ _ (kerC_symm hN hJ {τ})

theorem Vop_isSelfAdjoint (J : ℝ) : IsSelfAdjoint (Vop N J) := mop_isSelfAdjoint _ _

end G2S4a
