/-
G2S4a.ZProd3 (Phase 3 stage D, §3, D7): the product formula on S². As in ZProd (S³) with the
Legendre polynomials C̃_g = P_g in place of the Chebyshev U: t^k is a combination of the P_g, g ≤ k (Bonnet's
recurrence); a ridge power (z·x)^k lies in the span of the zonal functions of degree ≤ k; P_a(y·x) P_h(w·x) is a
combination of the s^i t^j (i ≤ a, j ≤ h; cPoly 3 has natural degree ≤ a), each a combination of ridge powers
(binom_span of ZProd); zonal_proj then gives the expansion.
-/
import G2S4a.Tet3b

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Polynomial

namespace G2S4a

open G2Kernel

/-! ### The span of the zonal functions on S² -/

/-- the span of the zonal functions Π_g(v, ·), g ≤ n, on S² -/
def zspan3 (n : ℕ) : Submodule ℝ (Sph 3 → ℝ) :=
  Submodule.span ℝ {f | ∃ g v, g ≤ n ∧ f = fun x => zonal 3 g v x}

theorem zspan3_mono {n n' : ℕ} (h : n ≤ n') : zspan3 n ≤ zspan3 n' :=
  Submodule.span_mono fun _ ⟨g, v, hg, hf⟩ => ⟨g, v, hg.trans h, hf⟩

theorem zonal_mem_zspan3 {g n : ℕ} (hg : g ≤ n) (v : Sph 3) : (fun x => zonal 3 g v x) ∈ zspan3 n :=
  Submodule.subset_span ⟨g, v, hg, rfl⟩

theorem continuous_of_mem_zspan3 {n : ℕ} {f : Sph 3 → ℝ} (hf : f ∈ zspan3 n) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, v, _, rfl⟩ := hf
    exact continuous_zonal_right 3 g v
  | zero => exact continuous_const
  | add f h _ _ hf hh => exact hf.add hh
  | smul c f _ hf => exact hf.const_smul c

/-- a function in the span is the sum of its harmonic parts -/
theorem zspan3_expand {n : ℕ} {f : Sph 3 → ℝ} (hf : f ∈ zspan3 n) (x : Sph 3) :
    f x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 3 g x v * f v ∂(omega 3) := by
  have h3 := omega_isProbabilityMeasure 3 (by norm_num)
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g0, v0, hg0, rfl⟩ := hf
    show zonal 3 g0 v0 x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 3 g x v * zonal 3 g0 v0 v ∂(omega 3)
    have e : ∀ g, ∫ v, zonal 3 g x v * zonal 3 g0 v0 v ∂(omega 3) = if g = g0 then zonal 3 g x v0 else 0 := by
      intro g
      rw [← zonal_proj (by norm_num) g g0 x v0]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      show zonal 3 g x v * zonal 3 g0 v0 v = zonal 3 g x v * zonal 3 g0 v v0
      rw [zonal_symm 3 g0 v0 v]
    simp only [e]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) g0, if_pos (Finset.mem_range.mpr (by omega))]
    exact zonal_symm 3 g0 v0 x
  | zero => simp
  | add f h hf hh ihf ihh =>
    show f x + h x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 3 g x v * (f v + h v) ∂(omega 3)
    rw [ihf, ihh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [mul_add]
    rw [integral_add]
    · exact integrable_of_continuous_compact _ ((continuous_zonal_right 3 g x).mul (continuous_of_mem_zspan3 hf))
    · exact integrable_of_continuous_compact _ ((continuous_zonal_right 3 g x).mul (continuous_of_mem_zspan3 hh))
  | smul c f hf ihf =>
    show c * f x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 3 g x v * (c * f v) ∂(omega 3)
    rw [ihf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    show c * (zonal 3 g x v * f v) = zonal 3 g x v * (c * f v)
    ring

/-! ### Powers of t through the Legendre polynomials -/

theorem legC_zero (t : ℝ) : CConc 3 0 t = 1 := by
  rw [CConc_three_eq]
  simp [legP]

theorem legC_one (t : ℝ) : CConc 3 1 t = t := by
  rw [CConc_three_eq]
  simp [legP]

/-- Bonnet's recurrence solved for t P_{n+1} -/
theorem legC_rec (n : ℕ) (t : ℝ) : t * CConc 3 (n + 1) t =
    ((n : ℝ) + 2) / (2 * (n : ℝ) + 3) * CConc 3 (n + 2) t + ((n : ℝ) + 1) / (2 * (n : ℝ) + 3) * CConc 3 n t := by
  rw [CConc_three_eq, CConc_three_eq, CConc_three_eq]
  have h := congrArg (Polynomial.eval t) (legP_rec n)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one] at h
  have hd : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  linear_combination -h

/-- t^k is a combination of the P_g, g ≤ k -/
theorem pow_mem_legSpan (k : ℕ) :
    (fun t : ℝ => t ^ k) ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k, f = CConc 3 g} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, le_refl 0, funext fun t => by simp [legC_zero]⟩
  | succ k ih =>
    have key : ∀ f ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k, f = CConc 3 g},
        (fun t => t * f t) ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k + 1, f = CConc 3 g} := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨g, hg, rfl⟩ := hf
        rcases g with _ | g
        · have e : (fun t => t * CConc 3 0 t) = CConc 3 1 := funext fun t => by
            rw [legC_zero, legC_one, mul_one]
          rw [e]
          exact Submodule.subset_span ⟨1, by omega, rfl⟩
        · have e : (fun t => t * CConc 3 (g + 1) t) =
              (((g : ℝ) + 2) / (2 * (g : ℝ) + 3)) • CConc 3 (g + 2) +
                (((g : ℝ) + 1) / (2 * (g : ℝ) + 3)) • CConc 3 g := funext fun t => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact legC_rec g t
          rw [e]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨g + 2, by omega, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, by omega, rfl⟩))
      | zero =>
        have e : (fun t => t * (0 : ℝ → ℝ) t) = 0 := funext fun t => by simp
        rw [e]
        exact Submodule.zero_mem _
      | add f h _ _ hf hh =>
        have e : (fun t => t * (f + h) t) = (fun t => t * f t) + (fun t => t * h t) := funext fun t => by
          simp only [Pi.add_apply]; ring
        rw [e]
        exact Submodule.add_mem _ hf hh
      | smul c f _ hf =>
        have e : (fun t => t * (c • f) t) = c • (fun t => t * f t) := funext fun t => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact Submodule.smul_mem _ _ hf
    have e : (fun t : ℝ => t ^ (k + 1)) = fun t => t * t ^ k := funext fun t => by ring
    rw [e]
    exact key _ ih

/-- f ↦ f ∘ (v · ) on S² -/
def precomp3 (v : Sph 3) : (ℝ → ℝ) →ₗ[ℝ] (Sph 3 → ℝ) where
  toFun f := fun x => f (dot v x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zonal_three (g : ℕ) (v x : Sph 3) : zonal 3 g v x = (2 * (g : ℝ) + 1) * CConc 3 g (dot v x) := by
  rw [zonal, dConc_three]

theorem zonal_three_zero (v x : Sph 3) : zonal 3 0 v x = 1 := by
  rw [zonal_three, legC_zero]
  norm_num

theorem dot_pow_mem_zspan3 (v : Sph 3) (k : ℕ) : (fun x : Sph 3 => dot v x ^ k) ∈ zspan3 k := by
  have hmap : Submodule.map (precomp3 v) (Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k, f = CConc 3 g}) ≤ zspan3 k := by
    rw [Submodule.map_span_le]
    rintro f ⟨g, hg, rfl⟩
    have e : precomp3 v (CConc 3 g) = (2 * (g : ℝ) + 1)⁻¹ • fun x => zonal 3 g v x := by
      funext x
      have hg1 : (2 * (g : ℝ) + 1) ≠ 0 := by positivity
      show CConc 3 g (dot v x) = (2 * (g : ℝ) + 1)⁻¹ * zonal 3 g v x
      rw [zonal_three]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (zonal_mem_zspan3 hg v)
  exact hmap (Submodule.mem_map_of_mem (pow_mem_legSpan k))

theorem ridge_mem_zspan3 (z : Amb 3) (k : ℕ) :
    (fun x : Sph 3 => (@inner ℝ (Amb 3) _ z (x : Amb 3)) ^ k) ∈ zspan3 k := by
  by_cases hz : z = 0
  · subst hz
    rcases k with _ | k
    · have e : (fun x : Sph 3 => (@inner ℝ (Amb 3) _ 0 (x : Amb 3)) ^ 0) = fun x => zonal 3 0 e3 x := by
        funext x
        rw [pow_zero, zonal_three_zero]
      rw [e]
      exact zonal_mem_zspan3 le_rfl e3
    · have e : (fun x : Sph 3 => (@inner ℝ (Amb 3) _ 0 (x : Amb 3)) ^ (k + 1)) = 0 := by
        funext x
        simp
      rw [e]
      exact Submodule.zero_mem _
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : Sph 3 := ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have e : (fun x : Sph 3 => (@inner ℝ (Amb 3) _ z (x : Amb 3)) ^ k) = (‖z‖ ^ k) • fun x => dot v x ^ k := by
      funext x
      have hd : dot v x = ‖z‖⁻¹ * @inner ℝ (Amb 3) _ z (x : Amb 3) := by
        show @inner ℝ (Amb 3) _ (‖z‖⁻¹ • z) (x : Amb 3) = _
        rw [real_inner_smul_left]
      rw [Pi.smul_apply, smul_eq_mul, hd, ← mul_pow, mul_inv_cancel_left₀ hn]
    rw [e]
    exact Submodule.smul_mem _ _ (dot_pow_mem_zspan3 v k)

theorem prod_dot_pow_mem3 (y w : Sph 3) (i j : ℕ) :
    (fun x : Sph 3 => dot y x ^ i * dot w x ^ j) ∈ zspan3 (i + j) := by
  obtain ⟨d, hd⟩ := binom_span (i + j) i (by omega)
  have e : (fun x : Sph 3 => dot y x ^ i * dot w x ^ j) =
      ∑ m ∈ Finset.range (i + j + 1), d m •
        fun x : Sph 3 => (@inner ℝ (Amb 3) _ ((m : ℝ) • (y : Amb 3) + (w : Amb 3)) (x : Amb 3)) ^ (i + j) := by
    funext x
    rw [Finset.sum_apply]
    have h := hd (dot y x) (dot w x)
    rw [show i + j - i = j by omega] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (ridge_mem_zspan3 _ _)

theorem legC_eq_sum (a : ℕ) (t : ℝ) :
    CConc 3 a t = ∑ i ∈ Finset.range (a + 1), (cPoly 3 a).coeff i * t ^ i := by
  rw [← eval_cPoly, Polynomial.eval_eq_sum_range' (n := a + 1) (by have := natDegree_cPoly_le 3 a; omega)]

theorem legC_prod_mem (y w : Sph 3) (a h : ℕ) :
    (fun x : Sph 3 => CConc 3 a (dot y x) * CConc 3 h (dot w x)) ∈ zspan3 (a + h) := by
  have e : (fun x : Sph 3 => CConc 3 a (dot y x) * CConc 3 h (dot w x)) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (h + 1),
        ((cPoly 3 a).coeff i * (cPoly 3 h).coeff j) • fun x : Sph 3 => dot y x ^ i * dot w x ^ j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [legC_eq_sum, legC_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  simp only [Finset.mem_range] at hi hj
  exact zspan3_mono (by omega) (prod_dot_pow_mem3 y w i j)

/-- ★ the product formula on S² -/
theorem zonal3_mul_expand (a h : ℕ) (y w x : Sph 3) :
    zonal 3 a y x * zonal 3 h w x =
      ∑ g ∈ Finset.range (a + h + 1), ∫ v, zonal 3 g x v * (zonal 3 a y v * zonal 3 h w v) ∂(omega 3) := by
  have hmem : (fun x : Sph 3 => zonal 3 a y x * zonal 3 h w x) ∈ zspan3 (a + h) := by
    have e : (fun x : Sph 3 => zonal 3 a y x * zonal 3 h w x) =
        ((2 * (a : ℝ) + 1) * (2 * (h : ℝ) + 1)) • fun x => CConc 3 a (dot y x) * CConc 3 h (dot w x) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, zonal_three]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (legC_prod_mem y w a h)
  exact zspan3_expand hmem x

end G2S4a
