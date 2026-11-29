/-
G2S4a.ZProd (Phase 3 stage C, §1): the product formula on S³. A product Π_a(y,·) Π_h(w,·) of two zonal
functions lies in the span of the zonal functions Π_g(v,·), g ≤ a + h: U_a(s) U_h(t) is a polynomial in s = y·x, t = w·x
of degree ≤ a + h; each monomial s^i t^j is a combination of the powers ((m y + w)·x)^(i+j), m = 0..i+j (Lagrange
interpolation in m); each ridge power (z·x)^k is a combination of the U_g(ẑ·x), g ≤ k. Then zonal_proj gives the expansion.
-/
import G2S4a.Char3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Polynomial

namespace G2S4a

open G2Kernel

/-! ### The span of the zonal functions -/

/-- the span of the zonal functions Π_g(v, ·), g ≤ n -/
def zspan (n : ℕ) : Submodule ℝ (Sph 4 → ℝ) :=
  Submodule.span ℝ {f | ∃ g v, g ≤ n ∧ f = fun x => zonal 4 g v x}

theorem zspan_mono {n n' : ℕ} (h : n ≤ n') : zspan n ≤ zspan n' :=
  Submodule.span_mono fun _ ⟨g, v, hg, hf⟩ => ⟨g, v, hg.trans h, hf⟩

theorem zonal_mem_zspan {g n : ℕ} (hg : g ≤ n) (v : Sph 4) : (fun x => zonal 4 g v x) ∈ zspan n :=
  Submodule.subset_span ⟨g, v, hg, rfl⟩

theorem continuous_of_mem_zspan {n : ℕ} {f : Sph 4 → ℝ} (hf : f ∈ zspan n) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, v, _, rfl⟩ := hf
    exact continuous_zonal_right 4 g v
  | zero => exact continuous_const
  | add f h _ _ hf hh => exact hf.add hh
  | smul c f _ hf => exact hf.const_smul c

/-- a function in the span is the sum of its harmonic parts -/
theorem zspan_expand {n : ℕ} {f : Sph 4 → ℝ} (hf : f ∈ zspan n) (x : Sph 4) :
    f x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 4 g x v * f v ∂(omega 4) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g0, v0, hg0, rfl⟩ := hf
    show zonal 4 g0 v0 x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 4 g x v * zonal 4 g0 v0 v ∂(omega 4)
    have e : ∀ g, ∫ v, zonal 4 g x v * zonal 4 g0 v0 v ∂(omega 4) = if g = g0 then zonal 4 g x v0 else 0 := by
      intro g
      rw [← zonal_proj (by norm_num) g g0 x v0]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      show zonal 4 g x v * zonal 4 g0 v0 v = zonal 4 g x v * zonal 4 g0 v v0
      rw [zonal_symm 4 g0 v0 v]
    simp only [e]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) g0, if_pos (Finset.mem_range.mpr (by omega))]
    exact zonal_symm 4 g0 v0 x
  | zero => simp
  | add f h hf hh ihf ihh =>
    show f x + h x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 4 g x v * (f v + h v) ∂(omega 4)
    rw [ihf, ihh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [mul_add]
    rw [integral_add]
    · exact integrable_of_continuous_compact _ ((continuous_zonal_right 4 g x).mul (continuous_of_mem_zspan hf))
    · exact integrable_of_continuous_compact _ ((continuous_zonal_right 4 g x).mul (continuous_of_mem_zspan hh))
  | smul c f hf ihf =>
    show c * f x = ∑ g ∈ Finset.range (n + 1), ∫ v, zonal 4 g x v * (c * f v) ∂(omega 4)
    rw [ihf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    show c * (zonal 4 g x v * f v) = zonal 4 g x v * (c * f v)
    ring

/-! ### Ridge powers -/

/-- t^k is a combination of the U_g, g ≤ k -/
theorem pow_mem_chebSpan (k : ℕ) :
    (fun t : ℝ => t ^ k) ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k, f = Ucheb g} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, le_refl 0, funext fun t => by simp [Ucheb_zero]⟩
  | succ k ih =>
    have key : ∀ f ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k, f = Ucheb g},
        (fun t => t * f t) ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k + 1, f = Ucheb g} := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨g, hg, rfl⟩ := hf
        rcases g with _ | g
        · have e : (fun t => t * Ucheb 0 t) = (1 / 2 : ℝ) • Ucheb 1 := funext fun t => by
            simp only [Ucheb_zero, Ucheb_one, Pi.smul_apply, smul_eq_mul]; ring
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by omega, rfl⟩)
        · have e : (fun t => t * Ucheb (g + 1) t) = (1 / 2 : ℝ) • Ucheb (g + 2) + (1 / 2 : ℝ) • Ucheb g :=
            funext fun t => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ucheb_succ_succ]
              ring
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

/-- f ↦ f ∘ (v · ) -/
def precomp (v : Sph 4) : (ℝ → ℝ) →ₗ[ℝ] (Sph 4 → ℝ) where
  toFun f := fun x => f (dot v x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zonal_four_zero (v x : Sph 4) : zonal 4 0 v x = 1 := by
  rw [zonal_four, Ucheb_zero]
  norm_num

theorem dot_pow_mem_zspan (v : Sph 4) (k : ℕ) : (fun x : Sph 4 => dot v x ^ k) ∈ zspan k := by
  have hmap : Submodule.map (precomp v) (Submodule.span ℝ {f : ℝ → ℝ | ∃ g ≤ k, f = Ucheb g}) ≤ zspan k := by
    rw [Submodule.map_span_le]
    rintro f ⟨g, hg, rfl⟩
    have e : precomp v (Ucheb g) = ((g : ℝ) + 1)⁻¹ • fun x => zonal 4 g v x := by
      funext x
      have hg1 : ((g : ℝ) + 1) ≠ 0 := by positivity
      show Ucheb g (dot v x) = ((g : ℝ) + 1)⁻¹ * zonal 4 g v x
      rw [zonal_four]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (zonal_mem_zspan hg v)
  exact hmap (Submodule.mem_map_of_mem (pow_mem_chebSpan k))

theorem ridge_mem_zspan (z : Amb 4) (k : ℕ) :
    (fun x : Sph 4 => (@inner ℝ (Amb 4) _ z (x : Amb 4)) ^ k) ∈ zspan k := by
  by_cases hz : z = 0
  · subst hz
    rcases k with _ | k
    · have e : (fun x : Sph 4 => (@inner ℝ (Amb 4) _ 0 (x : Amb 4)) ^ 0) = fun x => zonal 4 0 one4 x := by
        funext x
        rw [pow_zero, zonal_four_zero]
      rw [e]
      exact zonal_mem_zspan le_rfl one4
    · have e : (fun x : Sph 4 => (@inner ℝ (Amb 4) _ 0 (x : Amb 4)) ^ (k + 1)) = 0 := by
        funext x
        simp
      rw [e]
      exact Submodule.zero_mem _
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : Sph 4 := ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have e : (fun x : Sph 4 => (@inner ℝ (Amb 4) _ z (x : Amb 4)) ^ k) = (‖z‖ ^ k) • fun x => dot v x ^ k := by
      funext x
      have hd : dot v x = ‖z‖⁻¹ * @inner ℝ (Amb 4) _ z (x : Amb 4) := by
        show @inner ℝ (Amb 4) _ (‖z‖⁻¹ • z) (x : Amb 4) = _
        rw [real_inner_smul_left]
      rw [Pi.smul_apply, smul_eq_mul, hd, ← mul_pow, mul_inv_cancel_left₀ hn]
    rw [e]
    exact Submodule.smul_mem _ _ (dot_pow_mem_zspan v k)

/-! ### Products of two ridge powers -/

/-- s^i t^(n-i) is a combination of the ((m s + t))^n, m = 0..n (Lagrange interpolation in m) -/
theorem binom_span (n i : ℕ) (hi : i ≤ n) : ∃ d : ℕ → ℝ, ∀ s t : ℝ,
    s ^ i * t ^ (n - i) = ∑ m ∈ Finset.range (n + 1), d m * ((m : ℝ) * s + t) ^ n := by
  classical
  have hinj : Set.InjOn (fun m : ℕ => (m : ℝ)) (Finset.range (n + 1) : Set ℕ) := fun a _ b _ h =>
    Nat.cast_injective h
  have hC : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  refine ⟨fun m => (Lagrange.basis (Finset.range (n + 1)) (fun m : ℕ => (m : ℝ)) m).coeff i / (n.choose i : ℝ),
    fun s t => ?_⟩
  set P : ℝ[X] := (Polynomial.C s * Polynomial.X + Polynomial.C t) ^ n with hP
  have hnat : P.natDegree ≤ n := by
    rw [hP]
    refine (Polynomial.natDegree_pow_le).trans ?_
    have := Polynomial.natDegree_linear_le (a := s) (b := t)
    calc n * (Polynomial.C s * Polynomial.X + Polynomial.C t).natDegree ≤ n * 1 := Nat.mul_le_mul_left n this
      _ = n := mul_one n
  have hdeg : P.degree < ((Finset.range (n + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    exact (Polynomial.degree_le_of_natDegree_le hnat).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have hI := Lagrange.eq_interpolate hinj hdeg
  have hc := congrArg (fun p : ℝ[X] => p.coeff i) hI
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
  have hterm : ∀ k ∈ Finset.range (n + 1), (Polynomial.C s * Polynomial.X) ^ k * Polynomial.C t ^ (n - k) *
      (n.choose k : ℝ[X]) = Polynomial.C (s ^ k * t ^ (n - k) * (n.choose k : ℝ)) * Polynomial.X ^ k := by
    intro k _
    rw [← Polynomial.C_eq_natCast]
    simp only [mul_pow, map_mul, map_pow]
    ring
  have hPc : P.coeff i = s ^ i * t ^ (n - i) * (n.choose i : ℝ) := by
    rw [hP, add_pow, Finset.sum_congr rfl hterm, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) i, if_pos (Finset.mem_range.mpr (by omega))]
  have hPe : ∀ m : ℕ, P.eval (m : ℝ) = ((m : ℝ) * s + t) ^ n := by
    intro m
    simp only [hP, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  simp only [hPe] at hc
  rw [hPc] at hc
  have e : ∑ m ∈ Finset.range (n + 1), (Lagrange.basis (Finset.range (n + 1)) (fun m : ℕ => (m : ℝ)) m).coeff i /
      (n.choose i : ℝ) * ((m : ℝ) * s + t) ^ n =
      (∑ m ∈ Finset.range (n + 1), ((m : ℝ) * s + t) ^ n *
        (Lagrange.basis (Finset.range (n + 1)) (fun m : ℕ => (m : ℝ)) m).coeff i) / (n.choose i : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, ← hc]
  field_simp

theorem prod_dot_pow_mem (y w : Sph 4) (i j : ℕ) : (fun x : Sph 4 => dot y x ^ i * dot w x ^ j) ∈ zspan (i + j) := by
  obtain ⟨d, hd⟩ := binom_span (i + j) i (by omega)
  have e : (fun x : Sph 4 => dot y x ^ i * dot w x ^ j) =
      ∑ m ∈ Finset.range (i + j + 1), d m •
        fun x : Sph 4 => (@inner ℝ (Amb 4) _ ((m : ℝ) • (y : Amb 4) + (w : Amb 4)) (x : Amb 4)) ^ (i + j) := by
    funext x
    rw [Finset.sum_apply]
    have h := hd (dot y x) (dot w x)
    rw [show i + j - i = j by omega] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (ridge_mem_zspan _ _)

theorem Ucheb_eq_sum (a : ℕ) (t : ℝ) :
    Ucheb a t = ∑ i ∈ Finset.range (a + 1), (Polynomial.Chebyshev.U ℝ (a : ℤ)).coeff i * t ^ i := by
  rw [Ucheb_eq_U, Polynomial.eval_eq_sum_range' (n := a + 1)
    (by rw [Polynomial.Chebyshev.natDegree_U_natCast]; omega)]

theorem ucheb_prod_mem (y w : Sph 4) (a h : ℕ) :
    (fun x : Sph 4 => Ucheb a (dot y x) * Ucheb h (dot w x)) ∈ zspan (a + h) := by
  have e : (fun x : Sph 4 => Ucheb a (dot y x) * Ucheb h (dot w x)) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (h + 1),
        ((Polynomial.Chebyshev.U ℝ (a : ℤ)).coeff i * (Polynomial.Chebyshev.U ℝ (h : ℤ)).coeff j) •
          fun x : Sph 4 => dot y x ^ i * dot w x ^ j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Ucheb_eq_sum, Ucheb_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  simp only [Finset.mem_range] at hi hj
  exact zspan_mono (by omega) (prod_dot_pow_mem y w i j)

/-- ★ the product formula: Π_a(y,·) Π_h(w,·) ∈ ⊕_{g ≤ a+h} H_g -/
theorem zonal4_mul_expand (a h : ℕ) (y w x : Sph 4) :
    zonal 4 a y x * zonal 4 h w x =
      ∑ g ∈ Finset.range (a + h + 1), ∫ v, zonal 4 g x v * (zonal 4 a y v * zonal 4 h w v) ∂(omega 4) := by
  have hmem : (fun x : Sph 4 => zonal 4 a y x * zonal 4 h w x) ∈ zspan (a + h) := by
    have e : (fun x : Sph 4 => zonal 4 a y x * zonal 4 h w x) =
        (((a : ℝ) + 1) * ((h : ℝ) + 1)) • fun x => Ucheb a (dot y x) * Ucheb h (dot w x) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, zonal_four]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (ucheb_prod_mem y w a h)
  exact zspan_expand hmem x

end G2S4a
