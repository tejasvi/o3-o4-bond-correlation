/-
G2S4a.Coherent (Phase 3 stage C, §3): (CR) the coherent-state form of the zonal function on S³,
Π_l(x,y) = (l+1)³ ∫∫ conj(α(ū x w))^l α(ū y w)^l du dw. The w-integral is ∫ conj(α(w))^l α(h w)^l = α(h)^l/(l+1) (the
complex moments); the u-integral of α(ū g u)^l is U_l(re g)/(l+1): on the torus α(ū g u) = α(g) |α(u)|² + conj α(g) |β(u)|²,
and Σ_k z^k z̄^(l-k) = U_l(re z) for |z| = 1; conjugation reduces any g to the torus.
-/
import G2S4a.Spin

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Left multiplication -/

/-- u ↦ x u -/
def lmul (x u : Sph 4) : Sph 4 := rotS (qRot x one4) u

theorem qOf_lmul (x u : Sph 4) : qOf (lmul x u) = qOf x * qOf u := by
  rw [lmul, qOf_qRot, qOf_one4, star_one, mul_one]

theorem mp_lmul (x : Sph 4) : MeasurePreserving (lmul x) (omega 4) (omega 4) := hSphereIso_holds 4 _

theorem continuous_alphaQ_comp {X : Type*} [TopologicalSpace X] {f : X → ℍ} (hf : Continuous f) :
    Continuous fun x => alphaQ (f x) := by
  have e : (fun x => alphaQ (f x)) = fun x => ((f x).re : ℂ) + ((f x).imI : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [alphaQ]
  rw [e]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp hf)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp hf)).mul continuous_const)

/-! ### Σ z^k z̄^(l-k) = U_l -/

theorem geom_succ (z : ℂ) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 2), z ^ k * conj z ^ (l + 1 - k) =
      z ^ (l + 1) + conj z * ∑ k ∈ Finset.range (l + 1), z ^ k * conj z ^ (l - k) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show l + 1 - k = (l - k) + 1 by omega, pow_succ]
  ring

theorem geomU (z : ℂ) (hz : z * conj z = 1) :
    ∀ l : ℕ, ∑ k ∈ Finset.range (l + 1), z ^ k * conj z ^ (l - k) = (Ucheb l z.re : ℂ)
  | 0 => by simp [Ucheb_zero]
  | 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Ucheb_one]
    simp only [pow_zero, Nat.sub_zero, pow_one, one_mul, Nat.sub_self, mul_one]
    have h := Complex.add_conj z
    push_cast at h ⊢
    linear_combination h
  | l + 2 => by
    have hre : z + conj z = 2 * (z.re : ℂ) := by
      have h := Complex.add_conj z
      push_cast at h
      exact h
    have h1 : ∑ k ∈ Finset.range (l + 3), z ^ k * conj z ^ (l + 2 - k) =
        z ^ (l + 2) + conj z * ∑ k ∈ Finset.range (l + 2), z ^ k * conj z ^ (l + 1 - k) := geom_succ z (l + 1)
    have h0 : ∑ k ∈ Finset.range (l + 2), z ^ k * conj z ^ (l + 1 - k) =
        z ^ (l + 1) + conj z * ∑ k ∈ Finset.range (l + 1), z ^ k * conj z ^ (l - k) := geom_succ z l
    have ih1 : ∑ k ∈ Finset.range (l + 2), z ^ k * conj z ^ (l + 1 - k) = (Ucheb (l + 1) z.re : ℂ) :=
      geomU z hz (l + 1)
    have ih0 := geomU z hz l
    show ∑ k ∈ Finset.range (l + 3), z ^ k * conj z ^ (l + 2 - k) = (Ucheb (l + 2) z.re : ℂ)
    rw [Ucheb_succ_succ]
    push_cast
    set A := ∑ k ∈ Finset.range (l + 1), z ^ k * conj z ^ (l - k)
    set B := ∑ k ∈ Finset.range (l + 2), z ^ k * conj z ^ (l + 1 - k)
    linear_combination h1 + (-z) * h0 + (-A) * hz + B * hre + (2 * (z.re : ℂ)) * ih1 + (-1 : ℂ) * ih0

theorem integrable_of_continuous_compactC {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {f : Y → ℂ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))

/-! ### The two integrals -/

theorem integral_momF (p q r s : ℕ) : ∫ w, momF p q r s w ∂(omega 4) =
    if p = q ∧ r = s then ((p.factorial * r.factorial : ℕ) : ℂ) / ((p + r + 1).factorial : ℂ) else 0 :=
  cplx_moment p q r s

/-- ∫ conj(α(w))^l α(h w)^l = α(h)^l/(l+1) -/
theorem integral_conj_alpha_mul (l : ℕ) (h : ℍ) :
    ∫ w : Sph 4, conj (alphaQ (qOf w)) ^ l * alphaQ (h * qOf w) ^ l ∂(omega 4) = alphaQ h ^ l / ((l : ℂ) + 1) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have e : ∀ w : Sph 4, conj (alphaQ (qOf w)) ^ l * alphaQ (h * qOf w) ^ l =
      ∑ k ∈ Finset.range (l + 1), (alphaQ h ^ k * (-betaQ h) ^ (l - k) * (l.choose k : ℂ)) * momF k l 0 (l - k) w := by
    intro w
    rw [alphaQ_mul, sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold momF
    ring
  simp only [e]
  have hint : ∀ k ∈ Finset.range (l + 1), Integrable (fun w : Sph 4 =>
      (alphaQ h ^ k * (-betaQ h) ^ (l - k) * (l.choose k : ℂ)) * momF k l 0 (l - k) w) (omega 4) := fun k _ =>
    integrable_of_continuous_compactC _ (continuous_const.mul (continuous_momF _ _ _ _))
  rw [integral_finsetSum _ hint]
  simp only [integral_const_mul]
  rw [Finset.sum_eq_single l]
  · rw [Nat.sub_self, integral_momF, if_pos ⟨rfl, rfl⟩, Nat.choose_self, Nat.factorial_zero, add_zero,
      Nat.factorial_succ]
    push_cast
    have hf : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
    have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
    field_simp
    try ring
  · intro k _ hkl
    rw [integral_momF, if_neg (fun h' => hkl h'.1), mul_zero]
  · intro hl
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self l)) hl

/-- on the torus: α(ū g u) = α(g) |α(u)|² + conj α(g) |β(u)|² -/
theorem alphaQ_conj_torus (g u : ℍ) (hg : betaQ g = 0) :
    alphaQ (star u * g * u) = alphaQ g * (alphaQ u * conj (alphaQ u)) + conj (alphaQ g) * (betaQ u * conj (betaQ u)) := by
  rw [alphaQ_mul, alphaQ_mul, betaQ_mul, alphaQ_star, betaQ_star, hg]
  simp only [map_zero, mul_zero, sub_zero, zero_add, map_neg, map_mul, Complex.conj_conj]
  ring

theorem integral_alpha_conj_torus (l : ℕ) (g : Sph 4) (hg : betaQ (qOf g) = 0) :
    ∫ u : Sph 4, alphaQ (star (qOf u) * qOf g * qOf u) ^ l ∂(omega 4) =
      (Ucheb l (qOf g).re : ℂ) / ((l : ℂ) + 1) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hzz : alphaQ (qOf g) * conj (alphaQ (qOf g)) = 1 := by
    rw [Complex.mul_conj, normSq_alphaQ]
    have h1 := sum_sq_qOf g
    have h2 : (qOf g).imJ = 0 := by have := congrArg Complex.re hg; simpa [betaQ] using this
    have h3 : (qOf g).imK = 0 := by have := congrArg Complex.im hg; simpa [betaQ] using this
    rw [h2, h3] at h1
    norm_cast
    linarith
  have e : ∀ u : Sph 4, alphaQ (star (qOf u) * qOf g * qOf u) ^ l =
      ∑ k ∈ Finset.range (l + 1), (alphaQ (qOf g) ^ k * conj (alphaQ (qOf g)) ^ (l - k) * (l.choose k : ℂ)) *
        momF k k (l - k) (l - k) u := by
    intro u
    rw [alphaQ_conj_torus _ _ hg, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold momF
    ring
  simp only [e]
  have hint : ∀ k ∈ Finset.range (l + 1), Integrable (fun u : Sph 4 =>
      (alphaQ (qOf g) ^ k * conj (alphaQ (qOf g)) ^ (l - k) * (l.choose k : ℂ)) * momF k k (l - k) (l - k) u)
      (omega 4) := fun k _ =>
    integrable_of_continuous_compactC _ (continuous_const.mul (continuous_momF _ _ _ _))
  rw [integral_finsetSum _ hint]
  simp only [integral_const_mul]
  have hm : ∀ k ∈ Finset.range (l + 1), (alphaQ (qOf g) ^ k * conj (alphaQ (qOf g)) ^ (l - k) * (l.choose k : ℂ)) *
      ∫ u, momF k k (l - k) (l - k) u ∂(omega 4) =
      alphaQ (qOf g) ^ k * conj (alphaQ (qOf g)) ^ (l - k) / ((l : ℂ) + 1) := by
    intro k hk
    have hk' : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_momF, if_pos ⟨rfl, rfl⟩, show k + (l - k) + 1 = l + 1 by omega, Nat.cast_choose ℂ hk',
      Nat.factorial_succ]
    push_cast
    have hf1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hf2 : ((l - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (l - k)).ne'
    have hf : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
    have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
    field_simp
    try ring
  rw [Finset.sum_congr rfl hm, ← Finset.sum_div, geomU _ hzz l]
  rfl

/-- ∫ α(ū g u)^l du = U_l(re g)/(l+1) for every g ∈ S³ -/
theorem integral_alpha_conj (l : ℕ) (g : Sph 4) :
    ∫ u : Sph 4, alphaQ (star (qOf u) * qOf g * qOf u) ^ l ∂(omega 4) =
      (Ucheb l (qOf g).re : ℂ) / ((l : ℂ) + 1) := by
  obtain ⟨c, hc, hcJ, hcK⟩ := exists_conj_torus (qOf g)
  have hcont : Continuous fun u : Sph 4 => alphaQ (star (qOf u) * qOf g * qOf u) ^ l :=
    (continuous_alphaQ_comp (((continuous_star.comp continuous_qOf).mul continuous_const).mul continuous_qOf)).pow l
  rw [← integral_comp_mpC (lmul (sOf c hc)) (mp_lmul (sOf c hc)) _ hcont]
  have hn : ‖star c * qOf g * c‖ = 1 := by simp [norm_qOf, hc]
  have hg' : betaQ (qOf (sOf (star c * qOf g * c) hn)) = 0 := by
    rw [qOf_sOf]
    apply Complex.ext
    · simpa only [betaQ, Complex.zero_re] using hcJ
    · simpa only [betaQ, Complex.zero_im] using hcK
  have h := integral_alpha_conj_torus l (sOf (star c * qOf g * c) hn) hg'
  rw [qOf_sOf, re_conj c _ hc] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show alphaQ (star (qOf (lmul (sOf c hc) u)) * qOf g * qOf (lmul (sOf c hc) u)) ^ l =
    alphaQ (star (qOf u) * (star c * qOf g * c) * qOf u) ^ l
  rw [qOf_lmul, qOf_sOf, star_mul]
  congr 2
  noncomm_ring

theorem re_mul_star_eq_dot (x y : Sph 4) : (qOf y * star (qOf x)).re = dot x y := by
  have hdot : dot x y = ∑ i : Fin 4, (x : Amb 4) i * (y : Amb 4) i := by
    show @inner ℝ (Amb 4) _ (x : Amb 4) (y : Amb 4) = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    try exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hdot, Fin.sum_univ_four]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  show (y : Amb 4) 0 * (x : Amb 4) 0 - (y : Amb 4) 1 * -(x : Amb 4) 1 - (y : Amb 4) 2 * -(x : Amb 4) 2 -
    (y : Amb 4) 3 * -(x : Amb 4) 3 = _
  ring

/-- ★ (CR) the coherent-state form of Π_l at N = 4 -/
theorem zonal4_coherent (l : ℕ) (x y : Sph 4) :
    ((zonal 4 l x y : ℝ) : ℂ) = ((l : ℂ) + 1) ^ 3 * ∫ p : Sph 4 × Sph 4,
      conj (alphaQ (star (qOf p.1) * qOf x * qOf p.2)) ^ l * alphaQ (star (qOf p.1) * qOf y * qOf p.2) ^ l
        ∂((omega 4).prod (omega 4)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hcont : Continuous fun p : Sph 4 × Sph 4 =>
      conj (alphaQ (star (qOf p.1) * qOf x * qOf p.2)) ^ l * alphaQ (star (qOf p.1) * qOf y * qOf p.2) ^ l := by
    have c1 : Continuous fun p : Sph 4 × Sph 4 => star (qOf p.1) * qOf x * qOf p.2 :=
      ((continuous_star.comp (continuous_qOf.comp continuous_fst)).mul continuous_const).mul
        (continuous_qOf.comp continuous_snd)
    have c2 : Continuous fun p : Sph 4 × Sph 4 => star (qOf p.1) * qOf y * qOf p.2 :=
      ((continuous_star.comp (continuous_qOf.comp continuous_fst)).mul continuous_const).mul
        (continuous_qOf.comp continuous_snd)
    exact ((Complex.continuous_conj.comp (continuous_alphaQ_comp c1)).pow l).mul ((continuous_alphaQ_comp c2).pow l)
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  -- the inner integral, for each u
  have hinner : ∀ u : Sph 4, ∫ w, conj (alphaQ (star (qOf u) * qOf x * qOf w)) ^ l *
      alphaQ (star (qOf u) * qOf y * qOf w) ^ l ∂(omega 4) =
      alphaQ (star (qOf u) * (qOf y * star (qOf x)) * qOf u) ^ l / ((l : ℂ) + 1) := by
    intro u
    set v : Sph 4 := sOf (star (qOf x) * qOf u) (by simp [norm_qOf]) with hv
    have hc : Continuous fun w : Sph 4 => conj (alphaQ (star (qOf u) * qOf x * qOf w)) ^ l *
        alphaQ (star (qOf u) * qOf y * qOf w) ^ l :=
      ((Complex.continuous_conj.comp (continuous_alphaQ_comp (continuous_const.mul continuous_qOf))).pow l).mul
        ((continuous_alphaQ_comp (continuous_const.mul continuous_qOf)).pow l)
    rw [← integral_comp_mpC (lmul v) (mp_lmul v) _ hc, ← integral_conj_alpha_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show conj (alphaQ (star (qOf u) * qOf x * qOf (lmul v w))) ^ l * alphaQ (star (qOf u) * qOf y * qOf (lmul v w)) ^ l =
      conj (alphaQ (qOf w)) ^ l * alphaQ (star (qOf u) * (qOf y * star (qOf x)) * qOf u * qOf w) ^ l
    rw [qOf_lmul, hv, qOf_sOf]
    have e1 : star (qOf u) * qOf x * (star (qOf x) * qOf u * qOf w) = qOf w := by
      calc star (qOf u) * qOf x * (star (qOf x) * qOf u * qOf w)
          = star (qOf u) * (qOf x * star (qOf x)) * qOf u * qOf w := by noncomm_ring
        _ = qOf w := by rw [self_mul_star_of_norm (norm_qOf x), mul_one, star_mul_self_of_norm (norm_qOf u), one_mul]
    have e2 : star (qOf u) * qOf y * (star (qOf x) * qOf u * qOf w) =
        star (qOf u) * (qOf y * star (qOf x)) * qOf u * qOf w := by noncomm_ring
    rw [e1, e2]
  simp only [hinner]
  rw [integral_div]
  set g : Sph 4 := sOf (qOf y * star (qOf x)) (by simp [norm_qOf]) with hg
  have hg' : ∀ u : Sph 4, star (qOf u) * (qOf y * star (qOf x)) * qOf u = star (qOf u) * qOf g * qOf u := by
    intro u
    rw [hg, qOf_sOf]
  simp only [hg']
  rw [integral_alpha_conj, hg, qOf_sOf, re_mul_star_eq_dot, zonal_four]
  have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  push_cast
  field_simp
  try ring

end G2S4a
