/-
G2S4a.Coh3 (Phase 3 stage D, §3, D2): the coherent form of the zonal function on S² through the
Hopf map. With φ_j(q) = α(q)^j β(q)^j: ∫ conj φ_j(ū a) φ_j(ū b) du = ∫ conj φ_j(ū) φ_j(ū g) du (g = ā b, left
translation) = (-1)^j j!²/(2j+1)! Σ_r C(j,r)² (-1)^r |α(g)|^{2r} |β(g)|^{2(j-r)} (the complex moments); Murphy's formula
P_j(2x - 1) = Σ_r C(j,r)² x^r (x-1)^(j-r) (the two-variable recurrence, coefficientwise) and dot (hopf a) (hopf b) =
|α(g)|² - |β(g)|² give Π_j(hopf a, hopf b) = (2j+1)² C(2j,j) ∫ conj φ_j(ū a) φ_j(ū b) du.
-/
import G2S4a.Hopf

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Murphy's formula -/

/-- the homogeneous Murphy sum Σ_r C(n,r)² x^r y^(n-r) -/
def mS (n : ℕ) (x y : ℝ) : ℝ := ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * x ^ r * y ^ (n - r)

/-- the shift of a coefficient sequence -/
def shl (f : ℕ → ℝ) (s : ℕ) : ℝ := if s = 0 then 0 else f (s - 1)

theorem shl_succ (f : ℕ → ℝ) (s : ℕ) : shl f (s + 1) = f s := by
  simp [shl]

theorem sum_shl (f : ℕ → ℝ) (k m : ℕ) (x y : ℝ) :
    ∑ r ∈ Finset.range k, f r * x ^ (r + 1) * y ^ (m - r) =
      ∑ s ∈ Finset.range (k + 1), shl f s * x ^ s * y ^ (m + 1 - s) := by
  rw [Finset.sum_range_succ']
  simp only [shl_succ]
  rw [show shl f 0 = 0 by simp [shl], zero_mul, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show m + 1 - (r + 1) = m - r by omega]

theorem sum_ext_zero (f : ℕ → ℝ) (k m : ℕ) (x y : ℝ) (hf : f k = 0) :
    ∑ r ∈ Finset.range k, f r * x ^ r * y ^ (m - r) = ∑ r ∈ Finset.range (k + 1), f r * x ^ r * y ^ (m - r) := by
  rw [Finset.sum_range_succ, hf, zero_mul, zero_mul, add_zero]

/-- the coefficient identity of Bonnet's recurrence for the Murphy sums -/
theorem murphy_coeff (n s : ℕ) :
    ((n : ℝ) + 2) * (((n + 2).choose s : ℝ) ^ 2) -
      (2 * (n : ℝ) + 3) * (shl (fun r => (((n + 1).choose r : ℕ) : ℝ) ^ 2) s + (((n + 1).choose s : ℕ) : ℝ) ^ 2) +
      ((n : ℝ) + 1) * (shl (shl (fun r => ((n.choose r : ℕ) : ℝ) ^ 2)) s -
        2 * shl (fun r => ((n.choose r : ℕ) : ℝ) ^ 2) s + ((n.choose s : ℕ) : ℝ) ^ 2) = 0 := by
  rcases s with _ | _ | t
  · simp [shl]
    ring
  · simp [shl]
    push_cast
    ring
  · simp only [shl_succ]
    by_cases ht : t ≤ n
    · have hA : ((n + 2).choose (t + 2) : ℝ) * ((t : ℝ) + 2) = ((n : ℝ) + 2) * ((n + 1).choose (t + 1) : ℝ) := by
        have := Nat.add_one_mul_choose_eq (n + 1) (t + 1)
        exact_mod_cast this.symm
      have hB : ((n + 1).choose (t + 1) : ℝ) * ((t : ℝ) + 1) = ((n : ℝ) + 1) * (n.choose t : ℝ) := by
        have := Nat.add_one_mul_choose_eq n t
        exact_mod_cast this.symm
      have hC : ((n + 1).choose (t + 2) : ℝ) * ((t : ℝ) + 2) = ((n : ℝ) + 1) * (n.choose (t + 1) : ℝ) := by
        have := Nat.add_one_mul_choose_eq n (t + 1)
        exact_mod_cast this.symm
      have hD : (n.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = (n.choose t : ℝ) * ((n : ℝ) - t) := by
        have := Nat.choose_succ_right_eq n t
        have h2 : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := by push_cast [ht]; ring
        rw [← h2]
        exact_mod_cast this
      have hE : (n.choose (t + 2) : ℝ) * ((t : ℝ) + 2) * ((t : ℝ) + 1) =
          (n.choose t : ℝ) * ((n : ℝ) - t) * ((n : ℝ) - t - 1) := by
        have h1 := Nat.choose_succ_right_eq n (t + 1)
        have h1' : (n.choose (t + 2) : ℝ) * ((t : ℝ) + 2) = (n.choose (t + 1) : ℝ) * ((n - (t + 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rcases Nat.lt_or_ge t n with hlt | hge
        · have h3 : ((n - (t + 1) : ℕ) : ℝ) = (n : ℝ) - t - 1 := by push_cast [Nat.succ_le_of_lt hlt]; ring
          rw [h1', h3]
          linear_combination ((n : ℝ) - t - 1) * hD
        · have htn : t = n := le_antisymm ht hge
          subst htn
          have h0 : (t.choose (t + 1) : ℝ) = 0 := by
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t)]; simp
          rw [h1', h0]
          ring
      have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
      have ht2 : ((t : ℝ) + 2) ≠ 0 := by positivity
      have eB : ((n + 1).choose (t + 1) : ℝ) = ((n : ℝ) + 1) * (n.choose t : ℝ) / ((t : ℝ) + 1) := by
        rw [eq_div_iff ht1, hB]
      have eD : (n.choose (t + 1) : ℝ) = (n.choose t : ℝ) * ((n : ℝ) - t) / ((t : ℝ) + 1) := by
        rw [eq_div_iff ht1, hD]
      have eA : ((n + 2).choose (t + 2) : ℝ) = ((n : ℝ) + 2) * ((n + 1).choose (t + 1) : ℝ) / ((t : ℝ) + 2) := by
        rw [eq_div_iff ht2, hA]
      have eC : ((n + 1).choose (t + 2) : ℝ) = ((n : ℝ) + 1) * (n.choose (t + 1) : ℝ) / ((t : ℝ) + 2) := by
        rw [eq_div_iff ht2, hC]
      have eE : (n.choose (t + 2) : ℝ) =
          (n.choose t : ℝ) * ((n : ℝ) - t) * ((n : ℝ) - t - 1) / (((t : ℝ) + 2) * ((t : ℝ) + 1)) := by
        rw [eq_div_iff (mul_ne_zero ht2 ht1), ← mul_assoc, hE]
      push_cast
      rw [eA, eC, eE, eB, eD]
      field_simp
      ring
    · have hz : ∀ m k : ℕ, n + m < k → ((n + m).choose k : ℝ) = 0 := fun m k hk => by
        rw [Nat.choose_eq_zero_of_lt hk]; simp
      push_cast
      rw [hz 2 (t + 2) (by omega), hz 1 (t + 1) (by omega), hz 1 (t + 2) (by omega),
        show (n.choose t : ℝ) = 0 by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp,
        show (n.choose (t + 1) : ℝ) = 0 by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp,
        show (n.choose (t + 2) : ℝ) = 0 by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
      ring

/-- Bonnet's recurrence for the homogeneous Murphy sums -/
theorem mS_rec (n : ℕ) (x y : ℝ) : ((n : ℝ) + 2) * mS (n + 2) x y =
    (2 * (n : ℝ) + 3) * (x + y) * mS (n + 1) x y - ((n : ℝ) + 1) * (x - y) ^ 2 * mS n x y := by
  set c0 : ℕ → ℝ := fun r => ((n.choose r : ℕ) : ℝ) ^ 2 with hc0
  set c1 : ℕ → ℝ := fun r => (((n + 1).choose r : ℕ) : ℝ) ^ 2 with hc1
  set c2 : ℕ → ℝ := fun r => (((n + 2).choose r : ℕ) : ℝ) ^ 2 with hc2
  have hm0 : mS n x y = ∑ r ∈ Finset.range (n + 1), c0 r * x ^ r * y ^ (n - r) := rfl
  have hm1 : mS (n + 1) x y = ∑ r ∈ Finset.range (n + 2), c1 r * x ^ r * y ^ (n + 1 - r) := rfl
  have hm2 : mS (n + 2) x y = ∑ r ∈ Finset.range (n + 3), c2 r * x ^ r * y ^ (n + 2 - r) := rfl
  have z1 : c1 (n + 2) = 0 := by simp [hc1, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (n + 1))]
  have z0 : c0 (n + 1) = 0 := by simp [hc0, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  have z0' : shl c0 (n + 2) = 0 := by rw [shl_succ, z0]
  -- (x + y) mS (n+1)
  have T1 : x * mS (n + 1) x y = ∑ s ∈ Finset.range (n + 3), shl c1 s * x ^ s * y ^ (n + 2 - s) := by
    rw [hm1, Finset.mul_sum, ← sum_shl]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have T2 : y * mS (n + 1) x y = ∑ s ∈ Finset.range (n + 3), c1 s * x ^ s * y ^ (n + 2 - s) := by
    rw [hm1, Finset.mul_sum, ← sum_ext_zero c1 (n + 2) (n + 2) x y z1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    rw [show n + 2 - r = (n + 1 - r) + 1 by omega, pow_succ]
    ring
  -- (x - y)² mS n
  have T3 : x * x * mS n x y = ∑ s ∈ Finset.range (n + 3), shl (shl c0) s * x ^ s * y ^ (n + 2 - s) := by
    have e1 : x * mS n x y = ∑ s ∈ Finset.range (n + 2), shl c0 s * x ^ s * y ^ (n + 1 - s) := by
      rw [hm0, Finset.mul_sum, ← sum_shl]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [mul_assoc, e1, Finset.mul_sum, ← sum_shl]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have T4 : x * y * mS n x y = ∑ s ∈ Finset.range (n + 3), shl c0 s * x ^ s * y ^ (n + 2 - s) := by
    have e1 : x * mS n x y = ∑ s ∈ Finset.range (n + 2), shl c0 s * x ^ s * y ^ (n + 1 - s) := by
      rw [hm0, Finset.mul_sum, ← sum_shl]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [mul_comm x y, mul_assoc, e1, Finset.mul_sum, ← sum_ext_zero (shl c0) (n + 2) (n + 2) x y z0']
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    rw [show n + 2 - r = (n + 1 - r) + 1 by omega, pow_succ]
    ring
  have T5 : y * y * mS n x y = ∑ s ∈ Finset.range (n + 3), c0 s * x ^ s * y ^ (n + 2 - s) := by
    have z00 : c0 (n + 2) = 0 := by simp [hc0, Nat.choose_eq_zero_of_lt (show n < n + 2 by omega)]
    rw [hm0, Finset.mul_sum, ← sum_ext_zero c0 (n + 2) (n + 2) x y z00, ← sum_ext_zero c0 (n + 1) (n + 2) x y z0]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    rw [show n + 2 - r = (n - r) + 2 by omega, pow_add]
    ring
  have key : ((n : ℝ) + 2) * mS (n + 2) x y - ((2 * (n : ℝ) + 3) * (x + y) * mS (n + 1) x y -
      ((n : ℝ) + 1) * (x - y) ^ 2 * mS n x y) =
      ∑ s ∈ Finset.range (n + 3), (((n : ℝ) + 2) * c2 s - (2 * (n : ℝ) + 3) * (shl c1 s + c1 s) +
        ((n : ℝ) + 1) * (shl (shl c0) s - 2 * shl c0 s + c0 s)) * x ^ s * y ^ (n + 2 - s) := by
    have ex : (2 * (n : ℝ) + 3) * (x + y) * mS (n + 1) x y - ((n : ℝ) + 1) * (x - y) ^ 2 * mS n x y =
        (2 * (n : ℝ) + 3) * (x * mS (n + 1) x y + y * mS (n + 1) x y) -
          ((n : ℝ) + 1) * (x * x * mS n x y - 2 * (x * y * mS n x y) + y * y * mS n x y) := by ring
    rw [ex, T1, T2, T3, T4, T5, hm2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hz : ∀ s, ((n : ℝ) + 2) * c2 s - (2 * (n : ℝ) + 3) * (shl c1 s + c1 s) +
      ((n : ℝ) + 1) * (shl (shl c0) s - 2 * shl c0 s + c0 s) = 0 := fun s => by
    have := murphy_coeff n s
    simp only [hc0, hc1, hc2]
    push_cast at this ⊢
    linarith
  rw [← sub_eq_zero, key]
  exact Finset.sum_eq_zero fun s _ => by rw [hz s, zero_mul, zero_mul]

theorem legP_murphy_aux : ∀ n : ℕ, ∀ x : ℝ,
    (legP n).eval (2 * x - 1) = mS n x (x - 1) ∧ (legP (n + 1)).eval (2 * x - 1) = mS (n + 1) x (x - 1)
  | 0, x => by
    refine ⟨?_, ?_⟩
    · simp [legP, mS]
    · simp [legP, mS, Finset.sum_range_succ]
      ring
  | n + 1, x => by
    obtain ⟨h0, h1⟩ := legP_murphy_aux n x
    refine ⟨h1, ?_⟩
    have hr := congrArg (Polynomial.eval (2 * x - 1)) (legP_rec n)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one] at hr
    rw [h0, h1] at hr
    have hm := mS_rec n x (x - 1)
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [hr, hm]
    ring

/-- ★ Murphy's formula -/
theorem legP_murphy (j : ℕ) (x : ℝ) :
    (legP j).eval (2 * x - 1) = ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) ^ 2 * x ^ r * (x - 1) ^ (j - r) :=
  (legP_murphy_aux j x).1

/-! ### The coherent form -/

/-- the middle coherent function φ_j(q) = α(q)^j β(q)^j -/
def phi3 (j : ℕ) (q : ℍ) : ℂ := alphaQ q ^ j * betaQ q ^ j

theorem continuous_betaQ_comp {X : Type*} [TopologicalSpace X] {f : X → ℍ} (hf : Continuous f) :
    Continuous fun x => betaQ (f x) := by
  have e : (fun x => betaQ (f x)) = fun x => ((f x).imJ : ℂ) + ((f x).imK : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [betaQ]
  rw [e]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp hf)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp hf)).mul continuous_const)

theorem continuous_phi3 (j : ℕ) {X : Type*} [TopologicalSpace X] {f : X → ℍ} (hf : Continuous f) :
    Continuous fun t => phi3 j (f t) := by
  unfold phi3
  exact (continuous_alphaQ_comp hf |>.pow j).mul (continuous_betaQ_comp hf |>.pow j)

/-- the moment computation -/
theorem coh3_integral (j : ℕ) (g : ℍ) :
    ∫ u : Sph 4, conj (phi3 j (star (qOf u))) * phi3 j (star (qOf u) * g) ∂(omega 4) =
      ((-1) ^ j * ((j.factorial * j.factorial : ℕ) : ℂ) / ((2 * j + 1).factorial : ℂ)) *
        ∑ r ∈ Finset.range (j + 1), ((j.choose r : ℂ) ^ 2 * (-1) ^ r *
          (alphaQ g * conj (alphaQ g)) ^ r * (betaQ g * conj (betaQ g)) ^ (j - r)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have e : ∀ u : Sph 4, conj (phi3 j (star (qOf u))) * phi3 j (star (qOf u) * g) =
      ∑ r ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + 1),
        ((j.choose r : ℂ) * (j.choose s : ℂ) * alphaQ g ^ r * conj (betaQ g) ^ (j - r) * betaQ g ^ s *
          (-conj (alphaQ g)) ^ (j - s) * (-1) ^ j) * momF j (r + s) ((j - r) + (j - s)) j u := by
    intro u
    unfold phi3 momF
    rw [alphaQ_mul, betaQ_mul, alphaQ_star, betaQ_star]
    simp only [map_mul, map_pow, map_neg, Complex.conj_conj]
    rw [show conj (alphaQ (qOf u)) * alphaQ g - -betaQ (qOf u) * conj (betaQ g) =
        conj (alphaQ (qOf u)) * alphaQ g + betaQ (qOf u) * conj (betaQ g) by ring,
      show conj (alphaQ (qOf u)) * betaQ g + -betaQ (qOf u) * conj (alphaQ g) =
        conj (alphaQ (qOf u)) * betaQ g + (-betaQ (qOf u) * conj (alphaQ g)) by ring,
      add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_add, pow_add]
    ring
  simp only [e]
  rw [integral_sum2 (Finset.range (j + 1)) (fun _ => Finset.range (j + 1))
    (fun r s u => ((j.choose r : ℂ) * (j.choose s : ℂ) * alphaQ g ^ r * conj (betaQ g) ^ (j - r) * betaQ g ^ s *
      (-conj (alphaQ g)) ^ (j - s) * (-1) ^ j) * momF j (r + s) ((j - r) + (j - s)) j u)
    (fun r s => continuous_const.mul (continuous_momF _ _ _ _))]
  simp only [integral_const_mul, integral_momF]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.sum_eq_single (j - r)]
  · rw [if_pos ⟨by omega, by omega⟩, show j - (j - r) = r by omega, show j - r + r = j by omega,
      Nat.choose_symm hr']
    push_cast
    ring
  · intro s _ hsr
    rw [if_neg (fun h => hsr (by omega)), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- ★ the coherent form of the zonal function on S² -/
theorem zonal3_coherent (j : ℕ) (a b : Sph 4) :
    ((zonal 3 j (hopf a) (hopf b) : ℝ) : ℂ) = (2 * (j : ℂ) + 1) ^ 2 * (((2 * j).choose j : ℕ) : ℂ) *
      ∫ u : Sph 4, conj (phi3 j (star (qOf u) * qOf a)) * phi3 j (star (qOf u) * qOf b) ∂(omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  -- left translation u ↦ a u
  have hL : ∫ u : Sph 4, conj (phi3 j (star (qOf u) * qOf a)) * phi3 j (star (qOf u) * qOf b) ∂(omega 4) =
      ∫ u : Sph 4, conj (phi3 j (star (qOf u))) * phi3 j (star (qOf u) * (star (qOf a) * qOf b)) ∂(omega 4) := by
    have hmp : MeasurePreserving (rotS (qRot a one4)) (omega 4) (omega 4) := hSphereIso_holds 4 _
    have hc : Continuous fun u : Sph 4 => conj (phi3 j (star (qOf u) * qOf a)) * phi3 j (star (qOf u) * qOf b) :=
      (Complex.continuous_conj.comp (continuous_phi3 j ((continuous_star.comp continuous_qOf).mul continuous_const))).mul
        (continuous_phi3 j ((continuous_star.comp continuous_qOf).mul continuous_const))
    rw [← integral_comp_mpC _ hmp _ hc]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show conj (phi3 j (star (qOf (rotS (qRot a one4) u)) * qOf a)) *
      phi3 j (star (qOf (rotS (qRot a one4) u)) * qOf b) = _
    rw [qOf_qRot, qOf_one4, star_one, mul_one, star_mul]
    have h1 : star (qOf u) * star (qOf a) * qOf a = star (qOf u) := by
      rw [mul_assoc, star_mul_self_of_norm (norm_qOf a), mul_one]
    rw [h1, mul_assoc]
  rw [hL, coh3_integral]
  set g := star (qOf a) * qOf b with hg
  have hunit : Complex.normSq (alphaQ g) + Complex.normSq (betaQ g) = 1 := by
    rw [normSq_alphaQ, normSq_betaQ, hg, ← qOf_qDiv]
    linarith [sum_sq_qOf (qDiv a b)]
  have hz : zonal 3 j (hopf a) (hopf b) = (2 * (j : ℝ) + 1) *
      ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) ^ 2 * Complex.normSq (alphaQ g) ^ r *
        (-Complex.normSq (betaQ g)) ^ (j - r) := by
    rw [zonal, dConc_three, CConc_three_eq, dot_hopf,
      show Complex.normSq (alphaQ g) - Complex.normSq (betaQ g) = 2 * Complex.normSq (alphaQ g) - 1 by linarith,
      legP_murphy]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show Complex.normSq (alphaQ g) - 1 = -Complex.normSq (betaQ g) by linarith]
  have hfac : (((2 * j).choose j : ℕ) : ℂ) * ((j.factorial * j.factorial : ℕ) : ℂ) = ((2 * j).factorial : ℂ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at this
    rw [← this]
    push_cast
    ring
  have hf1 : ((2 * j + 1).factorial : ℂ) = (2 * (j : ℂ) + 1) * ((2 * j).factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf0 : ((2 * j).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hj : (2 * (j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (2 * j + 1 : ℕ) ≠ 0 by omega)
  have hscal : (2 * (j : ℂ) + 1) ^ 2 * (((2 * j).choose j : ℕ) : ℂ) *
      ((-1) ^ j * ((j.factorial * j.factorial : ℕ) : ℂ) / ((2 * j + 1).factorial : ℂ)) =
      (2 * (j : ℂ) + 1) * (-1) ^ j := by
    rw [mul_div_assoc', hf1, div_eq_iff (mul_ne_zero hj hf0)]
    linear_combination (2 * (j : ℂ) + 1) ^ 2 * (-1) ^ j * hfac
  rw [hz, ← mul_assoc, hscal]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : ((-1 : ℂ) ^ j) * (-1) ^ r = (-1) ^ (j - r) := by
    have h0 : (-1 : ℂ) ^ j = (-1) ^ (j - r) * (-1) ^ r := by rw [← pow_add, Nat.sub_add_cancel hr']
    rw [h0, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [Complex.mul_conj, Complex.mul_conj, neg_pow (Complex.normSq (betaQ g) : ℂ) (j - r), ← hpow]
  ring

end G2S4a
