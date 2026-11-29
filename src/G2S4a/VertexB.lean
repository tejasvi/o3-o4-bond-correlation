/-
G2S4a.VertexB (Phase 3 stage C, §3): the vertex formula from (KL) by coefficient extraction.
With A = Σ_k t_k z_k ξ_k†, ∫ (Σ_k t_k ξ_k† U z_k)^N = [N = 2J] N!/(J!(J+1)!) (Σ_{k<m} t_k t_m [z_k z_m] conj[ξ_k ξ_m])^J for
all t ∈ ℂ³; comparing the coefficients of t^l (MvPolynomial.funext) gives ∫ Π_k (ξ_k† U z_k)^{l_k} = C_v ι(z) conj ι(ξ).
-/
import G2S4a.Vertex

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Spinors -/

/-- the spinor (first column of the SU(2) matrix) -/
def spin (w : Sph 4) : Fin 2 → ℂ := ![alphaQ (qOf w), -conj (betaQ (qOf w))]

/-- the bracket [z z'] -/
def brk (z z' : Fin 2 → ℂ) : ℂ := z 0 * z' 1 - z 1 * z' 0

/-- the bracket monomial ι = [z1 z2]^k3 [z2 z3]^k1 [z3 z1]^k2 -/
def iotaB (l1 l2 l3 : ℕ) (z1 z2 z3 : Fin 2 → ℂ) : ℂ :=
  brk z1 z2 ^ ((l1 + l2 - l3) / 2) * brk z2 z3 ^ ((l2 + l3 - l1) / 2) * brk z3 z1 ^ ((l1 + l3 - l2) / 2)

/-- C_v = l1! l2! l3! / (k1! k2! k3! (J+1)!) on triads, 0 off them -/
def Cvert (l1 l2 l3 : ℕ) : ℚ :=
  if G2Num.SixJ.triad l1 l2 l3 then
    ((l1.factorial * l2.factorial * l3.factorial : ℕ) : ℚ) / (((l2 + l3 - l1) / 2).factorial *
      ((l1 + l3 - l2) / 2).factorial * ((l1 + l2 - l3) / 2).factorial * ((l1 + l2 + l3) / 2 + 1).factorial : ℕ)
  else 0

/-- ξ† U(g) z -/
def Lf (ξ z : Fin 2 → ℂ) (g : Sph 4) : ℂ :=
  conj (ξ 0) * (alphaQ (qOf g) * z 0 + betaQ (qOf g) * z 1) +
    conj (ξ 1) * (-conj (betaQ (qOf g)) * z 0 + conj (alphaQ (qOf g)) * z 1)

theorem alphaQ_eq_Lf (u g w : Sph 4) : alphaQ (star (qOf u) * qOf g * qOf w) = Lf (spin u) (spin w) g := by
  rw [alphaQ_mul, alphaQ_mul, betaQ_mul, alphaQ_star, betaQ_star]
  simp only [Lf, spin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, Complex.conj_conj]
  ring

theorem continuous_Lf (ξ z : Fin 2 → ℂ) : Continuous (Lf ξ z) := by
  unfold Lf
  have ca := continuous_alphaQ
  have cb := continuous_betaQ
  have cca := Complex.continuous_conj.comp continuous_alphaQ
  have ccb := Complex.continuous_conj.comp continuous_betaQ
  exact (continuous_const.mul ((ca.mul continuous_const).add (cb.mul continuous_const))).add
    (continuous_const.mul ((ccb.neg.mul continuous_const).add (cca.mul continuous_const)))

/-! ### Coefficient extraction -/

/-- the exponent vector (x, y, z) -/
def evec (x y z : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x, y, z]

theorem evec_eq_iff (x y z x' y' z' : ℕ) : evec x y z = evec x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
    simp only [evec, Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem eval_monomial_evec (c : ℂ) (x y z : ℕ) (t : Fin 3 → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (evec x y z) c) = c * (t 0 ^ x * t 1 ^ y * t 2 ^ z) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  simp only [evec, Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- equal polynomial functions on ℂ³ have equal coefficients -/
theorem coeff_extract2 (N J : ℕ) (f g : ℕ → ℕ → ℂ)
    (h : ∀ t : Fin 3 → ℂ, ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
        f a b * (t 0 ^ a * t 1 ^ b * t 2 ^ (N - a - b)) =
      ∑ p ∈ Finset.range (J + 1), ∑ q ∈ Finset.range (J - p + 1),
        g p q * (t 0 ^ (J - q) * t 1 ^ (p + q) * t 2 ^ (J - p)))
    (a0 b0 : ℕ) (hab : a0 + b0 ≤ N) :
    f a0 b0 = ∑ p ∈ Finset.range (J + 1), ∑ q ∈ Finset.range (J - p + 1),
      (if J - q = a0 ∧ p + q = b0 ∧ J - p = N - a0 - b0 then g p q else 0) := by
  classical
  set P : MvPolynomial (Fin 3) ℂ := ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
    MvPolynomial.monomial (evec a b (N - a - b)) (f a b) with hP
  set Q : MvPolynomial (Fin 3) ℂ := ∑ p ∈ Finset.range (J + 1), ∑ q ∈ Finset.range (J - p + 1),
    MvPolynomial.monomial (evec (J - q) (p + q) (J - p)) (g p q) with hQ
  have hPQ : P = Q := MvPolynomial.funext fun t => by
    simp only [hP, hQ, map_sum, eval_monomial_evec]
    exact h t
  have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ => p.coeff (evec a0 b0 (N - a0 - b0))) hPQ
  simp only [hP, hQ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, evec_eq_iff] at hc
  rw [← hc]
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single b0]
    · rw [if_pos ⟨rfl, rfl, rfl⟩]
    · intro b _ hb
      rw [if_neg (fun h' => hb h'.2.1)]
    · intro hb
      exact absurd (Finset.mem_range.mpr (by omega)) hb
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by rw [if_neg (fun h' => ha h'.1)]
  · intro ha
    exact absurd (Finset.mem_range.mpr (by omega)) ha

/-! ### The vertex formula -/

theorem pow3_expand (N : ℕ) (x y z : ℂ) :
    (x + y + z) ^ N = ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
      ((N.choose a * (N - a).choose b : ℕ) : ℂ) * (x ^ a * y ^ b * z ^ (N - a - b)) := by
  rw [add_assoc, add_pow]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

theorem integral_sum2 (s : Finset ℕ) (t : ℕ → Finset ℕ) (F : ℕ → ℕ → Sph 4 → ℂ) (hF : ∀ a b, Continuous (F a b)) :
    ∫ g, ∑ a ∈ s, ∑ b ∈ t a, F a b g ∂(omega 4) = ∑ a ∈ s, ∑ b ∈ t a, ∫ g, F a b g ∂(omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [integral_finsetSum _ fun a _ => integrable_of_continuous_compactC _ (continuous_finsetSum _ fun b _ => hF a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_of_continuous_compactC _ (hF a b)]

/-- ★ the vertex integral for arbitrary spinors -/
theorem vertex_integral_Lf (l : Fin 3 → ℕ) (ξ z : Fin 3 → Fin 2 → ℂ) :
    ∫ g : Sph 4, ∏ k, Lf (ξ k) (z k) g ^ l k ∂(omega 4) =
      (Cvert (l 0) (l 1) (l 2) : ℂ) * iotaB (l 0) (l 1) (l 2) (z 0) (z 1) (z 2) *
        conj (iotaB (l 0) (l 1) (l 2) (ξ 0) (ξ 1) (ξ 2)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N, N = l 0 + l 1 + l 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = N / 2 := ⟨_, rfl⟩
  set D01 := brk (z 0) (z 1) * conj (brk (ξ 0) (ξ 1)) with hD01
  set D12 := brk (z 1) (z 2) * conj (brk (ξ 1) (ξ 2)) with hD12
  set D02 := brk (z 0) (z 2) * conj (brk (ξ 0) (ξ 2)) with hD02
  set cN : ℂ := (N.factorial : ℂ) / ((J.factorial : ℂ) * ((J + 1).factorial : ℂ)) with hcN
  -- the two coefficient arrays
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℂ, ∀ a b, f a b = ((N.choose a * (N - a).choose b : ℕ) : ℂ) *
      ∫ g, Lf (ξ 0) (z 0) g ^ a * Lf (ξ 1) (z 1) g ^ b * Lf (ξ 2) (z 2) g ^ (N - a - b) ∂(omega 4) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨gc, hgc⟩ : ∃ gc : ℕ → ℕ → ℂ, ∀ p q, gc p q = if Even N then
      cN * (((J.choose p * (J - p).choose q : ℕ) : ℂ) * (D01 ^ p * D12 ^ q * D02 ^ (J - p - q))) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have key : ∀ t : Fin 3 → ℂ, ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1),
      f a b * (t 0 ^ a * t 1 ^ b * t 2 ^ (N - a - b)) =
      ∑ p ∈ Finset.range (J + 1), ∑ q ∈ Finset.range (J - p + 1),
        gc p q * (t 0 ^ (J - q) * t 1 ^ (p + q) * t 2 ^ (J - p)) := by
    intro t
    -- the left side is ∫ (Σ t_k L_k)^N
    have hL : ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N - a + 1), f a b * (t 0 ^ a * t 1 ^ b * t 2 ^ (N - a - b)) =
        ∫ g, (t 0 * Lf (ξ 0) (z 0) g + t 1 * Lf (ξ 1) (z 1) g + t 2 * Lf (ξ 2) (z 2) g) ^ N ∂(omega 4) := by
      simp only [pow3_expand]
      rw [integral_sum2 _ _ (fun a b g => ((N.choose a * (N - a).choose b : ℕ) : ℂ) *
        ((t 0 * Lf (ξ 0) (z 0) g) ^ a * (t 1 * Lf (ξ 1) (z 1) g) ^ b * (t 2 * Lf (ξ 2) (z 2) g) ^ (N - a - b)))
        (fun a b => continuous_const.mul ((((continuous_const.mul (continuous_Lf _ _)).pow _).mul
          ((continuous_const.mul (continuous_Lf _ _)).pow _)).mul ((continuous_const.mul (continuous_Lf _ _)).pow _)))]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hf, ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [mul_pow]
      ring
    rw [hL]
    have hform : ∀ g : Sph 4, t 0 * Lf (ξ 0) (z 0) g + t 1 * Lf (ξ 1) (z 1) g + t 2 * Lf (ξ 2) (z 2) g =
        alphaQ (qOf g) * (t 0 * conj (ξ 0 0) * z 0 0 + t 1 * conj (ξ 1 0) * z 1 0 + t 2 * conj (ξ 2 0) * z 2 0) +
        betaQ (qOf g) * (t 0 * conj (ξ 0 0) * z 0 1 + t 1 * conj (ξ 1 0) * z 1 1 + t 2 * conj (ξ 2 0) * z 2 1) -
        conj (betaQ (qOf g)) * (t 0 * conj (ξ 0 1) * z 0 0 + t 1 * conj (ξ 1 1) * z 1 0 + t 2 * conj (ξ 2 1) * z 2 0) +
        conj (alphaQ (qOf g)) * (t 0 * conj (ξ 0 1) * z 0 1 + t 1 * conj (ξ 1 1) * z 1 1 + t 2 * conj (ξ 2 1) * z 2 1) := by
      intro g
      simp only [Lf]
      ring
    simp only [hform]
    rw [trace_power_integral]
    have hdet : (t 0 * conj (ξ 0 0) * z 0 0 + t 1 * conj (ξ 1 0) * z 1 0 + t 2 * conj (ξ 2 0) * z 2 0) *
        (t 0 * conj (ξ 0 1) * z 0 1 + t 1 * conj (ξ 1 1) * z 1 1 + t 2 * conj (ξ 2 1) * z 2 1) -
        (t 0 * conj (ξ 0 1) * z 0 0 + t 1 * conj (ξ 1 1) * z 1 0 + t 2 * conj (ξ 2 1) * z 2 0) *
        (t 0 * conj (ξ 0 0) * z 0 1 + t 1 * conj (ξ 1 0) * z 1 1 + t 2 * conj (ξ 2 0) * z 2 1) =
        t 0 * t 1 * D01 + t 1 * t 2 * D12 + t 0 * t 2 * D02 := by
      simp only [hD01, hD12, hD02, brk, map_sub, map_mul]
      ring
    rw [hdet, ← hJ, ← hcN]
    by_cases hev : Even N
    · rw [if_pos hev, pow3_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp' := Finset.mem_range.mp hp
      have hq' := Finset.mem_range.mp hq
      rw [hgc, if_pos hev]
      have e1 : t 0 ^ (J - q) = t 0 ^ p * t 0 ^ (J - p - q) := by rw [← pow_add]; congr 1; omega
      have e2 : t 2 ^ (J - p) = t 2 ^ q * t 2 ^ (J - p - q) := by rw [← pow_add]; congr 1; omega
      rw [e1, e2]
      simp only [mul_pow]
      ring
    · rw [if_neg hev]
      symm
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hgc, if_neg hev, zero_mul]
  -- extraction at (l0, l1)
  have hx := coeff_extract2 N J f gc key (l 0) (l 1) (by omega)
  rw [hf, show N - l 0 - l 1 = l 2 by omega] at hx
  have hI : ∫ g : Sph 4, ∏ k, Lf (ξ k) (z k) g ^ l k ∂(omega 4) =
      ∫ g, Lf (ξ 0) (z 0) g ^ l 0 * Lf (ξ 1) (z 1) g ^ l 1 * Lf (ξ 2) (z 2) g ^ l 2 ∂(omega 4) := by
    simp only [Fin.prod_univ_three]
  rw [hI]
  have hC0 : ((N.choose (l 0) * (N - l 0).choose (l 1) : ℕ) : ℂ) ≠ 0 := by
    have h1 : 0 < N.choose (l 0) := Nat.choose_pos (by omega)
    have h2 : 0 < (N - l 0).choose (l 1) := Nat.choose_pos (by omega)
    exact_mod_cast (Nat.mul_pos h1 h2).ne'
  -- the brackets
  have hio : iotaB (l 0) (l 1) (l 2) (z 0) (z 1) (z 2) * conj (iotaB (l 0) (l 1) (l 2) (ξ 0) (ξ 1) (ξ 2)) =
      D01 ^ ((l 0 + l 1 - l 2) / 2) * D12 ^ ((l 1 + l 2 - l 0) / 2) * D02 ^ ((l 0 + l 2 - l 1) / 2) := by
    have h20 : brk (z 2) (z 0) * conj (brk (ξ 2) (ξ 0)) = D02 := by
      simp only [hD02, brk, map_sub, map_mul]
      ring
    simp only [iotaB, map_mul, map_pow]
    rw [← h20, hD01, hD12, mul_pow, mul_pow, mul_pow]
    ring
  rw [mul_assoc, hio]
  by_cases ht : G2Num.SixJ.triad (l 0) (l 1) (l 2)
  · obtain ⟨hpar, h1, h2, h3⟩ := ht
    have hev : Even N := Nat.even_iff.mpr (by omega)
    have hJ2 : N = 2 * J := by omega
    rw [Finset.sum_eq_single (J - l 2)] at hx
    · rw [Finset.sum_eq_single (J - l 0)] at hx
      · rw [if_pos ⟨by omega, by omega, by omega⟩, hgc, if_pos hev] at hx
        have e3 : J - l 2 = (l 0 + l 1 - l 2) / 2 := by omega
        have e4 : J - l 0 = (l 1 + l 2 - l 0) / 2 := by omega
        have e5 : J - (J - l 2) - (J - l 0) = (l 0 + l 2 - l 1) / 2 := by omega
        rw [e5, e3, e4] at hx
        have hJp : (l 0 + l 1 - l 2) / 2 ≤ J := by omega
        have hJq : (l 1 + l 2 - l 0) / 2 ≤ J - (l 0 + l 1 - l 2) / 2 := by omega
        have hscal : cN * ((J.choose ((l 0 + l 1 - l 2) / 2) *
            (J - (l 0 + l 1 - l 2) / 2).choose ((l 1 + l 2 - l 0) / 2) : ℕ) : ℂ) =
            (Cvert (l 0) (l 1) (l 2) : ℂ) * ((N.choose (l 0) * (N - l 0).choose (l 1) : ℕ) : ℂ) := by
          unfold Cvert
          rw [if_pos ⟨hpar, h1, h2, h3⟩, hcN]
          push_cast
          rw [Nat.cast_choose ℂ hJp,
            Nat.cast_choose ℂ hJq, Nat.cast_choose ℂ (show l 0 ≤ N by omega),
            Nat.cast_choose ℂ (show l 1 ≤ N - l 0 by omega)]
          rw [show J - (l 0 + l 1 - l 2) / 2 - (l 1 + l 2 - l 0) / 2 = (l 0 + l 2 - l 1) / 2 by omega,
            show J - (l 0 + l 1 - l 2) / 2 = (l 1 + l 2 - l 0) / 2 + (l 0 + l 2 - l 1) / 2 by omega,
            show N - l 0 - l 1 = l 2 by omega, show (l 0 + l 1 + l 2) / 2 = J by omega]
          push_cast
          have f0 : ((l 0).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f1 : ((l 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f2 : ((l 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f3 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f4 : (J.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f5 : ((J + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f6 : (((l 0 + l 1 - l 2) / 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f7 : (((l 1 + l 2 - l 0) / 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f8 : (((l 0 + l 2 - l 1) / 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f9 : ((N - l 0).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have f10 : (((l 1 + l 2 - l 0) / 2 + (l 0 + l 2 - l 1) / 2).factorial : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.factorial_pos _).ne'
          field_simp
          try ring
        have hfin : ((N.choose (l 0) * (N - l 0).choose (l 1) : ℕ) : ℂ) *
            ∫ g, Lf (ξ 0) (z 0) g ^ l 0 * Lf (ξ 1) (z 1) g ^ l 1 * Lf (ξ 2) (z 2) g ^ l 2 ∂(omega 4) =
            ((N.choose (l 0) * (N - l 0).choose (l 1) : ℕ) : ℂ) * ((Cvert (l 0) (l 1) (l 2) : ℂ) *
              (D01 ^ ((l 0 + l 1 - l 2) / 2) * D12 ^ ((l 1 + l 2 - l 0) / 2) * D02 ^ ((l 0 + l 2 - l 1) / 2))) := by
          rw [hx, ← mul_assoc, hscal]
          ring
        exact mul_left_cancel₀ hC0 hfin
      · intro q _ hq
        rw [if_neg (fun h' => hq (by omega))]
      · intro hq
        exact absurd (Finset.mem_range.mpr (by omega)) hq
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h' => hp (by omega))]
    · intro hp
      exact absurd (Finset.mem_range.mpr (by omega)) hp
  · have hz : ∑ p ∈ Finset.range (J + 1), ∑ q ∈ Finset.range (J - p + 1),
        (if J - q = l 0 ∧ p + q = l 1 ∧ J - p = l 2 then gc p q else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      rw [if_neg]
      rintro ⟨e1, e2, e3⟩
      have hp' := Finset.mem_range.mp hp
      have hq' := Finset.mem_range.mp hq
      exact ht ⟨by omega, by omega, by omega, by omega⟩
    rw [hz] at hx
    have hI0 := (mul_eq_zero.mp hx).resolve_left hC0
    rw [hI0]
    unfold Cvert
    rw [if_neg ht]
    simp

theorem vertex_integral (l : Fin 3 → ℕ) (u w : Fin 3 → Sph 4) :
    ∫ g : Sph 4, ∏ k, alphaQ (star (qOf (u k)) * qOf g * qOf (w k)) ^ l k ∂(omega 4) =
      (Cvert (l 0) (l 1) (l 2) : ℂ) * iotaB (l 0) (l 1) (l 2) (spin (w 0)) (spin (w 1)) (spin (w 2)) *
        conj (iotaB (l 0) (l 1) (l 2) (spin (u 0)) (spin (u 1)) (spin (u 2))) := by
  simp only [alphaQ_eq_Lf]
  exact vertex_integral_Lf l (fun k => spin (u k)) (fun k => spin (w k))

end G2S4a
