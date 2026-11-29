/-
G2S4a.Vert3 (Phase 3 stage D, §3, D3): the vertex integral at N = 3. α(ū g) = Lf(spin u, e₀, g) and
β(ū g) = Lf(spin u, e₁, g), so Lf(spin u, (1, t), g) = α(ū g) + t β(ū g). VertexB's formula for the labels 2j_k and the
spinors (1, t_k), expanded in t (binomial theorem on the left, iotaB_expand on the right) and compared at the
coefficient of t₀^{j₀} t₁^{j₁} t₂^{j₂} (MvPolynomial.funext), gives Π_k C(2j_k, j_k) ∫ Π_k φ_{j_k}(ū_k g) =
C_v(2j) · iotaMid(j) · conj ι(spin u).
-/
import G2S4a.Coh3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-- the middle coefficient of the vertex with doubled labels -/
def iotaMid (j1 j2 j3 : ℕ) : ℤ := iotaC (2 * j1) (2 * j2) (2 * j3) j1 j2 j3

/-- the spinors (1, 0) and (0, 1) -/
def e0v : Fin 2 → ℂ := ![1, 0]
def e1v : Fin 2 → ℂ := ![0, 1]

theorem alphaQ_eq_Lf0 (u g : Sph 4) : alphaQ (star (qOf u) * qOf g) = Lf (spin u) e0v g := by
  rw [alphaQ_mul, alphaQ_star, betaQ_star]
  simp only [Lf, spin, e0v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, Complex.conj_conj]
  ring

theorem betaQ_eq_Lf1 (u g : Sph 4) : betaQ (star (qOf u) * qOf g) = Lf (spin u) e1v g := by
  rw [betaQ_mul, alphaQ_star, betaQ_star]
  simp only [Lf, spin, e1v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, Complex.conj_conj]
  ring

theorem Lf_one_t (ξ : Fin 2 → ℂ) (t : ℂ) (g : Sph 4) : Lf ξ ![1, t] g = Lf ξ e0v g + t * Lf ξ e1v g := by
  simp only [Lf, e0v, e1v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem mono_one_t (l m : ℕ) (t : ℂ) : mono l m ![1, t] = t ^ m := by
  simp [mono]

/-- the box sum of an indicator -/
theorem sum_box_ite (s : Finset (ℕ × ℕ × ℕ)) (F : ℕ × ℕ × ℕ → ℂ) (m0 : ℕ × ℕ × ℕ) (hm : m0 ∈ s) :
    ∑ m ∈ s, (if m.1 = m0.1 ∧ m.2.1 = m0.2.1 ∧ m.2.2 = m0.2.2 then F m else 0) = F m0 := by
  have e : ∀ m : ℕ × ℕ × ℕ, (m.1 = m0.1 ∧ m.2.1 = m0.2.1 ∧ m.2.2 = m0.2.2) ↔ m = m0 := fun m => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
  simp only [e]
  rw [Finset.sum_ite_eq' s m0 F, if_pos hm]

/-- equal polynomial functions on ℂ³ over a box have equal coefficients -/
theorem coeff_box3 (l0 l1 l2 : ℕ) (c d : ℕ × ℕ × ℕ → ℂ)
    (h : ∀ t : Fin 3 → ℂ, ∑ m ∈ box3 l0 l1 l2, c m * (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2) =
      ∑ m ∈ box3 l0 l1 l2, d m * (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2))
    (m0 : ℕ × ℕ × ℕ) (hm : m0 ∈ box3 l0 l1 l2) : c m0 = d m0 := by
  classical
  set P : MvPolynomial (Fin 3) ℂ := ∑ m ∈ box3 l0 l1 l2, MvPolynomial.monomial (evec m.1 m.2.1 m.2.2) (c m) with hP
  set Q : MvPolynomial (Fin 3) ℂ := ∑ m ∈ box3 l0 l1 l2, MvPolynomial.monomial (evec m.1 m.2.1 m.2.2) (d m) with hQ
  have hPQ : P = Q := MvPolynomial.funext fun t => by
    simp only [hP, hQ, map_sum, eval_monomial_evec]
    exact h t
  have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ => p.coeff (evec m0.1 m0.2.1 m0.2.2)) hPQ
  simp only [hP, hQ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, evec_eq_iff] at hc
  rwa [sum_box_ite _ c m0 hm, sum_box_ite _ d m0 hm] at hc

/-- the product of three binomial expansions over a box -/
theorem prod3_expand (l : Fin 3 → ℕ) (A B t : Fin 3 → ℂ) :
    (A 0 + t 0 * B 0) ^ l 0 * (A 1 + t 1 * B 1) ^ l 1 * (A 2 + t 2 * B 2) ^ l 2 =
      ∑ m ∈ box3 (l 0) (l 1) (l 2),
        ((((l 0).choose m.1 * (l 1).choose m.2.1 * (l 2).choose m.2.2 : ℕ) : ℂ) *
          (A 0 ^ (l 0 - m.1) * B 0 ^ m.1 * (A 1 ^ (l 1 - m.2.1) * B 1 ^ m.2.1) * (A 2 ^ (l 2 - m.2.2) * B 2 ^ m.2.2))) *
          (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2) := by
  have hb : ∀ (a b : ℂ) (n : ℕ), (a + b) ^ n = ∑ m ∈ Finset.range (n + 1), b ^ m * a ^ (n - m) * (n.choose m : ℂ) := by
    intro a b n
    rw [add_comm, add_pow]
  rw [hb, hb, hb, Finset.sum_mul_sum, Finset.sum_mul, box3, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

/-- the box monomials of the vertex integrand -/
def vbox (l : Fin 3 → ℕ) (ξ : Fin 3 → Fin 2 → ℂ) (m : ℕ × ℕ × ℕ) (g : Sph 4) : ℂ :=
  Lf (ξ 0) e0v g ^ (l 0 - m.1) * Lf (ξ 0) e1v g ^ m.1 * (Lf (ξ 1) e0v g ^ (l 1 - m.2.1) * Lf (ξ 1) e1v g ^ m.2.1) *
    (Lf (ξ 2) e0v g ^ (l 2 - m.2.2) * Lf (ξ 2) e1v g ^ m.2.2)

theorem continuous_vbox (l : Fin 3 → ℕ) (ξ : Fin 3 → Fin 2 → ℂ) (m : ℕ × ℕ × ℕ) : Continuous (vbox l ξ m) := by
  unfold vbox
  exact (((((continuous_Lf _ _).pow _).mul ((continuous_Lf _ _).pow _))).mul
    (((continuous_Lf _ _).pow _).mul ((continuous_Lf _ _).pow _))).mul
      (((continuous_Lf _ _).pow _).mul ((continuous_Lf _ _).pow _))

/-- every box coefficient of VertexB's formula -/
theorem vertex_box (l : Fin 3 → ℕ) (ξ : Fin 3 → Fin 2 → ℂ) (m1 m2 m3 : ℕ) (h1 : m1 ≤ l 0) (h2 : m2 ≤ l 1)
    (h3 : m3 ≤ l 2) :
    (((l 0).choose m1 * (l 1).choose m2 * (l 2).choose m3 : ℕ) : ℂ) * ∫ g, vbox l ξ (m1, m2, m3) g ∂(omega 4) =
      (Cvert (l 0) (l 1) (l 2) : ℂ) * (iotaC (l 0) (l 1) (l 2) m1 m2 m3 : ℂ) *
        conj (iotaB (l 0) (l 1) (l 2) (ξ 0) (ξ 1) (ξ 2)) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hpoly : ∀ t : Fin 3 → ℂ, ∑ m ∈ box3 (l 0) (l 1) (l 2),
      ((((l 0).choose m.1 * (l 1).choose m.2.1 * (l 2).choose m.2.2 : ℕ) : ℂ) * ∫ g, vbox l ξ m g ∂(omega 4)) *
        (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2) =
      ∑ m ∈ box3 (l 0) (l 1) (l 2), ((Cvert (l 0) (l 1) (l 2) : ℂ) * (iotaC (l 0) (l 1) (l 2) m.1 m.2.1 m.2.2 : ℂ) *
        conj (iotaB (l 0) (l 1) (l 2) (ξ 0) (ξ 1) (ξ 2))) * (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2) := by
    intro t
    have hv := vertex_integral_Lf l ξ (fun k => ![1, t k])
    simp only [Fin.prod_univ_three, Lf_one_t] at hv
    have hL : ∫ g, (Lf (ξ 0) e0v g + t 0 * Lf (ξ 0) e1v g) ^ l 0 * (Lf (ξ 1) e0v g + t 1 * Lf (ξ 1) e1v g) ^ l 1 *
        (Lf (ξ 2) e0v g + t 2 * Lf (ξ 2) e1v g) ^ l 2 ∂(omega 4) =
        ∑ m ∈ box3 (l 0) (l 1) (l 2),
          ((((l 0).choose m.1 * (l 1).choose m.2.1 * (l 2).choose m.2.2 : ℕ) : ℂ) * ∫ g, vbox l ξ m g ∂(omega 4)) *
            (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2) := by
      have e : ∀ g, (Lf (ξ 0) e0v g + t 0 * Lf (ξ 0) e1v g) ^ l 0 * (Lf (ξ 1) e0v g + t 1 * Lf (ξ 1) e1v g) ^ l 1 *
          (Lf (ξ 2) e0v g + t 2 * Lf (ξ 2) e1v g) ^ l 2 =
          ∑ m ∈ box3 (l 0) (l 1) (l 2), ((((l 0).choose m.1 * (l 1).choose m.2.1 * (l 2).choose m.2.2 : ℕ) : ℂ) *
            (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2)) * vbox l ξ m g := by
        intro g
        rw [prod3_expand l (fun k => Lf (ξ k) e0v g) (fun k => Lf (ξ k) e1v g) t]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold vbox
        ring
      simp only [e]
      rw [integral_finsetSum (f := fun m g => ((((l 0).choose m.1 * (l 1).choose m.2.1 * (l 2).choose m.2.2 : ℕ) : ℂ) *
        (t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2)) * vbox l ξ m g) _ fun m _ => integrable_of_continuous_compactC _
        (continuous_const.mul (continuous_vbox l ξ m))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul]
      ring
    by_cases htri : G2Num.SixJ.triad (l 0) (l 1) (l 2)
    · rw [← hL, hv, iotaB_expand _ _ _ htri, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [mono_one_t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    · have hC : Cvert (l 0) (l 1) (l 2) = 0 := by unfold Cvert; rw [if_neg htri]
      rw [← hL, hv, hC]
      simp
  have hm0 : (m1, m2, m3) ∈ box3 (l 0) (l 1) (l 2) := by
    simp only [box3, Finset.mem_product, Finset.mem_range]
    omega
  exact coeff_box3 _ _ _ _ _ hpoly (m1, m2, m3) hm0

/-- ★ the N = 3 vertex integral -/
theorem vertex_integral3 (j : Fin 3 → ℕ) (u : Fin 3 → Sph 4) :
    ∫ g : Sph 4, ∏ k, phi3 (j k) (star (qOf (u k)) * qOf g) ∂(omega 4) =
      ((Cvert (2 * j 0) (2 * j 1) (2 * j 2) * (iotaMid (j 0) (j 1) (j 2) : ℚ) /
        (((2 * j 0).choose (j 0) * (2 * j 1).choose (j 1) * (2 * j 2).choose (j 2) : ℕ) : ℚ) : ℚ) : ℂ) *
        conj (iotaB (2 * j 0) (2 * j 1) (2 * j 2) (spin (u 0)) (spin (u 1)) (spin (u 2))) := by
  have key := vertex_box (fun k => 2 * j k) (fun k => spin (u k)) (j 0) (j 1) (j 2) (by omega) (by omega) (by omega)
  have hint : ∫ g : Sph 4, ∏ k, phi3 (j k) (star (qOf (u k)) * qOf g) ∂(omega 4) =
      ∫ g, vbox (fun k => 2 * j k) (fun k => spin (u k)) (j 0, j 1, j 2) g ∂(omega 4) := by
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    have hlj : ∀ k : Fin 3, 2 * j k - j k = j k := fun k => by omega
    simp only [Fin.prod_univ_three, phi3, alphaQ_eq_Lf0, betaQ_eq_Lf1, vbox, hlj]
  rw [hint]
  have hC0 : (((2 * j 0).choose (j 0) * (2 * j 1).choose (j 1) * (2 * j 2).choose (j 2) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < (2 * j 0).choose (j 0) * (2 * j 1).choose (j 1) * (2 * j 2).choose (j 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
    exact_mod_cast this.ne'
  have hG0 : ∫ g, vbox (fun k => 2 * j k) (fun k => spin (u k)) (j 0, j 1, j 2) g ∂(omega 4) =
      ((Cvert (2 * j 0) (2 * j 1) (2 * j 2) : ℂ) * (iotaMid (j 0) (j 1) (j 2) : ℂ) *
        conj (iotaB (2 * j 0) (2 * j 1) (2 * j 2) (spin (u 0)) (spin (u 1)) (spin (u 2)))) /
      (((2 * j 0).choose (j 0) * (2 * j 1).choose (j 1) * (2 * j 2).choose (j 2) : ℕ) : ℂ) := by
    rw [eq_div_iff hC0, mul_comm]
    exact key
  rw [hG0]
  push_cast
  ring

end G2S4a
