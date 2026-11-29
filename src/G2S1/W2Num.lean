/-
G2S1.W2Num (W2b of the Theorem 6.5 assembly;: series k0, k1, k2 equal S0's
kConc (termwise, E X^{2p}/(2p)! = Γ(N/2)/(4^p p! Γ(p + N/2)) and m2 = k0 - (N - 1) k1/J), so §A.2 boxes
(G2Num.WeakA2PaperN4/N3) bound the operator norms of G2S1.W2Glue: τ_∞ ≤ J⁴/376, c_0 ≤ 0.1028J⁴, c_1 ≤ 0.0258J⁴,
c ≤ 0.1286J⁴ at N = 4 (tex l.2789-2793) and τ_∞ ≤ J⁴/132, c ≤ 0.2313J⁴ at N = 3 (table of §A.6, l.2947).
-/
import G2S1.W2Glue
import G2Num.WeakA2PaperN4
import G2Num.WeakA2PaperN3

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-! ### series and kConc -/

theorem halfN_pos (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) / 2 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- E X^{2p}/(2p)! = Γ(N/2) / (4^p p! Γ(p + N/2)) -/
theorem mom_div_fact (hN : 2 ≤ N) (p : ℕ) :
    ((G2Num.mom N p : ℚ) : ℝ) / ((2 * p).factorial : ℝ)
      = Real.Gamma ((N : ℝ) / 2) / (4 ^ p * (p.factorial : ℝ) * Real.Gamma ((p : ℝ) + (N : ℝ) / 2)) := by
  have hN2 := halfN_pos hN
  induction p with
  | zero =>
    have hG : Real.Gamma ((N : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hN2).ne'
    simp only [G2Num.mom, Rat.cast_one, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul,
      Nat.cast_zero, zero_add]
    rw [div_self hG]
  | succ p ih =>
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hG : 0 < Real.Gamma ((p : ℝ) + (N : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hF : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hP : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hmom : ((G2Num.mom N (p + 1) : ℚ) : ℝ)
        = ((G2Num.mom N p : ℚ) : ℝ) * (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + N) := by
      simp only [G2Num.mom]; push_cast; ring
    have hfac : ((2 * (p + 1)).factorial : ℝ) = (2 * (p : ℝ) + 2) * (2 * (p : ℝ) + 1) * ((2 * p).factorial : ℝ) := by
      rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hgam : Real.Gamma (((p + 1 : ℕ) : ℝ) + (N : ℝ) / 2)
        = ((p : ℝ) + (N : ℝ) / 2) * Real.Gamma ((p : ℝ) + (N : ℝ) / 2) := by
      rw [show ((p + 1 : ℕ) : ℝ) + (N : ℝ) / 2 = ((p : ℝ) + (N : ℝ) / 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by linarith)
    have hX : ((G2Num.mom N p : ℚ) : ℝ)
        = Real.Gamma ((N : ℝ) / 2) / (4 ^ p * (p.factorial : ℝ) * Real.Gamma ((p : ℝ) + (N : ℝ) / 2))
          * ((2 * p).factorial : ℝ) := by
      rw [← ih]; field_simp
    rw [hmom, hfac, hgam, hX, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- E X^{2p+2}/(2p+1)! = Γ(N/2) / (2^{2p+1} p! Γ(1 + p + N/2)) -/
theorem mom1_div_fact (hN : 2 ≤ N) (p : ℕ) :
    ((G2Num.mom N (p + 1) : ℚ) : ℝ) / ((2 * p + 1).factorial : ℝ)
      = Real.Gamma ((N : ℝ) / 2) / (2 ^ (2 * p + 1) * (p.factorial : ℝ) * Real.Gamma (1 + (p : ℝ) + (N : ℝ) / 2)) := by
  have hN2 := halfN_pos hN
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hG : 0 < Real.Gamma ((p : ℝ) + (N : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hF : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hP : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmom : ((G2Num.mom N (p + 1) : ℚ) : ℝ)
      = ((G2Num.mom N p : ℚ) : ℝ) * (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + N) := by
    simp only [G2Num.mom]; push_cast; ring
  have hfac : ((2 * p + 1).factorial : ℝ) = (2 * (p : ℝ) + 1) * ((2 * p).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hgam : Real.Gamma (1 + (p : ℝ) + (N : ℝ) / 2) = ((p : ℝ) + (N : ℝ) / 2) * Real.Gamma ((p : ℝ) + (N : ℝ) / 2) := by
    rw [show 1 + (p : ℝ) + (N : ℝ) / 2 = ((p : ℝ) + (N : ℝ) / 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hX : ((G2Num.mom N p : ℚ) : ℝ)
      = Real.Gamma ((N : ℝ) / 2) / (4 ^ p * (p.factorial : ℝ) * Real.Gamma ((p : ℝ) + (N : ℝ) / 2))
        * ((2 * p).factorial : ℝ) := by
    rw [← mom_div_fact hN p]; field_simp
  rw [hmom, hfac, hgam, hX, pow_succ, pow_mul]
  field_simp
  ring

theorem k0_eq_kConc (hN : 2 ≤ N) (J : ℝ) : G2Num.k0 N J = kConc N 0 J := by
  unfold G2Num.k0 kConc
  rw [← tsum_mul_left]
  congr 1
  funext p
  have h := mom_div_fact hN p
  have hN2 := halfN_pos hN
  have hG : 0 < Real.Gamma ((p : ℝ) + (N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hP : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hF : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Rat.cast_div, Rat.cast_natCast, h, Nat.cast_zero, zero_add, zero_add, div_pow, pow_mul]
  field_simp
  have h4 : (2 : ℝ) ^ (2 * p) = 4 ^ p := by rw [pow_mul]; norm_num
  rw [h4]
  ring

theorem k1_eq_kConc (hN : 2 ≤ N) (J : ℝ) : G2Num.k1 N J = kConc N 1 J := by
  unfold G2Num.k1 kConc
  rw [← tsum_mul_left]
  congr 1
  funext p
  have h := mom1_div_fact hN p
  have hN2 := halfN_pos hN
  have hG : 0 < Real.Gamma (1 + (p : ℝ) + (N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hP : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Rat.cast_div, Rat.cast_natCast, h, Nat.cast_one, div_pow, add_comm 1 (2 * p)]
  field_simp

theorem mom_le_one (hN : 1 ≤ N) : ∀ p, G2Num.mom N p ≤ 1
  | 0 => by simp [G2Num.mom]
  | p + 1 => (G2Num.mom_succ_le hN p).trans (mom_le_one hN p)

/-- coefficient series converge for every w (dominated by the exponential series) -/
theorem summable_cf (hN : 1 ≤ N) (s t : ℕ) (w : ℝ) : Summable (fun p => ((G2Num.cf N s t p : ℚ) : ℝ) * w ^ p) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |w|) (fun p => ?_)
  have hcf0 : (0 : ℝ) ≤ ((G2Num.cf N s t p : ℚ) : ℝ) := by exact_mod_cast G2Num.cf_nonneg N s t p
  have hm : (0 : ℝ) ≤ ((G2Num.mom N (p + s) : ℚ) : ℝ) := by exact_mod_cast G2Num.mom_nonneg N (p + s)
  have hm1 : ((G2Num.mom N (p + s) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast mom_le_one hN (p + s)
  have hf : (p.factorial : ℝ) ≤ ((2 * p + t).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have hp : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcf1 : ((G2Num.cf N s t p : ℚ) : ℝ) ≤ 1 / (p.factorial : ℝ) := by
    simp only [G2Num.cf]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcf0, abs_pow]
  calc ((G2Num.cf N s t p : ℚ) : ℝ) * |w| ^ p ≤ 1 / (p.factorial : ℝ) * |w| ^ p :=
        mul_le_mul_of_nonneg_right hcf1 (by positivity)
    _ = |w| ^ p / (p.factorial : ℝ) := by ring

/-- m2 = k0 - (N - 1) k1/J (termwise) -/
theorem m2_eq_k0_k1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    G2Num.m2 N J = G2Num.k0 N J - ((N : ℝ) - 1) * (G2Num.k1 N J / J) := by
  have hN1 : 1 ≤ N := by omega
  have s00 := summable_cf hN1 0 0 (J ^ 2)
  have s11 := summable_cf hN1 1 1 (J ^ 2)
  have hk1 : G2Num.k1 N J / J = G2Num.ser N 1 1 (J ^ 2) := by
    rw [G2Num.k1_eq]; unfold G2Num.K1r; field_simp
  rw [G2Num.m2_eq, G2Num.k0_eq, hk1]
  unfold G2Num.ser
  rw [← tsum_mul_left, ← s00.tsum_sub (s11.mul_left _)]
  congr 1
  funext p
  have hcf : ((G2Num.cf N 1 0 p : ℚ) : ℝ) = ((G2Num.cf N 0 0 p : ℚ) : ℝ) - ((N : ℝ) - 1) * ((G2Num.cf N 1 1 p : ℚ) : ℝ) := by
    have hN0 : (0 : ℝ) < (2 * (p : ℝ) + N) := by positivity
    have hF : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp only [G2Num.cf, add_zero]
    push_cast
    simp only [G2Num.mom]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [hcf]
  ring

theorem k2_eq_kConc (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : G2Num.k2 N J = kConc N 2 J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 := kConc_three_term N hN 0 J
  push_cast at h3
  unfold G2Num.k2
  rw [m2_eq_k0_k1 hN hJ, k0_eq_kConc hN, k1_eq_kConc hN]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  nlinarith [h3]

/-! ### The paper's numbers -/

theorem kap_eq_N (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    kap0 N J = G2Num.k0 N J ^ 3 ∧ kap1 N J = G2Num.k1 N J ^ 2 * G2Num.k0 N J ∧
      kap2 N J = G2Num.k1 N J ^ 2 * G2Num.k2 N J := by
  rw [k0_eq_kConc hN, k1_eq_kConc hN, k2_eq_kConc hN hJ]
  exact ⟨rfl, rfl, rfl⟩

/-- §A.2 at N = 4 (l.2789-2793) -/
theorem level_bounds_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ‖Tinf 4 J‖ ≤ J ^ 4 / 376 ∧ ‖Cw 4 J ∘L P0w 4‖ ≤ 257 / 2500 * J ^ 4 ∧ ‖Cw 4 J ∘L P1w 4‖ ≤ 129 / 5000 * J ^ 4 ∧
      ‖Cw 4 J‖ ≤ 643 / 5000 * J ^ 4 := by
  have hJ1' : J ≤ 1 := by linarith
  obtain ⟨e0, e1, e2⟩ := kap_eq_N (N := 4) (by norm_num) hJ
  have ht := tau_norm_le (N := 4) (by norm_num) hJ hJ1'
  have hc0 := c0_norm_le (N := 4) (by norm_num) hJ hJ1'
  have hc1 := c1_norm_le (N := 4) (by norm_num) hJ hJ1'
  have hc := c_norm_le (N := 4) (by norm_num) hJ hJ1'
  rw [e2] at ht
  rw [e0, e2] at hc0
  rw [e1, e2] at hc1
  rw [e0, e1, e2] at hc
  unfold rho2 at hc0 hc1 hc
  refine ⟨ht.trans (G2Num.WeakA2PaperN4.tau_bound hJ.le hJ1), hc0.trans ?_, hc1.trans ?_, hc.trans ?_⟩
  · have := G2Num.WeakA2PaperN4.c0_bound hJ.le hJ1; linarith
  · have := G2Num.WeakA2PaperN4.c1_bound hJ.le hJ1; linarith
  · have := G2Num.WeakA2PaperN4.c_bound hJ.le hJ1; linarith

/-- the table of §A.6 at N = 3 (l.2947) -/
theorem level_bounds_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ‖Tinf 3 J‖ ≤ J ^ 4 / 132 ∧ ‖Cw 3 J‖ ≤ 2313 / 10000 * J ^ 4 := by
  have hJ1' : J ≤ 1 := by linarith
  obtain ⟨e0, e1, e2⟩ := kap_eq_N (N := 3) (by norm_num) hJ
  have ht := tau_norm_le (N := 3) (by norm_num) hJ hJ1'
  have hc := c_norm_le (N := 3) (by norm_num) hJ hJ1'
  rw [e2] at ht
  rw [e0, e1, e2] at hc
  unfold rho2 at hc
  refine ⟨ht.trans (G2Num.WeakA2PaperN3.tau_bound hJ.le hJ1), hc.trans ?_⟩
  have := G2Num.WeakA2PaperN3.c_bound hJ.le hJ1; linarith

/-- the hypotheses hτ and hC of Lemma A.1 (W2a) with the paper's τ_∞ and c, N = 4 -/
theorem lemmaA1_inputs_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    (∀ q ∈ Hinv 4, (∀ i, ⟪eL 4 i, q⟫_ℝ = 0) → ⟪Top 4 J q, q⟫_ℝ ≤ J ^ 4 / 376 * ‖q‖ ^ 2) ∧
    (∀ p ∈ H4 4, ∀ q ∈ Hinv 4, (∀ i, ⟪eL 4 i, q⟫_ℝ = 0) → |⟪Top 4 J p, q⟫_ℝ| ≤ 643 / 5000 * J ^ 4 * ‖p‖ * ‖q‖) := by
  have hJ1' : J ≤ 1 := by linarith
  obtain ⟨e0, e1, e2⟩ := kap_eq_N (N := 4) (by norm_num) hJ
  have hτ := G2Num.WeakA2PaperN4.tau_bound hJ.le hJ1
  have hc := G2Num.WeakA2PaperN4.c_bound hJ.le hJ1
  refine ⟨fun q hqH hqe => ?_, fun p hp q hqH hqe => ?_⟩
  · have h := tau_inner_le (N := 4) (by norm_num) hJ hJ1' q hqH hqe
    rw [e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hτ (sq_nonneg _))
  · have h := c_inner_le (N := 4) (by norm_num) hJ hJ1' p hp q hqH hqe
    rw [e0, e1, e2] at h
    unfold rho2 at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _))

/-- the same at N = 3 -/
theorem lemmaA1_inputs_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    (∀ q ∈ Hinv 3, (∀ i, ⟪eL 3 i, q⟫_ℝ = 0) → ⟪Top 3 J q, q⟫_ℝ ≤ J ^ 4 / 132 * ‖q‖ ^ 2) ∧
    (∀ p ∈ H4 3, ∀ q ∈ Hinv 3, (∀ i, ⟪eL 3 i, q⟫_ℝ = 0) → |⟪Top 3 J p, q⟫_ℝ| ≤ 2313 / 10000 * J ^ 4 * ‖p‖ * ‖q‖) := by
  have hJ1' : J ≤ 1 := by linarith
  obtain ⟨e0, e1, e2⟩ := kap_eq_N (N := 3) (by norm_num) hJ
  have hτ := G2Num.WeakA2PaperN3.tau_bound hJ.le hJ1
  have hc := G2Num.WeakA2PaperN3.c_bound hJ.le hJ1
  refine ⟨fun q hqH hqe => ?_, fun p hp q hqH hqe => ?_⟩
  · have h := tau_inner_le (N := 3) (by norm_num) hJ hJ1' q hqH hqe
    rw [e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hτ (sq_nonneg _))
  · have h := c_inner_le (N := 3) (by norm_num) hJ hJ1' p hp q hqH hqe
    rw [e0, e1, e2] at h
    unfold rho2 at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _))

end G2S1W
