/-
G2S1.W3E0j (W3a;: Q5_parity, the bound on Q_5 over the four-state space by the tails
χ_k, split by their flip parity (χ_3 odd, χ_1, χ_2, χ_4 even). The route: P_w is a bijection from span(φ_1, ..., φ_4) onto
the four-state space (a dimension count), and ‖Q_w v‖² ≤ ε‖v‖² on that span gives ‖Q_5 x‖² ≤ ε‖x‖².
-/
import G2S1.W3E0i

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem norm_sq_orth_sum (φ : Fin 4 → Lp ℝ 2 (mu3 N)) (hon : Orthonormal ℝ φ) (c : Fin 4 → ℝ) :
    ‖∑ j, c j • φ j‖ ^ 2 = ∑ j, c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hon.inner_sum c c Finset.univ]
  simp only [conj_trivial, sq]

/-- Cauchy-Schwarz with three terms -/
theorem cs3 (x0 x1 x3 a0 a1 a3 : ℝ) :
    (|x0| * a0 + |x1| * a1 + |x3| * a3) ^ 2 ≤ (x0 ^ 2 + x1 ^ 2 + x3 ^ 2) * (a0 ^ 2 + a1 ^ 2 + a3 ^ 2) := by
  rw [← sq_abs x0, ← sq_abs x1, ← sq_abs x3]
  nlinarith [sq_nonneg (|x0| * a1 - |x1| * a0), sq_nonneg (|x0| * a3 - |x3| * a0), sq_nonneg (|x1| * a3 - |x3| * a1)]

/-- the parity split: with χ_3 orthogonal to χ_1, χ_2, χ_4 (indices 2 and 0, 1, 3 here) -/
theorem qw_split (χ : Fin 4 → Lp ℝ 2 (mu3 N)) (h0 : ⟪χ 0, χ 2⟫_ℝ = 0) (h1 : ⟪χ 1, χ 2⟫_ℝ = 0)
    (h3 : ⟪χ 3, χ 2⟫_ℝ = 0) (c : Fin 4 → ℝ) :
    ‖∑ j, c j • χ j‖ ^ 2 ≤ max (‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 + ‖χ 3‖ ^ 2) (‖χ 2‖ ^ 2) * ∑ j, c j ^ 2 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hsplit : c 0 • χ 0 + c 1 • χ 1 + c 2 • χ 2 + c 3 • χ 3 = (c 0 • χ 0 + c 1 • χ 1 + c 3 • χ 3) + c 2 • χ 2 := by
    abel
  have horth : ⟪c 0 • χ 0 + c 1 • χ 1 + c 3 • χ 3, c 2 • χ 2⟫_ℝ = 0 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, h0, h1, h3]; ring
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hu_le : ‖c 0 • χ 0 + c 1 • χ 1 + c 3 • χ 3‖ ≤ |c 0| * ‖χ 0‖ + |c 1| * ‖χ 1‖ + |c 3| * ‖χ 3‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (le_of_eq ?_) (le_of_eq ?_))) (le_of_eq ?_)) <;> rw [norm_smul, Real.norm_eq_abs]
  have hcs := cs3 (c 0) (c 1) (c 3) ‖χ 0‖ ‖χ 1‖ ‖χ 3‖
  have hu2 : ‖c 0 • χ 0 + c 1 • χ 1 + c 3 • χ 3‖ ^ 2 ≤
      (c 0 ^ 2 + c 1 ^ 2 + c 3 ^ 2) * (‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 + ‖χ 3‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hu_le 2).trans hcs
  have hc2 : ‖c 2 • χ 2‖ ^ 2 = c 2 ^ 2 * ‖χ 2‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hA := le_max_left (‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 + ‖χ 3‖ ^ 2) (‖χ 2‖ ^ 2)
  have hB := le_max_right (‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 + ‖χ 3‖ ^ 2) (‖χ 2‖ ^ 2)
  have h4 : ‖c 0 • χ 0 + c 1 • χ 1 + c 2 • χ 2 + c 3 • χ 3‖ ^ 2 =
      ‖c 0 • χ 0 + c 1 • χ 1 + c 3 • χ 3‖ ^ 2 + ‖c 2 • χ 2‖ ^ 2 := by
    rw [hsplit]; simp only [sq]; exact hpy
  rw [h4, hc2]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ c 0 ^ 2 + c 1 ^ 2 + c 3 ^ 2),
    mul_le_mul_of_nonneg_left hB (sq_nonneg (c 2))]

/-- the linear map c ↦ coordw (Σ_j c_j φ_j) of ℝ⁴ -/
def gramT (N : ℕ) (φ : Fin 4 → Lp ℝ 2 (mu3 N)) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun c := coordw N (∑ j, c j • φ j)
  map_add' c d := by
    ext i
    simp only [coordw_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib, inner_add_right]
  map_smul' r c := by
    ext i
    simp only [coordw_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, inner_sum, real_inner_smul_right,
      Finset.mul_sum, mul_assoc]

/-- **the Gram step**: if ‖Q_w v‖² ≤ ε‖v‖² on span(φ_j) with ε < 1, then Σ_j ⟨φ_j, x⟩² ≥ (1 - ε)‖x‖² on the four-state
space -/
theorem gram_core (hN : 2 ≤ N) (φ : Fin 4 → Lp ℝ 2 (mu3 N)) (hon : Orthonormal ℝ φ) (hφH : ∀ j, φ j ∈ Hinv N)
    (ε : ℝ) (hε : ε < 1) (hQ : ∀ c : Fin 4 → ℝ, ‖Qw N (∑ j, c j • φ j)‖ ^ 2 ≤ ε * ∑ j, c j ^ 2)
    (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ H4 N) :
    (1 - ε) * ‖x‖ ^ 2 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := by
  have hvH : ∀ c : Fin 4 → ℝ, ∑ j, c j • φ j ∈ Hinv N := fun c =>
    (Hinv N).sum_mem fun j _ => (Hinv N).smul_mem _ (hφH j)
  have hpy : ∀ v ∈ Hinv N, ‖v‖ ^ 2 = ‖Pw N v‖ ^ 2 + ‖Qw N v‖ ^ 2 := by
    intro v hv
    have h0 : ⟪Pw N v, Qw N v⟫_ℝ = 0 := inner_H4_orth hN _ _ (Pw_mem_H4 v) (Qw_orth hN v)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [Pw_add_Qw v hv] at h
    simp only [sq]; exact h
  have hinj : Function.Injective (gramT N φ) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : coordw N (∑ j, c j • φ j) = 0 := hc
    have hP : ‖Pw N (∑ j, c j • φ j)‖ = 0 := by rw [← norm_coordw hN, hc', norm_zero]
    have h1 : ‖∑ j, c j • φ j‖ ^ 2 = ‖Pw N (∑ j, c j • φ j)‖ ^ 2 + ‖Qw N (∑ j, c j • φ j)‖ ^ 2 :=
      hpy _ (hvH (fun j => c j))
    have h2 : ‖Qw N (∑ j, c j • φ j)‖ ^ 2 ≤ ε * ∑ j, c j ^ 2 := hQ (fun j => c j)
    have h3 : ‖∑ j, c j • φ j‖ ^ 2 = ∑ j, c j ^ 2 := norm_sq_orth_sum φ hon (fun j => c j)
    rw [hP, h3] at h1
    have hs : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hs0 : ∑ j, c j ^ 2 = 0 := by nlinarith
    have hv0 : ∑ j, c j • φ j = 0 := by
      rw [hs0] at h3
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
    ext i
    have h4 : ⟪φ i, ∑ j, c j • φ j⟫_ℝ = c i := hon.inner_right_fintype (fun j => c j) i
    rw [hv0, inner_zero_right] at h4
    simpa using h4.symm
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) (coordw N x)
  have hc' : coordw N (∑ j, c j • φ j) = coordw N x := hc
  have hvHc : ∑ j, c j • φ j ∈ Hinv N := hvH (fun j => c j)
  have hPv : Pw N (∑ j, c j • φ j) = x := by
    rw [← embw_coordw_of_mem hN (Pw N (∑ j, c j • φ j)) (Pw_mem_H4 _), coordw_Pw hN, hc',
      embw_coordw_of_mem hN x hx]
  have h0 : ⟪Pw N (∑ j, c j • φ j), Qw N (∑ j, c j • φ j)⟫_ℝ = 0 :=
    inner_H4_orth hN _ _ (Pw_mem_H4 _) (Qw_orth hN _)
  have hxv : ⟪x, ∑ j, c j • φ j⟫_ℝ = ‖x‖ ^ 2 := by
    have e : ∑ j, c j • φ j = Pw N (∑ j, c j • φ j) + Qw N (∑ j, c j • φ j) := (Pw_add_Qw _ hvHc).symm
    calc ⟪x, ∑ j, c j • φ j⟫_ℝ
        = ⟪Pw N (∑ j, c j • φ j), Pw N (∑ j, c j • φ j) + Qw N (∑ j, c j • φ j)⟫_ℝ := by rw [← e, hPv]
      _ = ‖x‖ ^ 2 := by rw [inner_add_right, h0, add_zero, real_inner_self_eq_norm_sq, hPv]
  have hvn : ‖∑ j, c j • φ j‖ ^ 2 = ∑ j, c j ^ 2 := norm_sq_orth_sum φ hon (fun j => c j)
  have hpv : ‖∑ j, c j • φ j‖ ^ 2 = ‖Pw N (∑ j, c j • φ j)‖ ^ 2 + ‖Qw N (∑ j, c j • φ j)‖ ^ 2 := hpy _ hvHc
  rw [hPv] at hpv
  have hq : ‖Qw N (∑ j, c j • φ j)‖ ^ 2 ≤ ε * ∑ j, c j ^ 2 := hQ (fun j => c j)
  have h6 : (1 - ε) * ∑ j, c j ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
  have hxv' : ⟪x, ∑ j, c j • φ j⟫_ℝ = ∑ j, c j * ⟪φ j, x⟫_ℝ := by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_comm]
  have hcs : (∑ j, c j * ⟪φ j, x⟫_ℝ) ^ 2 ≤ (∑ j, c j ^ 2) * ∑ j, ⟪φ j, x⟫_ℝ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => c j) (fun j => ⟪φ j, x⟫_ℝ)
  rw [← hxv', hxv] at hcs
  have hσ : 0 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hX0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have h7 : ‖x‖ ^ 2 * ((1 - ε) * ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 * ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hε.le), mul_le_mul_of_nonneg_right h6 hσ]
  rcases eq_or_lt_of_le hX0 with h | h
  · rw [← h, mul_zero]; exact hσ
  · exact le_of_mul_le_mul_left h7 h

/-- ‖Q_5 x‖² = ‖x‖² - Σ_j ⟨φ_j, x⟩² on H -/
theorem Q5_norm_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (φ : Fin 4 → Lp ℝ 2 (mu3 N))
    (hφ : ∀ j : Fin 4, φ j = dPhi (S0op N J) j) (hon : Orthonormal ℝ φ) (x : Lp ℝ 2 (mu3 N)) (hxH : x ∈ Hinv N) :
    ‖Q5 N J x‖ ^ 2 = ‖x‖ ^ 2 - ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := by
  have hd : x = (∑ j, ⟪φ j, x⟫_ℝ • φ j) + Q5 N J x := by
    have h := decomp_H J x hxH
    rw [Finset.sum_range] at h
    simp only [← hφ] at h
    exact h
  have horth : ⟪∑ j, ⟪φ j, x⟫_ℝ • φ j, Q5 N J x⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, hφ j, inner_dPhi_Q5 hN hJ j j.isLt x, mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [← hd] at hpy
  have hPn : ‖∑ j, ⟪φ j, x⟫_ℝ • φ j‖ ^ 2 = ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := norm_sq_orth_sum φ hon (fun j => ⟪φ j, x⟫_ℝ)
  nlinarith [hpy, hPn]

theorem dPhi_orthonormal4 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J)
    (hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m) :
    Orthonormal ℝ (fun j : Fin 4 => dPhi (S0op N J) j) := by
  have hg := S0op_good hN hJ
  refine ⟨fun j => (dPhi_unit_or_zero _ hg j).resolve_left (dPhi_ne_zero_of_dec _ hg j (hdec j j.isLt)), ?_⟩
  intro i j hij
  exact dPhi_orth hN hJ i j (fun h => hij (Fin.ext h))

theorem q5_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (φ : Fin 4 → Lp ℝ 2 (mu3 N))
    (hφ : ∀ j : Fin 4, φ j = dPhi (S0op N J) j) (hon : Orthonormal ℝ φ)
    (h0 : ⟪Qw N (φ 0), Qw N (φ 2)⟫_ℝ = 0) (h1 : ⟪Qw N (φ 1), Qw N (φ 2)⟫_ℝ = 0)
    (h3 : ⟪Qw N (φ 3), Qw N (φ 2)⟫_ℝ = 0) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ H4 N) :
    ‖Q5 N J x‖ ≤ Real.sqrt (max (‖Qw N (φ 0)‖ ^ 2 + ‖Qw N (φ 1)‖ ^ 2 + ‖Qw N (φ 3)‖ ^ 2) (‖Qw N (φ 2)‖ ^ 2)) * ‖x‖ := by
  have hφH : ∀ j, φ j ∈ Hinv N := fun j => by rw [hφ j]; exact dPhi_mem hN hJ j
  have hε0 : 0 ≤ max (‖Qw N (φ 0)‖ ^ 2 + ‖Qw N (φ 1)‖ ^ 2 + ‖Qw N (φ 3)‖ ^ 2) (‖Qw N (φ 2)‖ ^ 2) :=
    le_max_of_le_right (sq_nonneg _)
  have hQ : ∀ c : Fin 4 → ℝ, ‖Qw N (∑ j, c j • φ j)‖ ^ 2 ≤
      max (‖Qw N (φ 0)‖ ^ 2 + ‖Qw N (φ 1)‖ ^ 2 + ‖Qw N (φ 3)‖ ^ 2) (‖Qw N (φ 2)‖ ^ 2) * ∑ j, c j ^ 2 := by
    intro c
    have h : Qw N (∑ j, c j • φ j) = ∑ j, c j • Qw N (φ j) := by simp only [map_sum, map_smul]
    rw [h]
    exact qw_split (fun j => Qw N (φ j)) h0 h1 h3 c
  have hxH : x ∈ Hinv N := by rw [← Pw_of_mem_H4 hN x hx]; exact Pw_mem hN x
  have hq5 := Q5_norm_sq hN hJ φ hφ hon x hxH
  have hσ : 0 ≤ ∑ j, ⟪φ j, x⟫_ℝ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hmain : ‖Q5 N J x‖ ^ 2 ≤
      max (‖Qw N (φ 0)‖ ^ 2 + ‖Qw N (φ 1)‖ ^ 2 + ‖Qw N (φ 3)‖ ^ 2) (‖Qw N (φ 2)‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [hq5]
    by_cases hε1 : max (‖Qw N (φ 0)‖ ^ 2 + ‖Qw N (φ 1)‖ ^ 2 + ‖Qw N (φ 3)‖ ^ 2) (‖Qw N (φ 2)‖ ^ 2) < 1
    · have := gram_core hN φ hon hφH _ hε1 hQ x hx
      linarith
    · nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hε1) (sq_nonneg ‖x‖)]
  calc ‖Q5 N J x‖ = Real.sqrt (‖Q5 N J x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (max (‖Qw N (φ 0)‖ ^ 2 + ‖Qw N (φ 1)‖ ^ 2 + ‖Qw N (φ 3)‖ ^ 2) (‖Qw N (φ 2)‖ ^ 2) * ‖x‖ ^ 2) :=
      Real.sqrt_le_sqrt hmain
    _ = _ := by rw [Real.sqrt_mul hε0, Real.sqrt_sq (norm_nonneg _)]

/-- **Q_5 on the four-state space** (§A.5 with the mode-parity split of §A.8): for x in the four-state space,
‖Q_5 x‖ ≤ (max(‖χ_1‖² + ‖χ_2‖² + ‖χ_4‖², ‖χ_3‖²))^{1/2} ‖x‖ -/
theorem Q5_parity (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (x : Lp ℝ 2 (mu3 N)) (hx : x ∈ H4 N) :
    ‖Q5 N J x‖ ≤ Real.sqrt (max (‖Qw N (phi N J 1)‖ ^ 2 + ‖Qw N (phi N J 2)‖ ^ 2 + ‖Qw N (phi N J 4)‖ ^ 2)
      (‖Qw N (phi N J 3)‖ ^ 2)) * ‖x‖ := by
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> norm_num
  have hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m := by
    rcases hN with rfl | rfl
    · exact lam_dec3 hJ hJ1
    · exact lam_dec4 hJ hJ1
  obtain ⟨p1, p2, p3, p4⟩ := errE0_parity hN hJ hJ1
  have hodd : flipL N (Qw N (phi N J 3)) = - Qw N (phi N J 3) := by rw [flipL_Qw hN2, p3, map_neg]
  have hev : ∀ y, flipL N y = y → ⟪Qw N y, Qw N (phi N J 3)⟫_ℝ = 0 := by
    intro y hy
    have h := flipL_inner (Qw N y) (Qw N (phi N J 3))
    rw [flipL_Qw hN2 y, hy, hodd, inner_neg_right] at h
    linarith
  exact q5_core hN2 hJ (fun j => dPhi (S0op N J) j) (fun j => rfl) (dPhi_orthonormal4 hN2 hJ hdec)
    (hev _ p1) (hev _ p2) (hev _ p4) x hx

end G2S1W
