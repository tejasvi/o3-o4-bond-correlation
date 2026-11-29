/-
G2SJ.LamMinMax (kernel-only; stage S2 of the small-J skeleton, the real part): the λ5 bound of pointMinMax as a theorem about
symmetric operators on a finite-dimensional real inner product space. For a frame p_0..p_3 and x ⊥ span p, the numerics give
⟪A x, x⟫ ≤ ⟪T0 x, x⟫ + B ‖x‖² (the T1, T2, T3 parts); in the eigen-coordinates of T0, ⟨φ_k, x⟩² ≤ ‖x‖² sin²∠(p_k, φ_k) and
sin² ≤ r0_k² / (d_k² ‖p_k‖²) when μ_k is at distance ≥ d_k from every other eigenvalue (Davis-Kahan for one vector), so
⟪T0 x, x⟫ ≤ (max E5 0 + max E1 0 Σ_k r0_k² / (d_k² den0_k)) ‖x‖²; min-max on (span p)ᗮ (G2Num.Eigen.eigenvalue_le_of_orth)
then bounds λ_4(A) (0-based).
-/
import G2Num.Eigen

set_option autoImplicit false

namespace G2SJ.LA

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- for x ⊥ p and a unit vector φ: ⟨φ, x⟩² ‖p‖² ≤ ‖x‖² (‖p‖² - ⟨φ, p⟩²) -/
theorem coeff_sq_le_of_orth (φ p x : E) (hφ : ‖φ‖ = 1) (hx : ⟪p, x⟫_ℝ = 0) :
    ⟪φ, x⟫_ℝ ^ 2 * ‖p‖ ^ 2 ≤ ‖x‖ ^ 2 * (‖p‖ ^ 2 - ⟪φ, p⟫_ℝ ^ 2) := by
  have hpp : ⟪p, p⟫_ℝ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
  have hφφ : ⟪φ, φ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hφ]; norm_num
  have hpφ : ⟪p, φ⟫_ℝ = ⟪φ, p⟫_ℝ := real_inner_comm φ p
  have hw : ⟪‖p‖ ^ 2 • φ - ⟪φ, p⟫_ℝ • p, x⟫_ℝ = ‖p‖ ^ 2 * ⟪φ, x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hx, mul_zero, sub_zero]
  have hww : ⟪‖p‖ ^ 2 • φ - ⟪φ, p⟫_ℝ • p, ‖p‖ ^ 2 • φ - ⟪φ, p⟫_ℝ • p⟫_ℝ =
      ‖p‖ ^ 2 * (‖p‖ ^ 2 - ⟪φ, p⟫_ℝ ^ 2) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hφφ, hpp, hpφ]
    ring
  have cs := real_inner_mul_inner_self_le (‖p‖ ^ 2 • φ - ⟪φ, p⟫_ℝ • p) x
  rw [hw, hww, real_inner_self_eq_norm_sq x] at cs
  rcases eq_or_lt_of_le (sq_nonneg ‖p‖) with h0 | hpos
  · have hp0 : ‖p‖ = 0 := by nlinarith [norm_nonneg p]
    have hp : p = 0 := norm_eq_zero.mp hp0
    rw [hp]; simp
  · have h2 : ‖p‖ ^ 2 * (⟪φ, x⟫_ℝ ^ 2 * ‖p‖ ^ 2) ≤ ‖p‖ ^ 2 * (‖x‖ ^ 2 * (‖p‖ ^ 2 - ⟪φ, p⟫_ℝ ^ 2)) := by nlinarith [cs]
    exact le_of_mul_le_mul_left h2 hpos

/-- one vector against the eigenbasis: the eigen-mass of p off the index k is at most ‖T p - μ p‖² / d² when every other
eigenvalue is at distance ≥ d from μ -/
theorem offk_mass_le {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) (p : E) (μ d : ℝ)
    (hsep : ∀ j : Fin n, j ≠ k → d ≤ |hT.eigenvalues hn j - μ|) (hd : 0 ≤ d) :
    d ^ 2 * (‖p‖ ^ 2 - ((hT.eigenvectorBasis hn).repr p k) ^ 2) ≤ ‖T p - μ • p‖ ^ 2 := by
  rw [G2Num.Eigen.norm_sq_eq_sum hT hn p, G2Num.Eigen.norm_sq_eq_sum hT hn (T p - μ • p)]
  simp_rw [G2Num.Eigen.coord_residual hT hn]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h1 : d ^ 2 * ∑ j ∈ Finset.univ.erase k, ((hT.eigenvectorBasis hn).repr p j) ^ 2 ≤
      ∑ j ∈ Finset.univ.erase k, ((hT.eigenvalues hn j - μ) * (hT.eigenvectorBasis hn).repr p j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hs := hsep j hjk
    have hsq : d ^ 2 ≤ (hT.eigenvalues hn j - μ) ^ 2 := by
      have := pow_le_pow_left₀ hd hs 2
      rwa [sq_abs] at this
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  nlinarith [h1, sq_nonneg ((hT.eigenvalues hn k - μ) * (hT.eigenvectorBasis hn).repr p k)]

/-- **the λ5 bound of pointMinMax, real part**: min-max on the complement of a four-vector frame with the frame angles of T0
bounded by the residuals -/
theorem lam4_le {A T0 : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hT : T0.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)
    (h4 : 4 < n) (p : Fin 4 → E) (B : ℝ)
    (hB : ∀ x ∈ (Submodule.span ℝ (Set.range p))ᗮ, ⟪A x, x⟫_ℝ ≤ ⟪T0 x, x⟫_ℝ + B * ‖x‖ ^ 2)
    (E1 E5 : ℝ) (hE1 : hT.eigenvalues hn ⟨0, by omega⟩ ≤ E1) (hE5 : hT.eigenvalues hn ⟨4, h4⟩ ≤ E5)
    (μ r0 d den0 : Fin 4 → ℝ) (hr0 : ∀ k, ‖T0 (p k) - μ k • p k‖ ≤ r0 k) (hden : ∀ k, den0 k ≤ ‖p k‖ ^ 2)
    (hden0 : ∀ k, 0 < den0 k) (hd : ∀ k, 0 < d k)
    (hsep : ∀ (k : Fin 4) (j : Fin n), j.val ≠ k.val → d k ≤ |hT.eigenvalues hn j - μ k|) :
    hA.eigenvalues hn ⟨4, h4⟩ ≤ max E5 0 + max E1 0 * ∑ k, r0 k ^ 2 / (d k ^ 2 * den0 k) + B := by
  apply G2Num.Eigen.eigenvalue_le_of_orth hA hn 4 h4 (Submodule.span ℝ (Set.range p))
  · calc finrank ℝ (Submodule.span ℝ (Set.range p)) ≤ Fintype.card (Fin 4) := finrank_range_le_card p
      _ = 4 := by simp
  · intro x hx
    have hxp : ∀ k, ⟪p k, x⟫_ℝ = 0 := fun k =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hx
    set b := hT.eigenvectorBasis hn
    set e : Fin 4 ↪ Fin n := Fin.castLEEmb h4.le
    -- the four head coordinates
    have hck : ∀ k : Fin 4, (b.repr x (e k)) ^ 2 ≤ ‖x‖ ^ 2 * (r0 k ^ 2 / (d k ^ 2 * den0 k)) := by
      intro k
      have hek : (e k).val = k.val := rfl
      have hφ : ‖b (e k)‖ = 1 := b.orthonormal.1 (e k)
      have h1 := coeff_sq_le_of_orth (b (e k)) (p k) x hφ (hxp k)
      have h2 := offk_mass_le hT hn (e k) (p k) (μ k) (d k)
        (fun j hj => hsep k j (fun h => hj (Fin.ext (by rw [h, hek])))) (le_of_lt (hd k))
      rw [OrthonormalBasis.repr_apply_apply] at h2
      have h3 : ‖T0 (p k) - μ k • p k‖ ^ 2 ≤ r0 k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hr0 k) 2
      rw [OrthonormalBasis.repr_apply_apply]
      have hdk := hd k
      have hd0 := hden0 k
      have hpk := hden k
      have hdd : 0 < d k ^ 2 * den0 k := by positivity
      rw [mul_div_assoc', le_div_iff₀ hdd]
      have hc2 : 0 ≤ ⟪b (e k), x⟫_ℝ ^ 2 * d k ^ 2 := by positivity
      have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      calc ⟪b (e k), x⟫_ℝ ^ 2 * (d k ^ 2 * den0 k) = (⟪b (e k), x⟫_ℝ ^ 2 * d k ^ 2) * den0 k := by ring
        _ ≤ (⟪b (e k), x⟫_ℝ ^ 2 * d k ^ 2) * ‖p k‖ ^ 2 := mul_le_mul_of_nonneg_left hpk hc2
        _ = d k ^ 2 * (⟪b (e k), x⟫_ℝ ^ 2 * ‖p k‖ ^ 2) := by ring
        _ ≤ d k ^ 2 * (‖x‖ ^ 2 * (‖p k‖ ^ 2 - ⟪b (e k), p k⟫_ℝ ^ 2)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ‖x‖ ^ 2 * (d k ^ 2 * (‖p k‖ ^ 2 - ⟪b (e k), p k⟫_ℝ ^ 2)) := by ring
        _ ≤ ‖x‖ ^ 2 * ‖T0 (p k) - μ k • p k‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hx2
        _ ≤ ‖x‖ ^ 2 * r0 k ^ 2 := mul_le_mul_of_nonneg_left h3 hx2
    -- split the eigen-sum at the head image
    set S4 : Finset (Fin n) := Finset.univ.map e
    have hmem : ∀ i : Fin n, i ∈ S4 ↔ i.val < 4 := by
      intro i
      constructor
      · intro hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
        exact k.isLt
      · intro hi
        exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hq := G2Num.Eigen.inner_self_eq_sum hT hn x
    have hnx := G2Num.Eigen.norm_sq_eq_sum hT hn x
    rw [← Finset.sum_add_sum_compl S4] at hq hnx
    have hhead : ∑ i ∈ S4, hT.eigenvalues hn i * (b.repr x i) ^ 2 ≤ max E1 0 * ∑ i ∈ S4, (b.repr x i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hl : hT.eigenvalues hn i ≤ E1 :=
        le_trans (hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr (Nat.zero_le i.val) : (⟨0, by omega⟩ : Fin n) ≤ i)) hE1
      exact mul_le_mul_of_nonneg_right (le_trans hl (le_max_left _ _)) (sq_nonneg _)
    have htail : ∑ i ∈ S4ᶜ, hT.eigenvalues hn i * (b.repr x i) ^ 2 ≤ max E5 0 * ∑ i ∈ S4ᶜ, (b.repr x i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi4 : 4 ≤ i.val := by
        have : i ∉ S4 := Finset.mem_compl.mp hi
        rw [hmem] at this
        omega
      have hl : hT.eigenvalues hn i ≤ E5 :=
        le_trans (hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr hi4 : (⟨4, h4⟩ : Fin n) ≤ i)) hE5
      exact mul_le_mul_of_nonneg_right (le_trans hl (le_max_left _ _)) (sq_nonneg _)
    have hS4 : ∑ i ∈ S4, (b.repr x i) ^ 2 ≤ ‖x‖ ^ 2 * ∑ k, r0 k ^ 2 / (d k ^ 2 * den0 k) := by
      rw [Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hck k
    have hS4c : ∑ i ∈ S4ᶜ, (b.repr x i) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnx]
      have : 0 ≤ ∑ i ∈ S4, (b.repr x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have hm1 : 0 ≤ max E1 0 := le_max_right _ _
    have hm5 : 0 ≤ max E5 0 := le_max_right _ _
    have hT0 : ⟪T0 x, x⟫_ℝ ≤ (max E5 0 + max E1 0 * ∑ k, r0 k ^ 2 / (d k ^ 2 * den0 k)) * ‖x‖ ^ 2 := by
      rw [hq]
      have a1 := mul_le_mul_of_nonneg_left hS4 hm1
      have a2 := mul_le_mul_of_nonneg_left hS4c hm5
      nlinarith [hhead, htail, a1, a2]
    have := hB x hx
    nlinarith [this, hT0]

end G2SJ.LA
