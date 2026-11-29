/-
G2S4a.VecN3a (post-freeze; o3cert6 vec mode, UNIF 9.24 (2) N = 3 as corrected by 9.27 MINOR-2 and 9.28): the tools of the
band-limited Combes–Thomas bound. Bessel and Parseval on orthonormal subfamilies of the e_s; the geometric sum of the
2m + 1 even shifts; the band estimate (an operator whose e_s-matrix elements vanish beyond the total-label change 2m,
between states of even total label, is bounded on e^{δΨ}-weighted coefficient vectors by ‖B‖ e^{2δm}/(1 - e^{-2δ}));
the decomposition of the vertical weight into the products Z_pq = zonal_p zonal_q; and the selection rule of the N = 3
replay entries (from hRecoupling3 (iii) and the vanishing of (x y z; 0 0 0) off the admissible triads).
-/
import G2S4a.TriN3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### Orthonormal subfamilies of the e_s -/

theorem bessel_eS (hN : 2 ≤ N) (F : Finset (Fin 3 → ℕ)) (hF : ∀ s ∈ F, ‖eS N s‖ = 1) (v : Lp ℝ 2 (mu3 N)) :
    ∑ s ∈ F, ⟪eS N s, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
  calc ∑ s ∈ F, ⟪eS N s, v⟫_ℝ ^ 2 ≤ ∑ s ∈ F, ‖PiS N s v‖ ^ 2 := by
        refine Finset.sum_le_sum fun s hs => ?_
        have he : ⟪eS N s, v⟫_ℝ = ⟪eS N s, PiS N s v⟫_ℝ := by
          rw [← sa_inner _ (PiS_isSelfAdjoint s), PiS_eS hN]
        rw [he]
        have hcs := abs_real_inner_le_norm (eS N s) (PiS N s v)
        rw [hF s hs, one_mul] at hcs
        calc ⟪eS N s, PiS N s v⟫_ℝ ^ 2 = |⟪eS N s, PiS N s v⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ ‖PiS N s v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ ≤ ‖v‖ ^ 2 := sum_norm_sq_PiS_le hN F v

theorem norm_sq_sum_eS (hN : 2 ≤ N) (F : Finset (Fin 3 → ℕ)) (hF : ∀ s ∈ F, ‖eS N s‖ = 1)
    (c : (Fin 3 → ℕ) → ℝ) : ‖∑ s ∈ F, c s • eS N s‖ ^ 2 = ∑ s ∈ F, c s ^ 2 := by
  have horth : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪c i • eS N i, c j • eS N j⟫_ℝ = 0 := by
    intro i _ j _ hij
    rw [real_inner_smul_left, real_inner_smul_right, inner_eS_of_ne hN hij, mul_zero, mul_zero]
  rw [norm_sq_sum_orth F _ horth]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [norm_smul, hF s hs, mul_one, Real.norm_eq_abs, sq_abs]

theorem kS_posN (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) : 0 < kS N J s := by
  unfold kS
  exact Finset.prod_pos fun τ _ => kConc_pos hN _ hJ

/-! ### The geometric sum of the even shifts -/

theorem geom_band_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) ≤
      Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))) := by
  have hr0 : 0 < Real.exp (-(2 * δ)) := Real.exp_pos _
  have hr1 : Real.exp (-(2 * δ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hre : ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) =
      ∑ i ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * m) * Real.exp (-(2 * δ)) ^ i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < 2 * m + 1 := Finset.mem_range.mp hi
    have h1 : ((2 * m + 1 - 1 - i : ℕ) : ℝ) + i = 2 * m := by
      exact_mod_cast (show 2 * m + 1 - 1 - i + i = 2 * m by omega)
    have hc : ((2 * m + 1 - 1 - i : ℕ) : ℝ) = 2 * (m : ℝ) - i := by linarith
    rw [hc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hg : ∑ i ∈ Finset.range (2 * m + 1), Real.exp (-(2 * δ)) ^ i ≤ (1 - Real.exp (-(2 * δ)))⁻¹ := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := 2 * m + 1) hr0.le hr1
    rw [← Finset.range_eq_Ico, pow_zero, one_div] at h
    exact h
  rw [hre, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le

theorem band_const_nonneg {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : 0 ≤ Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))) := by
  have hr1 : Real.exp (-(2 * δ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_nonneg (Real.exp_pos _).le (by linarith)

/-! ### The band estimate -/

/-- the total label -/
def tl (s : Fin 3 → ℕ) : ℕ := s 0 + s 1 + s 2

/-- the j-th shift coefficient: the inputs with tl s + 2j = tl s' + 2m (Ψ(s') - Ψ(s) = 2j - 2m) -/
def bandCoef (N : ℕ) (B : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (m : ℕ) (δ : ℝ) (A : Finset (Fin 3 → ℕ))
    (y : (Fin 3 → ℕ) → ℝ) (j : ℕ) (s' : Fin 3 → ℕ) : ℝ :=
  ∑ s ∈ A.filter (fun s => tl s + 2 * j = tl s' + 2 * m), (Real.exp (δ * Psi s) * y s) * ⟪eS N s', B (eS N s)⟫_ℝ

/-- the level-k input vector of the j-th shift -/
def bandVec (N : ℕ) (m : ℕ) (δ : ℝ) (A : Finset (Fin 3 → ℕ)) (y : (Fin 3 → ℕ) → ℝ) (j k : ℕ) : Lp ℝ 2 (mu3 N) :=
  ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), (Real.exp (δ * Psi s) * y s) • eS N s

theorem bandCoef_eq (B : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (m : ℕ) (δ : ℝ) (A : Finset (Fin 3 → ℕ))
    (y : (Fin 3 → ℕ) → ℝ) (j : ℕ) (s' : Fin 3 → ℕ) :
    bandCoef N B m δ A y j s' = ⟪eS N s', B (bandVec N m δ A y j (tl s'))⟫_ℝ := by
  unfold bandCoef bandVec
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, real_inner_smul_right]

theorem sum_fiber_le (A : Finset (Fin 3 → ℕ)) (K : Finset ℕ) (g : (Fin 3 → ℕ) → ℝ) (hg : ∀ s, 0 ≤ g s) (j m : ℕ) :
    ∑ k ∈ K, ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), g s ≤ ∑ s ∈ A, g s := by
  have hsw : ∑ k ∈ K, ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), g s =
      ∑ s ∈ A, ∑ k ∈ K.filter (fun k => tl s + 2 * j = k + 2 * m), g s := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsw]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (K.filter (fun k => tl s + 2 * j = k + 2 * m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hc' : ((K.filter (fun k => tl s + 2 * j = k + 2 * m)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  calc ((K.filter (fun k => tl s + 2 * j = k + 2 * m)).card : ℝ) * g s ≤ 1 * g s :=
        mul_le_mul_of_nonneg_right hc' (hg s)
    _ = g s := one_mul _

/-- ★ the band estimate (UNIF 9.24 (2), N = 3; 9.28) -/
theorem band_bound (hN : 2 ≤ N) (B : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (A F : Finset (Fin 3 → ℕ)) (hA1 : ∀ s ∈ A, ‖eS N s‖ = 1) (hF1 : ∀ s ∈ F, ‖eS N s‖ = 1)
    (hAe : ∀ s ∈ A, Even (s 0 + s 1 + s 2)) (hFe : ∀ s ∈ F, Even (s 0 + s 1 + s 2))
    (hsel : ∀ s ∈ A, ∀ s' ∈ F, ⟪eS N s', B (eS N s)⟫_ℝ ≠ 0 →
      s' 0 + s' 1 + s' 2 ≤ s 0 + s 1 + s 2 + 2 * m ∧ s 0 + s 1 + s 2 ≤ s' 0 + s' 1 + s' 2 + 2 * m)
    (y : (Fin 3 → ℕ) → ℝ) :
    ∑ s' ∈ F, (Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ) ^ 2 ≤
      (‖B‖ * (Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))))) ^ 2 *
        ∑ s ∈ A, (Real.exp (δ * Psi s) * y s) ^ 2 := by
  have hE0 := band_const_nonneg hδ m
  obtain ⟨SA, hSA⟩ : ∃ SA, SA = ∑ s ∈ A, (Real.exp (δ * Psi s) * y s) ^ 2 := ⟨_, rfl⟩
  rw [← hSA]
  have hSA0 : 0 ≤ SA := by rw [hSA]; exact Finset.sum_nonneg fun s _ => sq_nonneg _
  -- (1) the decomposition over the 2m + 1 shifts
  have hdec : ∀ s' ∈ F, Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ =
      ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) * bandCoef N B m δ A y j s' := by
    intro s' hs'
    have hR : ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) * bandCoef N B m δ A y j s' =
        ∑ s ∈ A, ∑ j ∈ Finset.range (2 * m + 1), if tl s + 2 * j = tl s' + 2 * m then
          Real.exp (2 * δ * ((j : ℝ) - m)) * ((Real.exp (δ * Psi s) * y s) * ⟪eS N s', B (eS N s)⟫_ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bandCoef, Finset.mul_sum, Finset.sum_filter]
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    by_cases h0 : ⟪eS N s', B (eS N s)⟫_ℝ = 0
    · simp [h0]
    · obtain ⟨hle1, hle2⟩ := hsel s hs s' hs' h0
      obtain ⟨a, ha⟩ := hAe s hs
      obtain ⟨b, hb⟩ := hFe s' hs'
      have htl : tl s = a + a := ha
      have htl' : tl s' = b + b := hb
      have hj0 : b + m - a ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (b + m - a)]
      · rw [if_pos (show tl s + 2 * (b + m - a) = tl s' + 2 * m by rw [htl, htl']; omega)]
        have hcast : ((b + m - a : ℕ) : ℝ) + a = b + m := by
          exact_mod_cast (show b + m - a + a = b + m by omega)
        have hj0r : ((b + m - a : ℕ) : ℝ) = b + m - a := by linarith
        have hPs : Psi s = 2 * (a : ℝ) := by
          show ((s 0 + s 1 + s 2 : ℕ) : ℝ) = _
          rw [ha]
          push_cast
          ring
        have hPs' : Psi s' = 2 * (b : ℝ) := by
          show ((s' 0 + s' 1 + s' 2 : ℕ) : ℝ) = _
          rw [hb]
          push_cast
          ring
        have hexp : Real.exp (δ * Psi s') =
            Real.exp (2 * δ * (((b + m - a : ℕ) : ℝ) - m)) * Real.exp (δ * Psi s) := by
          rw [← Real.exp_add, hj0r, hPs, hPs']
          congr 1
          ring
        rw [hexp]
        ring
      · intro j _ hj
        exact if_neg fun hc => hj (by rw [htl, htl'] at hc; omega)
      · intro hj
        exact absurd hj0 hj
  -- (2) each shift is bounded by ‖B‖ ‖e^{δΨ} y‖ (Bessel on each output level)
  have hclaim : ∀ j, ∑ s' ∈ F, bandCoef N B m δ A y j s' ^ 2 ≤ ‖B‖ ^ 2 * SA := by
    intro j
    have hK : ∀ s' ∈ F, tl s' ∈ F.image tl := fun s' hs' => Finset.mem_image_of_mem tl hs'
    rw [← Finset.sum_fiberwise_of_maps_to hK]
    have hk : ∀ k ∈ F.image tl, ∑ s' ∈ F.filter (fun s' => tl s' = k), bandCoef N B m δ A y j s' ^ 2 ≤
        ‖B‖ ^ 2 * ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), (Real.exp (δ * Psi s) * y s) ^ 2 := by
      intro k _
      have he : ∀ s' ∈ F.filter (fun s' => tl s' = k), bandCoef N B m δ A y j s' ^ 2 =
          ⟪eS N s', B (bandVec N m δ A y j k)⟫_ℝ ^ 2 := by
        intro s' hs'
        rw [bandCoef_eq, (Finset.mem_filter.mp hs').2]
      rw [Finset.sum_congr rfl he]
      have hFk : ∀ s' ∈ F.filter (fun s' => tl s' = k), ‖eS N s'‖ = 1 :=
        fun s' hs' => hF1 s' (Finset.mem_filter.mp hs').1
      have hAk : ∀ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), ‖eS N s‖ = 1 :=
        fun s hs => hA1 s (Finset.mem_filter.mp hs).1
      calc ∑ s' ∈ F.filter (fun s' => tl s' = k), ⟪eS N s', B (bandVec N m δ A y j k)⟫_ℝ ^ 2
          ≤ ‖B (bandVec N m δ A y j k)‖ ^ 2 := bessel_eS hN _ hFk _
        _ ≤ (‖B‖ * ‖bandVec N m δ A y j k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
        _ = ‖B‖ ^ 2 * ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), (Real.exp (δ * Psi s) * y s) ^ 2 := by
          rw [mul_pow, bandVec, norm_sq_sum_eS hN _ hAk]
    calc ∑ k ∈ F.image tl, ∑ s' ∈ F.filter (fun s' => tl s' = k), bandCoef N B m δ A y j s' ^ 2
        ≤ ∑ k ∈ F.image tl,
            ‖B‖ ^ 2 * ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), (Real.exp (δ * Psi s) * y s) ^ 2 :=
          Finset.sum_le_sum hk
      _ = ‖B‖ ^ 2 * ∑ k ∈ F.image tl,
            ∑ s ∈ A.filter (fun s => tl s + 2 * j = k + 2 * m), (Real.exp (δ * Psi s) * y s) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ‖B‖ ^ 2 * SA := by
          rw [hSA]
          exact mul_le_mul_of_nonneg_left
            (sum_fiber_le A (F.image tl) (fun s => (Real.exp (δ * Psi s) * y s) ^ 2) (fun s => sq_nonneg _) j m)
            (sq_nonneg _)
  -- (3) Minkowski over the shifts
  have hwj : ∀ j, ‖∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s'‖ ≤ ‖B‖ * Real.sqrt SA := by
    intro j
    have h2 := hclaim j
    rw [← norm_sq_sum_eS hN F hF1 (bandCoef N B m δ A y j)] at h2
    have h3 : ‖∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s'‖ ^ 2 ≤ (‖B‖ * Real.sqrt SA) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hSA0]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) h3
  have hW : ∑ s' ∈ F, (Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ) • eS N s' =
      ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) •
        ∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s' := by
    calc ∑ s' ∈ F, (Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ) • eS N s'
        = ∑ s' ∈ F, (∑ j ∈ Finset.range (2 * m + 1),
            Real.exp (2 * δ * ((j : ℝ) - m)) * bandCoef N B m δ A y j s') • eS N s' :=
          Finset.sum_congr rfl fun s' hs' => by rw [hdec s' hs']
      _ = ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) •
            ∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s' := by
          simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
  have hWn : ‖∑ s' ∈ F, (Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ) • eS N s'‖ ≤
      Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))) * (‖B‖ * Real.sqrt SA) := by
    rw [hW]
    calc ‖∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) •
          ∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s'‖
        ≤ ∑ j ∈ Finset.range (2 * m + 1), ‖Real.exp (2 * δ * ((j : ℝ) - m)) •
          ∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s'‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) *
          ‖∑ s' ∈ F, bandCoef N B m δ A y j s' • eS N s'‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m)) * (‖B‖ * Real.sqrt SA) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwj j) (Real.exp_pos _).le
      _ = (∑ j ∈ Finset.range (2 * m + 1), Real.exp (2 * δ * ((j : ℝ) - m))) * (‖B‖ * Real.sqrt SA) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))) * (‖B‖ * Real.sqrt SA) :=
          mul_le_mul_of_nonneg_right (geom_band_le hδ m) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [← norm_sq_sum_eS hN F hF1 (fun s' => Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ)]
  calc ‖∑ s' ∈ F, (Real.exp (δ * Psi s') * ∑ s ∈ A, y s * ⟪eS N s', B (eS N s)⟫_ℝ) • eS N s'‖ ^ 2
      ≤ (Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))) * (‖B‖ * Real.sqrt SA)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hWn 2
    _ = (‖B‖ * (Real.exp (2 * δ * m) / (1 - Real.exp (-(2 * δ))))) ^ 2 * SA := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hSA0]
        ring

/-! ### The vertical weight as a sum of zonal products -/

/-- the coefficient sequence of a single label -/
def dlt (p a : ℕ) : ℝ := if a = p then 1 else 0

/-- Z_pq = zonal_p(x0, x1) zonal_q(x1, x2) (for p, q ≤ A) -/
def Zpq (N A p q : ℕ) : C(Col N, ℝ) := vertC N A (dlt p) (dlt q)

theorem Zpq_apply (N A p q : ℕ) (hp : p ≤ A) (hq : q ≤ A) (x : Col N) :
    Zpq N A p q x = zonal N p (x 0) (x 1) * zonal N q (x 1) (x 2) := by
  simp [Zpq, vertC_apply, dlt, Nat.lt_succ_of_le hp, Nat.lt_succ_of_le hq]

theorem vertC_decomp (N A : ℕ) (cA cB : ℕ → ℝ) :
    vertC N A cA cB = ∑ p ∈ Finset.range (A + 1), ∑ q ∈ Finset.range (A + 1), (cA p * cB q) • Zpq N A p q := by
  ext x
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [vertC_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  rw [Zpq_apply N A p q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
  ring

theorem mop_add (v w : C(Col N, ℝ)) : mop (mu3 N) (v + w) = mop (mu3 N) v + mop (mu3 N) w := by
  ext1 f
  rw [ContinuousLinearMap.add_apply]
  apply Lp.ext
  filter_upwards [mop_ae (mu3 N) (v + w) f, mop_ae (mu3 N) v f, mop_ae (mu3 N) w f,
    Lp.coeFn_add (mop (mu3 N) v f) (mop (mu3 N) w f)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3, ContinuousMap.add_apply]
  ring

theorem mop_smul (c : ℝ) (v : C(Col N, ℝ)) : mop (mu3 N) (c • v) = c • mop (mu3 N) v := by
  ext1 f
  rw [ContinuousLinearMap.smul_apply]
  apply Lp.ext
  filter_upwards [mop_ae (mu3 N) (c • v) f, mop_ae (mu3 N) v f, Lp.coeFn_smul c (mop (mu3 N) v f)] with x h1 h2 h3
  rw [h3, Pi.smul_apply, h1, h2, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- mop as an additive map -/
def mopHom (N : ℕ) : C(Col N, ℝ) →+ (Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) :=
  AddMonoidHom.mk' (mop (mu3 N)) mop_add

theorem mop_sum {ι : Type*} (S : Finset ι) (f : ι → C(Col N, ℝ)) :
    mop (mu3 N) (∑ i ∈ S, f i) = ∑ i ∈ S, mop (mu3 N) (f i) :=
  map_sum (mopHom N) f S

theorem norm_mop_Zpq_le (hN : 2 ≤ N) {A p q : ℕ} (hp : p ≤ A) (hq : q ≤ A) :
    ‖mop (mu3 N) (Zpq N A p q)‖ ≤ dConc N p * dConc N q := by
  have hd : ∀ r, r ≤ A → ∑ a ∈ Finset.range (A + 1), dlt r a * dConc N a ≤ dConc N r := by
    intro r hr
    simp [dlt, Nat.lt_succ_of_le hr]
  have hnn : ∀ r a, 0 ≤ dlt r a := fun r a => by
    unfold dlt
    split_ifs <;> norm_num
  exact norm_mop_vertC_le hN A (dlt p) (dlt q) (hnn p) (hnn q) _ _ (hd p hp) (hd q hq)

/-! ### Matrix elements -/

theorem vertMat_eqN (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (A : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) :
    vertMat N J A cA cB s' s =
      Real.sqrt (kS N J s') * Real.sqrt (kS N J s) * ⟪eS N s', mop (mu3 N) (vertC N A cA cB) (eS N s)⟫_ℝ := by
  unfold vertMat
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← sa_inner _ (Khalf_isSelfAdjoint hN hJ), Khalf_eS hN hJ, Khalf_eS hN hJ, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem inner_eS3_sandwich {J : ℝ} (hJ : 0 < J) (M : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) (s s' : Fin 3 → ℕ) :
    ⟪eS3 s', (Khalf 3 J ∘L M ∘L Khalf 3 J) (eS3 s)⟫_ℝ =
      ((-1 : ℝ) ^ ((s' 0 + s' 1 + s' 2) / 2) * (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2)) *
        (Real.sqrt (kS 3 J s') * Real.sqrt (kS 3 J s) * ⟪eS 3 s', M (eS 3 s)⟫_ℝ) := by
  have h3 : (2 : ℕ) ≤ 3 := by norm_num
  unfold eS3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_smul, Khalf_eS h3 hJ, smul_smul, map_smul,
    map_smul, real_inner_smul_left, real_inner_smul_right, ← sa_inner _ (Khalf_isSelfAdjoint h3 hJ), Khalf_eS h3 hJ,
    real_inner_smul_left]
  ring

/-- ★ the selection rule of the N = 3 replay entries: ⟪e_s', Z_pq e_s⟫ ≠ 0 forces |Ψ(s') - Ψ(s)| ≤ 2(p + q) -/
theorem sel3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (hR3 : ∀ L, hRecoupling3 sixj three0 L)
    (h3 : ∀ x y z, three0 x y z ≠ 0 → adm x y z) (L' A p q : ℕ) (hp : p ≤ A) (hq : q ≤ A) (s s' : Fin 3 → ℕ)
    (hs : s ∈ admBox L') (hs' : s' ∈ admBox L')
    (hne : ⟪eS 3 s', mop (mu3 3) (Zpq 3 A p q) (eS 3 s)⟫_ℝ ≠ 0) :
    s' 0 + s' 1 + s' 2 ≤ s 0 + s 1 + s 2 + 2 * (p + q) ∧ s 0 + s 1 + s 2 ≤ s' 0 + s' 1 + s' 2 + 2 * (p + q) := by
  by_contra hfar
  apply hne
  have hrep := (hR3 L').2.2.1 1 one_pos A (dlt p) (dlt q) s hs s' hs'
  have hzero : replayM3 sixj three0 1 L' A (dlt p) (dlt q) s' s = 0 := by
    unfold replayM3
    refine mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => ?_
    by_cases hp' : p' = p
    · by_cases hq' : q' = q
      · subst p'
        subst q'
        by_cases e1 : three0 (s' 0) p (s 0) = 0
        · simp [g3, e1]
        by_cases e2 : three0 (s' 1) p b2 = 0
        · simp [g3, e2]
        by_cases e3 : three0 b2 q (s 1) = 0
        · simp [g3, e3]
        by_cases e4 : three0 (s' 2) q (s 2) = 0
        · simp [g3, e4]
        exfalso
        obtain ⟨-, a1, -, a3⟩ := h3 _ _ _ e1
        obtain ⟨-, b1, -, b3⟩ := h3 _ _ _ e2
        obtain ⟨-, c1, -, c3⟩ := h3 _ _ _ e3
        obtain ⟨-, d1, -, d3⟩ := h3 _ _ _ e4
        exact hfar ⟨by omega, by omega⟩
      · simp [dlt, hq']
    · simp [dlt, hp']
  rw [hzero, inner_eS3_sandwich one_pos] at hrep
  have hσ : ((-1 : ℝ) ^ ((s' 0 + s' 1 + s' 2) / 2) * (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hk : Real.sqrt (kS 3 1 s') * Real.sqrt (kS 3 1 s) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (kS_posN (by norm_num) one_pos s')).ne'
      (Real.sqrt_pos.mpr (kS_posN (by norm_num) one_pos s)).ne'
  rcases mul_eq_zero.mp hrep with h | h
  · exact absurd h hσ
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hk
    · exact h'

end G2S4a
