/-
G2S4a.TriN3 (post-freeze; o3cert6 tri mode, UNIF 9.30 (T2)): at N = 3, hRecoupling3 for all L gives the triangle rule
`hAdmVanish 3` (so every tri-mode bound of TriMode and VecMode3 holds at N = 3), multiplicity one and the expansion of
x ∈ P_L H in the basis e_s. For every N with `hAdmVanish N`, Θ vanishes off the admissible triples, and ‖Q_L b‖²,
‖Q_L R_τ K^{1/2} V 1‖² are sums over the admissible cut states; at N = 3 with the Gaunt hypothesis `hTheta3` they take
o3cert6's form b(a,b,c)² = W_a³ W_b W_c³ (2a+1)(2b+1)(2c+1)(a b c; 000)².
-/
import G2S4a.VecMode3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- ★ hRecoupling3 (ii) for all L gives the vanishing of the non-admissible components at N = 3 -/
theorem hAdmVanish_of_hRecoupling3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ L, hRecoupling3 sixj three0 L) : hAdmVanish 3 := by
  intro s x hx hna
  have h1 := (h (s 0 + s 1 + s 2)).2.1 x hx
  rw [← PiS_PL (by norm_num) (mem_box_sum s) x, h1, map_sum]
  refine Finset.sum_eq_zero fun s' hs' => ?_
  have hne : s' ≠ s := by
    intro he
    rw [he] at hs'
    exact hna (Finset.mem_filter.mp hs').2
  rw [map_smul, PiS_eS_ne (by norm_num) (Ne.symm hne), smul_zero]

theorem Theta3_ne (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ L, hRecoupling3 sixj three0 L) (s : Fin 3 → ℕ) (ha : adm (s 0) (s 1) (s 2)) : Theta 3 s ≠ 0 :=
  (h (s 0 + s 1 + s 2)).1 s (Finset.mem_filter.mpr ⟨mem_box_sum s, ha⟩)

theorem norm_eS3_adm (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ L, hRecoupling3 sixj three0 L) {s : Fin 3 → ℕ} (ha : adm (s 0) (s 1) (s 2)) : ‖eS 3 s‖ = 1 :=
  norm_eS s (Theta3_ne sixj three0 h s ha)

/-- Π_s w = ⟪e_s, w⟫ e_s for w ∈ H and s admissible, at N = 3 -/
theorem mult3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (h : ∀ L, hRecoupling3 sixj three0 L)
    (s : Fin 3 → ℕ) (ha : adm (s 0) (s 1) (s 2)) (w : Lp ℝ 2 (mu3 3)) (hw : w ∈ Hinv 3) :
    PiS 3 s w = ⟪eS 3 s, w⟫_ℝ • eS 3 s := by
  have h1 := (h (s 0 + s 1 + s 2)).2.1 w hw
  have hs : s ∈ admBox (s 0 + s 1 + s 2) := Finset.mem_filter.mpr ⟨mem_box_sum s, ha⟩
  rw [← PiS_PL (by norm_num) (mem_box_sum s) w, h1, map_sum, Finset.sum_eq_single s]
  · rw [map_smul, PiS_eS (by norm_num)]
  · intro s' _ hs'
    rw [map_smul, PiS_eS_ne (by norm_num) (Ne.symm hs'), smul_zero]
  · intro h'; exact absurd hs h'

theorem expand_PL3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ L, hRecoupling3 sixj three0 L) (L : ℕ) (x : Lp ℝ 2 (mu3 3)) (hx : x ∈ Hinv 3) (hPx : PL 3 L x = x) :
    x = ∑ s ∈ admBox L, ⟪eS 3 s, x⟫_ℝ • eS 3 s := by
  conv_lhs => rw [← hPx]
  exact (h L).2.1 x hx

/-- Θ vanishes off the admissible triples (from the triangle rule) -/
theorem Theta_eq_zero_of_not_adm (hN : 2 ≤ N) (hA : hAdmVanish N) (s : Fin 3 → ℕ) (hna : ¬ adm (s 0) (s 1) (s 2)) :
    Theta N s = 0 := by
  have h1 := hA s _ (Vop_mem 1 _ one_mem_Hinv) hna
  rw [PiS_V_one hN] at h1
  have hc : kConc N (s 0) 1 * kConc N (s 2) 1 ≠ 0 :=
    (mul_pos (kConc_pos hN _ one_pos) (kConc_pos hN _ one_pos)).ne'
  have h2 : thetaFn N s = 0 := (smul_eq_zero.mp h1).resolve_left hc
  rw [Theta, h2, norm_zero]
  norm_num

/-- ★ ‖Q_L b‖² over the admissible cut states (any N, triangle rule) -/
theorem norm_QL_bvec_sq_adm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    HasSum (fun s : Fin 3 → ℕ => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        kS N J s * (kConc N (s 0) J * kConc N (s 2) J) ^ 2 * Theta N s)
      (‖QL N L (bvec N J)‖ ^ 2) := by
  refine (norm_QL_bvec_sq hN hJ L).congr_fun fun s => ?_
  by_cases hs : s ∈ box L
  · simp [hs]
  · by_cases ha : adm (s 0) (s 1) (s 2)
    · simp [hs, ha]
    · simp [hs, ha, Theta_eq_zero_of_not_adm hN hA s ha]

/-- the same with r_{s_τ}² for Q_L R_τ K^{1/2} V 1 -/
theorem norm_QL_RKhalf_V_sq_adm (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) (τ : Fin 3) :
    HasSum (fun s : Fin 3 → ℕ => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate N (s τ) J ^ 2 * kS N J s * (kConc N (s 0) J * kConc N (s 2) J) ^ 2 * Theta N s)
      (‖QL N L (RKhalf N J τ (Vop N J (one N)))‖ ^ 2) := by
  refine (norm_QL_RKhalf_V_sq hN hJ L τ).congr_fun fun s => ?_
  by_cases hs : s ∈ box L
  · simp [hs]
  · by_cases ha : adm (s 0) (s 1) (s 2)
    · simp [hs, ha]
    · simp [hs, ha, Theta_eq_zero_of_not_adm hN hA s ha]

/-- the Gaunt integral as a named hypothesis: Θ(t, h, b) = (2t+1)(2h+1)(2b+1) (t h b; 0 0 0)² at N = 3 -/
def hTheta3 (three0 : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ s : Fin 3 → ℕ, Theta 3 s =
    (2 * (s 0 : ℝ) + 1) * (2 * (s 1 : ℝ) + 1) * (2 * (s 2 : ℝ) + 1) * three0 (s 0) (s 1) (s 2) ^ 2

/-- ★ o3cert6 (T2): ‖Q_L b‖² = Σ over admissible cut states of W_t³ W_h W_bb³ (2t+1)(2h+1)(2bb+1)(t h bb; 000)² -/
theorem norm_QL_bvec_sq_adm3 {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish 3) (three0 : ℕ → ℕ → ℕ → ℝ)
    (hT : hTheta3 three0) (L : ℕ) :
    HasSum (fun s : Fin 3 → ℕ => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 *
          ((2 * (s 0 : ℝ) + 1) * (2 * (s 1 : ℝ) + 1) * (2 * (s 2 : ℝ) + 1) * three0 (s 0) (s 1) (s 2) ^ 2))
      (‖QL 3 L (bvec 3 J)‖ ^ 2) := by
  refine (norm_QL_bvec_sq_adm (by norm_num) hJ hA L).congr_fun fun s => ?_
  rw [hT s]

theorem norm_QL_RKhalf_V_sq_adm3 {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish 3) (three0 : ℕ → ℕ → ℕ → ℝ)
    (hT : hTheta3 three0) (L : ℕ) (τ : Fin 3) :
    HasSum (fun s : Fin 3 → ℕ => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 3 (s τ) J ^ 2 * kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 *
          ((2 * (s 0 : ℝ) + 1) * (2 * (s 1 : ℝ) + 1) * (2 * (s 2 : ℝ) + 1) * three0 (s 0) (s 1) (s 2) ^ 2))
      (‖QL 3 L (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2) := by
  refine (norm_QL_RKhalf_V_sq_adm (by norm_num) hJ hA L τ).congr_fun fun s => ?_
  rw [hT s]

end G2S4a
