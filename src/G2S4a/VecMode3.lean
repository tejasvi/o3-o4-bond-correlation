/-
G2S4a.VecMode3 (post-freeze; UNIF_NOTES 9.27, the REV14A44 fixes folded into certint6):
- MINOR-3, tri form: on the admissible states above the cutoff, |r_{s_τ}| √K(s) ≤ max(r_max, r_Q) √κ_Q^Δ, where r_max bounds
  |r_l| for l ≤ L and r_Q bounds |r_l| (k_l / k_{L+1})^{1/2} for l ≥ L + 1; hence ‖Q_L R_τ K^{1/2} P_H‖ ≤ max(r_max, r_Q) √κ_Q^Δ
  (with the triangle rule hypothesis hAdmVanish).
- MINOR-1 (operator side of the eigenvector Q-parts), for any operator S, projection P (P P = P) and Q = 1 - P, and an
  eigenvector S φ = λ φ with ‖Q S Q‖ ≤ τ < λ:
    ‖Q φ‖ ≤ ‖Q S P φ‖ / (λ - τ);   ‖P S P φ - λ P φ‖ ≤ ‖P S Q‖ ‖Q φ‖;
    ‖Q φ‖ ≤ (|a| β + c ‖w‖) / (λ - τ) for P φ = a v + w, P w = w, ‖Q S v‖ ≤ β (the vec-mode bound), ‖Q S P‖ ≤ c.
  With P = P_L, Q_L = 1 - P_L (by definition), S = S0op, τ = e^{2J} κ_Q^Δ and c = e^{2J} √(k_0³ κ_Q^Δ) from TriMode and
  β from VecMode2, these give certint6's th_tr numerator.
-/
import G2S4a.VecMode2

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### MINOR-3: the row-energy weight over admissible cut states -/

/-- K(s) = k_{s_τ} (k_b k_c) with s_τ ≤ b + c, for an admissible triple and any row τ -/
theorem kS_split (J : ℝ) (s : Fin 3 → ℕ) (ha : adm (s 0) (s 1) (s 2)) (τ : Fin 3) :
    ∃ b c : ℕ, kS N J s = kConc N (s τ) J * (kConc N b J * kConc N c J) ∧ s τ ≤ b + c := by
  obtain ⟨-, h01, h02, h03⟩ := ha
  have hk : kS N J s = kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J := by
    unfold kS
    rw [Fin.prod_univ_three]
  have hτ : τ = 0 ∨ τ = 1 ∨ τ = 2 := by fin_cases τ <;> decide
  rcases hτ with rfl | rfl | rfl
  · exact ⟨s 1, s 2, by rw [hk]; ring, h01⟩
  · exact ⟨s 0, s 2, by rw [hk]; ring, h02⟩
  · exact ⟨s 0, s 1, by rw [hk]; ring, h03⟩

/-- ★ UNIF 9.27 MINOR-3 (tri form): |r_{s_τ}| √K(s) ≤ max(r_max, r_Q) √κ_Q^Δ on the admissible states above the cutoff -/
theorem rate_sqrt_kS_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (τ : Fin 3) (rmax rQ : ℝ)
    (hrmax : ∀ l, l ≤ L → |rate N l J| ≤ rmax)
    (hrQ : ∀ l, L + 1 ≤ l → |rate N l J| * Real.sqrt (kConc N l J) ≤ rQ * Real.sqrt (kConc N (L + 1) J))
    (s : Fin 3 → ℕ) (hs : s ∉ box L) (ha : adm (s 0) (s 1) (s 2)) :
    |rate N (s τ) J| * Real.sqrt (kS N J s) ≤ max rmax rQ * Real.sqrt (kapQtri N J L) := by
  have hn : ∀ l, 0 ≤ kConc N l J := fun l => (kConc_pos hN l hJ).le
  have hrmax0 : 0 ≤ rmax := (abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))
  have hm0 : 0 ≤ max rmax rQ := hrmax0.trans (le_max_left _ _)
  obtain ⟨b, c, hk, hbc⟩ := kS_split (N := N) J s ha τ
  by_cases hτ : s τ ≤ L
  · exact mul_le_mul ((hrmax _ hτ).trans (le_max_left _ _)) (Real.sqrt_le_sqrt (kS_le_kapQtri hN hJ L s hs ha))
      (Real.sqrt_nonneg _) hm0
  · have hτ' : L + 1 ≤ s τ := by omega
    have hprod := prod_le_kapQtri hN hJ L (L + 1) b c le_rfl (by omega)
    have hpos : 0 < Real.sqrt (kConc N (L + 1) J) := Real.sqrt_pos.mpr (kConc_pos hN _ hJ)
    have hrQ0 : 0 ≤ rQ := by
      have h1 : 0 * Real.sqrt (kConc N (L + 1) J) ≤ rQ * Real.sqrt (kConc N (L + 1) J) := by
        rw [zero_mul]
        exact (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans (hrQ (L + 1) le_rfl)
      exact le_of_mul_le_mul_right h1 hpos
    rw [hk, Real.sqrt_mul (hn (s τ)) (kConc N b J * kConc N c J), ← mul_assoc]
    calc |rate N (s τ) J| * Real.sqrt (kConc N (s τ) J) * Real.sqrt (kConc N b J * kConc N c J)
        ≤ rQ * Real.sqrt (kConc N (L + 1) J) * Real.sqrt (kConc N b J * kConc N c J) :=
          mul_le_mul_of_nonneg_right (hrQ _ hτ') (Real.sqrt_nonneg _)
      _ = rQ * Real.sqrt (kConc N (L + 1) J * (kConc N b J * kConc N c J)) := by
          rw [Real.sqrt_mul (hn (L + 1)) (kConc N b J * kConc N c J), mul_assoc]
      _ ≤ rQ * Real.sqrt (kapQtri N J L) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) hrQ0
      _ ≤ max rmax rQ * Real.sqrt (kapQtri N J L) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- ‖Q_L R_τ K^{1/2} P_H‖ ≤ M for M ≥ |r_{s_τ}| √K(s) on the admissible states above the cutoff -/
theorem norm_QL_RKhalf_PH_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) (τ : Fin 3) (M : ℝ)
    (hM : 0 ≤ M) (hk : ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) → |rate N (s τ) J| * Real.sqrt (kS N J s) ≤ M) :
    ‖QL N L ∘L RKhalf N J τ ∘L PH N‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hvH : PH N x ∈ Hinv N := PH_mem x
  have h1 := hasSum_norm_sq_QL hN L _ _ (hasSum_RKhalf hN hJ τ) (PH N x)
  obtain ⟨hsumm, hbess⟩ := tsum_norm_sq_PiS_le hN (PH N x)
  have hle : ∀ s, (if s ∈ box L then 0 else (rate N (s τ) J * Real.sqrt (kS N J s)) ^ 2 * ‖PiS N s (PH N x)‖ ^ 2) ≤
      M ^ 2 * ‖PiS N s (PH N x)‖ ^ 2 := by
    intro s
    split_ifs with hs
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · by_cases ha : adm (s 0) (s 1) (s 2)
      · have h2 : |rate N (s τ) J * Real.sqrt (kS N J s)| ≤ M := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hk s hs ha
        have h3 : (rate N (s τ) J * Real.sqrt (kS N J s)) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      · rw [hA s _ hvH ha, norm_zero]
        simp
  have h2 : ‖QL N L (RKhalf N J τ (PH N x))‖ ^ 2 ≤ M ^ 2 * ‖PH N x‖ ^ 2 := by
    calc ‖QL N L (RKhalf N J τ (PH N x))‖ ^ 2 ≤ ∑' s, M ^ 2 * ‖PiS N s (PH N x)‖ ^ 2 :=
          hasSum_le hle h1 (hsumm.mul_left _).hasSum
      _ = M ^ 2 * ∑' s, ‖PiS N s (PH N x)‖ ^ 2 := tsum_mul_left
      _ ≤ M ^ 2 * ‖PH N x‖ ^ 2 := mul_le_mul_of_nonneg_left hbess (sq_nonneg _)
  have h3 : ‖QL N L (RKhalf N J τ (PH N x))‖ ≤ M * ‖PH N x‖ := by
    have h4 : ‖QL N L (RKhalf N J τ (PH N x))‖ ^ 2 ≤ (M * ‖PH N x‖) ^ 2 := by
      rw [mul_pow]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hM (norm_nonneg _)) h4
  calc ‖(QL N L ∘L RKhalf N J τ ∘L PH N) x‖ = ‖QL N L (RKhalf N J τ (PH N x))‖ := rfl
    _ ≤ M * ‖PH N x‖ := h3
    _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_left (norm_PH_le x) hM

/-- ★ ‖Q_L R_τ K^{1/2} P_H‖ ≤ max(r_max, r_Q) √κ_Q^Δ (certint6 r_Qm with the triangle rule) -/
theorem norm_QL_RKhalf_PH_le_rQ (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) (τ : Fin 3)
    (rmax rQ : ℝ) (hrmax : ∀ l, l ≤ L → |rate N l J| ≤ rmax)
    (hrQ : ∀ l, L + 1 ≤ l → |rate N l J| * Real.sqrt (kConc N l J) ≤ rQ * Real.sqrt (kConc N (L + 1) J)) :
    ‖QL N L ∘L RKhalf N J τ ∘L PH N‖ ≤ max rmax rQ * Real.sqrt (kapQtri N J L) := by
  have hrmax0 : 0 ≤ rmax := (abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))
  refine norm_QL_RKhalf_PH_le hN hJ hA L τ _ (mul_nonneg (hrmax0.trans (le_max_left _ _)) (Real.sqrt_nonneg _))
    fun s hs ha => rate_sqrt_kS_le_tri hN hJ L τ rmax rQ hrmax hrQ s hs ha

/-! ### MINOR-1: the operator side of the eigenvector Q-parts (any normed space) -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem proj_apply_idem (P : E →L[ℝ] E) (hPP : P ∘L P = P) (y : E) : P (P y) = P y := by
  have h := congrArg (fun T : E →L[ℝ] E => T y) hPP
  simpa only [ContinuousLinearMap.comp_apply] using h

theorem compl_apply_idem (P : E →L[ℝ] E) (hPP : P ∘L P = P) (y : E) :
    ((1 : E →L[ℝ] E) - P) (((1 : E →L[ℝ] E) - P) y) = ((1 : E →L[ℝ] E) - P) y := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, proj_apply_idem P hPP]
  abel

theorem proj_add_compl (P : E →L[ℝ] E) (y : E) : y = P y + ((1 : E →L[ℝ] E) - P) y := by
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  abel

/-- ★ ‖Q φ‖ ≤ ‖Q S P φ‖ / (λ - τ) for S φ = λ φ, ‖Q S Q‖ ≤ τ < λ, Q = 1 - P -/
theorem norm_Qpart_le (P S : E →L[ℝ] E) (hPP : P ∘L P = P) (φ : E) (lam τ : ℝ) (hφ : S φ = lam • φ)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hlt : τ < lam) :
    ‖((1 : E →L[ℝ] E) - P) φ‖ ≤ ‖((1 : E →L[ℝ] E) - P) (S (P φ))‖ / (lam - τ) := by
  have hQQ := compl_apply_idem P hPP
  have hdec := proj_add_compl P φ
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 : E →L[ℝ] E) - P := ⟨_, rfl⟩
  rw [← hQ] at hτ hQQ hdec ⊢
  have heq : lam • Q φ = Q (S (P φ)) + (Q ∘L S ∘L Q) (Q φ) := by
    have h1 : Q (S φ) = lam • Q φ := by rw [hφ, map_smul]
    rw [← h1]
    conv_lhs => rw [hdec]
    rw [map_add, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQQ]
  have hb : ‖(Q ∘L S ∘L Q) (Q φ)‖ ≤ τ * ‖Q φ‖ := (Q ∘L S ∘L Q).le_of_opNorm_le hτ _
  have hlam : lam * ‖Q φ‖ ≤ ‖Q (S (P φ))‖ + τ * ‖Q φ‖ := by
    calc lam * ‖Q φ‖ ≤ ‖lam • Q φ‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ = ‖Q (S (P φ)) + (Q ∘L S ∘L Q) (Q φ)‖ := by rw [heq]
      _ ≤ ‖Q (S (P φ))‖ + ‖(Q ∘L S ∘L Q) (Q φ)‖ := norm_add_le _ _
      _ ≤ ‖Q (S (P φ))‖ + τ * ‖Q φ‖ := add_le_add le_rfl hb
  have hpos : 0 < lam - τ := sub_pos.mpr hlt
  have hfin : ‖Q φ‖ * (lam - τ) ≤ ‖Q (S (P φ))‖ := by
    calc ‖Q φ‖ * (lam - τ) = lam * ‖Q φ‖ - τ * ‖Q φ‖ := by ring
      _ ≤ ‖Q (S (P φ))‖ := by linarith
  exact (le_div_iff₀ hpos).mpr hfin

/-- ★ ‖P S P φ - λ P φ‖ ≤ c ‖Q φ‖ for S φ = λ φ and ‖P S Q‖ ≤ c: the P-part is an approximate eigenvector of P S P -/
theorem resid_Ppart_le (P S : E →L[ℝ] E) (hPP : P ∘L P = P) (φ : E) (lam : ℝ) (hφ : S φ = lam • φ) (c : ℝ)
    (hc : ‖P ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ c) :
    ‖P (S (P φ)) - lam • P φ‖ ≤ c * ‖((1 : E →L[ℝ] E) - P) φ‖ := by
  have hQQ := compl_apply_idem P hPP
  have hdec := proj_add_compl P φ
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 : E →L[ℝ] E) - P := ⟨_, rfl⟩
  rw [← hQ] at hc hQQ hdec ⊢
  have h2 : P (S φ) = lam • P φ := by rw [hφ, map_smul]
  have h3 : P (S φ) = P (S (P φ)) + P (S (Q φ)) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add]
  have h1 : P (S (P φ)) - lam • P φ = -(P (S (Q φ))) := by
    rw [← h2, h3]
    abel
  have h4 : P (S (Q φ)) = (P ∘L S ∘L Q) (Q φ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQQ]
  rw [h1, norm_neg, h4]
  exact (P ∘L S ∘L Q).le_of_opNorm_le hc _

/-- ★ certint6 th_tr numerator (UNIF 9.27 MINOR-1 (a)): for P φ = a v + w with P w = w,
‖Q φ‖ ≤ (|a| β + c ‖w‖) / (λ - τ) when ‖Q S v‖ ≤ β, ‖Q S P‖ ≤ c, ‖Q S Q‖ ≤ τ < λ -/
theorem norm_Qpart_split_le (P S : E →L[ℝ] E) (hPP : P ∘L P = P) (φ : E) (lam τ : ℝ) (hφ : S φ = lam • φ)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hlt : τ < lam)
    (v w : E) (a : ℝ) (hsplit : P φ = a • v + w) (hw : P w = w) (β c : ℝ)
    (hβ : ‖((1 : E →L[ℝ] E) - P) (S v)‖ ≤ β) (hc : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ ≤ c) :
    ‖((1 : E →L[ℝ] E) - P) φ‖ ≤ (|a| * β + c * ‖w‖) / (lam - τ) := by
  refine (norm_Qpart_le P S hPP φ lam τ hφ hτ hlt).trans (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hlt).le)
  have h1 : ((1 : E →L[ℝ] E) - P) (S (P φ)) =
      a • ((1 : E →L[ℝ] E) - P) (S v) + (((1 : E →L[ℝ] E) - P) ∘L S ∘L P) w := by
    rw [hsplit, map_add, map_smul, map_add, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hw]
  calc ‖((1 : E →L[ℝ] E) - P) (S (P φ))‖ ≤
        ‖a • ((1 : E →L[ℝ] E) - P) (S v)‖ + ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L P) w‖ := by
        rw [h1]
        exact norm_add_le _ _
    _ ≤ |a| * β + c * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
          ((((1 : E →L[ℝ] E) - P) ∘L S ∘L P).le_of_opNorm_le hc w)

end Generic

end G2S4a
