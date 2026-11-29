/-
G2S4a.Trunc2 (Phase 2): the truncation-tail theorem in operator form (proof of Theorem 6.6, tex l.1865-1868; certint6
`trunc_consts`, op mode: tau_inf, cQ).
- K^{1/2} = Σ_s √k_s Π_s (norm-convergent), so Q_L K^{1/2} = Σ_{s ∉ box L} √k_s Π_s with Q_L = 1 - P_L,
  P_L = Σ_{s ∈ box L} Π_s;
- ‖Σ_s c_s Π_s‖ ≤ sup |c_s| (orthogonal projections);
- ‖Q_L T Q_L‖ ≤ ‖V‖ κ_Q and ‖Q_L T P_L‖ ≤ ‖V‖ √(κ_Q κ_P), with κ_Q ≥ k_s for every s ∉ box L, κ_P ≥ k_s for s ∈ box L;
  ‖V‖ ≤ e^{2J}.
-/
import G2S4a.Trunc1

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- a product of three absolutely summable series -/
theorem hasSum_prod_three (a : Fin 3 → ℕ → ℝ) (ha : ∀ τ, Summable fun l => ‖a τ l‖) :
    HasSum (fun s : Fin 3 → ℕ => ∏ τ, a τ (s τ)) (∏ τ, ∑' l, a τ l) := by
  let e : (Fin 3 → ℕ) ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun s => (s 0, (s 1, s 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun s => by funext τ; fin_cases τ <;> rfl
      right_inv := fun p => rfl }
  have h12 : HasSum (fun q : ℕ × ℕ => a 1 q.1 * a 2 q.2) ((∑' l, a 1 l) * ∑' l, a 2 l) :=
    ((ha 1).of_norm.hasSum).mul ((ha 2).of_norm.hasSum) (summable_mul_of_summable_norm (ha 1) (ha 2))
  have hs12 : Summable fun q : ℕ × ℕ => ‖a 1 q.1 * a 2 q.2‖ := by
    simp only [norm_mul]
    exact (summable_mul_of_summable_norm (f := fun l => ‖a 1 l‖) (g := fun l => ‖a 2 l‖)
      (by simpa using ha 1) (by simpa using ha 2))
  have h012 : HasSum (fun p : ℕ × (ℕ × ℕ) => a 0 p.1 * (a 1 p.2.1 * a 2 p.2.2))
      ((∑' l, a 0 l) * ((∑' l, a 1 l) * ∑' l, a 2 l)) :=
    ((ha 0).of_norm.hasSum).mul h12 (summable_mul_of_summable_norm (ha 0) hs12)
  have key : HasSum ((fun p : ℕ × (ℕ × ℕ) => a 0 p.1 * (a 1 p.2.1 * a 2 p.2.2)) ∘ e)
      ((∑' l, a 0 l) * ((∑' l, a 1 l) * ∑' l, a 2 l)) := e.hasSum_iff.mpr h012
  have hval : ∏ τ, ∑' l, a τ l = (∑' l, a 0 l) * ((∑' l, a 1 l) * ∑' l, a 2 l) := by
    rw [Fin.prod_univ_three]; ring
  rw [hval]
  convert key using 1
  funext s
  rw [Fin.prod_univ_three]
  show a 0 (s 0) * a 1 (s 1) * a 2 (s 2) = a 0 (s 0) * (a 1 (s 1) * a 2 (s 2))
  ring

theorem sqk_nonneg {J : ℝ} (l : ℕ) : 0 ≤ sqk N J l := Real.sqrt_nonneg _

/-- the norm summability of √k_ℓ Π_ℓ -/
theorem summable_norm_sqk (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) : Summable fun l => ‖sqk N J l‖ * dConc N l := by
  simpa [Real.norm_eq_abs] using summable_sqk hN hJ

theorem norm_zonalSC_le (hN : 2 ≤ N) (s : Fin 3 → ℕ) : ‖zonalSC N s‖ ≤ ∏ τ, dConc N (s τ) := by
  refine (ContinuousMap.norm_le _ (Finset.prod_nonneg fun τ _ => (dConc_pos_S1 hN _).le)).mpr fun p => ?_
  simp only [zonalSC, ContinuousMap.coe_mk, Real.norm_eq_abs, Finset.abs_prod]
  gcongr with τ
  exact abs_zonal_le hN _ _ _

/-- **K^{1/2} = Σ_s √k_s Π_s** (norm-convergent) -/
theorem hasSum_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    HasSum (fun s : Fin 3 → ℕ => Real.sqrt (kS N J s) • PiS N s) (Khalf N J) := by
  -- the kernel series converges in norm
  have hsq : ∀ s : Fin 3 → ℕ, Real.sqrt (kS N J s) = ∏ τ, sqk N J (s τ) := by
    intro s
    simp only [kS, sqk, Fin.prod_univ_three]
    rw [Real.sqrt_mul (mul_nonneg (kConc_nonneg' hN _ hJ.le) (kConc_nonneg' hN _ hJ.le)),
      Real.sqrt_mul (kConc_nonneg' hN _ hJ.le)]
  have hnorm : Summable fun s : Fin 3 → ℕ => ‖Real.sqrt (kS N J s) • zonalSC N s‖ := by
    have hp := hasSum_prod_three (fun _ l => ‖sqk N J l‖ * dConc N l)
      (fun _ => (summable_norm_sqk hN hJ.le).congr fun l => by
        rw [Real.norm_eq_abs (‖sqk N J l‖ * dConc N l),
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (dConc_pos_S1 hN l).le)])
    refine Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => ?_) hp.summable
    rw [norm_smul, hsq, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun τ _ => sqk_nonneg (s τ))]
    calc (∏ τ, sqk N J (s τ)) * ‖zonalSC N s‖ ≤ (∏ τ, sqk N J (s τ)) * ∏ τ, dConc N (s τ) :=
          mul_le_mul_of_nonneg_left (norm_zonalSC_le hN s) (Finset.prod_nonneg fun τ _ => Real.sqrt_nonneg _)
      _ = ∏ τ, ‖sqk N J (s τ)‖ * dConc N (s τ) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun τ _ => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (sqk_nonneg (s τ))]
  obtain ⟨F, hF⟩ := hnorm.of_norm
  -- its value is the kernel of K^{1/2}
  have hFk : F = kerC N J ∅ := by
    ext p
    have hp := hF.map (ContinuousMap.evalCLM ℝ p) (ContinuousMap.evalCLM ℝ p).continuous
    have hp2 := hasSum_prod_three (fun τ l => sqk N J l * zonal N l (p.1 τ) (p.2 τ))
      (fun τ => by
        refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) (summable_norm_sqk hN hJ.le)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_zonal_le hN _ _ _) (norm_nonneg _))
    rw [kerC_apply hN hJ]
    simp only [kerFn, rowK, Finset.notMem_empty, if_false, gHalf, zser]
    refine hp.unique (hp2.congr_fun fun s => ?_)
    simp only [Function.comp, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, zonalSC,
      ContinuousMap.coe_mk, hsq, ← Finset.prod_mul_distrib]
  rw [hFk] at hF
  have h := hF.map (kopL (mu3 N)) (kopL (mu3 N)).continuous
  have e2 : (⇑(kopL (mu3 N)) ∘ fun s => Real.sqrt (kS N J s) • zonalSC N s) =
      fun s => Real.sqrt (kS N J s) • PiS N s := by
    funext s
    simp only [Function.comp_apply, map_smul, kopL_apply, PiS]
  rw [e2, kopL_apply] at h
  exact h

end G2S4a
