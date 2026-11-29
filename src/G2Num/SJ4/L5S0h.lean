/- patched from L5S0h.lean d6c6468d with (1 replacements) -/
/- generated (mode m2s4c) from L5S0h.lean 13eba526 -/
/-
G2Num.SJ4.L5S0h (kernel-only; L5S0e 8f267294 re-pointed to CertStmtsS0e, otherwise unchanged; S0 vtmv assembly, part 1, core 5c, model 4): the Bessel weights are smooth (kConc = kSer 4 l 0 with
deriv (kSer 4 l j) = kSer 4 l (j + 1), all differentiable), so every row function t ↦ Σ_j X~(t)_ij ξ_j is C³ on J0 + t > 0 (rowF_contDiffAt),
and Taylor's theorem of order 2 with the Lagrange remainder in iteratedDeriv form (taylor3, from Mathlib's
taylor_mean_remainder_lagrange_iteratedDeriv).
-/
import G2Num.SJ4.L5S0d
import G2Num.SJ4.CertStmtsS0e

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-! ### smoothness of the weights -/

theorem iteratedDeriv_kSer (l j m : ℕ) : iteratedDeriv m (kSer 4 l j) = kSer 4 l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_kSer (by norm_num)]; rfl

theorem contDiff_kSer4 (l j n : ℕ) : ContDiff ℝ n (kSer 4 l j) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_kSer]
  exact differentiable_kSer (by norm_num) l (j + m)

theorem contDiff_kConc4 (l n : ℕ) : ContDiff ℝ n (kConc 4 l) := by
  rw [kConc_eq_kSer]; exact contDiff_kSer4 l 0 n

theorem contDiff_dkConc4 (l n : ℕ) : ContDiff ℝ n (deriv (kConc 4 l)) := by
  rw [kConc_eq_kSer, deriv_kSer (by norm_num)]; exact contDiff_kSer4 l 1 n

theorem contDiff_wA (kd : Kind) (a n : ℕ) : ContDiff ℝ n (fun J => wA kd J a) := by
  cases kd
  · exact contDiff_kConc4 a n
  · exact contDiff_dkConc4 a n
  · exact contDiff_kConc4 a n
  · exact contDiff_dkConc4 a n

theorem contDiff_wB (kd : Kind) (a n : ℕ) : ContDiff ℝ n (fun J => wB kd J a) := by
  cases kd
  · exact contDiff_kConc4 a n
  · exact contDiff_kConc4 a n
  · exact contDiff_dkConc4 a n
  · exact contDiff_dkConc4 a n

theorem contDiff_shift {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) (J0 : ℝ) : ContDiff ℝ n (fun t => g (J0 + t)) :=
  hg.comp (contDiff_const.add contDiff_id)

/-! ### the row functions of X~ -/

/-- the row i of X~(t) applied to ξ -/
def rowF (iv : IvData) (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) (t : ℝ) : ℝ :=
  ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val

theorem rowF_contDiffAt (iv : IvData) (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) {y : ℝ} (hy : 0 < G2Num.Link5c.J0S iv + y) :
    ContDiffAt ℝ 3 (rowF iv kd ξ i hi) y := by
  have hW : ∀ l, ContDiff ℝ 3 (fun t => W4 (G2Num.Link5c.J0S iv + t) l) := fun l => by
    unfold W4; exact contDiff_const.mul (contDiff_shift (contDiff_kConc4 l 3) (G2Num.Link5c.J0S iv))
  have hsq : ∀ s : Fin 3 → ℕ, ContDiffAt ℝ 3
      (fun t => Real.sqrt (W4 (G2Num.Link5c.J0S iv + t) (s 0) * W4 (G2Num.Link5c.J0S iv + t) (s 1) * W4 (G2Num.Link5c.J0S iv + t) (s 2))) y := by
    intro s
    refine ContDiffAt.sqrt (((hW _).mul (hW _)).mul (hW _)).contDiffAt (ne_of_gt ?_)
    have := W4_pos hy (s 0); have := W4_pos hy (s 1); have := W4_pos hy (s 2)
    positivity
  have hexp : ContDiff ℝ 3 (fun t => cP iv ^ 5 * Real.exp (-(kapR iv * t))) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  unfold rowF Xtil
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold MOp4 replayM4
  refine ContDiffAt.sum (fun j _ => ?_)
  refine ContDiffAt.mul ?_ contDiffAt_const
  refine ContDiffAt.mul hexp.contDiffAt ?_
  refine ContDiffAt.mul (ContDiffAt.mul (hsq _) (hsq _)) ?_
  refine ContDiff.contDiffAt (ContDiff.sum (fun g _ => ContDiff.sum (fun a _ => ContDiff.sum (fun b _ => ?_))))
  exact (contDiff_const.mul (contDiff_const.mul (contDiff_shift (contDiff_wB _ b 3) (G2Num.Link5c.J0S iv)))).mul
    (contDiff_const.mul (contDiff_const.mul (contDiff_shift (contDiff_wA _ a 3) (G2Num.Link5c.J0S iv))))

/-! ### Taylor's theorem of order 2 with the Lagrange remainder -/

theorem taylor3 {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {t : ℝ} (hsub : Set.uIcc 0 t ⊆ U) :
    ∃ τ ∈ Set.uIcc 0 t,
      f t = f 0 + iteratedDeriv 1 f 0 * t + iteratedDeriv 2 f 0 / 2 * t ^ 2 + iteratedDeriv 3 f τ / 6 * t ^ 3 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨0, by simp, by simp⟩
  · have hf' : ContDiffOn ℝ (2 + 1) f (Set.uIcc 0 t) := by
      have := hf.mono hsub
      norm_num
      exact this
    obtain ⟨τ, hτ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (x₀ := 0) (x := t) (Ne.symm ht) hf'
    refine ⟨τ, Set.Ioo_subset_Icc_self hτ, ?_⟩
    have hu : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht)
    have h0 : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
    have hca : ContDiffAt ℝ 3 f 0 := hf.contDiffAt (hU.mem_nhds (hsub h0))
    have e1 : iteratedDerivWithin 1 f (Set.uIcc 0 t) 0 = iteratedDeriv 1 f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hca.of_le (by norm_num)) h0
    have e2 : iteratedDerivWithin 2 f (Set.uIcc 0 t) 0 = iteratedDeriv 2 f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hca.of_le (by norm_num)) h0
    rw [taylor_within_apply] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDerivWithin_zero, e1, e2, sub_zero, smul_eq_mul,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h
    norm_num at h
    simp only [iteratedDeriv_one]
    linarith

end G2Num.CertSJ4.M
