/- G2Num.SJ3N.L5S0h (generated from G2Num.L5S0h; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.CertStmtsS0e
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

theorem iteratedDeriv_kSer (l j m : ℕ) : iteratedDeriv m (kSer 4 l j) = kSer 4 l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_kSer (by norm_num)]; rfl

theorem contDiff_shift {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) (J0 : ℝ) : ContDiff ℝ n (fun t => g (J0 + t)) :=
  hg.comp (contDiff_const.add contDiff_id)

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

end G2Num.CertSJ3N.M
