/-
G2Num.L5S0h3 (kernel-only; S0_3.f part 1, the model-3 delta of L5S0h
): the N = 3 weights are smooth (kConc 3 l = kSer 3 l 0), so every row t ↦ Σ_j Xtil3(t)_ij ξ_j is C³ on J0 + t > 0. Taylor's
theorem (taylor3) and the rest of L5S0h are model-free and reused.
-/
import G2Num.L5S0h
import G2Num.CertStmtsS0_3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5

theorem iteratedDeriv_kSer3 (l j m : ℕ) : iteratedDeriv m (kSer 3 l j) = kSer 3 l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_kSer (by norm_num)]; rfl

theorem contDiff_kSer3 (l j n : ℕ) : ContDiff ℝ n (kSer 3 l j) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_kSer3]
  exact differentiable_kSer (by norm_num) l (j + m)

theorem contDiff_kConc3 (l n : ℕ) : ContDiff ℝ n (kConc 3 l) := by
  rw [kConc_eq_kSer]; exact contDiff_kSer3 l 0 n

theorem contDiff_dkConc3 (l n : ℕ) : ContDiff ℝ n (deriv (kConc 3 l)) := by
  rw [kConc_eq_kSer, deriv_kSer (by norm_num)]; exact contDiff_kSer3 l 1 n

theorem contDiff_wP3 (kd : Kind) (a n : ℕ) : ContDiff ℝ n (fun J => wP3 kd J a) := by
  cases kd
  · exact contDiff_kConc3 a n
  · exact contDiff_dkConc3 a n
  · exact contDiff_kConc3 a n
  · exact contDiff_dkConc3 a n

theorem contDiff_wQ3 (kd : Kind) (a n : ℕ) : ContDiff ℝ n (fun J => wQ3 kd J a) := by
  cases kd
  · exact contDiff_kConc3 a n
  · exact contDiff_kConc3 a n
  · exact contDiff_dkConc3 a n
  · exact contDiff_dkConc3 a n

/-- the row i of Xtil3(t) applied to ξ -/
def rowF3 (iv : IvData) (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) (t : ℝ) : ℝ :=
  ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val

theorem rowF3_contDiffAt (iv : IvData) (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) {y : ℝ}
    (hy : 0 < J0F iv + y) : ContDiffAt ℝ 3 (rowF3 iv kd ξ i hi) y := by
  have hk : ∀ l, ContDiff ℝ 3 (fun t => kConc 3 l (J0F iv + t)) := fun l =>
    contDiff_shift (contDiff_kConc3 l 3) (J0F iv)
  have hsq : ∀ s : Fin 3 → ℕ, ContDiffAt ℝ 3
      (fun t => Real.sqrt (kConc 3 (s 0) (J0F iv + t) * kConc 3 (s 1) (J0F iv + t) * kConc 3 (s 2) (J0F iv + t))) y := by
    intro s
    refine ContDiffAt.sqrt (((hk _).mul (hk _)).mul (hk _)).contDiffAt (ne_of_gt ?_)
    have h0 := kConc_pos (N := 3) (by norm_num) (s 0) hy
    have h1 := kConc_pos (N := 3) (by norm_num) (s 1) hy
    have h2 := kConc_pos (N := 3) (by norm_num) (s 2) hy
    positivity
  have hexp : ContDiff ℝ 3 (fun t => cR iv ^ 5 * Real.exp (-(kapR iv * t))) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  unfold rowF3 Xtil3
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold MOp3 replayM3
  refine ContDiffAt.sum (fun j _ => ?_)
  refine ContDiffAt.mul ?_ contDiffAt_const
  refine ContDiffAt.mul hexp.contDiffAt ?_
  refine ContDiffAt.mul (ContDiffAt.mul (hsq _) (hsq _)) ?_
  refine ContDiff.contDiffAt (ContDiff.sum (fun b2 _ => ContDiff.sum (fun p _ => ContDiff.sum (fun q _ => ?_))))
  exact (contDiff_const.mul (contDiff_shift (contDiff_wP3 _ p 3) (J0F iv))).mul
    (contDiff_const.mul (contDiff_shift (contDiff_wQ3 _ q 3) (J0F iv)))

end G2Num.Cert5c

#print axioms G2Num.Cert5c.rowF3_contDiffAt
