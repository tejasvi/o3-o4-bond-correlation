/- N = 3 port of G2S4a.CertS2h generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS2h (post-freeze; cert stage S2, part h;. The calculus of S2 for the family of kind S:
J0 + t > 0 on the interval, smoothness and symmetry of the entries of X~(t), symmetry of their t-derivatives, termwise
derivatives of the quadratic form and of the rows, Taylor's formula of order 2 with the Lagrange remainder on [-|t|, |t|], and the
Collatz-Wielandt bound from row bounds on boxes.
-/
import G2Num.CertStmtsSt3
import G2Num.L5StmtsN3
import G2S4a.LinkN3A
import G2S4a.TriN3
import G2S4a.S3S1FrameN3
import G2S4a.CertS2g
import G2S4a.CertS5EN3
import G2S4a.GenLA3
import G2S4a.Link4
import G2Num.S3LeibCalc

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c
open scoped InnerProductSpace

/-! ### the interval -/

theorem pos_of_InIN3 {iv : IvData} (hC : HypC3 iv) {τ : ℝ} (ht : InI iv τ) : 0 < G2Num.Link5c.J0F iv + τ := by
  have hds := hC.2.1.1
  have hj : iv.j0Exp ≤ Q := hds.1
  have hh : iv.hExp ≤ Q := hds.2.1
  have hs : setupOk iv = true := hC.2.2.2
  apply J_posN3 hs hj hh
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h1 : |τ| * 2 ^ Q ≤ G2Num.Link5c.hF iv * 2 ^ Q := by rw [← hQ_realN3 iv hh]; exact ht
  have h2 : |τ| ≤ G2Num.Link5c.hF iv := le_of_mul_le_mul_right h1 hQ
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem InI_monoN3 {iv : IvData} {t τ : ℝ} (ht : InI iv t) (h : |τ| ≤ |t|) : InI iv τ := by
  unfold InI at *
  exact le_trans (mul_le_mul_of_nonneg_right h (pow_pos (by norm_num) Q).le) ht

/-! ### the entries of the family of kind S -/

theorem Xs_entryN3 (iv : IvData) (τ : ℝ) (i j : Fin (nSt iv)) :
    Xtil3 iv Kind.S τ i j = (cR iv ^ 5 * Real.exp (-(kapR iv * τ))) *
      G2S4a.M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + τ) iv.L (stE iv) i j := rfl

theorem contDiff_kConc3N3 (l m : ℕ) : ContDiff ℝ m (kConc 3 l) := by
  rw [G2Kernel.kConc_eq_kSer]
  exact G2Num.S3L.contDiff_kSer (by norm_num) l 0 m

theorem contDiffAt_XsN3 (iv : IvData) (τ : ℝ) (hτ : 0 < G2Num.Link5c.J0F iv + τ) (i j : Fin (nSt iv)) (n : ℕ) :
    ContDiffAt ℝ n (fun τ => Xtil3 iv Kind.S τ i j) τ := by
  have hk : ∀ a : ℕ, ContDiff ℝ n (fun τ => kConc 3 a (G2Num.Link5c.J0F iv + τ)) := fun a =>
    (contDiff_kConc3N3 a n).comp (contDiff_const.add contDiff_id)
  have hkp : ∀ a : ℕ, 0 < kConc 3 a (G2Num.Link5c.J0F iv + τ) := fun a => kConc_pos (by norm_num) a hτ
  have hs : ContDiffAt ℝ n (fun τ => cR iv ^ 5 * Real.exp (-(kapR iv * τ))) τ := by fun_prop
  simp only [Xs_entryN3, G2S4a.M3, G2S4a.MOp3, G2S4a.replayM3]
  refine ContDiffAt.mul hs ?_
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_) ?_
  · exact ContDiffAt.sqrt (((hk _).mul (hk _)).mul (hk _)).contDiffAt
      (ne_of_gt (mul_pos (mul_pos (hkp _) (hkp _)) (hkp _)))
  · exact ContDiffAt.sqrt (((hk _).mul (hk _)).mul (hk _)).contDiffAt
      (ne_of_gt (mul_pos (mul_pos (hkp _) (hkp _)) (hkp _)))
  · refine ContDiffAt.sum fun g _ => ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    exact (contDiffAt_const.mul (hk a).contDiffAt).mul (contDiffAt_const.mul (hk b).contDiffAt)

theorem Xs_symmN3 {iv : IvData} (hC : HypC3 iv) (τ : ℝ) (hτ : 0 < G2Num.Link5c.J0F iv + τ) (i j : Fin (nSt iv)) :
    Xtil3 iv Kind.S τ i j = Xtil3 iv Kind.S τ j i := by
  have hS := G2S4a.M3_isSymmetric G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hτ (G2S4a.L53.stmt_stRep_isEnum_holds iv.L)
  have hH := Matrix.isSymmetric_toEuclideanLin_iff.mp hS
  have h2 : G2S4a.M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + τ) iv.L (stE iv) j i =
      G2S4a.M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + τ) iv.L (stE iv) i j := by
    have := hH.apply i j
    rwa [star_trivial] at this
  rw [Xs_entryN3, Xs_entryN3, h2]

theorem iD_symmN3 {iv : IvData} (hC : HypC3 iv) (τ0 : ℝ) (hτ : 0 < G2Num.Link5c.J0F iv + τ0) (i j : Fin (nSt iv))
    (k : ℕ) : iteratedDeriv k (fun τ => Xtil3 iv Kind.S τ i j) τ0 = iteratedDeriv k (fun τ => Xtil3 iv Kind.S τ j i) τ0 := by
  have hopen : IsOpen {τ : ℝ | 0 < G2Num.Link5c.J0F iv + τ} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hev : (fun τ => Xtil3 iv Kind.S τ i j) =ᶠ[nhds τ0] (fun τ => Xtil3 iv Kind.S τ j i) := by
    filter_upwards [hopen.mem_nhds hτ] with τ hτ'
    exact Xs_symmN3 hC τ hτ' i j
  exact (hev.iteratedDeriv k).eq_of_nhds

/-! ### termwise derivatives -/

theorem iteratedDeriv_finsumN3 {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (k : ℕ) (x : ℝ)
    (h : ∀ i ∈ s, ContDiffAt ℝ k (g i) x) :
    iteratedDeriv k (fun t => ∑ i ∈ s, g i t) x = ∑ i ∈ s, iteratedDeriv k (g i) x := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  have h1 : ContDiffAt ℝ k (g a) x := h a (Finset.mem_insert_self a s)
  have h2 : ∀ i ∈ s, ContDiffAt ℝ k (g i) x := fun i hi => h i (Finset.mem_insert_of_mem hi)
  have e : (fun t => ∑ i ∈ insert a s, g i t) = (fun t => g a t + ∑ i ∈ s, g i t) :=
    funext fun t => Finset.sum_insert ha
  rw [e, iteratedDeriv_fun_add h1 (ContDiffAt.sum fun i hi => h2 i hi), ih h2, Finset.sum_insert ha]

theorem quad_derivN3 {iv : IvData} (x : Fin (nSt iv) → ℝ) (τ0 : ℝ) (hτ : 0 < G2Num.Link5c.J0F iv + τ0) (k : ℕ) :
    iteratedDeriv k (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) τ0 =
      ∑ i, ∑ j, (x i * x j) * iteratedDeriv k (fun τ => Xtil3 iv Kind.S τ i j) τ0 := by
  rw [iteratedDeriv_finsumN3 Finset.univ (fun i τ => ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) k τ0
    (fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiffAt_XsN3 iv τ0 hτ i j k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_finsumN3 Finset.univ (fun j τ => (x i * x j) * Xtil3 iv Kind.S τ i j) k τ0
    (fun j _ => contDiffAt_const.mul (contDiffAt_XsN3 iv τ0 hτ i j k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact iteratedDeriv_const_mul_field (x i * x j) (fun τ => Xtil3 iv Kind.S τ i j)

theorem row_derivN3 {iv : IvData} (τ0 : ℝ) (hτ : 0 < G2Num.Link5c.J0F iv + τ0) (i : Fin (nSt iv)) (ξ : ℕ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => ∑ j : Fin (nSt iv), Xtil3 iv Kind.S t i j * ξ j.val) τ0 =
      ∑ j : Fin (nSt iv), iteratedDeriv k (fun t => Xtil3 iv Kind.S t i j) τ0 * ξ j.val := by
  rw [iteratedDeriv_finsumN3 Finset.univ (fun j t => Xtil3 iv Kind.S t i j * ξ j.val) k τ0
    (fun j _ => (contDiffAt_XsN3 iv τ0 hτ i j k).mul contDiffAt_const)]
  refine Finset.sum_congr rfl fun j _ => ?_
  show iteratedDeriv k (fun t => Xtil3 iv Kind.S t i j * ξ j.val) τ0 =
    iteratedDeriv k (fun t => Xtil3 iv Kind.S t i j) τ0 * ξ j.val
  have e : (fun t => Xtil3 iv Kind.S t i j * ξ j.val) = (fun t => ξ j.val * Xtil3 iv Kind.S t i j) :=
    funext fun t => mul_comm _ _
  rw [e, iteratedDeriv_const_mul_field, mul_comm]

/-! ### Taylor's formula of order 2 -/

theorem taylor3N3 (f : ℝ → ℝ) (t : ℝ) (hf : ∀ τ, |τ| ≤ |t| → ∀ n : ℕ, ContDiffAt ℝ n f τ) :
    ∃ y, |y| ≤ |t| ∧ f t = f 0 + t * iteratedDeriv 1 f 0 + t ^ 2 / 2 * iteratedDeriv 2 f 0 +
      iteratedDeriv 3 f y * t ^ 3 / 6 := by
  by_cases ht : t = 0
  · refine ⟨0, by rw [ht], ?_⟩
    rw [ht]
    ring
  · have hne : (0 : ℝ) ≠ t := fun h => ht h.symm
    have hsub : ∀ τ ∈ Set.uIcc 0 t, |τ| ≤ |t| := fun τ hτ => by
      rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]
        exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]
        linarith
    have hcd : ContDiffOn ℝ ((2 : ℕ) + 1) f (Set.uIcc 0 t) := fun τ hτ => by
      have h := hf τ (hsub τ hτ) (2 + 1)
      rw [Nat.cast_add_one] at h
      exact h.contDiffWithinAt
    obtain ⟨y, hy, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
    refine ⟨y, hsub y (Set.uIoo_subset_uIcc_self hy), ?_⟩
    rw [taylor_within_apply] at hT
    have hu := uniqueDiffOn_uIcc hne
    have h0 : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
    have hd : ∀ k : ℕ, iteratedDerivWithin k f (Set.uIcc 0 t) 0 = iteratedDeriv k f 0 := fun k =>
      iteratedDerivWithin_eq_iteratedDeriv hu (hf 0 (by simp) k) h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul, sub_zero, hd,
      iteratedDeriv_zero] at hT
    norm_num [Nat.factorial] at hT
    rw [iteratedDeriv_one]
    linarith

/-! ### the Collatz-Wielandt bound from row bounds on boxes -/

theorem collatz_boundN3 {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (hN : ∀ i j, N i j = N j i) (u : Fin m → ℝ)
    (hu : ∀ i, 0 < u i) (γ : ℝ)
    (hrow : ∀ (i : Fin m) (ξ : Fin m → ℝ), (∀ j, |ξ j| ≤ u j) → |∑ j, N i j * ξ j| ≤ γ * u i)
    (x : EuclideanSpace ℝ (Fin m)) : |⟪x, Matrix.toEuclideanLin N x⟫_ℝ| ≤ γ * ‖x‖ ^ 2 := by
  refine abs_inner_toEuclideanLin_le_collatz N hN u hu γ (fun i => ?_) x
  have hb := hrow i (fun j => if 0 ≤ N i j then u j else -u j) (fun j => by
    by_cases h : 0 ≤ N i j
    · rw [if_pos h, abs_of_pos (hu j)]
    · rw [if_neg h, abs_neg, abs_of_pos (hu j)])
  have e : ∑ j, N i j * (if 0 ≤ N i j then u j else -u j) = ∑ j, |N i j| * u j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ N i j
    · rw [if_pos h, abs_of_nonneg h]
    · rw [if_neg h, abs_of_neg (lt_of_not_ge h)]
      ring
  rw [e] at hb
  exact le_trans (le_abs_self _) hb

end G2S4a.Cert
