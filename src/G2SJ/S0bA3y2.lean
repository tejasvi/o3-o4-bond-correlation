/- generated from G2SJ.S0bAH 9c165065 -/
/- generated (mode x2h) from S0bA.lean de7f9731 -/
/-
G2SJ.S0bA (kernel-only, the small-J core c, N = 3): the own parts of S0b (G2SJ.Spec4d's stmt_S0_applyK).
- Xtil_symm: every family X~(t) is symmetric. The states of buildStruct3V L L are those of buildStruct L 0 (the same first
  loop), so enumeration stmt_stRep_isEnum puts them in admBox L; hRecoupling4 (ii) at J = 1 makes replayM3 the
  matrix of K^{1/2} M K^{1/2}, which is self-adjoint; dividing out the positive symmetric prefactor √(W W W)(s') √(W W W)(s)
  at J = 1 makes the label sum symmetric, hence replayM3 at every J.
- taylor_form: the quadratic form t ↦ x · X~(t) x has the third-order Taylor form on the interval. The entries are C³ at every
  J0 + t > 0 (as L5S0h rowF_contDiffAt: kConc 3 l = kSer 3 l 0 is smooth, W > 0 under the square roots), Taylor's
  theorem with the Lagrange remainder in iteratedDeriv form, and finite sums differentiated termwise (iteratedDeriv_fun_add).
-/
import G2SJ.S0bSt3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S0b

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the interval -/

/-- the N = 3 weight of replayM3: W_l = k_l (G2S4a.Recoupling, replayM3's square-root factors) -/
def W3 (J : ℝ) (l : ℕ) : ℝ := kConc 3 l J

theorem setup_facts3 (iv : IvData) (h : setupOk iv = true) :
    iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ (s0Of iv).hq < (s0Of iv).J0 := by
  unfold setupOk setupOkR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, ⟨⟨⟨⟨⟨_, _⟩, _⟩, he⟩, hh⟩, _⟩⟩, ⟨⟨⟨_, _⟩, _⟩, hpos⟩⟩ := h
  exact ⟨he, hh, by omega⟩

theorem J0_cast3 (iv : IvData) (h : iv.j0Exp ≤ Q) : ((s0Of iv).J0 : ℝ) = J0S3 iv * 2 ^ Q := by
  show (((iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int) : Int) : ℝ) = J0S3 iv * 2 ^ Q
  unfold G2Num.LinkS3c.J0S3
  push_cast
  rw [pow_sub₀ (2 : ℝ) two_ne_zero h]
  ring

theorem InI_pos3 (iv : IvData) (hH : HypSJ iv) {s : ℝ} (hs : InI iv s) : 0 < J0S3 iv + s := by
  obtain ⟨he, _, hlt⟩ := setup_facts3 iv hH.2.2.1
  have h2 : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := J0_cast3 iv he
  have hlt' : ((s0Of iv).hq : ℝ) < ((s0Of iv).J0 : ℝ) := by exact_mod_cast hlt
  have hs' : |s| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ) := hs
  have hs1 : -(|s| * 2 ^ Q) ≤ s * 2 ^ Q := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le s) h2.le
    linarith
  have hprod : 0 < (J0S3 iv + s) * 2 ^ Q := by rw [add_mul, ← hJ]; linarith
  exact (mul_pos_iff_of_pos_right h2).1 hprod

theorem InI_of_uIcc (iv : IvData) {t s : ℝ} (ht : InI iv t) (hs : s ∈ Set.uIcc 0 t) : InI iv s := by
  have habs : |s| ≤ |t| := by
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t], by linarith [le_abs_self t, abs_nonneg t]⟩
    · exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t], by linarith [le_abs_self t, abs_nonneg t]⟩
  have h2 : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have ht' : |t| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ) := ht
  show |s| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ)
  exact le_trans (mul_le_mul_of_nonneg_right habs h2.le) ht'

/-! ### smoothness of the entries -/

theorem iteratedDeriv_kSer4 (l j m : ℕ) : iteratedDeriv m (kSer 3 l j) = kSer 3 l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_kSer (by norm_num)]; rfl

theorem contDiff_kSer4 (l j n : ℕ) : ContDiff ℝ n (kSer 3 l j) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_kSer4]
  exact differentiable_kSer (by norm_num) l (j + m)

theorem contDiff_kConc4 (l n : ℕ) : ContDiff ℝ n (kConc 3 l) := by
  rw [kConc_eq_kSer]; exact contDiff_kSer4 l 0 n

theorem contDiff_dkConc4 (l n : ℕ) : ContDiff ℝ n (deriv (kConc 3 l)) := by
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

theorem W4_pos {J : ℝ} (hJ : 0 < J) (l : ℕ) : 0 < W3 J l := by
  unfold W3
  have := kConc_pos (by norm_num : 2 ≤ 3) l hJ
  positivity

theorem entry_contDiffAt (iv : IvData) (kd : Kind) (i j : Fin (nSt iv)) {y : ℝ} (hy : 0 < J0S3 iv + y) :
    ContDiffAt ℝ 3 (fun s => Xtil iv kd s i j) y := by
  have hW : ∀ l, ContDiff ℝ 3 (fun t => W3 (J0S3 iv + t) l) := fun l => by
    unfold W3; exact contDiff_shift (contDiff_kConc4 l 3) (J0S3 iv)
  have hsq : ∀ s : Fin 3 → ℕ, ContDiffAt ℝ 3
      (fun t => Real.sqrt (W3 (J0S3 iv + t) (s 0) * W3 (J0S3 iv + t) (s 1) * W3 (J0S3 iv + t) (s 2))) y := by
    intro s
    refine ContDiffAt.sqrt (((hW _).mul (hW _)).mul (hW _)).contDiffAt (ne_of_gt ?_)
    have := W4_pos hy (s 0); have := W4_pos hy (s 1); have := W4_pos hy (s 2)
    positivity
  have hexp : ContDiff ℝ 3 (fun t => cP iv ^ 5 * Real.exp (-(kapR iv * t))) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  unfold Xtil
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold MOp3 replayM3
  refine ContDiffAt.mul hexp.contDiffAt ?_
  refine ContDiffAt.mul (ContDiffAt.mul (hsq _) (hsq _)) ?_
  refine ContDiff.contDiffAt (ContDiff.sum (fun g _ => ContDiff.sum (fun a _ => ContDiff.sum (fun b _ => ?_))))
  exact (contDiff_const.mul (contDiff_shift (contDiff_wA _ a 3) (J0S3 iv))).mul
    (contDiff_const.mul (contDiff_shift (contDiff_wB _ b 3) (J0S3 iv)))

/-! ### the quadratic form and its derivatives -/

theorem iteratedDeriv_fsum {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ → ℝ) (n : ℕ) {y : ℝ} :
    (∀ i ∈ S, ContDiffAt ℝ n (g i) y) →
      iteratedDeriv n (fun s => ∑ i ∈ S, g i s) y = ∑ i ∈ S, iteratedDeriv n (g i) y := by
  refine Finset.induction_on S (fun _ => by simp) ?_
  intro a S ha ih h
  have hS : ∀ i ∈ S, ContDiffAt ℝ n (g i) y := fun i hi => h i (Finset.mem_insert_of_mem hi)
  simp only [Finset.sum_insert ha]
  rw [iteratedDeriv_fun_add (h a (Finset.mem_insert_self a S)) (ContDiffAt.sum (fun i hi => hS i hi)), ih hS]

/-- the quadratic form as a double sum -/
theorem quad_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    dotR x (A.mulVec x) = ∑ i, ∑ j, x i * x j * A i j := by
  unfold dotR
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem quad_contDiffAt (iv : IvData) (x : Fin (nSt iv) → ℝ) {y : ℝ} (hy : 0 < J0S3 iv + y) :
    ContDiffAt ℝ 3 (fun s => dotR x ((Xtil iv .S s).mulVec x)) y := by
  simp only [quad_eq]
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
    contDiffAt_const.mul (entry_contDiffAt iv .S i j hy)))

theorem quad_iteratedDeriv (iv : IvData) (x : Fin (nSt iv) → ℝ) (n : ℕ) (hn : n ≤ 3) {y : ℝ} (hy : 0 < J0S3 iv + y) :
    iteratedDeriv n (fun s => dotR x ((Xtil iv .S s).mulVec x)) y = dotR x ((XD iv n y).mulVec x) := by
  have hc : ∀ i j : Fin (nSt iv), ContDiffAt ℝ n (fun s => Xtil iv .S s i j) y := fun i j =>
    (entry_contDiffAt iv .S i j hy).of_le (by exact_mod_cast hn)
  simp only [quad_eq]
  rw [iteratedDeriv_fsum Finset.univ (fun i s => ∑ j, x i * x j * Xtil iv .S s i j) n
    (fun i _ => ContDiffAt.sum (fun j _ => contDiffAt_const.mul (hc i j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [iteratedDeriv_fsum Finset.univ (fun j s => x i * x j * Xtil iv .S s i j) n
    (fun j _ => contDiffAt_const.mul (hc i j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [iteratedDeriv_const_mul_field]
  rfl

/-! ### Taylor's theorem of order 2 with the Lagrange remainder (as L5S0h taylor3) -/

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
      Nat.factorial, Nat.cast_one, Nat.cast_mul] at h
    norm_num at h
    simp only [iteratedDeriv_one]
    linarith

/-- **S0b, fourth part**: the third-order Taylor form of the quadratic form on the interval -/
theorem taylor_form (iv : IvData) (hH : HypSJ iv) : ∀ t, InI iv t → ∀ x : Fin (nSt iv) → ℝ, ∃ τ, InI iv τ ∧
    dotR x ((Xtil iv .S t).mulVec x) = dotR x ((XD iv 0 0).mulVec x) + t * dotR x ((XD iv 1 0).mulVec x) +
      t ^ 2 / 2 * dotR x ((XD iv 2 0).mulVec x) + t ^ 3 / 6 * dotR x ((XD iv 3 τ).mulVec x) := by
  intro t ht x
  have hU : IsOpen {s : ℝ | 0 < J0S3 iv + s} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hf : ContDiffOn ℝ 3 (fun s => dotR x ((Xtil iv .S s).mulVec x)) {s : ℝ | 0 < J0S3 iv + s} :=
    fun y hy => (quad_contDiffAt iv x hy).contDiffWithinAt
  have hsub : Set.uIcc 0 t ⊆ {s : ℝ | 0 < J0S3 iv + s} := fun s hs => InI_pos3 iv hH (InI_of_uIcc iv ht hs)
  obtain ⟨τ, hτ, hT⟩ := taylor3 hU hf hsub
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
  have hp0 : 0 < J0S3 iv + 0 := InI_pos3 iv hH (InI_of_uIcc iv ht h0)
  have hpτ : 0 < J0S3 iv + τ := InI_pos3 iv hH (InI_of_uIcc iv ht hτ)
  refine ⟨τ, InI_of_uIcc iv ht hτ, ?_⟩
  rw [quad_iteratedDeriv iv x 1 (by norm_num) hp0, quad_iteratedDeriv iv x 2 (by norm_num) hp0,
    quad_iteratedDeriv iv x 3 (by norm_num) hpτ] at hT
  have hX0 : dotR x ((Xtil iv .S 0).mulVec x) = dotR x ((XD iv 0 0).mulVec x) := by
    rw [← quad_iteratedDeriv iv x 0 (by norm_num) hp0, iteratedDeriv_zero]
  rw [hT, hX0]
  ring

/-! ### symmetry -/

theorem sa_inner' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x y : E) : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := hA.isSymmetric x y

theorem vertMat_symm {J : ℝ} (hJ : 0 < J) (A : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) :
    vertMat 3 J A cA cB s' s = vertMat 3 J A cA cB s s' := by
  have hK := Khalf_isSelfAdjoint (N := 3) (by norm_num) hJ
  have hM := mop_isSelfAdjoint (μ := mu3 3) (vertC 3 A cA cB)
  unfold vertMat
  simp only [ContinuousLinearMap.comp_apply]
  rw [← sa_inner' _ hK, ← sa_inner' _ hM, ← sa_inner' _ hK]
  exact real_inner_comm _ _

/-- the label sum of replayM3 (replayM3 without its two square-root factors) -/
def rsum (L Lv : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) : ℝ :=
  ∑ b2 ∈ Finset.range (2 * L + 1), ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1),
    ((-1 : ℝ) ^ (s 0 + s' 1) * g3 three0R (s' 0) p (s 0) * g3 three0R (s' 1) p b2 *
        sixjR (s' 0) (s' 1) (s' 2) b2 (s 0) p * cA p) *
      ((-1 : ℝ) ^ (s 0 + s 2 + s' 2) * g3 three0R b2 q (s 1) * g3 three0R (s' 2) q (s 2) *
        sixjR b2 (s' 2) (s 0) (s 2) (s 1) q * cB q)

/-- the square-root factor of replayM3 -/
def wroot (J : ℝ) (s : Fin 3 → ℕ) : ℝ := Real.sqrt (W3 J (s 0) * W3 J (s 1) * W3 J (s 2))

theorem replayM4_eq (J : ℝ) (L Lv : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) :
    replayM3 sixjR three0R J L Lv cA cB s' s = wroot J s' * wroot J s * rsum L Lv cA cB s' s := rfl

theorem wroot_pos {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) : 0 < wroot J s := by
  unfold wroot
  have := W4_pos hJ (s 0); have := W4_pos hJ (s 1); have := W4_pos hJ (s 2)
  exact Real.sqrt_pos.2 (by positivity)

theorem rsum_symm (L : ℕ) (hR : hRecoupling3 sixjR three0R L) (Lv : ℕ) (cA cB : ℕ → ℝ) {s' s : Fin 3 → ℕ}
    (hs' : s' ∈ admBox L) (hs : s ∈ admBox L) : rsum L Lv cA cB s' s = rsum L Lv cA cB s s' := by
  have hK := Khalf_isSelfAdjoint (N := 3) (by norm_num) (one_pos : (0 : ℝ) < 1)
  have hM := mop_isSelfAdjoint (μ := mu3 3) (vertC 3 Lv cA cB)
  have hsym : ∀ x y : Lp ℝ 2 (mu3 3), ⟪x, (Khalf 3 1 ∘L mop (mu3 3) (vertC 3 Lv cA cB) ∘L Khalf 3 1) y⟫_ℝ =
      ⟪y, (Khalf 3 1 ∘L mop (mu3 3) (vertC 3 Lv cA cB) ∘L Khalf 3 1) x⟫_ℝ := fun x y => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← sa_inner' _ hK, ← sa_inner' _ hM, ← sa_inner' _ hK]
    exact real_inner_comm _ _
  have h1 := hR.2.2.1 1 one_pos Lv cA cB s hs s' hs'
  have h2 := hR.2.2.1 1 one_pos Lv cA cB s' hs' s hs
  rw [hsym, h2, replayM4_eq, replayM4_eq] at h1
  have hp : 0 < wroot 1 s' * wroot 1 s := mul_pos (wroot_pos one_pos s') (wroot_pos one_pos s)
  have h1' : wroot 1 s' * wroot 1 s * rsum L Lv cA cB s s' = wroot 1 s' * wroot 1 s * rsum L Lv cA cB s' s := by
    linear_combination h1
  exact (mul_left_cancel₀ hp.ne' h1').symm

theorem nSt_eq (iv : IvData) : nSt iv = nAdm iv.L := (bsV_nS iv.L iv.L P).trans (bs_nS iv.L 0).symm

theorem stE_eq (iv : IvData) (i : Fin (nSt iv)) : stE iv i = stRep iv.L ⟨i.val, nSt_eq iv ▸ i.isLt⟩ := by
  unfold stE stRep
  rw [show (s0Of iv).SL = G2Num.StripS3v.buildStruct3V iv.L iv.L P from rfl, bsV_ts, bsV_hs, bsV_bs, bs_ts, bs_hs, bs_bs]

theorem stE_mem (hE : stmt_stRep_isEnum) (iv : IvData) (i : Fin (nSt iv)) : stE iv i ∈ admBox iv.L := by
  rw [stE_eq iv i]
  exact ((hE iv.L).2 _).2 ⟨_, rfl⟩

/-- **S0b, first part**: every family X~(t) is symmetric (for every t) -/
theorem Xtil_symm (hE : stmt_stRep_isEnum) (iv : IvData) (hH : HypSJ iv) (kd : Kind) (t : ℝ) (i j : Fin (nSt iv)) :
    Xtil iv kd t i j = Xtil iv kd t j i := by
  have hR := hH.2.1 iv.L
  unfold Xtil
  simp only [Matrix.smul_apply, smul_eq_mul, MOp3]
  rw [replayM4_eq, replayM4_eq, rsum_symm iv.L hR iv.L _ _ (stE_mem hE iv i) (stE_mem hE iv j)]
  ring

end G2Num.CertSJ3Y.S0b
