/-
G2S4a.Flip3 §1): the fields flip3 and a3h of Structural (G2Num.L7Stmts). flipL is
composition with the measure-preserving involution flipC (rows 0 and 2 exchanged), so a linear isometric involution and
self-adjoint. The kernels of Khalf, Kop, RKhalf 1 and the weight of Vop are invariant under flipC (kop_comm_comp,
mop_comm_comp), and flipC commutes with every rotation, so flipL maps Hinv into itself (comm_PH); hence flipL commutes
with Top and S0op. dPhi_simple: an eigenvector of a GoodOp S for λ_k with λ_j > λ_k (j < k) and λ_(k+1) < λ_k is a
multiple of φ_k (the deflation). flip3: flipL φ3 is a λ3-eigenvector of norm 1. a3h: L1 h i and LE h i are flip-even and
uT is linear in its vector arguments, so uTil h i is flip-even.
-/
import G2S4a.Final
import G2S4a.MinMax

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-! ### Composition operators -/

section Comp

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem compL_comm (φ ψ : X → X) (hφ : MeasurePreserving φ μ μ) (hψ : MeasurePreserving ψ μ μ)
    (h : ∀ x, φ (ψ x) = ψ (φ x)) (f : Lp ℝ 2 μ) :
    compL μ φ hφ (compL μ ψ hψ f) = compL μ ψ hψ (compL μ φ hφ f) := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (compL μ ψ hψ f : X → ℝ) (φ x)) =ᵐ[μ] fun x => f (ψ (φ x)) :=
    hφ.quasiMeasurePreserving.ae_eq_comp (compL_ae μ ψ hψ f)
  have h2 : (fun x => (compL μ φ hφ f : X → ℝ) (ψ x)) =ᵐ[μ] fun x => f (φ (ψ x)) :=
    hψ.quasiMeasurePreserving.ae_eq_comp (compL_ae μ φ hφ f)
  filter_upwards [compL_ae μ φ hφ (compL μ ψ hψ f), h1, compL_ae μ ψ hψ (compL μ φ hφ f), h2] with x a1 a2 a3 a4
  rw [a1, Function.comp_apply, a2, a3, Function.comp_apply, a4, h]

theorem compL_invol (φ : X → X) (hφ : MeasurePreserving φ μ μ) (h : ∀ x, φ (φ x) = x) (f : Lp ℝ 2 μ) :
    compL μ φ hφ (compL μ φ hφ f) = f := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (compL μ φ hφ f : X → ℝ) (φ x)) =ᵐ[μ] fun x => f (φ (φ x)) :=
    hφ.quasiMeasurePreserving.ae_eq_comp (compL_ae μ φ hφ f)
  filter_upwards [compL_ae μ φ hφ (compL μ φ hφ f), h1] with x a1 a2
  rw [a1, Function.comp_apply, a2, h]

end Comp

/-! ### The top-bottom reflection -/

variable {N : ℕ}

theorem flipC_zero (x : Col N) : flipC N x 0 = x 2 := by
  have h := flipC_apply x 2
  rwa [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide] at h

theorem flipC_one (x : Col N) : flipC N x 1 = x 1 := by
  have h := flipC_apply x 1
  rwa [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide] at h

theorem flipC_two (x : Col N) : flipC N x 2 = x 0 := by
  have h := flipC_apply x 0
  rwa [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide] at h

theorem flipC_flipC (x : Col N) : flipC N (flipC N x) = x := by
  funext τ
  fin_cases τ
  · show flipC N (flipC N x) 0 = x 0
    rw [flipC_zero, flipC_two]
  · show flipC N (flipC N x) 1 = x 1
    rw [flipC_one, flipC_one]
  · show flipC N (flipC N x) 2 = x 2
    rw [flipC_two, flipC_zero]

theorem flipC_rotC (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : flipC N (rotC A x) = rotC A (flipC N x) := by
  funext τ
  fin_cases τ
  · show flipC N (rotC A x) 0 = rotS A (flipC N x 0)
    rw [flipC_zero, flipC_zero]
    rfl
  · show flipC N (rotC A x) 1 = rotS A (flipC N x 1)
    rw [flipC_one, flipC_one]
    rfl
  · show flipC N (rotC A x) 2 = rotS A (flipC N x 2)
    rw [flipC_two, flipC_two]
    rfl

/-- ★ flipL is an involution -/
theorem flipL_flipL (N : ℕ) (f : Lp ℝ 2 (mu3 N)) : flipL N (flipL N f) = f :=
  compL_invol (mu3 N) (flipC N) mp_flipC flipC_flipC f

/-- ★ flipL preserves the inner product -/
theorem inner_flipL_flipL (N : ℕ) (f g : Lp ℝ 2 (mu3 N)) : ⟪flipL N f, flipL N g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (flipC N) mp_flipC).inner_map_map f g

theorem norm_flipL (N : ℕ) (f : Lp ℝ 2 (mu3 N)) : ‖flipL N f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (flipC N) mp_flipC).norm_map f

theorem flipL_isSelfAdjoint (N : ℕ) : IsSelfAdjoint (flipL N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [← inner_flipL_flipL N (flipL N x) y, flipL_flipL]

/-! ### Invariance of the kernels and weights -/

theorem kerC_flip_empty (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Col N) :
    kerC N J ∅ (flipC N x, flipC N y) = kerC N J ∅ (x, y) := by
  rw [kerC_apply hN hJ, kerC_apply hN hJ]
  simp only [kerFn, Fin.prod_univ_three, flipC_zero, flipC_one, flipC_two, rowK, Finset.notMem_empty, if_false]
  ring

theorem kerC_flip_one (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x y : Col N) :
    kerC N J {1} (flipC N x, flipC N y) = kerC N J {1} (x, y) := by
  rw [kerC_apply hN hJ, kerC_apply hN hJ]
  simp only [kerFn, Fin.prod_univ_three, flipC_zero, flipC_one, flipC_two, rowK, Finset.mem_singleton]
  simp
  ring

theorem κJ_flip (J : ℝ) (x y : Col N) : κJ N J (flipC N x, flipC N y) = κJ N J (x, y) := by
  show (∏ τ : Fin 3, rowExp J τ (flipC N x, flipC N y)) = ∏ τ : Fin 3, rowExp J τ (x, y)
  simp only [Fin.prod_univ_three, rowExp, flipC_zero, flipC_one, flipC_two]
  ring

theorem vJ_flip (J : ℝ) (x : Col N) : vJ N J (flipC N x) = vJ N J x := by
  show Real.exp (J * (Xf (flipC N x) + Yf (flipC N x))) = Real.exp (J * (Xf x + Yf x))
  simp only [Xf, Yf, flipC_zero, flipC_one, flipC_two]
  rw [dot_comm (x 2) (x 1), dot_comm (x 1) (x 0)]
  ring_nf

/-! ### flipL commutes with the operators -/

theorem flipL_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (Khalf N J f) = Khalf N J (flipL N f) :=
  kop_comm_comp (mu3 N) (flipC N) mp_flipC (kerC N J ∅) (kerC_flip_empty hN hJ) f

theorem flipL_RKhalf1 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (RKhalf N J 1 f) = RKhalf N J 1 (flipL N f) :=
  kop_comm_comp (mu3 N) (flipC N) mp_flipC (kerC N J {1}) (kerC_flip_one hN hJ) f

theorem flipL_Kop (J : ℝ) (f : Lp ℝ 2 (mu3 N)) : flipL N (Kop N J f) = Kop N J (flipL N f) :=
  kop_comm_comp (mu3 N) (flipC N) mp_flipC (κJ N J) (κJ_flip J) f

theorem flipL_Vop (J : ℝ) (f : Lp ℝ 2 (mu3 N)) : flipL N (Vop N J f) = Vop N J (flipL N f) :=
  mop_comm_comp (mu3 N) (flipC N) mp_flipC (vJ N J) (vJ_flip J) f

theorem flipL_rotL (A : Amb N ≃ₗᵢ[ℝ] Amb N) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (rotL N A f) = rotL N A (flipL N f) :=
  compL_comm (mu3 N) (flipC N) (rotC A) mp_flipC (mp_rotC A) (flipC_rotC A) f

theorem flipL_mem_Hinv (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : flipL N f ∈ Hinv N := by
  rw [mem_Hinv] at hf ⊢
  intro A
  rw [← flipL_rotL, hf A]

theorem flipL_PH (f : Lp ℝ 2 (mu3 N)) : flipL N (PH N f) = PH N (flipL N f) :=
  (comm_PH (flipL N) (flipL_isSelfAdjoint N) (fun g hg => flipL_mem_Hinv g hg) f).symm

theorem flipL_Top (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (Top N J f) = Top N J (flipL N f) := by
  simp only [Top, ContinuousLinearMap.comp_apply]
  rw [flipL_Khalf hN hJ, flipL_Vop, flipL_Khalf hN hJ]

/-- ★ flipL commutes with S0op -/
theorem flipL_S0op (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (S0op N J f) = S0op N J (flipL N f) := by
  simp only [S0op, ContinuousLinearMap.comp_apply]
  rw [flipL_Top hN hJ, flipL_PH]

theorem flipL_Top_pow (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (f : Lp ℝ 2 (mu3 N)) :
    flipL N ((Top N J ^ m) f) = (Top N J ^ m) (flipL N f) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, flipL_Top hN hJ, ih, ← ContinuousLinearMap.mul_apply]

/-! ### Flip-even vectors -/

theorem flipL_one (N : ℕ) : flipL N (one N) = one N := by
  have hone : one N = toL2 (mu3 N) 1 := rfl
  rw [hone]
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (toL2 (mu3 N) (1 : C(Col N, ℝ)) : Col N → ℝ) (flipC N x)) =ᵐ[mu3 N]
      fun x => (1 : C(Col N, ℝ)) (flipC N x) :=
    mp_flipC.quasiMeasurePreserving.ae_eq_comp (toL2_ae (mu3 N) 1)
  filter_upwards [compL_ae (mu3 N) (flipC N) mp_flipC (toL2 (mu3 N) 1), h1, toL2_ae (mu3 N) (1 : C(Col N, ℝ))]
    with x a1 a2 a3
  show (flipL N (toL2 (mu3 N) 1) : Col N → ℝ) x = (toL2 (mu3 N) 1 : Col N → ℝ) x
  rw [show flipL N (toL2 (mu3 N) 1) = compL (mu3 N) (flipC N) mp_flipC (toL2 (mu3 N) 1) from rfl, a1,
    Function.comp_apply, a2, a3]
  rfl

theorem flipL_bvec (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : flipL N (bvec N J) = bvec N J := by
  unfold bvec
  rw [flipL_Khalf hN hJ, flipL_Vop, flipL_one]

theorem flipL_chainVec (J : ℝ) (i : ℕ) : flipL N (chainVec N J i) = chainVec N J i := by
  induction i with
  | zero =>
    have e : chainVec N J 0 = Vop N J (one N) := by
      simp only [chainVec, pow_zero, ContinuousLinearMap.one_apply]
    rw [e, flipL_Vop, flipL_one]
  | succ i ih =>
    have e : chainVec N J (i + 1) = Vop N J (Kop N J (chainVec N J i)) := by
      simp only [chainVec, pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
    rw [e, flipL_Vop, flipL_Kop, ih]

/-- ★ the vectors ũ of the middle type are flip-even -/
theorem flipL_uTil_h (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    flipL N (uTil N J EType.h i) = uTil N J EType.h i := by
  have hL1 : flipL N (L1 N J EType.h i) = L1 N J EType.h i := by
    unfold L1
    rw [flipL_Top_pow hN hJ, flipL_bvec hN hJ]
  have hLE : flipL N (LE N J EType.h i) = LE N J EType.h i := by
    show flipL N (RKhalf N J 1 (chainVec N J i)) = RKhalf N J 1 (chainVec N J i)
    rw [flipL_RKhalf1 hN hJ, flipL_chainVec]
  unfold uTil uT
  rw [map_smul, map_sub, map_smul, hL1, hLE]

/-! ### Simple eigenvalues of the deflation -/

section Simple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem S_dPhi (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) : S (dPhi S k) = dLam S k • dPhi S k := by
  have h := deflOp_dPhi S hS k
  rw [deflOp_eq_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply] at h
  have hz : ∑ j ∈ Finset.range k, (dLam S j • rank1 (dPhi S j)) (dPhi S k) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ContinuousLinearMap.smul_apply, rank1_apply, real_inner_comm,
      (deflOp_kills S hS k).2 j (Finset.mem_range.mp hj), zero_smul, smul_zero]
  rw [hz, sub_zero] at h
  exact h

/-- ★ an eigenvector for a simple deflation eigenvalue is a multiple of φ_k -/
theorem dPhi_simple (S : E →L[ℝ] E) (hS : GoodOp S) (k : ℕ) (hlt : ∀ j < k, dLam S k < dLam S j)
    (hgap : dLam S (k + 1) < dLam S k) (ψ : E) (hψ : S ψ = dLam S k • ψ) : ψ = ⟪dPhi S k, ψ⟫_ℝ • dPhi S k := by
  have hsa : ∀ u v : E, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v => hS.2.1.isSymmetric u v
  have horth : ∀ j < k, ⟪dPhi S j, ψ⟫_ℝ = 0 := by
    intro j hj
    have e1 : ⟪S (dPhi S j), ψ⟫_ℝ = ⟪dPhi S j, S ψ⟫_ℝ := hsa _ _
    rw [S_dPhi S hS j, hψ, real_inner_smul_left, real_inner_smul_right] at e1
    have hne : dLam S j - dLam S k ≠ 0 := sub_ne_zero.mpr (hlt j hj).ne'
    have h0 : (dLam S j - dLam S k) * ⟪dPhi S j, ψ⟫_ℝ = 0 := by linear_combination e1
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hd : deflOp S k ψ = dLam S k • ψ := by
    rw [deflOp_eq_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, hψ,
      Finset.sum_eq_zero fun j hj => by
        rw [ContinuousLinearMap.smul_apply, rank1_apply, horth j (Finset.mem_range.mp hj), zero_smul, smul_zero],
      sub_zero]
  have hpos : 0 < dLam S k := lt_of_le_of_lt (dLam_nonneg S hS (k + 1)) hgap
  have hu : ‖dPhi S k‖ = 1 := dPhi_unit_of_pos S hS k hpos
  have hφφ : ⟪dPhi S k, dPhi S k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  set c := ⟪dPhi S k, ψ⟫_ℝ with hc
  set r := ψ - c • dPhi S k with hr
  have hrφ : ⟪dPhi S k, r⟫_ℝ = 0 := by
    rw [hr, inner_sub_right, real_inner_smul_right, hφφ, mul_one, hc, sub_self]
  have hdr : deflOp S (k + 1) r = dLam S k • r := by
    rw [deflOp_succ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, rank1_apply, hrφ, zero_smul,
      smul_zero, sub_zero, hr, map_sub, map_smul, hd, deflOp_dPhi S hS k]
    module
  have hnorm : ‖deflOp S (k + 1) r‖ ≤ dLam S (k + 1) * ‖r‖ := by
    rw [dLam_eq_norm S hS (k + 1)]
    exact (deflOp S (k + 1)).le_opNorm r
  rw [hdr, norm_smul, Real.norm_of_nonneg hpos.le] at hnorm
  have hr0 : ‖r‖ = 0 := by
    by_contra hne
    have hrpos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  have h0 : r = 0 := norm_eq_zero.mp hr0
  rw [hr, sub_eq_zero] at h0
  exact h0

end Simple

/-! ### The two fields -/

/-- ★ Structural.flip3 -/
theorem structural_flip3 {N : ℕ} {J : ℝ} (hN : 2 ≤ N) (hJ : 0 < J) :
    lam N J 4 < lam N J 3 → lam N J 3 < lam N J 2 →
      flipL N (phi N J 3) = phi N J 3 ∨ flipL N (phi N J 3) = -phi N J 3 := by
  intro h43 h32
  have hS := S0op_good hN hJ
  have e2 : lam N J 2 = dLam (S0op N J) 1 := rfl
  have e3 : lam N J 3 = dLam (S0op N J) 2 := rfl
  have e4 : lam N J 4 = dLam (S0op N J) 3 := rfl
  have ep : phi N J 3 = dPhi (S0op N J) 2 := rfl
  rw [e3, e4] at h43
  rw [e2, e3] at h32
  rw [ep]
  have hlt : ∀ j < 2, dLam (S0op N J) 2 < dLam (S0op N J) j := by
    intro j hj
    interval_cases j
    · exact lt_of_lt_of_le h32 (dLam_succ_le _ hS 0)
    · exact h32
  have hψ : S0op N J (flipL N (dPhi (S0op N J) 2)) = dLam (S0op N J) 2 • flipL N (dPhi (S0op N J) 2) := by
    rw [← flipL_S0op hN hJ, S_dPhi _ hS 2, map_smul]
  have hsimp := dPhi_simple _ hS 2 hlt h43 _ hψ
  have hpos : 0 < dLam (S0op N J) 2 := lt_of_le_of_lt (dLam_nonneg _ hS 3) h43
  have hu : ‖dPhi (S0op N J) 2‖ = 1 := dPhi_unit_of_pos _ hS 2 hpos
  have habs : |⟪dPhi (S0op N J) 2, flipL N (dPhi (S0op N J) 2)⟫_ℝ| = 1 := by
    have h := congrArg norm hsimp
    rw [norm_smul, hu, mul_one, norm_flipL, hu, Real.norm_eq_abs] at h
    exact h.symm
  rcases (abs_eq zero_le_one).mp habs with h | h
  · left
    rw [hsimp, h, one_smul]
  · right
    rw [hsimp, h, neg_one_smul]

/-- ★ Structural.a3h -/
theorem structural_a3h {N : ℕ} {J : ℝ} (hN : 2 ≤ N) (hJ : 0 < J) :
    flipL N (phi N J 3) = -phi N J 3 → ∀ i, ahat N J EType.h i 3 = 0 := by
  intro hodd i
  unfold ahat
  have h1 : ⟪phi N J 3, uTil N J EType.h i⟫_ℝ = ⟪flipL N (phi N J 3), flipL N (uTil N J EType.h i)⟫_ℝ :=
    (inner_flipL_flipL N _ _).symm
  rw [hodd, flipL_uTil_h hN hJ, inner_neg_left] at h1
  linarith

end G2S4a
