/-
G2S4a.Bridge1: the chain integral in operator form (Section 6.3).
- ∫ chainF w κ = ⟨1, ℓ_n⟩ with ℓ_{c+1} = M_{w_{c+1}} K_{κ_c} ℓ_c (symmetric bond kernels);
- gluing at a cut p: ⟨1, ℓ_{p+q+1}⟩ = ⟨ℓ'_q, K_{κ_p} ℓ_p⟩ with ℓ' the chain of the reversed data (read from the right end);
- the plain chain: ℓ_i = (VK)^i V 1 = `chainVec i`, K^{1/2} ℓ_i = T^i b.
-/
import G2S4a.ZonalOps
import G2S4a.Lemma63

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- the constant function 1 in L²(ω^{⊗3}) -/
def one (N : ℕ) : Lp ℝ 2 (mu3 N) := toL2 (mu3 N) 1

/-- ℓ_c as an element of L² -/
def lvecL (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (c : ℕ) : Lp ℝ 2 (mu3 N) :=
  toL2 (mu3 N) (lvec w κ c)

theorem toL2_mul (v g : C(Col N, ℝ)) : toL2 (mu3 N) (v * g) = mop (mu3 N) v (toL2 (mu3 N) g) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [toL2_ae (mu3 N) (v * g), mop_ae (mu3 N) v (toL2 (mu3 N) g), toL2_ae (mu3 N) g] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply]

theorem kswap_eq (κ : C(Col N × Col N, ℝ)) (hκ : ∀ x y, κ (x, y) = κ (y, x)) : kswap κ = κ := by
  ext ⟨x, y⟩
  rw [kswap_apply, hκ]

theorem lvecL_zero (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) :
    lvecL w κ 0 = mop (mu3 N) (w 0) (one N) := by
  unfold lvecL one
  rw [← toL2_mul, mul_one]
  rfl

theorem lvecL_succ (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (c : ℕ)
    (hκ : ∀ x y, κ c (x, y) = κ c (y, x)) :
    lvecL w κ (c + 1) = mop (mu3 N) (w (c + 1)) (kop (mu3 N) (κ c) (lvecL w κ c)) := by
  unfold lvecL
  show toL2 (mu3 N) (w (c + 1) * kint (mu3 N) (kswap (κ c)) (toL2 (mu3 N) (lvec w κ c))) = _
  rw [toL2_mul, kswap_eq _ hκ]
  rfl

theorem inner_one_toL2 (g : C(Col N, ℝ)) : ⟪one N, toL2 (mu3 N) g⟫_ℝ = ∫ x, g x ∂(mu3 N) := by
  unfold one
  rw [inner_toL2_left]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 N) g] with x hx
  rw [hx, ContinuousMap.one_apply, one_mul]

/-- **the chain integral in operator form** -/
theorem integral_chainF (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (n : ℕ) :
    ∫ σ, chainF w κ σ ∂(freeMeasure N (Fin 3 × Fin (n + 1))) = ⟪one N, lvecL w κ n⟫_ℝ := by
  have h := chain_integral w κ n 1
  simp only [ContinuousMap.one_apply, mul_one] at h
  rw [h, lvecL, inner_one_toL2]

theorem sa_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x y : E) : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := hA.isSymmetric x y

/-- the data read from the right end of a chain with n + 1 columns -/
def revW (w : ℕ → C(Col N, ℝ)) (n : ℕ) : ℕ → C(Col N, ℝ) := fun d => w (n - d)
def revK (κ : ℕ → C(Col N × Col N, ℝ)) (n : ℕ) : ℕ → C(Col N × Col N, ℝ) := fun d => κ (n - 1 - d)

/-- **gluing at the cut p** -/
theorem glue (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (hκ : ∀ c x y, κ c (x, y) = κ c (y, x)) :
    ∀ q p : ℕ, ⟪one N, lvecL w κ (p + q + 1)⟫_ℝ =
      ⟪lvecL (revW w (p + q + 1)) (revK κ (p + q + 1)) q, kop (mu3 N) (κ p) (lvecL w κ p)⟫_ℝ := by
  have hM : ∀ v : C(Col N, ℝ), IsSelfAdjoint (mop (mu3 N) v) := fun v => mop_isSelfAdjoint _ v
  have hK : ∀ c, IsSelfAdjoint (kop (mu3 N) (κ c)) := fun c => kop_isSelfAdjoint _ _ (hκ c)
  intro q
  induction q with
  | zero =>
    intro p
    rw [lvecL_succ w κ p (hκ p), lvecL_zero]
    simp only [revW, Nat.sub_zero, add_zero]
    exact (sa_inner _ (hM (w (p + 1))) _ _).symm
  | succ q ih =>
    intro p
    have h1 := ih (p + 1)
    rw [show p + 1 + q + 1 = p + (q + 1) + 1 by ring] at h1
    rw [h1, lvecL_succ w κ p (hκ p), lvecL_succ (revW w (p + (q + 1) + 1)) (revK κ (p + (q + 1) + 1)) q
      (by intro x y; exact hκ _ x y)]
    have e1 : revW w (p + (q + 1) + 1) (q + 1) = w (p + 1) := by simp only [revW]; congr 1; omega
    have e2 : revK κ (p + (q + 1) + 1) q = κ (p + 1) := by simp only [revK]; congr 1; omega
    rw [e1, e2, ← sa_inner _ (hK (p + 1)), ← sa_inner _ (hM (w (p + 1)))]

/-! ### The plain chain -/

/-- ℓ_i = (VK)^i V 1 -/
def chainVec (N : ℕ) (J : ℝ) (i : ℕ) : Lp ℝ 2 (mu3 N) := ((Vop N J ∘L Kop N J) ^ i) (Vop N J (one N))

/-- b = K^{1/2} V 1 -/
def bvec (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) := Khalf N J (Vop N J (one N))

theorem κJ_symm (J : ℝ) (x y : Col N) : κJ N J (x, y) = κJ N J (y, x) := by
  simp only [κJ, ContinuousMap.coe_mk, rowExp]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [dot_comm]

theorem lvecL_plain (J : ℝ) (i : ℕ) : lvecL (fun _ => vJ N J) (fun _ => κJ N J) i = chainVec N J i := by
  induction i with
  | zero =>
    rw [lvecL_zero]
    rfl
  | succ i ih =>
    rw [lvecL_succ _ _ i (κJ_symm J), ih, chainVec, chainVec, pow_succ', ContinuousLinearMap.mul_apply]
    rfl

theorem Top_pow_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) :
    ∀ (i : ℕ) (x : Lp ℝ 2 (mu3 N)), (Top N J ^ i) (Khalf N J x) = Khalf N J (((Vop N J ∘L Kop N J) ^ i) x) := by
  intro i
  induction i with
  | zero => intro x; rfl
  | succ i ih =>
    intro x
    rw [pow_succ', pow_succ']
    show Top N J ((Top N J ^ i) (Khalf N J x)) = Khalf N J ((Vop N J ∘L Kop N J) (((Vop N J ∘L Kop N J) ^ i) x))
    rw [ih, ← Khalf_comp_Khalf hN hJ]
    rfl

/-- **K^{1/2} ℓ_i = T^i b** -/
theorem Khalf_chainVec (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    Khalf N J (chainVec N J i) = (Top N J ^ i) (bvec N J) := by
  rw [chainVec, bvec, Top_pow_Khalf hN hJ]

end G2S4a
