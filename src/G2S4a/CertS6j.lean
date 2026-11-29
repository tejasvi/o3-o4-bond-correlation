/-
G2S4a.CertS6j (kernel-only; S6 of the cert chain, part 10): the two Davis-Kahan bounds of the true block.
- blockQ_gen (generic): for eigenvectors φ_a of S with eigenvalues in [dlo, dhi] and ‖Q S Q‖ ≤ τ < dlo,
  ‖Q Φ‖ ≤ ‖(Q S P) Φ‖/(dlo - τ) (dk_op with A = Q S Q, Λ = diag d; Φ c = Σ c_a φ_a);
- blockP: in the coordinates of M4 with the eigenbasis projection onto the components outside {1, 2, 3},
  ‖projI ∘ coordS ∘ P Φ‖ ≤ ‖P S Q‖ ‖Q Φ‖/δ' when the outside eigenvalues are δ' away from [λ_3, λ_1] (dk_op with A = M4).
-/
import G2S4a.CertS6i

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- the shift bound of dk_op from a quadratic form bound -/
theorem shift_of_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (τ c0 : ℝ)
    (hA : ‖A‖ ≤ τ) (u : E) : (c0 - τ) * ‖u‖ ≤ ‖A u - c0 • u‖ := by
  rcases (norm_nonneg u).lt_or_eq with hu | hu
  · have h1 : ⟪u, A u⟫_ℝ ≤ τ * ‖u‖ ^ 2 := by
      have := real_inner_le_norm u (A u)
      have h2 : ‖A u‖ ≤ τ * ‖u‖ := le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      nlinarith [norm_nonneg u]
    have h3 : ⟪u, c0 • u - A u⟫_ℝ ≤ ‖u‖ * ‖A u - c0 • u‖ := by
      rw [← norm_neg (A u - c0 • u), neg_sub]
      exact real_inner_le_norm _ _
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    have h4 : (c0 - τ) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖A u - c0 • u‖ := by nlinarith
    rw [sq, ← mul_assoc] at h4
    exact le_of_mul_le_mul_right (by linarith [mul_comm ‖u‖ ‖A u - c0 • u‖]) hu
  · rw [← hu, mul_zero]
    exact norm_nonneg _

/-- ★ the Q-part of a block of eigenvectors (generic) -/
theorem blockQ_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
    (P S : E →L[ℝ] E) (hPP : P ∘L P = P) (φ : Fin m → E) (d : Fin m → ℝ) (hφ : ∀ a, S (φ a) = d a • φ a)
    (dlo dhi τ : ℝ) (hdd : dlo ≤ dhi) (hd : ∀ a, dlo ≤ d a ∧ d a ≤ dhi)
    (hτ : ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ ≤ τ) (hlt : τ < dlo) :
    ‖((1 : E →L[ℝ] E) - P) ∘L blockL φ‖ ≤ ‖(((1 : E →L[ℝ] E) - P) ∘L S ∘L P) ∘L blockL φ‖ / (dlo - τ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 : E →L[ℝ] E) - P := ⟨_, rfl⟩
  rw [← hQ] at hτ ⊢
  have hQQ : ∀ y, Q (Q y) = Q y := by
    intro y
    rw [hQ]
    exact compl_apply_idem P hPP y
  have hPQ : ∀ y, y = P y + Q y := by
    intro y
    rw [hQ]
    exact proj_add_compl P y
  have hr : 0 ≤ (dhi - dlo) / 2 := by linarith
  have hδ : 0 < dlo - τ := by linarith
  have hA : ∀ x, ((dhi - dlo) / 2 + (dlo - τ)) * ‖(Q ∘L blockL φ) x‖ ≤
      ‖(Q ∘L S ∘L Q) ((Q ∘L blockL φ) x) - ((dhi + dlo) / 2) • (Q ∘L blockL φ) x‖ := by
    intro x
    have h := shift_of_quad (Q ∘L S ∘L Q) τ ((dhi + dlo) / 2) hτ ((Q ∘L blockL φ) x)
    have e : (dhi + dlo) / 2 - τ = (dhi - dlo) / 2 + (dlo - τ) := by ring
    rw [e] at h
    exact h
  have hL : ∀ x, ‖diagL d x - ((dhi + dlo) / 2) • x‖ ≤ (dhi - dlo) / 2 * ‖x‖ :=
    diagL_bound d _ _ hr (fun a => abs_le.mpr ⟨by linarith [(hd a).1, (hd a).2], by linarith [(hd a).1, (hd a).2]⟩)
  have key := dk_op (Q ∘L blockL φ) (Q ∘L S ∘L Q) (diagL d) _ _ _ hδ hr hA hL
  have hid : (Q ∘L S ∘L Q) ∘L (Q ∘L blockL φ) - (Q ∘L blockL φ) ∘L diagL d = -((Q ∘L S ∘L P) ∘L blockL φ) := by
    ext1 x
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← blockL_eig S φ d hφ x, hQQ]
    conv_lhs => arg 2; rw [hPQ (blockL φ x), map_add, map_add]
    abel
  rw [hid, norm_neg] at key
  exact key

/-! ### the true eigenvectors of the block -/

/-- the true eigenvectors φ_2, φ_3, φ_4 (dPhi S0 1, 2, 3) -/
def phiB (iv : IvData) (t : ℝ) : Fin 3 → Lp ℝ 2 (mu3 4) :=
  fun a => dPhi (S0op 4 (G2Num.Link5c.J0F iv + t)) (a.val + 1)

/-- the true eigenvalues λ_2, λ_3, λ_4 -/
def lamB (iv : IvData) (t : ℝ) : Fin 3 → ℝ :=
  fun a => dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) (a.val + 1)

theorem phiB_facts {iv : IvData} (hC : HypC iv) {t : ℝ} (ht : InI iv t)
    (hpos : 0 < dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 3) :
    Orthonormal ℝ (phiB iv t) ∧ (∀ a, S0op 4 (G2Num.Link5c.J0F iv + t) (phiB iv t a) = lamB iv t a • phiB iv t a) ∧
      (∀ a, phiB iv t a ∈ Hinv 4) ∧
      (∀ a, dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 3 ≤ lamB iv t a ∧
        lamB iv t a ≤ dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 1) := by
  have hJ := pos_of_InI hC ht
  have hG := S0op_good (N := 4) (by norm_num) hJ
  have hanti := dLam_antitone _ hG
  have hpa : ∀ a : Fin 3, 0 < lamB iv t a := fun a => lt_of_lt_of_le hpos (hanti (by omega))
  refine ⟨?_, fun a => apply_dPhi _ hG _, fun a => ?_, fun a => ⟨hanti (by omega), hanti (by omega)⟩⟩
  · refine orthonormal_iff_ite.mpr fun a b => ?_
    by_cases hab : a = b
    · subst hab
      have hu : ‖phiB iv t a‖ = 1 := dPhi_unit_of_pos _ hG _ (hpa a)
      rw [if_pos rfl, real_inner_self_eq_norm_sq, hu]
      norm_num
    · rw [if_neg hab]
      exact inner_dPhi_ne _ hG (fun h => hab (Fin.ext (by omega)))
  · have e : phiB iv t a = (lamB iv t a)⁻¹ • S0op 4 (G2Num.Link5c.J0F iv + t) (phiB iv t a) := by
      rw [show S0op 4 (G2Num.Link5c.J0F iv + t) (phiB iv t a) = lamB iv t a • phiB iv t a from apply_dPhi _ hG _,
        smul_smul, inv_mul_cancel₀ (hpa a).ne', one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Top_mem (by norm_num) hJ _ (PH_mem _))

/-- the block map of the true eigenvectors lands in H -/
theorem blockL_phiB_mem {iv : IvData} (hC : HypC iv) {t : ℝ} (ht : InI iv t)
    (hpos : 0 < dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 3) (c : EuclideanSpace ℝ (Fin 3)) :
    blockL (phiB iv t) c ∈ Hinv 4 := by
  rw [blockL_apply]
  unfold embE
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((phiB_facts hC ht hpos).2.2.1 a)

end G2S4a.Cert

#check @G2S4a.Cert.blockQ_gen
#check @G2S4a.Cert.phiB_facts
