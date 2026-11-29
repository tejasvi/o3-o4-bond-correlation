/-
G2Num.S3S8Trunc (S10 stage S8, part 2; core 5c, model 4): the truncation recursion (UNIF_NOTES 9.15, w17/unif
l.678-684). Abstractly: X_{i+1} = m_i S X_i and x_{i+1} = m_i P S x_i with ⟨φS, P S x⟩ = lamS ⟨φS, x⟩ give
‖X_i - x_i‖ ≤ E_i ⟨φS, x_i⟩ with E_0 = ‖X_0 - x_0‖/⟨φS, x_0⟩ and E_{i+1} = ρ E_i + b_i/lamS, for lamT ≤ ρ lamS, ‖S y‖ ≤ lamT ‖y‖ and
‖S x_i - P S x_i‖ ≤ b_i ⟨φS, x_i⟩. The core's trel = trelA + trelB bounds the closed form of E at II + 2.
-/
import G2NumX.S3S9EpsM
import G2NumX.S3S8TruncM
import G2Num.CertMirror5ccF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### the bound sequence -/







/-! ### the abstract truncation recursion -/


/-! ### the core's powers and sums -/





/-- **the core's trel bounds the closed form of E at II + 2** -/
theorem trel_geF (iv : IvData) (s : ItSt) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOfF iv) (hr : 0 ≤ (rhoOf iv : ℝ))
    (hQb : 0 ≤ ((tcC iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ)) (hbx : ∀ j < II + 2, 0 ≤ (bxOf iv s j : ℝ)) :
    truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv))
      (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 2) ≤ (trelOfF iv s : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hub : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
  set ρ' := (rhoOf iv : ℝ) / 2 ^ Q with hρ'
  have hρ0 : 0 ≤ ρ' := div_nonneg hr hQ0.le
  rw [truncE_closed]
  -- trelA
  set sumA : ℤ := (Array.range (II + 2)).foldl (fun a j => a + umul (rhoPowOf iv (II + 2 - 1 - j)) (bxOf iv s j)) 0 with hsA
  have hA : (sumA : ℝ) / (lloOf iv 0 : ℝ) ≤ (trelAOf iv s : ℝ) / 2 ^ Q := by
    have h := (SI.mem_div (SI.mem_pt sumA) (SI.mem_pt (lloOf iv 0)) (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hllo))).2
    unfold trelAOf
    rw [le_div_iff₀ hQ0]
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hsAge : ∑ j ∈ Finset.range (II + 2), ρ' ^ (II + 2 - 1 - j) * ((bxOf iv s j : ℝ) / lloOf iv 0) ≤
      (sumA : ℝ) / (lloOf iv 0 : ℝ) := by
    rw [hsA, foldl_range_add, zero_add]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 := s3eps_umul_ge (rhoPowOf iv (II + 2 - 1 - j)) (bxOf iv s j)
    have h2 := rhoPow_ge iv hr (II + 2 - 1 - j)
    have hb := hbx j (Finset.mem_range.mp hj)
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hl.le
    calc ρ' ^ (II + 2 - 1 - j) * (bxOf iv s j : ℝ) = (ρ' ^ (II + 2 - 1 - j) * 2 ^ Q) * (bxOf iv s j : ℝ) / 2 ^ Q := by
          field_simp
      _ ≤ (rhoPowOf iv (II + 2 - 1 - j) : ℝ) * (bxOf iv s j : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h1
  -- trelB
  have hB : ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv)) ≤ (trelBOfF iv : ℝ) / 2 ^ Q := by
    set w : ℤ := umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv) with hw
    have h := (SI.mem_div (SI.mem_pt w) (SI.mem_pt (u0bOfF iv)) (Or.inl (show (0 : ℤ) < (SI.pt (u0bOfF iv)).lo from hu0b))).2
    have h1 := s3eps_umul_ge (rhoPowOf iv (II + 2)) (tcC iv).Qb
    have h2 := s3eps_umul_ge (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)
    have h3 := rhoPow_ge iv hr (II + 2)
    have hm1 : ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) ≤ (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb : ℝ) := by
      calc ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) = (ρ' ^ (II + 2) * 2 ^ Q) * ((tcC iv).Qb : ℝ) / 2 ^ Q := by field_simp
        _ ≤ (rhoPowOf iv (II + 2) : ℝ) * ((tcC iv).Qb : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h1
    have hm2 : ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q ≤ (w : ℝ) := by
      calc ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q ≤
            (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h2
    have hwu : (w : ℝ) / (u0bOfF iv : ℝ) ≤ (trelBOfF iv : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQ0]
      have e : (w : ℝ) / 2 ^ Q / ((u0bOfF iv : ℝ) / 2 ^ Q) = (w : ℝ) / (u0bOfF iv : ℝ) := by field_simp
      unfold trelBOfF
      rw [← hw, ← e]
      exact h
    calc ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv)) =
          (ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q) / (u0bOfF iv : ℝ) := by field_simp
      _ ≤ (w : ℝ) / (u0bOfF iv : ℝ) := div_le_div_of_nonneg_right hm2 hub.le
      _ ≤ _ := hwu
  unfold trelOfF
  push_cast
  rw [add_div]
  rw [show II + 2 - 1 = II + 1 from rfl] at hsAge
  linarith [hA, hsAge, hB]

end G2Num.Cert5c
