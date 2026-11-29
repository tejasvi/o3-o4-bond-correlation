/-
G2Num.S3S8Trunc (S10 stage S8, part 2; core 5c, model 4): the truncation recursion (UNIF_NOTES 9.15, w17/unif
l.678-684). Abstractly: X_{i+1} = m_i S X_i and x_{i+1} = m_i P S x_i with ⟨φS, P S x⟩ = lamS ⟨φS, x⟩ give
‖X_i - x_i‖ ≤ E_i ⟨φS, x_i⟩ with E_0 = ‖X_0 - x_0‖/⟨φS, x_0⟩ and E_{i+1} = ρ E_i + b_i/lamS, for lamT ≤ ρ lamS, ‖S y‖ ≤ lamT ‖y‖ and
‖S x_i - P S x_i‖ ≤ b_i ⟨φS, x_i⟩. The core's trel = trelA + trelB bounds the closed form of E at II + 2.
-/
import G2NumX.S3S9EpsM

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### the bound sequence -/

/-- E_0 = E0, E_{i+1} = ρ E_i + c_i -/
def truncE (ρ E0 : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => E0
  | i + 1 => ρ * truncE ρ E0 c i + c i

theorem truncE_nonneg {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) :
    ∀ i, 0 ≤ truncE ρ E0 c i
  | 0 => hE
  | i + 1 => by
    show 0 ≤ ρ * truncE ρ E0 c i + c i
    have h1 := truncE_nonneg hρ hE hc i
    have h2 := hc i
    positivity

theorem truncE_succ_ge {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 1 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) (i : ℕ) :
    truncE ρ E0 c i ≤ truncE ρ E0 c (i + 1) := by
  show truncE ρ E0 c i ≤ ρ * truncE ρ E0 c i + c i
  have h0 := truncE_nonneg (ρ := ρ) (by linarith) hE hc i
  have h1 := hc i
  have h2 : truncE ρ E0 c i ≤ ρ * truncE ρ E0 c i := le_mul_of_one_le_left h0 hρ
  linarith

theorem truncE_mono {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 1 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) {i : ℕ} :
    ∀ k, i ≤ k → truncE ρ E0 c i ≤ truncE ρ E0 c k
  | 0, hik => by rw [show i = 0 by omega]
  | k + 1, hik => by
    rcases Nat.lt_or_eq_of_le hik with h | h
    · exact le_trans (truncE_mono hρ hE hc k (by omega)) (truncE_succ_ge hρ hE hc k)
    · rw [h]

theorem truncE_le {ρ ρ' E0 E0' : ℝ} {c c' : ℕ → ℝ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hE : 0 ≤ E0) (hEE : E0 ≤ E0')
    (hc : ∀ j, 0 ≤ c j) (hcc : ∀ j, c j ≤ c' j) : ∀ i, truncE ρ E0 c i ≤ truncE ρ' E0' c' i
  | 0 => hEE
  | i + 1 => by
    show ρ * truncE ρ E0 c i + c i ≤ ρ' * truncE ρ' E0' c' i + c' i
    have h1 := truncE_le hρ hρρ hE hEE hc hcc i
    have h2 := truncE_nonneg hρ hE hc i
    have h3 := hcc i
    have h4 : ρ * truncE ρ E0 c i ≤ ρ' * truncE ρ' E0' c' i := mul_le_mul hρρ h1 h2 (le_trans hρ hρρ)
    linarith

theorem truncE_closed (ρ E0 : ℝ) (c : ℕ → ℝ) :
    ∀ i, truncE ρ E0 c i = ρ ^ i * E0 + ∑ j ∈ Finset.range i, ρ ^ (i - 1 - j) * c j
  | 0 => by simp [truncE]
  | i + 1 => by
    rw [show truncE ρ E0 c (i + 1) = ρ * truncE ρ E0 c i + c i from rfl, truncE_closed ρ E0 c i, Finset.sum_range_succ,
      mul_add, Finset.mul_sum]
    have h : ∑ j ∈ Finset.range i, ρ * (ρ ^ (i - 1 - j) * c j) = ∑ j ∈ Finset.range i, ρ ^ (i + 1 - 1 - j) * c j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show i + 1 - 1 - j = (i - 1 - j) + 1 by omega, pow_succ]; ring
    rw [h, show i + 1 - 1 - i = 0 by omega, pow_zero, one_mul, pow_succ]; ring

/-! ### the abstract truncation recursion -/

theorem trunc_rec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S P : E →L[ℝ] E) (φS : E) {lamT lamS ρ : ℝ} (m : ℕ → ℝ) (X x : ℕ → E) (b : ℕ → ℝ)
    (hlamS : 0 < lamS) (hlamT : 0 ≤ lamT) (hρ : lamT ≤ ρ * lamS) (hT : ∀ y, ‖S y‖ ≤ lamT * ‖y‖) (hm : ∀ i, 0 < m i)
    (hX : ∀ i, X (i + 1) = m i • S (X i)) (hx : ∀ i, x (i + 1) = m i • P (S (x i)))
    (hu : ∀ i, ⟪φS, P (S (x i))⟫_ℝ = lamS * ⟪φS, x i⟫_ℝ) (hu0 : 0 < ⟪φS, x 0⟫_ℝ)
    (hb : ∀ i, ‖S (x i) - P (S (x i))‖ ≤ b i * ⟪φS, x i⟫_ℝ) :
    ∀ i, 0 < ⟪φS, x i⟫_ℝ ∧
      ‖X i - x i‖ ≤ truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamS) i * ⟪φS, x i⟫_ℝ
  | 0 => ⟨hu0, by
      show ‖X 0 - x 0‖ ≤ ‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ * ⟪φS, x 0⟫_ℝ
      rw [div_mul_cancel₀ _ hu0.ne']⟩
  | i + 1 => by
    obtain ⟨hui, hDi⟩ := trunc_rec S P φS m X x b hlamS hlamT hρ hT hm hX hx hu hu0 hb i
    set u := ⟪φS, x i⟫_ℝ with hu'
    set Ei := truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamS) i with hEi
    have hui1 : ⟪φS, x (i + 1)⟫_ℝ = m i * lamS * u := by
      rw [hx i, real_inner_smul_right, hu i]; ring
    have hmi := hm i
    have hpos : 0 < ⟪φS, x (i + 1)⟫_ℝ := by rw [hui1]; positivity
    refine ⟨hpos, ?_⟩
    have hD : X (i + 1) - x (i + 1) = m i • (S (X i - x i) + (S (x i) - P (S (x i)))) := by
      rw [hX i, hx i, map_sub, smul_add, smul_sub, smul_sub]; abel
    have hEu : 0 ≤ Ei * u := le_trans (norm_nonneg _) hDi
    have h1 : ‖S (X i - x i) + (S (x i) - P (S (x i)))‖ ≤ lamT * (Ei * u) + b i * u :=
      le_trans (norm_add_le _ _) (add_le_add (le_trans (hT _) (mul_le_mul_of_nonneg_left hDi hlamT)) (hb i))
    have h2 : lamT * (Ei * u) ≤ ρ * lamS * (Ei * u) := mul_le_mul_of_nonneg_right hρ hEu
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hmi, hui1]
    show m i * ‖S (X i - x i) + (S (x i) - P (S (x i)))‖ ≤ (ρ * Ei + b i / lamS) * (m i * lamS * u)
    have e : (ρ * Ei + b i / lamS) * (m i * lamS * u) = m i * (ρ * lamS * (Ei * u) + b i * u) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hmi.le

/-! ### the core's powers and sums -/

theorem arr_range_foldl {β : Type} (f : β → ℕ → β) (b : β) (n : ℕ) :
    (Array.range n).foldl f b = (List.range n).foldl f b := by
  rw [← Array.foldl_toList, Array.toList_range]

theorem rhoPow_succ (iv : IvData) (k : ℕ) : rhoPowOf iv (k + 1) = umul (rhoPowOf iv k) (rhoOf iv) := by
  unfold rhoPowOf; rw [arr_range_foldl, arr_range_foldl, List.range_succ, List.foldl_append]; rfl

theorem rhoPow_ge (iv : IvData) (hr : 0 ≤ (rhoOf iv : ℝ)) :
    ∀ k, ((rhoOf iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q ≤ (rhoPowOf iv k : ℝ)
  | 0 => by unfold rhoPowOf; rw [arr_range_foldl]; simp [SQ_cast]
  | k + 1 => by
    rw [rhoPow_succ]
    have ih := rhoPow_ge iv hr k
    have h := s3eps_umul_ge (rhoPowOf iv k) (rhoOf iv)
    have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
    calc ((rhoOf iv : ℝ) / 2 ^ Q) ^ (k + 1) * 2 ^ Q = (((rhoOf iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q) * (rhoOf iv : ℝ) / 2 ^ Q := by
          rw [pow_succ]; field_simp
      _ ≤ (rhoPowOf iv k : ℝ) * (rhoOf iv : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h

theorem foldl_range_add (f : ℕ → ℤ) (a0 : ℤ) :
    ∀ n, (Array.range n).foldl (fun a j => a + f j) a0 = a0 + ∑ j ∈ Finset.range n, f j
  | 0 => by rw [arr_range_foldl]; simp
  | n + 1 => by
    rw [arr_range_foldl, List.range_succ, List.foldl_append, ← arr_range_foldl, foldl_range_add f a0 n,
      Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]; ring

/-- **the core's trel bounds the closed form of E at II + 2** -/
theorem trel_ge (iv : IvData) (s : ItSt) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOf iv) (hr : 0 ≤ (rhoOf iv : ℝ))
    (hQb : 0 ≤ ((tcC iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ)) (hbx : ∀ j < II + 2, 0 ≤ (bxOf iv s j : ℝ)) :
    truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
      (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 2) ≤ (trelOf iv s : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hub : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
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
  have hB : ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) ≤ (trelBOf iv : ℝ) / 2 ^ Q := by
    set w : ℤ := umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv) with hw
    have h := (SI.mem_div (SI.mem_pt w) (SI.mem_pt (u0bOf iv)) (Or.inl (show (0 : ℤ) < (SI.pt (u0bOf iv)).lo from hu0b))).2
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
    have hwu : (w : ℝ) / (u0bOf iv : ℝ) ≤ (trelBOf iv : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQ0]
      have e : (w : ℝ) / 2 ^ Q / ((u0bOf iv : ℝ) / 2 ^ Q) = (w : ℝ) / (u0bOf iv : ℝ) := by field_simp
      unfold trelBOf
      rw [← hw, ← e]
      exact h
    calc ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) =
          (ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q) / (u0bOf iv : ℝ) := by field_simp
      _ ≤ (w : ℝ) / (u0bOf iv : ℝ) := div_le_div_of_nonneg_right hm2 hub.le
      _ ≤ _ := hwu
  unfold trelOf
  push_cast
  rw [add_div]
  rw [show II + 2 - 1 = II + 1 from rfl] at hsAge
  linarith [hA, hsAge, hB]

end G2Num.Cert5c
