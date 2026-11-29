/-
G2S4a.CertS2f (post-freeze; cert stage S2, part f;. The rank-4 model of lam5Frob: the model entries FnE
(orders 0-6), the model quadratic forms QnE, the polynomial identity Σ_k c_k(t) ⟨v_k(t), x⟩² = Σ_n t^n Q_n(x), the exact model
columns FzI = 2^{3P} FnE (orders ≤ 2), and the Frobenius bound 2^Q ‖T_n - F_n‖_F ≤ fro[n] for any enclosed symmetric T_n.
-/
import G2S4a.CertS2e

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Num.PilotF5c

/-! ### the model -/

/-- the frame vector entries V_kb[r] / 2^P -/
def vbE (V : Array (Array (Array Int))) (k b r : ℕ) : ℝ := (((V[k]!)[b]!)[r]! : ℝ) / 2 ^ P

/-- the model coefficients Cf_ka / 2^P -/
def cfE (Cf : Array (Array Int)) (k a : ℕ) : ℝ := ((Cf[k]!)[a]! : ℝ) / 2 ^ P

/-- ⟨V_kb / 2^P, x⟩ over m coordinates -/
def wE (V : Array (Array (Array Int))) (m : ℕ) (x : ℕ → ℝ) (k b : ℕ) : ℝ := ∑ r ∈ Finset.range m, vbE V k b r * x r

/-- the model matrix of order n: Σ_k Σ_{a+b+c=n} c_ka v_kb v_kc^T -/
def FnE (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n r s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ c ∈ Finset.range 3,
    if a + b + c = n then cfE Cf k a * (vbE V k b r * vbE V k c s) else 0

/-- the model quadratic form of order n -/
def QnE (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ c ∈ Finset.range 3,
    if a + b + c = n then cfE Cf k a * (wE V m x k b * wE V m x k c) else 0

theorem sum_move2 {M : Type*} [AddCommMonoid M] (A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ r ∈ A, ∑ s ∈ B, ∑ k ∈ C, f r s k = ∑ k ∈ C, ∑ r ∈ A, ∑ s ∈ B, f r s k := by
  calc ∑ r ∈ A, ∑ s ∈ B, ∑ k ∈ C, f r s k = ∑ r ∈ A, ∑ k ∈ C, ∑ s ∈ B, f r s k :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ k ∈ C, ∑ r ∈ A, ∑ s ∈ B, f r s k := Finset.sum_comm

theorem sum_inner3 {M : Type*} [AddCommMonoid M] (N A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ n ∈ N, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f n a b c = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ n ∈ N, f n a b c := by
  calc ∑ n ∈ N, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f n a b c = ∑ a ∈ A, ∑ n ∈ N, ∑ b ∈ B, ∑ c ∈ C, f n a b c :=
        Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ n ∈ N, ∑ c ∈ C, f n a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ n ∈ N, f n a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- ★ the quadratic form of the model matrix of order n is Q_n -/
theorem quad_FnE (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, FnE V Cf n r s * (x r * x s) = QnE V Cf m x n := by
  unfold FnE QnE
  simp only [Finset.sum_mul]
  rw [sum_move2 (Finset.range m) (Finset.range m) (Finset.range 4)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_move2 (Finset.range m) (Finset.range m) (Finset.range 3)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_move2 (Finset.range m) (Finset.range m) (Finset.range 3)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_move2 (Finset.range m) (Finset.range m) (Finset.range 3)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a + b + c = n
  · simp only [if_pos h]
    unfold wE
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · simp only [if_neg h, zero_mul, Finset.sum_const_zero]

/-- ★ the polynomial identity of the rank-4 model: Σ_k c_k(t) ⟨v_k(t), x⟩² = Σ_{n ≤ 6} t^n Q_n(x) -/
theorem model_eq (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (x : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ Finset.range 4, (∑ a ∈ Finset.range 3, cfE Cf k a * t ^ a) * (∑ b ∈ Finset.range 3, t ^ b * wE V m x k b) ^ 2 =
      ∑ n ∈ Finset.range 7, t ^ n * QnE V Cf m x n := by
  unfold QnE
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range 7)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_inner3 (Finset.range 7) (Finset.range 3) (Finset.range 3) (Finset.range 3), sq, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at ha hb hc
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega)), pow_add, pow_add]
  ring

/-! ### the exact model columns (orders ≤ 2) -/

set_option maxHeartbeats 2000000 in
theorem FzI_int (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n s r : ℕ) (hn : n ≤ 2) :
    FzI V Cf n s r = ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ c ∈ Finset.range 3,
      if a + b + c = n then (Cf[k]!)[a]! * (((V[k]!)[b]!)[r]! * ((V[k]!)[c]!)[s]!) else 0 := by
  have e4 : List.range' 0 4 = [0, 1, 2, 3] := rfl
  have e3 : List.range' 0 3 = [0, 1, 2] := rfl
  have e2 : List.range' 0 2 = [0, 1] := rfl
  have e1 : List.range' 0 1 = [0] := rfl
  interval_cases n <;> simp [FzI, betaF, e4, e3, e2, e1, Finset.sum_range_succ] <;> ring

theorem FzI_FnE (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n s r : ℕ) (hn : n ≤ 2) :
    (FzI V Cf n s r : ℝ) = 2 ^ (3 * P) * FnE V Cf n r s := by
  rw [FzI_int V Cf n s r hn]
  unfold FnE cfE vbE
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a + b + c = n
  · rw [if_pos h, if_pos h, show 3 * P = P + P + P by ring, pow_add, pow_add]
    field_simp
  · rw [if_neg h, if_neg h, mul_zero]

theorem FnE_symm (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n r s : ℕ) :
    FnE V Cf n r s = FnE V Cf n s r := by
  unfold FnE
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [show a + c + b = a + b + c by ring, mul_comm (vbE V k c r)]

/-! ### the Frobenius bound -/

theorem l5acc_size (cf : Cfg) (PT : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) :
    (l5acc cf PT V Cf).size = 3 := by
  unfold l5acc
  have key : ∀ (L : List ℕ) (A : Array ℕ), A.size = 3 →
      (L.foldl (fun acc s => (List.range' 0 3).foldl (fun acc nn =>
        acc.set! nn (acc[nn]! + l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s))) acc) A).size = 3 := by
    intro L
    induction L with
    | nil => intro A hA; exact hA
    | cons s L ih =>
      intro A hA
      rw [List.foldl_cons]
      exact ih _ (acc3_step A hA (fun nn => l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s))).1
  exact key _ _ rfl

/-- the scaled difference column 2^{3P} T_n(r, s) - FzI(n, s, r) -/
def Mcol (Tn : ℕ → ℕ → ℝ) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n r s : ℕ) : ℝ :=
  Tn r s * 2 ^ (3 * P) - (FzI V Cf n s r : ℝ)

/-- ★ the Frobenius bound of lam5Frob: for T_n enclosed column by column by l5Ts and symmetric,
2^Q ‖T_n - F_n‖_F ≤ fro[n] (orders n ≤ 2) -/
theorem fro_bound (cf : Cfg) (PT : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (Tn : ℕ → ℕ → ℝ)
    (n : ℕ) (hn : n ≤ 2)
    (hT : ∀ s < cf.nS, (l5Ts cf PT s)[n]!.Mem (cf.nS - s) (fun i0 => Tn (s + i0) s))
    (hsym : ∀ r < cf.nS, ∀ s < cf.nS, Tn r s = Tn s r) :
    Real.sqrt (∑ r ∈ Finset.range cf.nS, ∑ s ∈ Finset.range cf.nS, (Tn r s - FnE V Cf n r s) ^ 2) * 2 ^ Q ≤
      ((((l5acc cf PT V Cf).map (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) := by
  have hn3 : n < 3 := by omega
  have hsz : n < (l5acc cf PT V Cf).size := by rw [l5acc_size]; exact hn3
  rw [getElem!_amap _ _ hsz]
  show _ ≤ (((ceilSqrt ((l5acc cf PT V Cf)[n]! * 2 ^ (2 * (Q - 3 * P))) : ℕ) : ℤ) : ℝ)
  rw [Int.cast_natCast]
  apply fro_ge _ _ (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg _)
  have hM : ∀ r s, Mcol Tn V Cf n r s = 2 ^ (3 * P) * (Tn r s - FnE V Cf n r s) := fun r s => by
    unfold Mcol
    rw [FzI_FnE V Cf n s r hn]
    ring
  have hMs : ∀ r < cf.nS, ∀ s < cf.nS, Mcol Tn V Cf n r s = Mcol Tn V Cf n s r := fun r hr s hs => by
    rw [hM, hM, hsym r hr s hs, FnE_symm V Cf n r s]
  have e1 : (∑ r ∈ Finset.range cf.nS, ∑ s ∈ Finset.range cf.nS, (Tn r s - FnE V Cf n r s) ^ 2) * 2 ^ (6 * P) =
      ∑ r ∈ Finset.range cf.nS, ∑ s ∈ Finset.range cf.nS, Mcol Tn V Cf n r s ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hM r s]
    ring
  rw [e1, ← sym_half (Mcol Tn V Cf n) cf.nS hMs, l5acc_get cf PT V Cf n hn3, Nat.cast_list_sum, List.map_map]
  apply List.sum_le_sum
  intro s hs
  rw [List.mem_range'_1] at hs
  have hs' : s < cf.nS := by omega
  simp only [Function.comp_apply]
  refine le_trans (le_of_eq ?_) (l5sacc_ge _ (l5F V Cf (cf.nS - s) s n) _ (fun i0 => Tn (s + i0) s) (hT s hs'))
  congr 1
  apply List.map_congr_left
  intro i0 hi0
  rw [List.mem_range'_1] at hi0
  rw [(l5F_get V Cf (cf.nS - s) s n).2 i0 (by omega)]
  rfl

end G2S4a.Cert
