/-
G2S4a.CertS2j (post-freeze; cert stage S2, part j;. ★ stmt_S2_lam5c_holds: λ5 of X~(t), kind S, is at most
lam5Of/2^Q on the interval, from ptEncl2 and blEncl2, corrected leibniz3 and leibniz3pt, and L5.2's applyK,
with 0 ≤ cwQ and L ≤ 59. Route: Taylor's formula of order 2 with the Lagrange remainder for x^T X~(t) x, the rank-4 model
Σ_k c_k(t) ⟨v_k(t), x⟩² of lam5Frob, the Frobenius bounds of orders 0-2, the rank-one bounds of orders 3-6, the Collatz bound of
X~''', the bound of lam5Frob, and GenLA's eigenvalues_le_of_lowrank_quad (λ5 = the eigenvalue of index 4).
-/
import G2S4a.CertS2i

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- **S2**: λ5 of X~(t) by Eckart-Young, with the hypotheses of the S0 chain -/
def stmt_S2_lam5c : Prop :=
  ∀ iv : IvData, HypC iv → 0 ≤ iv.cwQ → iv.L ≤ 59 → frameOk iv = true → ∀ t, InI iv t →
    eigR (Xtil iv .S t) 4 ≤ (lam5Of iv : ℝ) / 2 ^ Q

/-! ### coordinates -/

def xNat {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (r : ℕ) : ℝ := if h : r < m then x ⟨r, h⟩ else 0

theorem xNat_val {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : xNat x i.val = x i := by
  simp [xNat, i.isLt]

theorem fin_quad {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (F : ℕ → ℕ → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, F i j * (x i * x j) =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, F r s * (xNat x r * xNat x s) := by
  simp only [← xNat_val x]
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ j : Fin m, F r j * (xNat x r * xNat x j)) m]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun s => F r s * (xNat x r * xNat x s)) m

theorem norm_sq_xNat {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ∑ r ∈ Finset.range m, xNat x r ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eucl, ← Fin.sum_univ_eq_sum_range (fun r => xNat x r ^ 2) m]
  exact Finset.sum_congr rfl fun i _ => by rw [xNat_val]

/-! ### the rank-4 model as vectors -/

/-- c_k(t) = Σ_a Cf_ka t^a / 2^P -/
def cAf (Cf : Array (Array Int)) (t : ℝ) (a : Fin 4) : ℝ := ∑ a' ∈ Finset.range 3, cfE Cf a a' * t ^ a'

/-- v_k(t) = Σ_b t^b V_kb / 2^P -/
def vAf (V : Array (Array (Array Int))) (m : ℕ) (t : ℝ) (a : Fin 4) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r : Fin m => ∑ b ∈ Finset.range 3, t ^ b * vbE V a b r)

theorem inner_vAf (V : Array (Array (Array Int))) (m : ℕ) (t : ℝ) (a : Fin 4) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪vAf V m t a, x⟫_ℝ = ∑ b ∈ Finset.range 3, t ^ b * wE V m (xNat x) a b := by
  rw [inner_eucl]
  have e : ∀ r : Fin m, (vAf V m t a) r * x r = ∑ b ∈ Finset.range 3, t ^ b * (vbE V a b r * xNat x r) := by
    intro r
    show (∑ b ∈ Finset.range 3, t ^ b * vbE V a b r) * x r = _
    rw [Finset.sum_mul, xNat_val]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold wE
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun r => t ^ b * (vbE V a b r * xNat x r)) m]

theorem model_vec (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∑ a : Fin 4, cAf Cf t a * ⟪vAf V m t a, x⟫_ℝ ^ 2 = ∑ n ∈ Finset.range 7, t ^ n * QnE V Cf m (xNat x) n := by
  simp only [inner_vAf, cAf]
  rw [Fin.sum_univ_eq_sum_range (fun a => (∑ a' ∈ Finset.range 3, cfE Cf a a' * t ^ a') *
    (∑ b ∈ Finset.range 3, t ^ b * wE V m (xNat x) a b) ^ 2) 4]
  exact model_eq V Cf m (xNat x) t

/-! ### the quadratic-form pieces -/

/-- Σ_ij T_k(i, j) x_i x_j -/
def AqT (iv : IvData) (κc : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin (nSt iv))) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, (x i * x j) * TnC iv κc k i j

/-- Q_n(x) of the model of the interval -/
def QmT (iv : IvData) (x : EuclideanSpace ℝ (Fin (nSt iv))) (n : ℕ) : ℝ := QnE (VOf iv) (CfOf iv) (nSt iv) (xNat x) n

/-- T_k - F_k as a matrix on the cut states -/
def DkM (iv : IvData) (κc : ℕ → ℝ) (k : ℕ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  fun i j => TnC iv κc k i j - FnE (VOf iv) (CfOf iv) k i j

theorem fact_vals : (fact 0 : ℝ) = 1 ∧ (fact 1 : ℝ) = 1 ∧ (fact 2 : ℝ) = 2 := by
  have h0 : fact 0 = 1 := rfl
  have h1 : fact 1 = 1 := rfl
  have h2 : fact 2 = 2 := rfl
  rw [h0, h1, h2]
  norm_num

/-- ★ **S2** -/
theorem stmt_S2_lam5c_holds (hpt : stmt_S0_ptEncl2) (hbl : stmt_S0_blEncl2) (hlz : stmt_S0_leibniz3)
    (hlzp : stmt_S0_leibniz3pt) (hak : stmt_L52_applyK) : stmt_S2_lam5c := by
  intro iv hC hcw hL _hfr t ht
  have hm := nSt_eq hC.1
  obtain ⟨κc, hA, hcomp⟩ := L53At_of hC.1 (by omega)
  have h0 : InI iv 0 := InI_mono ht (by simp)
  have hpt' := hpt iv hC κc hA
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hV := VOf_size iv
  have hV3 := VOf_k_size iv
  -- the bound of lam5Frob
  have hBle : ∑ n ∈ Finset.range 3, |t| ^ n * ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
        (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) +
      ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * (((l5Fh (VOf iv) (CfOf iv))[i + 3]! : ℤ) : ℝ) +
      |t| ^ 3 * ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ) ≤ (lam5Of iv : ℝ) := by
    have hb := bound_ge (cfOf iv) (ctxOf iv) (PTOf iv) (BLOf iv) (VOf iv) (CfOf iv) t ht hV hV3
    unfold lam5Of
    rw [lam5Frob_fst]
    exact hb
  have hB0 : (0 : ℝ) ≤ ∑ n ∈ Finset.range 3, |t| ^ n * ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
        (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) +
      ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * (((l5Fh (VOf iv) (CfOf iv))[i + 3]! : ℤ) : ℝ) +
      |t| ^ 3 * ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ) := by
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun n hn => ?_) (Finset.sum_nonneg fun i hi => ?_))
      (mul_nonneg (pow_nonneg (abs_nonneg t) 3) (Rn_nonneg _ _ _))
    · exact mul_nonneg (pow_nonneg (abs_nonneg t) n)
        (fro_nonneg (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv) n (Finset.mem_range.mp hn))
    · exact mul_nonneg (pow_nonneg (abs_nonneg t) _)
        (Fh_nonneg (VOf iv) (CfOf iv) (i + 3) (by have := Finset.mem_range.mp hi; omega) hV hV3)
  -- the quadratic-form bound against the rank-4 model
  have hquad : ∀ x : EuclideanSpace ℝ (Fin (nSt iv)),
      |⟪x, Matrix.toEuclideanLin (Xtil iv Kind.S t) x⟫_ℝ -
        ∑ a : Fin 4, cAf (CfOf iv) t a * ⟪vAf (VOf iv) (nSt iv) t a, x⟫_ℝ ^ 2| ≤ (lam5Of iv : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
    intro x
    have hN0 : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hfX : ⟪x, Matrix.toEuclideanLin (Xtil iv Kind.S t) x⟫_ℝ = ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S t i j := by
      rw [inner_toEuclideanLin_eq_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsm : ∀ τ, |τ| ≤ |t| → ∀ n : ℕ,
        ContDiffAt ℝ n (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S τ i j) τ := fun τ hτ n =>
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        contDiffAt_const.mul (contDiffAt_Xs iv τ (pos_of_InI hC (InI_mono ht hτ)) i j n)
    obtain ⟨y, hy, hT⟩ := taylor3 (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S τ i j) t hsm
    beta_reduce at hT
    have hyI : InI iv y := InI_mono ht hy
    have hd : ∀ k ≤ 2, iteratedDeriv k (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S τ i j) 0 =
        (fact k : ℝ) * AqT iv κc x k := by
      intro k hk
      unfold AqT
      rw [quad_deriv x 0 (pos_of_InI hC h0) k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TnC_deriv hC hcw hA hcomp hlzp h0 k hk i j]
      ring
    have hf0 : ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S 0 i j = AqT iv κc x 0 := by
      have h := hd 0 (by norm_num)
      rw [iteratedDeriv_zero, fact_vals.1, one_mul] at h
      exact h
    have key : ⟪x, Matrix.toEuclideanLin (Xtil iv Kind.S t) x⟫_ℝ -
        ∑ a : Fin 4, cAf (CfOf iv) t a * ⟪vAf (VOf iv) (nSt iv) t a, x⟫_ℝ ^ 2 =
        ∑ k ∈ Finset.range 3, t ^ k * (AqT iv κc x k - QmT iv x k) -
          ∑ i ∈ Finset.range 4, t ^ (i + 3) * QmT iv x (i + 3) +
          iteratedDeriv 3 (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S τ i j) y * t ^ 3 / 6 := by
      rw [hfX, hT, model_vec, hd 1 (by norm_num), hd 2 (by norm_num), hf0, fact_vals.2.1, fact_vals.2.2]
      unfold QmT
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
      ring
    rw [key]
    have hAk : ∀ k < 3, |AqT iv κc x k - QmT iv x k| ≤
        ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
          (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[k]! : ℤ) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
      intro k hk
      have e1 : AqT iv κc x k - QmT iv x k = ⟪x, Matrix.toEuclideanLin (DkM iv κc k) x⟫_ℝ := by
        rw [inner_toEuclideanLin_eq_sum]
        unfold AqT QmT DkM
        rw [← quad_FnE (VOf iv) (CfOf iv) (nSt iv) (xNat x) k, ← fin_quad x (FnE (VOf iv) (CfOf iv) k),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e1]
      refine le_trans (abs_inner_toEuclideanLin_le_frob (DkM iv κc k) x) (mul_le_mul_of_nonneg_right ?_ hN0)
      have hfb := fro_bound (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv) (TnC iv κc k) k (by omega)
        (fun s hs => TnC_mem hC hA hpt' k (by omega) s hs)
        (fun r hr s hs => TnC_symm hC hcw hA hcomp hlzp h0 k (by omega) r s hr hs)
      have e2 : ∑ i, ∑ j, DkM iv κc k i j ^ 2 = ∑ r ∈ Finset.range (cfOf iv).nS, ∑ s ∈ Finset.range (cfOf iv).nS,
          (TnC iv κc k r s - FnE (VOf iv) (CfOf iv) k r s) ^ 2 := by
        rw [← hm]
        unfold DkM
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑ j : Fin (nSt iv), (TnC iv κc k r j - FnE (VOf iv) (CfOf iv) k r j) ^ 2)]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact Fin.sum_univ_eq_sum_range (fun s => (TnC iv κc k r s - FnE (VOf iv) (CfOf iv) k r s) ^ 2) _
      rw [e2, le_div_iff₀ hQ]
      exact hfb
    have hQk : ∀ i < 4, |QmT iv x (i + 3)| ≤ (((l5Fh (VOf iv) (CfOf iv))[i + 3]! : ℤ) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
      intro i hi
      unfold QmT
      rw [← norm_sq_xNat x]
      exact Fh_bound (VOf iv) (CfOf iv) (nSt iv) (xNat x) (i + 3) (by omega) hV hV3
    have hDk : |iteratedDeriv 3 (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil iv Kind.S τ i j) y| ≤
        6 * ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
      rw [quad_deriv x y (pos_of_InI hC hyI) 3]
      exact X3_collatz hC hcw hA hcomp hbl hlz hak hyI x
    refine le_trans (comb_bound (AqT iv κc x) (QmT iv x) _ t (‖x‖ ^ 2) (2 ^ Q)
      (fun k => ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
        (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[k]! : ℤ) : ℝ))
      (fun k => (((l5Fh (VOf iv) (CfOf iv))[k]! : ℤ) : ℝ)) ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ)
      hQ hN0 hAk hQk hDk) ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBle hQ.le) hN0
  -- λ5 by GenLA
  unfold eigR
  split_ifs with h
  · exact eigenvalues_le_of_lowrank_quad finrank_euclideanSpace_fin h.1 (vAf (VOf iv) (nSt iv) t) (cAf (CfOf iv) t) _
      hquad ⟨4, h.2⟩ (le_refl 4)
  · exact div_nonneg (le_trans hB0 hBle) hQ.le

end G2S4a.Cert
