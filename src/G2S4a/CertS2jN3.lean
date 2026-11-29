/- N = 3 port of G2S4a.CertS2j generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS2j (post-freeze; cert stage S2, part j;. ★ stmt_S2_lam5c_holdsN3: λ5 of X~(t), kind S, is at most
lam5Of/2^Q on the interval, from ptEncl2 and blEncl2, corrected leibniz3 and leibniz3pt, and L5.2's applyK,
with 0 ≤ cwQ and L ≤ 59. Route: Taylor's formula of order 2 with the Lagrange remainder for x^T X~(t) x, the rank-4 model
Σ_k c_k(t) ⟨v_k(t), x⟩² of lam5Frob, the Frobenius bounds of orders 0-2, the rank-one bounds of orders 3-6, the Collatz bound of
X~''', the bound of lam5Frob, and GenLA's eigenvalues_le_of_lowrank_quad (λ5 = the eigenvalue of index 4).
-/
import G2S4a.CertS2iN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- **S2**: λ5 of X~(t) by Eckart-Young, with the hypotheses of the S0 chain -/
def stmt_S2_lam5cN3 : Prop :=
  ∀ iv : IvData, HypC3 iv → 0 ≤ iv.cwQ → iv.L ≤ 59 → frameOk iv = true → ∀ t, InI iv t →
    eigR (Xtil3 iv .S t) 4 ≤ (lam5Of iv : ℝ) / 2 ^ Q

/-! ### coordinates -/

def xNatN3 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (r : ℕ) : ℝ := if h : r < m then x ⟨r, h⟩ else 0

theorem xNat_valN3 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : xNatN3 x i.val = x i := by
  simp [xNatN3, i.isLt]

theorem fin_quadN3 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (F : ℕ → ℕ → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, F i j * (x i * x j) =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, F r s * (xNatN3 x r * xNatN3 x s) := by
  simp only [← xNat_valN3 x]
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ j : Fin m, F r j * (xNatN3 x r * xNatN3 x j)) m]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun s => F r s * (xNatN3 x r * xNatN3 x s)) m

theorem norm_sq_xNatN3 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ∑ r ∈ Finset.range m, xNatN3 x r ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eucl, ← Fin.sum_univ_eq_sum_range (fun r => xNatN3 x r ^ 2) m]
  exact Finset.sum_congr rfl fun i _ => by rw [xNat_valN3]

/-! ### the rank-4 model as vectors -/

/-- c_k(t) = Σ_a Cf_ka t^a / 2^P -/
def cAfN3 (Cf : Array (Array Int)) (t : ℝ) (a : Fin 4) : ℝ := ∑ a' ∈ Finset.range 3, cfE Cf a a' * t ^ a'

/-- v_k(t) = Σ_b t^b V_kb / 2^P -/
def vAfN3 (V : Array (Array (Array Int))) (m : ℕ) (t : ℝ) (a : Fin 4) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r : Fin m => ∑ b ∈ Finset.range 3, t ^ b * vbE V a b r)

theorem inner_vAfN3 (V : Array (Array (Array Int))) (m : ℕ) (t : ℝ) (a : Fin 4) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪vAfN3 V m t a, x⟫_ℝ = ∑ b ∈ Finset.range 3, t ^ b * wE V m (xNatN3 x) a b := by
  rw [inner_eucl]
  have e : ∀ r : Fin m, (vAfN3 V m t a) r * x r = ∑ b ∈ Finset.range 3, t ^ b * (vbE V a b r * xNatN3 x r) := by
    intro r
    show (∑ b ∈ Finset.range 3, t ^ b * vbE V a b r) * x r = _
    rw [Finset.sum_mul, xNat_valN3]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold wE
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun r => t ^ b * (vbE V a b r * xNatN3 x r)) m]

theorem model_vecN3 (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∑ a : Fin 4, cAfN3 Cf t a * ⟪vAfN3 V m t a, x⟫_ℝ ^ 2 = ∑ n ∈ Finset.range 7, t ^ n * QnE V Cf m (xNatN3 x) n := by
  simp only [inner_vAfN3, cAfN3]
  rw [Fin.sum_univ_eq_sum_range (fun a => (∑ a' ∈ Finset.range 3, cfE Cf a a' * t ^ a') *
    (∑ b ∈ Finset.range 3, t ^ b * wE V m (xNatN3 x) a b) ^ 2) 4]
  exact model_eq V Cf m (xNatN3 x) t

/-! ### the quadratic-form pieces -/

/-- Σ_ij T_k(i, j) x_i x_j -/
def AqTN3 (iv : IvData) (κc : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin (nSt iv))) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, (x i * x j) * TnCN3 iv κc k i j

/-- Q_n(x) of the model of the interval -/
def QmTN3 (iv : IvData) (x : EuclideanSpace ℝ (Fin (nSt iv))) (n : ℕ) : ℝ := QnE (VOf iv) (CfOf iv) (nSt iv) (xNatN3 x) n

/-- T_k - F_k as a matrix on the cut states -/
def DkMN3 (iv : IvData) (κc : ℕ → ℝ) (k : ℕ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  fun i j => TnCN3 iv κc k i j - FnE (VOf iv) (CfOf iv) k i j

theorem fact_valsN3 : (fact 0 : ℝ) = 1 ∧ (fact 1 : ℝ) = 1 ∧ (fact 2 : ℝ) = 2 := by
  have h0 : fact 0 = 1 := rfl
  have h1 : fact 1 = 1 := rfl
  have h2 : fact 2 = 2 := rfl
  rw [h0, h1, h2]
  norm_num

end G2S4a.Cert
