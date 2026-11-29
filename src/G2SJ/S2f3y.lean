/- generated from G2SJ.S2f3 364d9e04 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2f3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part f): the eigenvalue enclosures of T0 by the Eckart-Young
data, λ_j(T0) ∈ [encLo_j, encHi_j] / 2^Q (j < m) and |λ_j(T0)| ≤ eQ / 2^Q (j ≥ m), from the stage checks "point data order" and
"point Gram deviation" (Λ positive and non-increasing, f < 1), Weyl in Frobenius form and low-rank Ostrowski (G2Num.Eigen).
-/
import G2SJ.S2e3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the values Λ are positive and non-increasing (stage "point data order") -/
theorem lam_pos_anti (r : R0) (h : pmOrderOk r = true) (hsz : r.Lam.size = pmM r) (hm : 0 < pmM r) :
    (∀ i, 0 < Lr r i) ∧ Antitone (Lr r) := by
  simp only [pmOrderOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at h
  obtain ⟨hlast, hstep⟩ := h
  have hmono : ∀ d i, i + d < pmM r → r.Lam[i + d]! ≤ r.Lam[i]! := by
    intro d
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hid
      have h1 := ih i (by omega)
      have h2 := hstep (i + d) ⟨by omega, by omega⟩
      simp only [ge_iff_le, decide_eq_true_eq] at h2
      rw [show i + (d + 1) = i + d + 1 by omega]
      linarith
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  constructor
  · intro i
    have := hmono (pmM r - 1 - i.val) i.val (by omega)
    rw [show i.val + (pmM r - 1 - i.val) = pmM r - 1 by omega] at this
    have hpos : (0 : ℝ) < (r.Lam[i.val]! : ℝ) := by exact_mod_cast lt_of_lt_of_le hlast this
    exact div_pos hpos hQ
  · intro a b hab
    have := hmono (b.val - a.val) a.val (by omega)
    rw [show a.val + (b.val - a.val) = b.val by omega] at this
    simp only [Lr]
    apply div_le_div_of_nonneg_right _ (le_of_lt hQ)
    exact_mod_cast this

/-- **the Eckart-Young enclosures of the eigenvalues of T0** -/
theorem eig_encl (r : R0) (hV : VShape r) (T0 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (hE : EYHyp r T0)
    (hord : pmOrderOk r = true) (hgram : decide (2 * pmFQ r < SQ) = true) (hsz : r.Lam.size = pmM r) (hm : 0 < pmM r)
    (j : ℕ) (hj : j < pmN r) :
    (j < pmM r → ((pmEncLo r)[j]! : ℝ) / 2 ^ Q ≤
        (toLin_isSymm T0 hE.sym).eigenvalues finrank_euclideanSpace_fin ⟨j, hj⟩ ∧
      (toLin_isSymm T0 hE.sym).eigenvalues finrank_euclideanSpace_fin ⟨j, hj⟩ ≤ ((pmEncHi r)[j]! : ℝ) / 2 ^ Q) ∧
    (pmM r ≤ j → |(toLin_isSymm T0 hE.sym).eigenvalues finrank_euclideanSpace_fin ⟨j, hj⟩| ≤ (pmEQ r : ℝ) / 2 ^ Q) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  set F := (Vr r).transpose * Matrix.diagonal (Lr r) * Vr r with hFdef
  have hFsym : ∀ i k, F i k = F k i := by
    intro i k
    simp only [hFdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l' _
    split_ifs with h
    · subst h; ring
    · ring
  have hF := toLin_isSymm F hFsym
  have hT := toLin_isSymm T0 hE.sym
  obtain ⟨hpos, hanti⟩ := lam_pos_anti r hord hsz hm
  have hf := f_bound r hV
  have hf1 : (pmFQ r : ℝ) / 2 ^ Q < 1 := by
    have h2 : 2 * pmFQ r < SQ := of_decide_eq_true hgram
    have h2' : (2 : ℝ) * (pmFQ r : ℝ) < 2 ^ Q := by rw [← SQ_cast]; exact_mod_cast h2
    rw [div_lt_one hQ]
    have : (0 : ℝ) ≤ (pmFQ r : ℝ) := by
      show (0 : ℝ) ≤ (((ceilSqrt (pmF2 r) : ℕ) : ℤ) : ℝ)
      exact_mod_cast Nat.zero_le _
    linarith
  have hW := G2Num.Eigen.eigenvalue_le_add_frobenius T0 F hT hF j hj
  have he := e_bound r hV T0 hE
  have hWe := le_trans hW he
  obtain ⟨hO1, hO2⟩ := G2Num.Eigen.eigenvalues_lowrank_ostrowski (Vr r) (Lr r) hpos hanti _ hf hf1 hF j hj
  rw [abs_le] at hWe
  obtain ⟨hWl, hWu⟩ := hWe
  constructor
  · intro hjm
    obtain ⟨hl, hu⟩ := hO1 hjm
    have hjs : j < r.Lam.size := by rw [hsz]; exact hjm
    have hLo : (pmEncLo r)[j]! = (SI.pt r.Lam[j]! * (SI.one - SI.pt (pmFQ r))).lo - pmEQ r := by
      simp only [pmEncLo]; exact getElem!_amap _ _ hjs
    have hHi : (pmEncHi r)[j]! = (SI.pt r.Lam[j]! * (SI.one + SI.pt (pmFQ r))).hi + pmEQ r := by
      simp only [pmEncHi]; exact getElem!_amap _ _ hjs
    have mL := SI.mem_mul (SI.mem_pt r.Lam[j]!) (SI.mem_sub (SI.mem_ofInt 1) (SI.mem_pt (pmFQ r)))
    have mH := SI.mem_mul (SI.mem_pt r.Lam[j]!) (SI.mem_add (SI.mem_ofInt 1) (SI.mem_pt (pmFQ r)))
    have eL : Lr r ⟨j, hjm⟩ = (r.Lam[j]! : ℝ) / 2 ^ Q := rfl
    simp only [Int.cast_one] at mL mH
    have hlo : ((SI.pt r.Lam[j]! * (SI.one - SI.pt (pmFQ r))).lo : ℝ) / 2 ^ Q ≤
        (r.Lam[j]! : ℝ) / 2 ^ Q * (1 - (pmFQ r : ℝ) / 2 ^ Q) := by
      rw [div_le_iff₀ hQ]; exact mL.1
    have hhi : (r.Lam[j]! : ℝ) / 2 ^ Q * (1 + (pmFQ r : ℝ) / 2 ^ Q) ≤
        ((SI.pt r.Lam[j]! * (SI.one + SI.pt (pmFQ r))).hi : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQ]; exact mH.2
    rw [eL] at hl hu
    rw [hLo, hHi, Int.cast_sub, Int.cast_add, sub_div, add_div]
    constructor
    · linarith
    · linarith
  · intro hjm
    have h0 := hO2 hjm
    rw [abs_le]
    constructor <;> linarith

end G2Num.CertSJ3Y
