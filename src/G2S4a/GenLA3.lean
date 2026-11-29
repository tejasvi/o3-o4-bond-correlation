/-
G2S4a.GenLA3 (post-freeze; GenLA, the S2 and S3 items of. S2: λ_k from a quadratic-form bound
against a rank-r form, and the quadratic-form bounds of lam5Frob (Frobenius, rank-one, Collatz-Wielandt). S3: the Rayleigh
quotient minimizes the residual, Weinstein for an unnormalized vector, the matching of ordered disjoint intervals with the
sorted eigenvalues, and Temple with a gap.
-/
import G2S4a.GenLA2
import G2S4a.LinkGen

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

/-! ### Quadratic-form bounds of matrices (S2) -/

section Mat

theorem inner_toEuclideanLin_eq_sum {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, Matrix.toEuclideanLin N x⟫_ℝ = ∑ i, ∑ j, N i j * (x i * x j) := by
  rw [inner_eucl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_apply_coord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_sq_eucl {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucl]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- ★ the Frobenius bound of a quadratic form -/
theorem abs_inner_toEuclideanLin_le_frob {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |⟪x, Matrix.toEuclideanLin N x⟫_ℝ| ≤ Real.sqrt (∑ i, ∑ j, N i j ^ 2) * ‖x‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum]
  have hcs : (∑ i, ∑ j, N i j * (x i * x j)) ^ 2 ≤ (∑ i, ∑ j, N i j ^ 2) * (∑ i, ∑ j, (x i * x j) ^ 2) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hxx : ∑ i, ∑ j, (x i * x j) ^ 2 = (‖x‖ ^ 2) ^ 2 := by
    rw [norm_sq_eucl, sq (∑ i, x i ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hxx] at hcs
  have h1 := Real.abs_le_sqrt hcs
  have hN0 : (0 : ℝ) ≤ ∑ i, ∑ j, N i j ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rwa [Real.sqrt_mul hN0, Real.sqrt_sq (sq_nonneg _)] at h1

/-- ★ the Collatz-Wielandt bound of a symmetric quadratic form, with a positive test vector u -/
theorem abs_inner_toEuclideanLin_le_collatz {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) (hN : ∀ i j, N i j = N j i)
    (u : Fin m → ℝ) (hu : ∀ i, 0 < u i) (γ : ℝ) (hγ : ∀ i, ∑ j, |N i j| * u j ≤ γ * u i)
    (x : EuclideanSpace ℝ (Fin m)) : |⟪x, Matrix.toEuclideanLin N x⟫_ℝ| ≤ γ * ‖x‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum, norm_sq_eucl]
  have hamgm : ∀ i j, |x i| * |x j| ≤ (x i ^ 2 * (u j / u i) + x j ^ 2 * (u i / u j)) / 2 := by
    intro i j
    have hi := hu i
    have hj := hu j
    have e : x i ^ 2 * (u j / u i) + x j ^ 2 * (u i / u j) = (x i ^ 2 * u j ^ 2 + x j ^ 2 * u i ^ 2) / (u i * u j) := by
      field_simp
    rw [e, div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|x i| * u j - |x j| * u i), sq_abs (x i), sq_abs (x j), mul_pos hi hj]
  have h1 : |∑ i, ∑ j, N i j * (x i * x j)| ≤ ∑ i, ∑ j, |N i j| * (|x i| * |x j|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_mul]
  have h2 : ∑ i, ∑ j, |N i j| * (|x i| * |x j|) ≤
      ∑ i, ∑ j, |N i j| * ((x i ^ 2 * (u j / u i) + x j ^ 2 * (u i / u j)) / 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hamgm i j) (abs_nonneg _)
  have hswap : ∑ i, ∑ j, |N i j| * (x j ^ 2 * (u i / u j)) = ∑ i, ∑ j, |N i j| * (x i ^ 2 * (u j / u i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN j i]
  have h3 : ∑ i, ∑ j, |N i j| * ((x i ^ 2 * (u j / u i) + x j ^ 2 * (u i / u j)) / 2) =
      ∑ i, ∑ j, |N i j| * (x i ^ 2 * (u j / u i)) := by
    have e : ∀ i j, |N i j| * ((x i ^ 2 * (u j / u i) + x j ^ 2 * (u i / u j)) / 2) =
        (|N i j| * (x i ^ 2 * (u j / u i)) + |N i j| * (x j ^ 2 * (u i / u j))) / 2 := fun i j => by ring
    simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, hswap]
    ring
  have h4 : ∑ i, ∑ j, |N i j| * (x i ^ 2 * (u j / u i)) ≤ γ * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hu i
    have e : ∑ j, |N i j| * (x i ^ 2 * (u j / u i)) = x i ^ 2 / u i * ∑ j, |N i j| * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e]
    have h5 : x i ^ 2 / u i * ∑ j, |N i j| * u j ≤ x i ^ 2 / u i * (γ * u i) :=
      mul_le_mul_of_nonneg_left (hγ i) (div_nonneg (sq_nonneg _) hi.le)
    have h6 : x i ^ 2 / u i * (γ * u i) = γ * x i ^ 2 := by
      field_simp
    linarith
  linarith

end Mat

section GenLA3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a rank-one quadratic form -/
theorem abs_inner_mul_inner_le_norm (v w x : E) : |⟪v, x⟫_ℝ * ⟪w, x⟫_ℝ| ≤ ‖v‖ * ‖w‖ * ‖x‖ ^ 2 := by
  rw [abs_mul]
  have h1 := abs_real_inner_le_norm v x
  have h2 := abs_real_inner_le_norm w x
  calc |⟪v, x⟫_ℝ| * |⟪w, x⟫_ℝ| ≤ (‖v‖ * ‖x‖) * (‖w‖ * ‖x‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = ‖v‖ * ‖w‖ * ‖x‖ ^ 2 := by ring

/-- the Rayleigh quotient minimizes the residual (any linear T) -/
theorem norm_sub_rayleigh_le (T : E →ₗ[ℝ] E) (v : E) (σ : ℝ) :
    ‖T v - (⟪v, T v⟫_ℝ / ‖v‖ ^ 2) • v‖ ≤ ‖T v - σ • v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hn2 : 0 < ‖v‖ ^ 2 := by positivity
  have key : ‖T v - (⟪v, T v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 ≤ ‖T v - σ • v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm v (T v), Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    set a := ⟪v, T v⟫_ℝ with ha
    set q := ‖v‖ ^ 2 with hq
    have hρ : a / q * q = a := div_mul_cancel₀ a hn2.ne'
    have h2 : (a / q) ^ 2 * q = a / q * a := by rw [sq, mul_assoc, hρ]
    have h3 : σ * (a / q) * q = σ * a := by rw [mul_assoc, hρ]
    nlinarith [mul_nonneg (sq_nonneg (a / q - σ)) hn2.le, h2, h3]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key

variable [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

/-- ★ λ_k from a quadratic-form bound against a rank-r form (r ≤ k) -/
theorem eigenvalues_le_of_lowrank_quad {r : ℕ} (v : Fin r → E) (c : Fin r → ℝ) (ε : ℝ)
    (h : ∀ x, |⟪x, T x⟫_ℝ - ∑ a, c a * ⟪v a, x⟫_ℝ ^ 2| ≤ ε * ‖x‖ ^ 2) (k : Fin n) (hk : r ≤ (k : ℕ)) :
    hT.eigenvalues hn k ≤ ε := by
  refine eigenvalues_le_of_orth hn hT k (fun a : Fin (k : ℕ) => if hb : (a : ℕ) < r then v ⟨a, hb⟩ else 0) ε
    fun x hx => ?_
  have hw : ∀ b : Fin r, ⟪v b, x⟫_ℝ = 0 := by
    intro b
    have h1 := hx ⟨b, lt_of_lt_of_le b.isLt hk⟩
    simpa [b.isLt] using h1
  have h0 : ∑ a, c a * ⟪v a, x⟫_ℝ ^ 2 = 0 := Finset.sum_eq_zero fun a _ => by rw [hw a]; ring
  have h1 := h x
  rw [h0, sub_zero] at h1
  exact (le_abs_self _).trans h1

/-- ★ Weinstein, for an unnormalized vector and any σ -/
theorem exists_eigenvalue_near (v : E) (hv : v ≠ 0) (σ : ℝ) :
    ∃ i, |hT.eigenvalues hn i - σ| ≤ ‖T v - σ • v‖ / ‖v‖ := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have h1 := norm_sq_eq_sum_eig hn hT v
    rw [hcon, Finset.sum_empty] at h1
    have : ‖v‖ ^ 2 > 0 := by positivity
    linarith
  obtain ⟨i0, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => |hT.eigenvalues hn i - σ|) hne
  refine ⟨i0, ?_⟩
  rw [le_div_iff₀ hvpos]
  have hexp : ‖T v - σ • v‖ ^ 2 = ∑ i, (hT.eigenvalues hn i - σ) * (hT.eigenvalues hn i - σ) *
      ⟪hT.eigenvectorBasis hn i, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_sub_eq_sum_eig hn hT]
  have key : (|hT.eigenvalues hn i0 - σ| * ‖v‖) ^ 2 ≤ ‖T v - σ • v‖ ^ 2 := by
    rw [hexp, mul_pow, norm_sq_eq_sum_eig hn hT v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hmin i (Finset.mem_univ i)
    have h2 : |hT.eigenvalues hn i0 - σ| ^ 2 ≤ (hT.eigenvalues hn i - σ) * (hT.eigenvalues hn i - σ) := by
      rw [← sq, ← sq_abs (hT.eigenvalues hn i - σ)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp key

include hT in
/-- ★ Temple with a gap, for an unnormalized vector and its exact Rayleigh quotient -/
theorem temple_gap (v : E) (hv : v ≠ 0) (k : Fin n) {R δ : ℝ} (hδ : 0 < δ)
    (hR : ‖T v - (⟪v, T v⟫_ℝ / ‖v‖ ^ 2) • v‖ / ‖v‖ ≤ R)
    (hk : |hT.eigenvalues hn k - ⟪v, T v⟫_ℝ / ‖v‖ ^ 2| ≤ R)
    (hgap : ∀ i, i ≠ k → δ ≤ |hT.eigenvalues hn i - ⟪v, T v⟫_ℝ / ‖v‖ ^ 2|) :
    |hT.eigenvalues hn k - ⟪v, T v⟫_ℝ / ‖v‖ ^ 2| ≤ R ^ 2 / δ := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hR0 : 0 ≤ R := (div_nonneg (norm_nonneg _) hvpos.le).trans hR
  by_cases hRδ : R < δ
  · set ρ := ⟪v, T v⟫_ℝ / ‖v‖ ^ 2 with hρdef
    set x := ‖v‖⁻¹ • v with hxdef
    have hx : ‖x‖ = 1 := by
      rw [hxdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
    have hTx : T x = ‖v‖⁻¹ • T v := by rw [hxdef, map_smul]
    have hρx : ⟪x, T x⟫_ℝ = ρ := by
      rw [hTx, hxdef, real_inner_smul_left, real_inner_smul_right, hρdef]
      field_simp
    have hrx : ‖T x - ⟪x, T x⟫_ℝ • x‖ = ‖T v - ρ • v‖ / ‖v‖ := by
      rw [hρx, hTx, hxdef, smul_smul, mul_comm ρ, ← smul_smul, ← smul_sub, norm_smul, norm_inv, norm_norm]
      field_simp
    have hj : ρ - δ ≤ hT.eigenvalues hn k ∧ hT.eigenvalues hn k ≤ ρ + δ := by
      constructor <;> linarith [(abs_le.mp hk).1, (abs_le.mp hk).2]
    have hg : ∀ i, i ≠ k → hT.eigenvalues hn i ≤ ρ - δ ∨ ρ + δ ≤ hT.eigenvalues hn i := by
      intro i hi
      rcases le_abs.mp (hgap i hi) with h | h
      · right
        linarith
      · left
        linarith
    have ht := kato_temple hn hT x hx k (α := ρ - δ) (β := ρ + δ) (by rw [hρx]; linarith) (by rw [hρx]; linarith)
      hj hg
    rw [hrx, hρx] at ht
    have e1 : ρ + δ - ρ = δ := by ring
    have e2 : ρ - (ρ - δ) = δ := by ring
    rw [e1, e2] at ht
    have hr0 : 0 ≤ ‖T v - ρ • v‖ / ‖v‖ := div_nonneg (norm_nonneg _) hvpos.le
    have hr2 : (‖T v - ρ • v‖ / ‖v‖) ^ 2 / δ ≤ R ^ 2 / δ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hR 2) hδ.le
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · push Not at hRδ
    have h1 : R ≤ R ^ 2 / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith
    linarith

end GenLA3

/-! ### Matching ordered intervals with sorted eigenvalues (S3) -/

/-- ★ ordered disjoint intervals above λ_r, each holding an eigenvalue, hold λ_0, ..., λ_{r-1} in order -/
theorem antitone_match {n r : ℕ} (l : Fin n → ℝ) (hl : Antitone l) (hrn : r ≤ n) (ρ R : Fin r → ℝ)
    (hord : ∀ a b : Fin r, a < b → ρ b + R b < ρ a - R a) (hex : ∀ a, ∃ i, |l i - ρ a| ≤ R a)
    (hbelow : ∀ i : Fin n, r ≤ (i : ℕ) → ∀ a, l i < ρ a - R a) (a : Fin r) :
    |l ⟨a, lt_of_lt_of_le a.isLt hrn⟩ - ρ a| ≤ R a := by
  choose f hf using hex
  have hmono : ∀ a b : Fin r, a < b → (f a : ℕ) < f b := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    have h1 := hl (show f b ≤ f a from hcon)
    have h2 := hord a b hab
    have h3 := (abs_le.mp (hf a)).1
    have h4 := (abs_le.mp (hf b)).2
    linarith
  have hlt : ∀ a : Fin r, (f a : ℕ) < r := by
    intro a
    by_contra hcon
    push Not at hcon
    have h1 := hbelow (f a) hcon a
    have h3 := (abs_le.mp (hf a)).1
    linarith
  have hge : ∀ (j : ℕ) (hj : j < r), j ≤ (f ⟨j, hj⟩ : ℕ) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hmono ⟨j, by omega⟩ ⟨j + 1, hj⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      omega
  have hle : ∀ (d j : ℕ) (hj : j < r), j + d + 1 = r → (f ⟨j, hj⟩ : ℕ) ≤ j := by
    intro d
    induction d with
    | zero =>
      intro j hj hjr
      have := hlt ⟨j, hj⟩
      omega
    | succ d ih =>
      intro j hj hjr
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 := hmono ⟨j, hj⟩ ⟨j + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      omega
  have h1 := hge a a.isLt
  have h2 := hle (r - a - 1) a a.isLt (by have := a.isLt; omega)
  simp only [Fin.eta] at h1 h2
  have hfa : f a = ⟨a, lt_of_lt_of_le a.isLt hrn⟩ := Fin.ext (by simp only; omega)
  rw [← hfa]
  exact hf a

end G2S4a
