/-
G2Num.Eigen (library L6, part a; kernel-only): eigenvalue certificates for a symmetric operator T on a finite-dimensional real
inner product space E (finrank E = n), with the eigenvalues of Mathlib's spectral theorem, sorted decreasingly
(`LinearMap.IsSymmetric.eigenvalues`, antitone).

- `exists_eigenvalue_near` (residual bound, Krylov-Bogoliubov): for v ≠ 0 and any μ, some eigenvalue λ_i has
  |λ_i - μ| ‖v‖ ≤ ‖T v - μ v‖. This is the certificate of every eigenvalue enclosure of the strip cover (S4(c)).
- `inner_self_eq_sum`: ⟪T x, x⟫ = Σ_i λ_i c_i² in eigen-coordinates; `norm_sq_eq_sum` (Parseval).
- `eigenvalue_le_of_orth` (upper half of min-max): if W has dimension ≤ k and ⟪T x, x⟫ ≤ c ‖x‖² for x ⊥ W, then λ_k ≤ c.
- `le_eigenvalue_of_mem` (lower half of min-max): if V has dimension ≥ k + 1 and ⟪T x, x⟫ ≥ c ‖x‖² on V, then c ≤ λ_k.
- `weyl_upper`, `weyl`: if |⟪(T' - T) x, x⟫| ≤ ε ‖x‖² for all x, then |λ_k(T') - λ_k(T)| ≤ ε.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace G2Num.Eigen

open Module

/-! ### Index helpers -/

/-- the head indices 0, ..., k (k < n) -/
def headIdx {n : ℕ} (k : ℕ) (hk : k < n) : Fin (k + 1) → Fin n := fun i => ⟨i.val, by omega⟩

theorem headIdx_inj {n : ℕ} (k : ℕ) (hk : k < n) : Function.Injective (headIdx (n := n) k hk) := by
  intro a b h
  simp only [headIdx, Fin.mk.injEq] at h
  exact Fin.ext h

/-- the tail indices k, ..., n - 1 -/
def tailIdx {n : ℕ} (k : ℕ) (hk : k < n) : Fin (n - k) → Fin n := fun i => ⟨k + i.val, by omega⟩

theorem tailIdx_inj {n : ℕ} (k : ℕ) (hk : k < n) : Function.Injective (tailIdx (n := n) k hk) := by
  intro a b h
  simp only [tailIdx, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem mem_range_headIdx {n : ℕ} (k : ℕ) (hk : k < n) (j : Fin n) : j ∈ Set.range (headIdx k hk) ↔ j.val ≤ k := by
  constructor
  · rintro ⟨i, rfl⟩; simp only [headIdx]; omega
  · intro h; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩

theorem mem_range_tailIdx {n : ℕ} (k : ℕ) (hk : k < n) (j : Fin n) : j ∈ Set.range (tailIdx k hk) ↔ k ≤ j.val := by
  constructor
  · rintro ⟨i, rfl⟩; simp only [tailIdx]; omega
  · intro h; exact ⟨⟨j.val - k, by omega⟩, Fin.ext (by simp only [tailIdx]; omega)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section basic

variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

/-- Parseval in the eigenbasis -/
theorem norm_sq_eq_sum (x : E) : ‖x‖ ^ 2 = ∑ i, ((hT.eigenvectorBasis hn).repr x i) ^ 2 := by
  have h := (hT.eigenvectorBasis hn).repr.norm_map x
  rw [← h, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [Real.norm_eq_abs, sq_abs]

/-- the eigen-coordinates of T v - μ v -/
theorem coord_residual (v : E) (μ : ℝ) (i : Fin n) :
    (hT.eigenvectorBasis hn).repr (T v - μ • v) i =
      (hT.eigenvalues hn i - μ) * (hT.eigenvectorBasis hn).repr v i := by
  rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hT.eigenvectorBasis_apply_self_apply hn v i, smul_eq_mul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- ⟪T x, x⟫ = Σ_i λ_i c_i² -/
theorem inner_self_eq_sum (x : E) :
    inner ℝ (T x) x = ∑ i, hT.eigenvalues hn i * ((hT.eigenvectorBasis hn).repr x i) ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map (T x) x, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  rw [hT.eigenvectorBasis_apply_self_apply hn x i]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- residual bound: some eigenvalue lies within ‖T v - μ v‖/‖v‖ of μ -/
theorem exists_eigenvalue_near (v : E) (hv : v ≠ 0) (μ : ℝ) :
    ∃ i : Fin n, |hT.eigenvalues hn i - μ| * ‖v‖ ≤ ‖T v - μ • v‖ := by
  have hn0 : 0 < n := by
    rw [← hn]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => |hT.eigenvalues hn j - μ|)
    ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  have h1 : (|hT.eigenvalues hn i - μ| * ‖v‖) ^ 2 ≤ ‖T v - μ • v‖ ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum hT hn v, norm_sq_eq_sum hT hn (T v - μ • v), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [coord_residual hT hn v μ j, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ j)) 2
    rwa [sq_abs (hT.eigenvalues hn j - μ)] at h2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h1

end basic

section minmax

variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

/-- coordinates of a vector in the span of a subfamily vanish outside it -/
theorem coord_zero_of_mem_span {ι : Type*} (f : ι → Fin n) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range ((hT.eigenvectorBasis hn) ∘ f))) {j : Fin n} (hj : j ∉ Set.range f) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hne : j ≠ f i := fun h => hj ⟨i, h.symm⟩
    exact (hT.eigenvectorBasis hn).orthonormal.2 hne
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]

/-- the span of the eigenvectors with index in the range of an injective f has dimension card ι -/
theorem finrank_span_sub {ι : Type*} [Fintype ι] (f : ι → Fin n) (hf : Function.Injective f) :
    finrank ℝ (Submodule.span ℝ (Set.range ((hT.eigenvectorBasis hn) ∘ f))) = Fintype.card ι :=
  finrank_span_eq_card ((hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp f hf)

/-- two subspaces whose dimensions add up to more than n meet in a nonzero vector -/
theorem exists_ne_zero_inf (hn' : finrank ℝ E = n) (V W : Submodule ℝ E) (h : n < finrank ℝ V + finrank ℝ W) :
    ∃ x : E, x ∈ V ∧ x ∈ W ∧ x ≠ 0 := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle := Submodule.finrank_le (V ⊔ W)
  have hpos : finrank ℝ (V ⊓ W : Submodule ℝ E) ≠ 0 := by omega
  have hne : V ⊓ W ≠ ⊥ := fun hb => hpos (by rw [hb]; simp)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, (Submodule.mem_inf.mp hx).1, (Submodule.mem_inf.mp hx).2, hx0⟩

/-- upper half of min-max: if dim W ≤ k and ⟪T x, x⟫ ≤ c ‖x‖² for every x ⊥ W, then λ_k ≤ c -/
theorem eigenvalue_le_of_orth (k : ℕ) (hk : k < n) (W : Submodule ℝ E) (hW : finrank ℝ W ≤ k) (c : ℝ)
    (h : ∀ x ∈ Wᗮ, inner ℝ (T x) x ≤ c * ‖x‖ ^ 2) : hT.eigenvalues hn ⟨k, hk⟩ ≤ c := by
  set V := Submodule.span ℝ (Set.range ((hT.eigenvectorBasis hn) ∘ headIdx k hk))
  have hV : finrank ℝ V = k + 1 := by rw [finrank_span_sub hT hn _ (headIdx_inj k hk)]; simp
  have hWo := Submodule.finrank_add_finrank_orthogonal W
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_ne_zero_inf hn V Wᗮ (by omega)
  have hxpos : 0 < ‖x‖ ^ 2 := by positivity
  have hq : hT.eigenvalues hn ⟨k, hk⟩ * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := by
    rw [inner_self_eq_sum hT hn x, norm_sq_eq_sum hT hn x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val ≤ k
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr hj)
    · have h0 := coord_zero_of_mem_span hT hn (headIdx k hk) hxV (j := j)
        (by rw [mem_range_headIdx]; exact hj)
      rw [h0]; simp
  have := le_trans hq (h x hxW)
  exact le_of_mul_le_mul_right this hxpos

/-- lower half of min-max: if dim V ≥ k + 1 and ⟪T x, x⟫ ≥ c ‖x‖² on V, then c ≤ λ_k -/
theorem le_eigenvalue_of_mem (k : ℕ) (hk : k < n) (V : Submodule ℝ E) (hV : k + 1 ≤ finrank ℝ V) (c : ℝ)
    (h : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ inner ℝ (T x) x) : c ≤ hT.eigenvalues hn ⟨k, hk⟩ := by
  set W := Submodule.span ℝ (Set.range ((hT.eigenvectorBasis hn) ∘ tailIdx k hk))
  have hWd : finrank ℝ W = n - k := by rw [finrank_span_sub hT hn _ (tailIdx_inj k hk)]; simp
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_ne_zero_inf hn V W (by omega)
  have hxpos : 0 < ‖x‖ ^ 2 := by positivity
  have hq : inner ℝ (T x) x ≤ hT.eigenvalues hn ⟨k, hk⟩ * ‖x‖ ^ 2 := by
    rw [inner_self_eq_sum hT hn x, norm_sq_eq_sum hT hn x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : k ≤ j.val
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr hj)
    · have h0 := coord_zero_of_mem_span hT hn (tailIdx k hk) hxW (j := j)
        (by rw [mem_range_tailIdx]; exact hj)
      rw [h0]; simp
  have := le_trans (h x hxV) hq
  exact le_of_mul_le_mul_right this hxpos

end minmax

section weyl

variable {T T' : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

/-- Weyl, upper half: if ⟪(T' - T) x, x⟫ ≤ ε ‖x‖² for all x, then λ_k(T') ≤ λ_k(T) + ε -/
theorem weyl_upper (k : ℕ) (hk : k < n) (ε : ℝ) (hE : ∀ x : E, inner ℝ (T' x) x - inner ℝ (T x) x ≤ ε * ‖x‖ ^ 2) :
    hT'.eigenvalues hn ⟨k, hk⟩ ≤ hT.eigenvalues hn ⟨k, hk⟩ + ε := by
  -- W = span of the eigenvectors 0, ..., k-1 of T (dimension k)
  set W := Submodule.span ℝ (Set.range ((hT.eigenvectorBasis hn) ∘ (fun i : Fin k => (⟨i.val, by omega⟩ : Fin n))))
  have hWd : finrank ℝ W ≤ k := by
    rw [finrank_span_sub hT hn]
    · simp
    · intro a b h; simp only [Fin.mk.injEq] at h; exact Fin.ext h
  apply eigenvalue_le_of_orth hT' hn k hk W hWd
  intro x hx
  -- x ⊥ W: the coordinates 0..k-1 of x (in T's eigenbasis) vanish
  have hc : ∀ j : Fin n, j.val < k → (hT.eigenvectorBasis hn).repr x j = 0 := by
    intro j hj
    rw [OrthonormalBasis.repr_apply_apply]
    have hmem : (hT.eigenvectorBasis hn) j ∈ W :=
      Submodule.subset_span ⟨⟨j.val, hj⟩, by simp⟩
    exact Submodule.inner_right_of_mem_orthogonal hmem hx
  have hq : inner ℝ (T x) x ≤ hT.eigenvalues hn ⟨k, hk⟩ * ‖x‖ ^ 2 := by
    rw [inner_self_eq_sum hT hn x, norm_sq_eq_sum hT hn x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val < k
    · rw [hc j hj]; simp
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr (by omega))
  have := hE x
  nlinarith

/-- Weyl: if |⟪(T' - T) x, x⟫| ≤ ε ‖x‖² for all x, then |λ_k(T') - λ_k(T)| ≤ ε -/
theorem weyl (k : ℕ) (hk : k < n) (ε : ℝ) (hE : ∀ x : E, |inner ℝ (T' x) x - inner ℝ (T x) x| ≤ ε * ‖x‖ ^ 2) :
    |hT'.eigenvalues hn ⟨k, hk⟩ - hT.eigenvalues hn ⟨k, hk⟩| ≤ ε := by
  have h1 := weyl_upper hT hT' hn k hk ε (fun x => le_trans (le_abs_self _) (hE x))
  have h2 := weyl_upper hT' hT hn k hk ε (fun x => by
    have := hE x
    rw [abs_sub_comm] at this
    exact le_trans (le_abs_self _) this)
  rw [abs_le]
  constructor <;> linarith

end weyl

end G2Num.Eigen
