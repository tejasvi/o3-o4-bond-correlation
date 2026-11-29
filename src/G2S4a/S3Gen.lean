/-
G2S4a.S3Gen (post-freeze; the generic part of cert stage S3). Four frames of a symmetric operator with
residual radii R_a, ordered disjoint Weinstein intervals, the eigenvalues of index ≥ 4 below every interval, and gaps δ_a: then
the dimension is at least 4, frame a localizes the eigenvalue of index a (Weinstein, antitone_match) to R_a²/δ_a (Temple with the
gap), and every other eigenvalue is at distance ≥ δ_a from ρ_a.
-/
import G2S4a.GenLA3

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace G2S4a

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- ★ the generic S3: matching of four frames with the eigenvalues 0-3, Temple with the gaps -/
theorem s3_gen {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (v : Fin 4 → E) (hv : ∀ a, v a ≠ 0) (R δ : Fin 4 → ℝ) (B : ℝ)
    (hR : ∀ a, ‖T (v a) - (⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2) • v a‖ / ‖v a‖ ≤ R a)
    (hord : ∀ a b : Fin 4, a < b →
      ⟪v b, T (v b)⟫_ℝ / ‖v b‖ ^ 2 + R b < ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2 - R a)
    (hbelow : ∀ i : Fin n, 4 ≤ (i : ℕ) → hT.eigenvalues hn i ≤ B)
    (hB : ∀ a, B < ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2 - R a)
    (hδ : ∀ a, 0 < δ a)
    (hδ1 : ∀ a b, a ≠ b → δ a ≤ |⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2 - ⟪v b, T (v b)⟫_ℝ / ‖v b‖ ^ 2| - R b)
    (hδ2 : ∀ a, δ a ≤ ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2 - B) :
    ∃ h4 : 4 ≤ n, ∀ a : Fin 4,
      |hT.eigenvalues hn ⟨a, lt_of_lt_of_le a.isLt h4⟩ - ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2| ≤ R a ^ 2 / δ a ∧
      ∀ i : Fin n, (i : ℕ) ≠ a → δ a ≤ |hT.eigenvalues hn i - ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2| := by
  -- Weinstein
  have hex : ∀ a, ∃ i, |hT.eigenvalues hn i - ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2| ≤ R a := fun a => by
    obtain ⟨i, hi⟩ := exists_eigenvalue_near hn hT (v a) (hv a) (⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2)
    exact ⟨i, hi.trans (hR a)⟩
  choose idx hidx using hex
  have hsep : ∀ a b : Fin 4, a < b → idx a ≠ idx b := by
    intro a b hab he
    have h1 := hidx a
    have h2 := hidx b
    rw [he] at h1
    have h3 := hord a b hab
    rw [abs_le] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hinj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hsep a b h hab
    · exact hsep b a h hab.symm
  have h4 : 4 ≤ n := by simpa using Fintype.card_le_of_injective idx hinj
  have hmatch : ∀ a : Fin 4,
      |hT.eigenvalues hn ⟨a, lt_of_lt_of_le a.isLt h4⟩ - ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2| ≤ R a :=
    antitone_match (hT.eigenvalues hn) (hT.eigenvalues_antitone hn) h4
      (fun a => ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2) R hord (fun a => ⟨idx a, hidx a⟩)
      (fun i hi a => lt_of_le_of_lt (hbelow i hi) (hB a))
  refine ⟨h4, fun a => ?_⟩
  have hgap : ∀ i : Fin n, (i : ℕ) ≠ a → δ a ≤ |hT.eigenvalues hn i - ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2| := by
    intro i hia
    by_cases hi4 : (i : ℕ) < 4
    · have hba : (⟨i, hi4⟩ : Fin 4) ≠ a := fun h => hia (by rw [← h])
      have hb := hmatch ⟨i, hi4⟩
      have he : (⟨(⟨i, hi4⟩ : Fin 4), lt_of_lt_of_le (⟨i, hi4⟩ : Fin 4).isLt h4⟩ : Fin n) = i := Fin.ext rfl
      rw [he] at hb
      have h1 := hδ1 a ⟨i, hi4⟩ (Ne.symm hba)
      have htri : |⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2 - ⟪v ⟨i, hi4⟩, T (v ⟨i, hi4⟩)⟫_ℝ / ‖v ⟨i, hi4⟩‖ ^ 2| ≤
          |hT.eigenvalues hn i - ⟪v a, T (v a)⟫_ℝ / ‖v a‖ ^ 2| +
            |hT.eigenvalues hn i - ⟪v ⟨i, hi4⟩, T (v ⟨i, hi4⟩)⟫_ℝ / ‖v ⟨i, hi4⟩‖ ^ 2| := by
        rw [abs_sub_comm (hT.eigenvalues hn i)]
        exact abs_sub_le _ _ _
      linarith
    · have hbi := hbelow i (by omega)
      have h2 := hδ2 a
      rw [abs_sub_comm]
      exact le_trans h2 (le_trans (by linarith) (le_abs_self _))
  exact ⟨temple_gap hn hT (v a) (hv a) ⟨a, lt_of_lt_of_le a.isLt h4⟩ (hδ a) (hR a) (hmatch a)
    (fun i hi => hgap i (fun h => hi (Fin.ext h))), hgap⟩

end G2S4a
