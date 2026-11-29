/-
G2Num.CoverProofs: the soundness of the cover check (stmt_coverCheck_sound) and the two concrete covers (stmt_cover4, stmt_cover3),
by the walk invariant and one kernel evaluation of coverCheckZ per list (decide +kernel: Int comparisons at scale 2^80 only).
-/
import G2Num.CoverStmtsL

set_option autoImplicit false

namespace G2Num.Cover

open G2S4a G2Kernel G2Num.Link

theorem pow_split (S e : ℕ) (h : e ≤ S) : (2 : ℝ) ^ S = 2 ^ e * 2 ^ (S - e) := by
  rw [← pow_add, Nat.add_sub_cancel' h]

theorem scale_div (S e n : ℕ) (h : e ≤ S) : ((n : ℝ) * 2 ^ (S - e)) / 2 ^ S = (n : ℝ) / 2 ^ e := by
  rw [pow_split S e h]
  exact mul_div_mul_right (n : ℝ) (2 ^ e) (pow_ne_zero _ two_ne_zero)

theorem loZ_real (S : ℕ) (p : IvB) (h1 : p.j0Exp ≤ S) (h2 : p.hExp ≤ S) :
    ((p.loZ S : ℤ) : ℝ) / 2 ^ S = p.toRC.1 - p.toRC.2 := by
  unfold IvB.loZ IvB.toRC
  push_cast
  rw [sub_div, scale_div S p.j0Exp p.j0Num h1, scale_div S p.hExp p.hNum h2]

theorem hiZ_real (S : ℕ) (p : IvB) (h1 : p.j0Exp ≤ S) (h2 : p.hExp ≤ S) :
    ((p.hiZ S : ℤ) : ℝ) / 2 ^ S = p.toRC.1 + p.toRC.2 := by
  unfold IvB.hiZ IvB.toRC
  push_cast
  rw [add_div, scale_div S p.j0Exp p.j0Num h1, scale_div S p.hExp p.hNum h2]

/-- the walk invariant: below the final reach, a point is below the initial reach or in one of the walked intervals -/
theorem walk_spec (S : ℕ) : ∀ (l : List IvB) (r r' : ℤ), (∀ p ∈ l, p.j0Exp ≤ S ∧ p.hExp ≤ S) → walkZ S l r = some r' →
    ∀ J : ℝ, J ≤ (r' : ℝ) / 2 ^ S →
      J ≤ (r : ℝ) / 2 ^ S ∨ ∃ p ∈ l, p.toRC.1 - p.toRC.2 ≤ J ∧ J ≤ p.toRC.1 + p.toRC.2 := by
  intro l
  induction l with
  | nil =>
    intro r r' _ hw J hJ
    simp only [walkZ, Option.some.injEq] at hw
    subst hw
    exact Or.inl hJ
  | cons p l ih =>
    intro r r' hex hw J hJ
    have hp := hex p (List.mem_cons_self ..)
    have hex' : ∀ q ∈ l, q.j0Exp ≤ S ∧ q.hExp ≤ S := fun q hq => hex q (List.mem_cons_of_mem _ hq)
    unfold walkZ at hw
    by_cases hlo : p.loZ S ≤ r
    · rw [if_pos hlo] at hw
      rcases ih _ _ hex' hw J hJ with h | ⟨q, hq, hq'⟩
      · by_cases hJr : J ≤ (r : ℝ) / 2 ^ S
        · exact Or.inl hJr
        · right
          refine ⟨p, List.mem_cons_self .., ?_, ?_⟩
          · rw [← loZ_real S p hp.1 hp.2]
            have : ((p.loZ S : ℤ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlo
            have h2 : (0 : ℝ) < 2 ^ S := by positivity
            have := div_le_div_of_nonneg_right this h2.le
            linarith
          · rw [← hiZ_real S p hp.1 hp.2]
            have h2 : (0 : ℝ) < 2 ^ S := by positivity
            have hmax : ((max r (p.hiZ S) : ℤ) : ℝ) = max (r : ℝ) ((p.hiZ S : ℤ) : ℝ) := by push_cast; rfl
            rw [hmax, ← max_div_div_right h2.le] at h
            rcases le_max_iff.mp h with h' | h'
            · exact absurd h' hJr
            · exact h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
    · rw [if_neg hlo] at hw
      exact absurd hw (by simp)

theorem coverCheck_sound : stmt_coverCheck_sound := by
  intro S l a b hc
  unfold coverCheckZ at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hall, hw⟩ := hc
  have hex : ∀ p ∈ l, p.j0Exp ≤ S ∧ p.hExp ≤ S := by
    intro p hp
    have := List.all_eq_true.mp hall p hp
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  cases hwk : walkZ S l (a - 1) with
  | none => rw [hwk] at hw; exact absurd hw (by simp)
  | some r =>
    rw [hwk] at hw
    have hbr : b ≤ r := of_decide_eq_true hw
    intro J hJ
    have h2 : (0 : ℝ) < 2 ^ S := by positivity
    have hJr : J ≤ (r : ℝ) / 2 ^ S := by
      have : (b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hbr
      exact le_trans hJ.2 (div_le_div_of_nonneg_right this h2.le)
    rcases walk_spec S l (a - 1) r hex hwk J hJr with h | ⟨q, hq, h1, h2'⟩
    · exfalso
      have : ((a - 1 : ℤ) : ℝ) / 2 ^ S < (a : ℝ) / 2 ^ S := by
        apply div_lt_div_of_pos_right _ h2
        push_cast; linarith
      linarith [hJ.1]
    · exact ⟨q.toRC, List.mem_map_of_mem hq, h1, h2'⟩

/-- monotonicity of a cover in its ends -/
theorem coverOK_mono (ivs : List (ℝ × ℝ)) (a b a' b' : ℝ) (h : CoverOK ivs a b) (ha : a ≤ a') (hb : b' ≤ b) :
    CoverOK ivs a' b' := fun J hJ => h J ⟨le_trans ha hJ.1, le_trans hJ.2 hb⟩

theorem check4 : coverCheckZ 80 coverN4 11968365614184828829591 24255887644747919761304716 = true := by decide +kernel

theorem check3 : coverCheckZ 80 coverN3 11968365614184828829591 24263141199665607536352953 = true := by decide +kernel

theorem cover4_holds : stmt_cover4 := by
  have h := coverCheck_sound _ _ _ _ check4
  refine coverOK_mono _ _ _ _ _ h ?_ ?_
  · norm_num
  · norm_num [stripTop]

theorem cover3_holds : stmt_cover3 := by
  have h := coverCheck_sound _ _ _ _ check3
  refine coverOK_mono _ _ _ _ _ h ?_ ?_
  · norm_num
  · norm_num [stripTop]

#print axioms coverCheck_sound
#print axioms cover4_holds
#print axioms cover3_holds

end G2Num.Cover
