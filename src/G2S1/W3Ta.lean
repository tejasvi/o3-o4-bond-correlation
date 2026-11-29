/-
G2S1.W3Ta (W3f;: the parts of Crit N J 0 other than (C4), (C5) and (C7): (C1) from the
order of the eigenvalues and the parity of φ_3, (C2) from Lemma A.2(b) and (E0), (C3) from (E5), (C6) vacuous at m0 = 0.
The identity of the concrete mode data for every J > 0 (the proof of hStripIdentity_conc, which uses only J > 0), and
hWeak from Crit N J 0 on (0, 1/100]: the case analysis of the kernel's stripD_thm, with the corner replacement replace_end,
crit_regular with criterion_thm for the regular pairs, and crit_column for the two vertical edges of an interior column.
-/
import G2S1.W3F0f

set_option autoImplicit false

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

variable {N : ℕ}

theorem C1_holds (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C1 N J := by
  have hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m := by
    rcases hN with rfl | rfl
    · exact lam_dec3 hJ hJ1
    · exact lam_dec4 hJ hJ1
  exact ⟨hdec 0 (by norm_num), hdec 1 (by norm_num), hdec 2 (by norm_num), hdec 3 (by norm_num),
    (errE0_parity hN hJ hJ1).2.2.1⟩

theorem C2_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C2 4 J := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨-, -, -, h4⟩ := lemA2_b hJ hJ1 hM
  obtain ⟨kE1, -⟩ := kapE_bounds hJ hJ1
  obtain ⟨-, lk, -⟩ := errE0_lam (N := 4) (Or.inr rfl) hJ hJ1 hM
  have e1 : |lam 4 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 4 * J ^ 6 := lk 1 (by decide)
  have e2 : |lam 4 J 3 - hM.eigenvalues finrank_euclideanSpace_fin 2| ≤ cLam 4 * J ^ 6 := lk 2 (by decide)
  have e3 : |lam 4 J 4 - hM.eigenvalues finrank_euclideanSpace_fin 3| ≤ cLam 4 * J ^ 6 := lk 3 (by decide)
  rw [cLam_4, abs_le] at e1 e2 e3
  obtain ⟨e1a, -⟩ := e1
  obtain ⟨-, e2b⟩ := e2
  obtain ⟨e3a, -⟩ := e3
  have hk := mul_le_mul_of_nonneg_right kE1 (by positivity : (0 : ℝ) ≤ 12 / 100 * J ^ 2)
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have p4 : 0 < J ^ 4 := by positivity
  show 0 < lam 4 J 2 + lam 4 J 4 - 2 * lam 4 J 3
  linarith

theorem C2_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C2 3 J := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hM := Mw_isSymmetric hN hJ
  obtain ⟨-, -, -, h4⟩ := lemA2_N3_b hJ hJ1 hM
  obtain ⟨kE1, -⟩ := kapE_bounds3 hJ hJ1
  obtain ⟨-, lk, -⟩ := errE0_lam (N := 3) (Or.inl rfl) hJ hJ1 hM
  have e1 : |lam 3 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 3 * J ^ 6 := lk 1 (by decide)
  have e2 : |lam 3 J 3 - hM.eigenvalues finrank_euclideanSpace_fin 2| ≤ cLam 3 * J ^ 6 := lk 2 (by decide)
  have e3 : |lam 3 J 4 - hM.eigenvalues finrank_euclideanSpace_fin 3| ≤ cLam 3 * J ^ 6 := lk 3 (by decide)
  rw [cLam_3, abs_le] at e1 e2 e3
  obtain ⟨e1a, -⟩ := e1
  obtain ⟨-, e2b⟩ := e2
  obtain ⟨e3a, -⟩ := e3
  have hk := mul_le_mul_of_nonneg_right kE1 (by positivity : (0 : ℝ) ≤ 1999 / 10000 * J ^ 2)
  have k6 : J ^ 6 ≤ 1 / 10000 * J ^ 4 := jstep hJ hJ1 4
  have p4 : 0 < J ^ 4 := by positivity
  show 0 < lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3
  linarith

theorem C3_holds (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : C3 N J := by
  obtain ⟨s2, s3, s4, hs2, hs3, hs4, hE⟩ := errE5 hN hJ hJ1
  have hu : 0 < unitN N J := lt_of_lt_of_le (by positivity) (unitN_ge hN hJ)
  have hcD : cDel N * J ≤ 4 / 10 * J := mul_le_mul_of_nonneg_right (by rcases hN with rfl | rfl <;> norm_num [cDel]) hJ.le
  have hcH : cDelH N * J ≤ 24 / 100 * J :=
    mul_le_mul_of_nonneg_right (by rcases hN with rfl | rfl <;> norm_num [cDelH]) hJ.le
  have hr2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by norm_num))
  have pos : ∀ x : ℝ, 0 < x / unitN N J → 0 < x := fun x h => (div_pos_iff_of_pos_right hu).mp h
  have neg : ∀ x : ℝ, x / unitN N J < 0 → x < 0 := fun x h => by
    by_contra hc
    exact absurd h (not_lt.mpr (div_nonneg (not_lt.mp hc) hu.le))
  have tb : ∀ (ty : EType) (i : ℕ), (ty.isTop ∨ ty.isBot) →
      0 < s2 * ahat N J ty i 2 ∧ 0 < s4 * ahat N J ty i 4 := fun ty i h => by
    obtain ⟨a, b, -⟩ := (hE ty i).1 h
    rw [abs_le] at a b
    exact ⟨pos _ (by linarith [a.1]), pos _ (by linarith [b.1])⟩
  have top : ∀ (ty : EType) (i : ℕ), ty.isTop → 0 < s3 * ahat N J ty i 3 := fun ty i h => by
    have c := (hE ty i).2.1 h
    rw [abs_le] at c
    exact pos _ (by linarith [c.1])
  have bot : ∀ (ty : EType) (i : ℕ), ty.isBot → s3 * ahat N J ty i 3 < 0 := fun ty i h => by
    have c := (hE ty i).2.2.1 h
    rw [abs_le] at c
    exact neg _ (by linarith [c.2])
  refine ⟨s2, s3, s4, hs2, hs3, hs4, fun ty i => ?_⟩
  cases ty with
  | t => exact ⟨(tb EType.t i (Or.inl trivial)).1, (tb EType.t i (Or.inl trivial)).2, top EType.t i, fun h => (h : False).elim,
      fun h => absurd h (by decide)⟩
  | a => exact ⟨(tb EType.a i (Or.inl trivial)).1, (tb EType.a i (Or.inl trivial)).2, top EType.a i, fun h => (h : False).elim,
      fun h => absurd h (by decide)⟩
  | bb => exact ⟨(tb EType.bb i (Or.inr trivial)).1, (tb EType.bb i (Or.inr trivial)).2, fun h => (h : False).elim, bot _ i,
      fun h => absurd h (by decide)⟩
  | b => exact ⟨(tb EType.b i (Or.inr trivial)).1, (tb EType.b i (Or.inr trivial)).2, fun h => (h : False).elim, bot _ i,
      fun h => absurd h (by decide)⟩
  | h =>
    obtain ⟨a, b, c⟩ := (hE EType.h i).2.2.2 rfl
    rw [abs_le] at a b
    exact ⟨pos _ (by linarith [a.1]), pos _ (by linarith [b.1]), fun h => (h : False).elim, fun h => (h : False).elim,
      fun _ => c⟩

theorem C6_zero {J : ℝ} : C6 N J 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- H10's identity for the concrete mode data at every J > 0 (as hStripIdentity_conc) -/
theorem identity_conc (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (n : ℕ) (hn : 3 ≤ n) (e f : Sym2 (Fin 3 × Fin n))
    (he : e ∈ (strip n).edgeSet) (hf : f ∈ (strip n).edgeSet) (hef : e ≠ f) (hreg : regularPair n e f) :
    (mdConc N n J e f).cov = gibbsCov N (strip n) (uniform J) (bond e) (bond f) ∧ (mdConc N n J e f).identity := by
  obtain ⟨d0, hd0v, hd0⟩ := regular_decomp n hn e f he hf hef hreg
  unfold mdConc
  by_cases h : ∃ d : PairD, d.valid ∧ RegDecomp n e f d
  · rw [dif_pos h]
    obtain ⟨hv, hd⟩ := Classical.choose_spec h
    obtain ⟨hZ, hcov⟩ := decomp_facts hN hJ n e f _ hv hd
    exact ⟨rfl, modeData_identity hN hJ _ _ hZ hcov⟩
  · have h' : ∃ d : PairD, d.valid ∧ RegDecomp n f e d := by
      rcases hd0 with hd0 | hd0
      · exact absurd ⟨d0, hd0v, hd0⟩ h
      · exact ⟨d0, hd0v, hd0⟩
    rw [dif_neg h, dif_pos h']
    obtain ⟨hv, hd⟩ := Classical.choose_spec h'
    obtain ⟨hZ, hcov⟩ := decomp_facts hN hJ n f e _ hv hd
    rw [gibbsCov_comm] at hcov
    exact ⟨rfl, modeData_identity hN hJ _ _ hZ hcov⟩

/-- hWeak from Crit N J 0 on (0, 1/100] (the case analysis of stripD_thm) -/
theorem hWeak_of_crit (hN : N = 3 ∨ N = 4) (hC : ∀ J : ℝ, 0 < J → J ≤ 1 / 100 → Crit N J 0) : hWeak N := by
  intro n hn J hJ0 hJs e he f hf hef hsc
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> norm_num
  have hS := hSphereIso_holds N
  have hCJ := hC J hJ0 hJs
  have hreg : ∀ e' ∈ (strip n).edgeSet, ∀ f' ∈ (strip n).edgeSet, e' ≠ f' → regularPair n e' f' →
      0 < gibbsCov N (strip n) (uniform J) (bond e') (bond f') := by
    intro e' he' f' hf' hne hr
    obtain ⟨hcv, hid⟩ := identity_conc hN2 hJ0 n hn e' f' he' hf' hne hr
    have hc := crit_regular hN2 hJ0 0 hCJ n hn e' f' he' hf' hne hr
    have hpos := criterion_thm (mdConc N n J e' f') 0 hid hc.1 hc.2
    rwa [hcv] at hpos
  by_cases hev : endVertical n e
  · obtain ⟨h, hh, hhf, hhv, hhsc, hhcol, hcov⟩ := replace_end hS hn J hev hsc
    rw [hcov]
    by_cases hfv : endVertical n f
    · have hsc' : ¬ seriesCorner n f h := fun ⟨c, hc, h1, h2⟩ => hhsc ⟨c, hc, h2, h1⟩
      obtain ⟨h', hh', hh'h, hh'v, -, -, hcov'⟩ := replace_end hS hn J hfv hsc'
      rw [gibbsCov_comm, hcov', gibbsCov_comm]
      exact hreg h hh h' hh' (Ne.symm hh'h) ⟨(hhcol h').1, hhv, hh'v⟩
    · exact hreg h hh f hf hhf ⟨(hhcol f).1, hhv, hfv⟩
  · by_cases hfv : endVertical n f
    · have hsc' : ¬ seriesCorner n f e := fun ⟨c, hc, h1, h2⟩ => hsc ⟨c, hc, h2, h1⟩
      obtain ⟨h, hh, hhe, hhv, -, hhcol, hcov⟩ := replace_end hS hn J hfv hsc'
      rw [gibbsCov_comm, hcov, gibbsCov_comm]
      exact hreg e he h hh (Ne.symm hhe) ⟨(hhcol e).2, hev, hhv⟩
    · by_cases hsame : sameColumn n e f
      · apply crit_column hN2 hJ0 0 hCJ n e f
        obtain ⟨j, hj⟩ := hsame
        have hjv : e = vUp j ∨ e = vDown j := by
          rcases hj with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        refine ⟨j, ?_, ?_, hj⟩
        · by_contra h0
          exact hev ⟨j, Or.inl (by omega), hjv⟩
        · by_contra h1
          exact hev ⟨j, Or.inr (by omega), hjv⟩
      · exact hreg e he f hf hef ⟨hsame, hev, hfv⟩

end G2S1W
