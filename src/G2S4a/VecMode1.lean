/-
G2S4a.VecMode1 (post-freeze; certint6 truncation mode `vec`, UNIF_NOTES 9.24 (2)): helpers for the Combes–Thomas vector
bound at N = 4. Multiplicity one for every admissible label triple and the expansion of x ∈ P_L H in the basis e_s
(from hRecoupling4 (i) for all L); nonnegativity of the replay matrix and the termwise comparison
replayM4(c) ≤ e^{δ(Ψ(s) - Ψ(s'))} replayM4(c e^{2δ·}) (a nonzero term has Ψ(s') - Ψ(s) ≤ 2(a + b), from the triads of the
6j symbols); the sup bound of the weighted vertical weight; G_Q(δ) = e^{-2δ(L+1)} √κ_Q^Δ.
-/
import G2S4a.TriMode

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### Multiplicity one -/

/-- Π_s w = ⟪e_s, w⟫ e_s for w ∈ H and s admissible (hRecoupling4 (i) for all L) -/
theorem mult4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L) (s : Fin 3 → ℕ)
    (ha : adm (s 0) (s 1) (s 2)) (w : Lp ℝ 2 (mu3 4)) (hw : w ∈ Hinv 4) :
    PiS 4 s w = ⟪eS 4 s, w⟫_ℝ • eS 4 s := by
  have h1 := (hR (s 0 + s 1 + s 2)).1 w hw
  have hs : s ∈ admBox (s 0 + s 1 + s 2) := Finset.mem_filter.mpr ⟨mem_box_sum s, ha⟩
  rw [← PiS_PL (by norm_num) (mem_box_sum s) w, h1, map_sum, Finset.sum_eq_single s]
  · rw [map_smul, PiS_eS (by norm_num)]
  · intro s' _ hs'
    rw [map_smul, PiS_eS_ne (by norm_num) (Ne.symm hs'), smul_zero]
  · intro h; exact absurd hs h

/-- x ∈ P_L H is the finite sum Σ_{s ∈ admBox L} ⟪e_s, x⟫ e_s -/
theorem expand_PL (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L) (L : ℕ)
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    x = ∑ s ∈ admBox L, ⟪eS 4 s, x⟫_ℝ • eS 4 s := by
  conv_lhs => rw [← hPx]
  exact (hR L).1 x hx

theorem exists_label_gt {L : ℕ} {s : Fin 3 → ℕ} (hs : s ∉ box L) : L + 1 ≤ s 0 ∨ L + 1 ≤ s 1 ∨ L + 1 ≤ s 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨c0, c1, c2⟩ := hc
  apply hs
  simp only [box, Fintype.mem_piFinset, Finset.mem_range]
  intro τ
  fin_cases τ
  · exact c0
  · exact c1
  · exact c2

theorem box_mono {L L' : ℕ} (h : L ≤ L') {s : Fin 3 → ℕ} (hs : s ∈ box L) : s ∈ box L' := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_range] at hs ⊢
  intro τ
  exact lt_of_lt_of_le (hs τ) (by omega)

/-! ### The replay matrix: nonnegativity and the exponential comparison -/

/-- Ψ(s) = t + h + b -/
def Psi (s : Fin 3 → ℕ) : ℝ := ((s 0 + s 1 + s 2 : ℕ) : ℝ)

/-- c_p e^{2δp} -/
def cexp (c : ℕ → ℝ) (δ : ℝ) (p : ℕ) : ℝ := c p * Real.exp (2 * δ * p)

theorem cexp_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (δ : ℝ) (p : ℕ) : 0 ≤ cexp c δ p :=
  mul_nonneg (hc p) (Real.exp_pos _).le

theorem replayM4_nonneg (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (J : ℝ) (L Lv : ℕ) (cA cB : ℕ → ℝ) (hcA : ∀ p, 0 ≤ cA p) (hcB : ∀ q, 0 ≤ cB q) (s' s : Fin 3 → ℕ) :
    0 ≤ replayM4 sixjSq J L Lv cA cB s' s := by
  unfold replayM4
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hb : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
  have ha : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
  exact mul_nonneg (mul_nonneg (hnn _ _ _ _ _ _) (mul_nonneg hb (hcB b)))
    (mul_nonneg (mul_nonneg (hnn _ _ _ _ _ _) hg) (mul_nonneg ha (hcA a)))

/-- the termwise Combes–Thomas comparison of the replay matrix -/
theorem replayM4_le_exp (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    (J : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (L Lv : ℕ) (cA cB : ℕ → ℝ) (hcA : ∀ p, 0 ≤ cA p) (hcB : ∀ q, 0 ≤ cB q)
    (s' s : Fin 3 → ℕ) :
    replayM4 sixjSq J L Lv cA cB s' s ≤
      Real.exp (δ * (Psi s - Psi s')) * replayM4 sixjSq J L Lv (cexp cA δ) (cexp cB δ) s' s := by
  unfold replayM4
  rw [show ∀ X Y : ℝ, Real.exp (δ * (Psi s - Psi s')) * (X * Y) = X * (Real.exp (δ * (Psi s - Psi s')) * Y) from
    fun X Y => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hb : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
  have ha : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
  by_cases h1 : sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g = 0
  · simp [h1]
  by_cases h2 : sixjSq (s 2) g (s' 0) a (s 0) (s 1) = 0
  · simp [h2]
  obtain ⟨-, -, t3, t4⟩ := htri _ _ _ _ _ _ h1
  obtain ⟨-, -, u3, u4⟩ := htri _ _ _ _ _ _ h2
  obtain ⟨-, -, t3b, -⟩ := t3
  obtain ⟨-, -, -, t4c⟩ := t4
  obtain ⟨-, -, u3b, -⟩ := u3
  obtain ⟨-, -, -, u4c⟩ := u4
  have hnat : s' 0 + s' 1 + s' 2 ≤ s 0 + s 1 + s 2 + 2 * (a + b) := by omega
  have hΨ : Psi s' - Psi s ≤ 2 * ((a : ℝ) + b) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at h
    unfold Psi
    push_cast
    linarith
  have hexp : 1 ≤ Real.exp (δ * (Psi s - Psi s')) * (Real.exp (2 * δ * b) * Real.exp (2 * δ * a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hT : 0 ≤ (sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g * (((b : ℝ) + 1) * cB b)) *
      (sixjSq (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a)) :=
    mul_nonneg (mul_nonneg (hnn _ _ _ _ _ _) (mul_nonneg hb (hcB b)))
      (mul_nonneg (mul_nonneg (hnn _ _ _ _ _ _) hg) (mul_nonneg ha (hcA a)))
  unfold cexp
  calc (sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g * (((b : ℝ) + 1) * cB b)) *
        (sixjSq (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a))
      = 1 * ((sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g * (((b : ℝ) + 1) * cB b)) *
        (sixjSq (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a))) := (one_mul _).symm
    _ ≤ (Real.exp (δ * (Psi s - Psi s')) * (Real.exp (2 * δ * b) * Real.exp (2 * δ * a))) *
        ((sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g * (((b : ℝ) + 1) * cB b)) *
        (sixjSq (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a))) :=
        mul_le_mul_of_nonneg_right hexp hT
    _ = Real.exp (δ * (Psi s - Psi s')) * ((sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g *
          (((b : ℝ) + 1) * (cB b * Real.exp (2 * δ * b)))) *
        (sixjSq (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * (cA a * Real.exp (2 * δ * a))))) := by
        ring

/-! ### The weighted vertical weight and G_Q -/

theorem abs_vertSum_le (hN : 2 ≤ N) (A : ℕ) (c : ℕ → ℝ) (hc : ∀ p, 0 ≤ c p) (x y : Sph N) :
    |∑ a ∈ Finset.range (A + 1), c a * zonal N a x y| ≤ ∑ a ∈ Finset.range (A + 1), c a * dConc N a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hc a)]
  exact mul_le_mul_of_nonneg_left (abs_zonal_le hN a x y) (hc a)

theorem norm_mop_vertC_le (hN : 2 ≤ N) (A : ℕ) (cA cB : ℕ → ℝ) (hcA : ∀ p, 0 ≤ cA p) (hcB : ∀ q, 0 ≤ cB q)
    (ΛA ΛB : ℝ) (hΛA : ∑ p ∈ Finset.range (A + 1), cA p * dConc N p ≤ ΛA)
    (hΛB : ∑ q ∈ Finset.range (A + 1), cB q * dConc N q ≤ ΛB) :
    ‖mop (mu3 N) (vertC N A cA cB)‖ ≤ ΛA * ΛB := by
  have hA0 : 0 ≤ ∑ p ∈ Finset.range (A + 1), cA p * dConc N p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hcA p) (dConc_pos_S1 hN p).le
  have hB0 : 0 ≤ ∑ q ∈ Finset.range (A + 1), cB q * dConc N q :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hcB q) (dConc_pos_S1 hN q).le
  have hΛA0 : 0 ≤ ΛA := hA0.trans hΛA
  have hΛB0 : 0 ≤ ΛB := hB0.trans hΛB
  refine (norm_mop_le _).trans ((ContinuousMap.norm_le _ (mul_nonneg hΛA0 hΛB0)).mpr fun x => ?_)
  rw [vertC_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((abs_vertSum_le hN A cA hcA _ _).trans hΛA) ((abs_vertSum_le hN A cB hcB _ _).trans hΛB)
    (abs_nonneg _) hΛA0

/-- G_Q(δ) = e^{-2δ(L+1)} √κ_Q^Δ (certint6: k_{L+1}^{1/2} e^{-δ(L+1)} max_{a+b=L+1} (k_a k_b)^{1/2} e^{-δ(a+b)}) -/
def GQ (N : ℕ) (J δ : ℝ) (L : ℕ) : ℝ := Real.exp (-(2 * δ * ((L : ℝ) + 1))) * Real.sqrt (kapQtri N J L)

theorem GQ_nonneg (N : ℕ) (J δ : ℝ) (L : ℕ) : 0 ≤ GQ N J δ L :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem Psi_ge_of_not_box (L : ℕ) (s : Fin 3 → ℕ) (hs : s ∉ box L) (ha : adm (s 0) (s 1) (s 2)) :
    2 * ((L : ℝ) + 1) ≤ Psi s := by
  obtain ⟨-, h01, h02, h03⟩ := ha
  have hex := exists_label_gt hs
  have hnat : 2 * (L + 1) ≤ s 0 + s 1 + s 2 := by omega
  unfold Psi
  exact_mod_cast hnat

/-- √k_s e^{-δΨ(s)} ≤ G_Q(δ) on the admissible states above the cutoff -/
theorem GQ_bound (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (s : Fin 3 → ℕ) (hs : s ∉ box L)
    (ha : adm (s 0) (s 1) (s 2)) : Real.sqrt (kS N J s) * Real.exp (-(δ * Psi s)) ≤ GQ N J δ L := by
  have h1 : Real.sqrt (kS N J s) ≤ Real.sqrt (kapQtri N J L) := Real.sqrt_le_sqrt (kS_le_kapQtri hN hJ L s hs ha)
  have h2 : Real.exp (-(δ * Psi s)) ≤ Real.exp (-(2 * δ * ((L : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have := Psi_ge_of_not_box L s hs ha
    nlinarith
  unfold GQ
  calc Real.sqrt (kS N J s) * Real.exp (-(δ * Psi s)) ≤
        Real.sqrt (kapQtri N J L) * Real.exp (-(2 * δ * ((L : ℝ) + 1))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = Real.exp (-(2 * δ * ((L : ℝ) + 1))) * Real.sqrt (kapQtri N J L) := mul_comm _ _

end G2S4a
