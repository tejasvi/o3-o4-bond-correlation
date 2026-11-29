/-
G2S4a.VecMode2 (post-freeze; certint6 truncation mode `vec`, UNIF_NOTES 9.24 (2) and 9.27): the Combes–Thomas vector
bound at N = 4. For x ∈ P_L H and δ ≥ 0,
  ‖Q_L K^{1/2} B K^{1/2} x‖ ≤ G_Q(δ) Λ_A Λ_B ‖e^{δΨ} K^{1/2} x‖,   ‖e^{δΨ} K^{1/2} x‖² = Σ_{s ∈ admBox L} e^{2δΨ(s)} k_s ⟪e_s, x⟫²,
for B = V, XV, YV, XYV (T, T_X, T_Y, T_XY), where Λ_A, Λ_B bound the partial sums of Σ_p c_p e^{2δp} d_p of the two vertical
coefficient sequences; and the R-weighted version (R_τ K^{1/2} in place of the left K^{1/2}). Conditional on hRecoupling4
for all L and on the two properties of the 6j parameter (nonnegative; zero off the triads).
Proof: on a finite set F of output states, choose L' with F ∪ admBox L ⊆ admBox L'; the entries of K^{1/2} B K^{1/2} are the
replay matrix (hRecoupling4 (iii) and (ii) at L'), whose termwise comparison with the e^{2δ·}-weighted matrix is
`replayM4_le_exp`; the weighted matrix is the compression of the multiplication by a vertical weight of sup norm ≤ Λ_A Λ_B,
so Bessel over F closes the bound; the full norm is the limit over F (multiplicity one).
-/
import G2S4a.VecMode1

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-- z = Σ_{s ∈ admBox L} e^{δΨ(s)} √k_s |⟪e_s, x⟫| e_s -/
def zvec (J δ : ℝ) (L : ℕ) (x : Lp ℝ 2 (mu3 4)) : Lp ℝ 2 (mu3 4) :=
  ∑ s ∈ admBox L, (Real.exp (δ * Psi s) * Real.sqrt (kS 4 J s) * |⟪eS 4 s, x⟫_ℝ|) • eS 4 s

theorem norm_eS4 {s : Fin 3 → ℕ} (ha : adm (s 0) (s 1) (s 2)) : ‖eS 4 s‖ = 1 :=
  norm_eS s (Theta4_pos_of_adm s ha).ne'

theorem kS_pos4 {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) : 0 < kS 4 J s := by
  unfold kS
  exact Finset.prod_pos fun τ _ => kConc_pos (by norm_num) _ hJ

theorem norm_sq_zvec {J : ℝ} (hJ : 0 < J) (δ : ℝ) (L : ℕ) (x : Lp ℝ 2 (mu3 4)) :
    ‖zvec J δ L x‖ ^ 2 = ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2 := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have horth : ∀ i ∈ admBox L, ∀ j ∈ admBox L, i ≠ j →
      ⟪(Real.exp (δ * Psi i) * Real.sqrt (kS 4 J i) * |⟪eS 4 i, x⟫_ℝ|) • eS 4 i,
        (Real.exp (δ * Psi j) * Real.sqrt (kS 4 J j) * |⟪eS 4 j, x⟫_ℝ|) • eS 4 j⟫_ℝ = 0 := by
    intro i _ j _ hij
    rw [real_inner_smul_left, real_inner_smul_right, inner_eS_of_ne h4 hij, mul_zero, mul_zero]
  rw [zvec, norm_sq_sum_orth (admBox L) _ horth]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hk := kS_nonneg h4 hJ.le s
  have he : Real.exp (δ * Psi s) ^ 2 = Real.exp (2 * δ * Psi s) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [norm_smul, norm_eS4 (Finset.mem_filter.mp hs).2, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    Real.sq_sqrt hk, sq_abs, he]

/-- vertMat = √k_s' √k_s ⟪e_s', mop(vertC) e_s⟫ -/
theorem vertMat_eq {J : ℝ} (hJ : 0 < J) (A : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) :
    vertMat 4 J A cA cB s' s =
      Real.sqrt (kS 4 J s') * Real.sqrt (kS 4 J s) * ⟪eS 4 s', mop (mu3 4) (vertC 4 A cA cB) (eS 4 s)⟫_ℝ := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  unfold vertMat
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← sa_inner _ (Khalf_isSelfAdjoint h4 hJ), Khalf_eS h4 hJ, Khalf_eS h4 hJ, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- ★ the Combes–Thomas estimate on a finite set F of admissible output states above the cutoff -/
theorem vec_core (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (cA cB : ℕ → ℝ) (hcA : ∀ p, 0 ≤ cA p) (hcB : ∀ q, 0 ≤ cB q)
    (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hOp : ∀ L', ∀ s ∈ admBox L', ∀ s' ∈ admBox L', ⟪eS 4 s', Op (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L') cA cB s' s)
    (ΛA ΛB : ℝ) (hΛA : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp cA δ p * dConc 4 p ≤ ΛA)
    (hΛB : ∀ A, ∑ q ∈ Finset.range (A + 1), cexp cB δ q * dConc 4 q ≤ ΛB)
    (ω : (Fin 3 → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hωM : ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) → |ω s| * (Real.sqrt (kS 4 J s) * Real.exp (-(δ * Psi s))) ≤ M)
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ s ∈ F, s ∉ box L ∧ adm (s 0) (s 1) (s 2)) :
    ∑ s' ∈ F, (ω s' * ⟪eS 4 s', Op x⟫_ℝ) ^ 2 ≤
      (M * (ΛA * ΛB)) ^ 2 * ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2 := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  -- a box containing F and box L
  obtain ⟨L', hL'⟩ : ∃ L', L' = L + ∑ s'' ∈ F, (s'' 0 + s'' 1 + s'' 2) := ⟨_, rfl⟩
  have hFL' : ∀ s' ∈ F, s' ∈ admBox L' := by
    intro s' hs'
    have h1 : s' 0 + s' 1 + s' 2 ≤ ∑ s'' ∈ F, (s'' 0 + s'' 1 + s'' 2) :=
      Finset.single_le_sum (f := fun s'' : Fin 3 → ℕ => s'' 0 + s'' 1 + s'' 2) (fun _ _ => Nat.zero_le _) hs'
    exact Finset.mem_filter.mpr ⟨box_mono (by omega) (mem_box_sum s'), (hF s' hs').2⟩
  have hLL' : ∀ s ∈ admBox L, s ∈ admBox L' := by
    intro s hs
    obtain ⟨hb, ha⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨box_mono (by omega) hb, ha⟩
  -- the comparison operator and vector
  obtain ⟨W, hW⟩ : ∃ W, W = mop (mu3 4) (vertC 4 (2 * L') (cexp cA δ) (cexp cB δ)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = zvec J δ L x := ⟨_, rfl⟩
  have hWnorm : ‖W‖ ≤ ΛA * ΛB := by
    rw [hW]
    exact norm_mop_vertC_le h4 (2 * L') _ _ (cexp_nonneg hcA δ) (cexp_nonneg hcB δ) ΛA ΛB (hΛA _) (hΛB _)
  have hxe := expand_PL sixjSq hR L x hx hPx
  have hkpos : ∀ s, 0 < Real.sqrt (kS 4 J s) := fun s => Real.sqrt_pos.mpr (kS_pos4 hJ s)
  -- the bound for one output state
  have hkey : ∀ s' ∈ F, (ω s' * ⟪eS 4 s', Op x⟫_ℝ) ^ 2 ≤ M ^ 2 * ⟪eS 4 s', W z⟫_ℝ ^ 2 := by
    intro s' hs'
    have hs'L' := hFL' s' hs'
    have hent : ∀ s ∈ admBox L, ⟪eS 4 s', Op (eS 4 s)⟫_ℝ = replayM4 sixjSq J L' (2 * L') cA cB s' s := by
      intro s hs
      rw [hOp L' s (hLL' s hs) s' hs'L']
      exact (hR L').2.1 J hJ (2 * L') cA cB s (hLL' s hs) s' hs'L'
    have hentW : ∀ s ∈ admBox L, Real.sqrt (kS 4 J s') * Real.sqrt (kS 4 J s) * ⟪eS 4 s', W (eS 4 s)⟫_ℝ =
        replayM4 sixjSq J L' (2 * L') (cexp cA δ) (cexp cB δ) s' s := by
      intro s hs
      rw [hW, ← vertMat_eq hJ]
      exact (hR L').2.1 J hJ (2 * L') _ _ s (hLL' s hs) s' hs'L'
    have hWe0 : ∀ s ∈ admBox L, 0 ≤ ⟪eS 4 s', W (eS 4 s)⟫_ℝ := by
      intro s hs
      have h1 := replayM4_nonneg sixjSq hnn J L' (2 * L') _ _ (cexp_nonneg hcA δ) (cexp_nonneg hcB δ) s' s
      rw [← hentW s hs] at h1
      exact le_of_mul_le_mul_left (by rwa [mul_zero]) (mul_pos (hkpos s') (hkpos s))
    have hOpx : ⟪eS 4 s', Op x⟫_ℝ = ∑ s ∈ admBox L, ⟪eS 4 s, x⟫_ℝ * replayM4 sixjSq J L' (2 * L') cA cB s' s := by
      conv_lhs => rw [hxe]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [map_smul, real_inner_smul_right, hent s hs]
    have hWz : ⟪eS 4 s', W z⟫_ℝ = ∑ s ∈ admBox L,
        (Real.exp (δ * Psi s) * Real.sqrt (kS 4 J s) * |⟪eS 4 s, x⟫_ℝ|) * ⟪eS 4 s', W (eS 4 s)⟫_ℝ := by
      rw [hz, zvec, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, real_inner_smul_right]
    have hbound : |⟪eS 4 s', Op x⟫_ℝ| ≤ Real.sqrt (kS 4 J s') * Real.exp (-(δ * Psi s')) * ⟪eS 4 s', W z⟫_ℝ := by
      rw [hOpx, hWz, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [abs_mul, abs_of_nonneg (replayM4_nonneg sixjSq hnn J L' (2 * L') cA cB hcA hcB s' s)]
      have h1 := replayM4_le_exp sixjSq hnn htri J hδ L' (2 * L') cA cB hcA hcB s' s
      rw [← hentW s hs] at h1
      calc |⟪eS 4 s, x⟫_ℝ| * replayM4 sixjSq J L' (2 * L') cA cB s' s ≤
            |⟪eS 4 s, x⟫_ℝ| * (Real.exp (δ * (Psi s - Psi s')) *
              (Real.sqrt (kS 4 J s') * Real.sqrt (kS 4 J s) * ⟪eS 4 s', W (eS 4 s)⟫_ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = Real.sqrt (kS 4 J s') * Real.exp (-(δ * Psi s')) *
            ((Real.exp (δ * Psi s) * Real.sqrt (kS 4 J s) * |⟪eS 4 s, x⟫_ℝ|) * ⟪eS 4 s', W (eS 4 s)⟫_ℝ) := by
            rw [show δ * (Psi s - Psi s') = δ * Psi s + -(δ * Psi s') by ring, Real.exp_add]
            ring
    have hWz0 : 0 ≤ ⟪eS 4 s', W z⟫_ℝ := by
      rw [hWz]
      exact Finset.sum_nonneg fun s hs =>
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (abs_nonneg _)) (hWe0 s hs)
    obtain ⟨hs'b, hs'a⟩ := hF s' hs'
    have hω := hωM s' hs'b hs'a
    have h2 : |ω s' * ⟪eS 4 s', Op x⟫_ℝ| ≤ M * ⟪eS 4 s', W z⟫_ℝ := by
      rw [abs_mul]
      calc |ω s'| * |⟪eS 4 s', Op x⟫_ℝ| ≤
            |ω s'| * (Real.sqrt (kS 4 J s') * Real.exp (-(δ * Psi s')) * ⟪eS 4 s', W z⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
        _ = (|ω s'| * (Real.sqrt (kS 4 J s') * Real.exp (-(δ * Psi s')))) * ⟪eS 4 s', W z⟫_ℝ := by ring
        _ ≤ M * ⟪eS 4 s', W z⟫_ℝ := mul_le_mul_of_nonneg_right hω hWz0
    calc (ω s' * ⟪eS 4 s', Op x⟫_ℝ) ^ 2 = |ω s' * ⟪eS 4 s', Op x⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (M * ⟪eS 4 s', W z⟫_ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = M ^ 2 * ⟪eS 4 s', W z⟫_ℝ ^ 2 := by ring
  -- Bessel over F
  have hbess : ∑ s' ∈ F, ⟪eS 4 s', W z⟫_ℝ ^ 2 ≤ ‖W z‖ ^ 2 := by
    calc ∑ s' ∈ F, ⟪eS 4 s', W z⟫_ℝ ^ 2 ≤ ∑ s' ∈ F, ‖PiS 4 s' (W z)‖ ^ 2 := by
          refine Finset.sum_le_sum fun s' hs' => ?_
          have he : ⟪eS 4 s', W z⟫_ℝ = ⟪eS 4 s', PiS 4 s' (W z)⟫_ℝ := by
            rw [← sa_inner _ (PiS_isSelfAdjoint s'), PiS_eS h4]
          rw [he]
          have hcs := abs_real_inner_le_norm (eS 4 s') (PiS 4 s' (W z))
          rw [norm_eS4 (hF s' hs').2, one_mul] at hcs
          calc ⟪eS 4 s', PiS 4 s' (W z)⟫_ℝ ^ 2 = |⟪eS 4 s', PiS 4 s' (W z)⟫_ℝ| ^ 2 := (sq_abs _).symm
            _ ≤ ‖PiS 4 s' (W z)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ ≤ ‖W z‖ ^ 2 := sum_norm_sq_PiS_le h4 F (W z)
  have hWz_norm : ‖W z‖ ≤ ΛA * ΛB * ‖z‖ := W.le_of_opNorm_le hWnorm z
  have hz2 : ‖z‖ ^ 2 = ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2 := by
    rw [hz]; exact norm_sq_zvec hJ δ L x
  calc ∑ s' ∈ F, (ω s' * ⟪eS 4 s', Op x⟫_ℝ) ^ 2 ≤ ∑ s' ∈ F, M ^ 2 * ⟪eS 4 s', W z⟫_ℝ ^ 2 :=
        Finset.sum_le_sum hkey
    _ = M ^ 2 * ∑ s' ∈ F, ⟪eS 4 s', W z⟫_ℝ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ M ^ 2 * ‖W z‖ ^ 2 := mul_le_mul_of_nonneg_left hbess (sq_nonneg _)
    _ ≤ M ^ 2 * (ΛA * ΛB * ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hWz_norm 2) (sq_nonneg _)
    _ = (M * (ΛA * ΛB)) ^ 2 * ‖z‖ ^ 2 := by ring
    _ = _ := by rw [hz2]

/-- the squared norm of Q_L A v, A = Σ ω_s √k_s Π_s, as a sum over the admissible output states (multiplicity one) -/
theorem hasSum_QL_out (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L) {J : ℝ} (hJ : 0 < J)
    (L : ℕ) (ω : (Fin 3 → ℕ) → ℝ) (A : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hA : HasSum (fun s => (ω s * Real.sqrt (kS 4 J s)) • PiS 4 s) A) (v : Lp ℝ 2 (mu3 4)) (hv : v ∈ Hinv 4) :
    HasSum (fun s => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else (ω s * ⟪eS 4 s, Khalf 4 J v⟫_ℝ) ^ 2)
      (‖QL 4 L (A v)‖ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have hKv : Khalf 4 J v ∈ Hinv 4 := Khalf_mem h4 hJ v hv
  have key : ∀ s, (if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else (ω s * ⟪eS 4 s, Khalf 4 J v⟫_ℝ) ^ 2) =
      (if s ∈ box L then 0 else (ω s * Real.sqrt (kS 4 J s)) ^ 2 * ‖PiS 4 s v‖ ^ 2) := by
    intro s
    have hPK : PiS 4 s (Khalf 4 J v) = Real.sqrt (kS 4 J s) • PiS 4 s v := by
      rw [← ContinuousLinearMap.comp_apply, PiS_comp_Khalf h4 hJ, ContinuousLinearMap.smul_apply]
    have hterm : (ω s * Real.sqrt (kS 4 J s)) ^ 2 * ‖PiS 4 s v‖ ^ 2 = ω s ^ 2 * ‖PiS 4 s (Khalf 4 J v)‖ ^ 2 := by
      rw [hPK, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    by_cases hs : s ∈ box L
    · simp [hs]
    · rw [if_neg hs, hterm]
      by_cases ha : adm (s 0) (s 1) (s 2)
      · have hn : ¬(s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2)) := fun h => h.elim hs fun h' => h' ha
        rw [if_neg hn, mult4 sixjSq hR s ha _ hKv, norm_smul, norm_eS4 ha, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      · rw [if_pos (Or.inr ha), hAdmVanish_of_hRecoupling4 sixjSq hR s _ hKv ha, norm_zero]
        ring
  exact (hasSum_norm_sq_QL h4 L _ _ hA v).congr_fun key

/-- ★ the norm form, generic: ‖Q_L A (B (K^{1/2} x))‖ ≤ M Λ_A Λ_B ‖e^{δΨ} K^{1/2} x‖ for A = Σ ω_s √k_s Π_s and B
preserving H whose K^{1/2} B K^{1/2} entries are the vertical replay entries -/
theorem norm_QL_vec_gen (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (cA cB : ℕ → ℝ) (hcA : ∀ p, 0 ≤ cA p) (hcB : ∀ q, 0 ≤ cB q)
    (B : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)) (hB : ∀ y ∈ Hinv 4, B y ∈ Hinv 4)
    (hOp : ∀ L', ∀ s ∈ admBox L', ∀ s' ∈ admBox L',
      ⟪eS 4 s', (Khalf 4 J ∘L B ∘L Khalf 4 J) (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L') cA cB s' s)
    (ΛA ΛB : ℝ) (hΛA : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp cA δ p * dConc 4 p ≤ ΛA)
    (hΛB : ∀ A, ∑ q ∈ Finset.range (A + 1), cexp cB δ q * dConc 4 q ≤ ΛB)
    (ω : (Fin 3 → ℕ) → ℝ) (A : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hA : HasSum (fun s => (ω s * Real.sqrt (kS 4 J s)) • PiS 4 s) A) (M : ℝ) (hM : 0 ≤ M)
    (hωM : ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) → |ω s| * (Real.sqrt (kS 4 J s) * Real.exp (-(δ * Psi s))) ≤ M)
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    ‖QL 4 L (A (B (Khalf 4 J x)))‖ ≤
      M * (ΛA * ΛB) * Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2 := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (kS_nonneg h4 hJ.le s)) (sq_nonneg _)
  have hΛA0 : 0 ≤ ΛA :=
    (Finset.sum_nonneg fun p _ => mul_nonneg (cexp_nonneg hcA δ p) (dConc_pos_S1 h4 p).le).trans (hΛA 0)
  have hΛB0 : 0 ≤ ΛB :=
    (Finset.sum_nonneg fun q _ => mul_nonneg (cexp_nonneg hcB δ q) (dConc_pos_S1 h4 q).le).trans (hΛB 0)
  have hv : B (Khalf 4 J x) ∈ Hinv 4 := hB _ (Khalf_mem h4 hJ x hx)
  have hsum := hasSum_QL_out sixjSq hR hJ L ω A hA _ hv
  have hle : ‖QL 4 L (A (B (Khalf 4 J x)))‖ ^ 2 ≤ (M * (ΛA * ΛB)) ^ 2 * S := by
    refine hasSum_le_of_sum_le hsum fun G => ?_
    have hF : ∀ s ∈ G.filter (fun s => s ∉ box L ∧ adm (s 0) (s 1) (s 2)), s ∉ box L ∧ adm (s 0) (s 1) (s 2) :=
      fun s hs => (Finset.mem_filter.mp hs).2
    have hc := vec_core sixjSq hR hnn htri hJ hδ L cA cB hcA hcB (Khalf 4 J ∘L B ∘L Khalf 4 J) hOp ΛA ΛB hΛA hΛB
      ω M hM hωM x hx hPx _ hF
    rw [← hS] at hc
    refine Eq.trans_le ?_ hc
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ box L
    · simp [hs]
    · by_cases ha : adm (s 0) (s 1) (s 2)
      · simp [hs, ha]
      · simp [hs, ha]
  have hsq : ‖QL 4 L (A (B (Khalf 4 J x)))‖ ^ 2 ≤ (M * (ΛA * ΛB) * Real.sqrt S) ^ 2 := by
    rw [mul_pow (M * (ΛA * ΛB)), Real.sq_sqrt hS0]
    exact hle
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (mul_nonneg hM (mul_nonneg hΛA0 hΛB0)) (Real.sqrt_nonneg _)) hsq

theorem hasSum_Khalf_one {J : ℝ} (hJ : 0 < J) :
    HasSum (fun s : Fin 3 → ℕ => (1 * Real.sqrt (kS 4 J s)) • PiS 4 s) (Khalf 4 J) :=
  (hasSum_Khalf (by norm_num) hJ).congr_fun fun s => by rw [one_mul]

theorem GQ_bound_one {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) →
      |(1 : ℝ)| * (Real.sqrt (kS 4 J s) * Real.exp (-(δ * Psi s))) ≤ GQ 4 J δ L :=
  fun s hs ha => by rw [abs_one, one_mul]; exact GQ_bound (by norm_num) hJ hδ L s hs ha

/-- ★ ‖Q_L T x‖ ≤ G_Q(δ) Λ² ‖e^{δΨ} K^{1/2} x‖ for x ∈ P_L H (UNIF 9.24 (2): the vec-mode bound β(x)) -/
theorem norm_QL_Top_vec (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (Λ : ℝ)
    (hΛ : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤ Λ)
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    ‖QL 4 L (Top 4 J x)‖ ≤
      GQ 4 J δ L * Λ ^ 2 * Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have hk : ∀ p, 0 ≤ kConc 4 p J := fun p => (kConc_pos h4 p hJ).le
  have h := norm_QL_vec_gen sixjSq hR hnn htri hJ hδ L _ _ hk hk (Vop 4 J) (fun y hy => Vop_mem J y hy)
    (fun L' s hs s' hs' => ((hR L').2.2 J hJ s hs s' hs').1) Λ Λ hΛ hΛ (fun _ => 1) (Khalf 4 J)
    (hasSum_Khalf_one hJ) (GQ 4 J δ L) (GQ_nonneg 4 J δ L) (GQ_bound_one hJ hδ L) x hx hPx
  rw [show Top 4 J x = Khalf 4 J (Vop 4 J (Khalf 4 J x)) from rfl, sq]
  exact h

/-- ‖Q_L T_X x‖ ≤ G_Q(δ) Λ' Λ ‖e^{δΨ} K^{1/2} x‖ (k' on the first vertical factor) -/
theorem norm_QL_TX_vec (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (Λ Λ' : ℝ)
    (hΛ : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤ Λ)
    (hΛ' : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => deriv (kConc 4 a) J) δ p * dConc 4 p ≤ Λ')
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    ‖QL 4 L (TX 4 J x)‖ ≤
      GQ 4 J δ L * (Λ' * Λ) * Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have hk : ∀ p, 0 ≤ kConc 4 p J := fun p => (kConc_pos h4 p hJ).le
  have hk' : ∀ p, 0 ≤ deriv (kConc 4 p) J := fun p => (deriv_kConc_bound h4 p hJ).1
  have h := norm_QL_vec_gen sixjSq hR hnn htri hJ hδ L _ _ hk' hk (XVop 4 J)
    (fun y hy => mopIns_mem J (XC 4) XC_rot y hy)
    (fun L' s hs s' hs' => ((hR L').2.2 J hJ s hs s' hs').2.1) Λ' Λ hΛ' hΛ (fun _ => 1) (Khalf 4 J)
    (hasSum_Khalf_one hJ) (GQ 4 J δ L) (GQ_nonneg 4 J δ L) (GQ_bound_one hJ hδ L) x hx hPx
  rw [show TX 4 J x = Khalf 4 J (XVop 4 J (Khalf 4 J x)) from rfl]
  exact h

/-- ‖Q_L T_Y x‖ ≤ G_Q(δ) Λ Λ' ‖e^{δΨ} K^{1/2} x‖ (k' on the second vertical factor) -/
theorem norm_QL_TY_vec (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (Λ Λ' : ℝ)
    (hΛ : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤ Λ)
    (hΛ' : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => deriv (kConc 4 a) J) δ p * dConc 4 p ≤ Λ')
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    ‖QL 4 L (TY 4 J x)‖ ≤
      GQ 4 J δ L * (Λ * Λ') * Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have hk : ∀ p, 0 ≤ kConc 4 p J := fun p => (kConc_pos h4 p hJ).le
  have hk' : ∀ p, 0 ≤ deriv (kConc 4 p) J := fun p => (deriv_kConc_bound h4 p hJ).1
  have h := norm_QL_vec_gen sixjSq hR hnn htri hJ hδ L _ _ hk hk' (YVop 4 J)
    (fun y hy => mopIns_mem J (YC 4) YC_rot y hy)
    (fun L' s hs s' hs' => ((hR L').2.2 J hJ s hs s' hs').2.2.1) Λ Λ' hΛ hΛ' (fun _ => 1) (Khalf 4 J)
    (hasSum_Khalf_one hJ) (GQ 4 J δ L) (GQ_nonneg 4 J δ L) (GQ_bound_one hJ hδ L) x hx hPx
  rw [show TY 4 J x = Khalf 4 J (YVop 4 J (Khalf 4 J x)) from rfl]
  exact h

/-- ‖Q_L T_XY x‖ ≤ G_Q(δ) Λ'² ‖e^{δΨ} K^{1/2} x‖ -/
theorem norm_QL_TXY_vec (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (Λ' : ℝ)
    (hΛ' : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => deriv (kConc 4 a) J) δ p * dConc 4 p ≤ Λ')
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    ‖QL 4 L (TXY 4 J x)‖ ≤
      GQ 4 J δ L * Λ' ^ 2 * Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have hk' : ∀ p, 0 ≤ deriv (kConc 4 p) J := fun p => (deriv_kConc_bound h4 p hJ).1
  have h := norm_QL_vec_gen sixjSq hR hnn htri hJ hδ L _ _ hk' hk' (XYVop 4 J)
    (fun y hy => mop_mem_Hinv _ (fun A z => by simp only [ContinuousMap.mul_apply, vJ_rot, XC_rot, YC_rot]) y hy)
    (fun L' s hs s' hs' => ((hR L').2.2 J hJ s hs s' hs').2.2.2) Λ' Λ' hΛ' hΛ' (fun _ => 1) (Khalf 4 J)
    (hasSum_Khalf_one hJ) (GQ 4 J δ L) (GQ_nonneg 4 J δ L) (GQ_bound_one hJ hδ L) x hx hPx
  rw [show TXY 4 J x = Khalf 4 J (XYVop 4 J (Khalf 4 J x)) from rfl, sq]
  exact h

/-- ★ the R-weighted version: ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ M Λ² ‖e^{δΨ} K^{1/2} x‖ for
M ≥ sup |r_{s_τ}| √k_s e^{-δΨ(s)} over the admissible s ∉ box L -/
theorem norm_QL_RKhalf_vec (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L)
    (hnn : ∀ a b c d e f, 0 ≤ sixjSq a b c d e f)
    (htri : ∀ a b c d e f, sixjSq a b c d e f ≠ 0 → adm a b c ∧ adm a e f ∧ adm d b f ∧ adm d e c)
    {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (τ : Fin 3) (Λ : ℝ)
    (hΛ : ∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤ Λ)
    (M : ℝ) (hM : 0 ≤ M)
    (hrM : ∀ s, s ∉ box L → adm (s 0) (s 1) (s 2) →
      |rate 4 (s τ) J| * (Real.sqrt (kS 4 J s) * Real.exp (-(δ * Psi s))) ≤ M)
    (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    ‖QL 4 L (RKhalf 4 J τ (Vop 4 J (Khalf 4 J x)))‖ ≤
      M * Λ ^ 2 * Real.sqrt (∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have hk : ∀ p, 0 ≤ kConc 4 p J := fun p => (kConc_pos h4 p hJ).le
  rw [sq]
  exact norm_QL_vec_gen sixjSq hR hnn htri hJ hδ L _ _ hk hk (Vop 4 J) (fun y hy => Vop_mem J y hy)
    (fun L' s hs s' hs' => ((hR L').2.2 J hJ s hs s' hs').1) Λ Λ hΛ hΛ (fun s => rate 4 (s τ) J) (RKhalf 4 J τ)
    (hasSum_RKhalf h4 hJ τ) M hM hrM x hx hPx

end G2S4a
