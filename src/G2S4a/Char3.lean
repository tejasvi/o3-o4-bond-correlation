/-
G2S4a.Char3 (Phase 3 stage B, §4): multiplicity one at N = 3. The character
tr(v ↦ x v x̄ | H_l(S²)) = U_{2l}(re x) (torus formula, S² moments, the integral identity of Char3a, conjugation), so
∫_{S³} Π_τ tr_{s τ} = [triangle] by Theta4's ∫ U U U; the trace bound of MOGen gives multiplicity at most one, and
-I ∈ O(3) acts on H_s by (-1)^{s0+s1+s2}, which removes the odd-sum triples.
-/
import G2S4a.Char3a

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion Polynomial

namespace G2S4a

open G2Kernel

/-! ### The character at N = 3 -/

/-- for x ∈ ℝ + ℝi -/
theorem trZ_cRot_torus (l : ℕ) (x : Sph 4) (hx : (qOf x).imJ = 0 ∧ (qOf x).imK = 0) :
    trZ 3 l (cRot x) = Ucheb (2 * l) (qOf x).re := by
  have hab : (qOf x).re ^ 2 + (qOf x).imI ^ 2 = 1 := by
    have := sum_sq_qOf x
    rw [hx.1, hx.2] at this
    linarith
  set c := 2 * (qOf x).re ^ 2 - 1 with hc
  set pp : ℝ[X] := Polynomial.C (2 * (l : ℝ) + 1) *
    (legP l).comp (Polynomial.C c + Polynomial.C (1 - c) * Polynomial.X) with hpp
  have hpe : ∀ r : ℝ, pp.eval r = (2 * (l : ℝ) + 1) * (legP l).eval (c + (1 - c) * r) := by
    intro r
    simp only [hpp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X]
  have e : ∀ v : Sph 3, zonal 3 l v (rotS (cRot x) v) = pp.eval ((v : Amb 3) 0 ^ 2) := by
    intro v
    rw [hpe, zonal, dConc_three, CConc_three_eq, dot_cRot_torus x hx v]
    congr 2
    rw [hc]
    linear_combination (2 * (v : Amb 3) 0 ^ 2 - 1) * hab
  unfold trZ
  simp only [e]
  rw [sphere3_poly]
  simp only [hpe]
  rw [intervalIntegral.integral_const_mul]
  exact tau_eq (qOf x).re l

/-- ★ tr(v ↦ x v x̄ | H_l(S²)) = U_{2l}(re x) -/
theorem trZ_cRot (l : ℕ) (x : Sph 4) : trZ 3 l (cRot x) = Ucheb (2 * l) ((x : Amb 4) 0) := by
  obtain ⟨c, hc, hcJ, hcK⟩ := exists_conj_torus (qOf x)
  rw [← trZ_conj 3 l (cRot x) (cRot (sOf c hc)), cRot_conj, trZ_cRot_torus]
  · rw [qOf_sOf, qOf_sOf, re_conj c _ hc]
    rfl
  · rw [qOf_sOf, qOf_sOf]
    exact ⟨hcJ, hcK⟩

theorem adm_double (a b c : ℕ) : adm (2 * a) (2 * b) (2 * c) ↔ (a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b) := by
  unfold adm
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨a + b + c, by ring⟩, by omega, by omega, by omega⟩

/-- ∫_{S³} Π_τ U_{2 s τ}(re x) = [s is a triangle] -/
theorem int_trS_cRot (s : Fin 3 → ℕ) :
    ∫ x, trS 3 s (cRot x) ∂(omega 4) = if s 0 ≤ s 1 + s 2 ∧ s 1 ≤ s 0 + s 2 ∧ s 2 ≤ s 0 + s 1 then 1 else 0 := by
  have e : ∀ x : Sph 4, trS 3 s (cRot x) = ∏ τ, Ucheb (2 * s τ) ((x : Amb 4) 0) := by
    intro x
    rw [trS_eq_prod]
    exact Finset.prod_congr rfl fun τ _ => trZ_cRot (s τ) x
  simp only [e]
  rw [int_prod_Ucheb (fun τ => 2 * s τ)]
  by_cases h : s 0 ≤ s 1 + s 2 ∧ s 1 ≤ s 0 + s 2 ∧ s 2 ≤ s 0 + s 1
  · rw [if_pos ((adm_double _ _ _).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((adm_double _ _ _).mp h')), if_neg h]

/-! ### -I and the odd-sum triples -/

/-- C̃_l(-t) = (-1)^l C̃_l(t) -/
theorem CConc_neg (N : ℕ) : ∀ (l : ℕ) (t : ℝ), CConc N l (-t) = (-1) ^ l * CConc N l t
  | 0, t => by simp [CConc]
  | 1, t => by simp [CConc]
  | n + 2, t => by
    rw [CConc, CConc, CConc_neg N (n + 1) t, CConc_neg N n t]
    ring

section Parity

variable {N : ℕ}

theorem dot_rotS_neg_left (x y : Sph N) : dot (rotS (LinearIsometryEquiv.neg ℝ) x) y = -dot x y := by
  show @inner ℝ (Amb N) _ (-(x : Amb N)) (y : Amb N) = -(@inner ℝ (Amb N) _ (x : Amb N) (y : Amb N))
  exact inner_neg_left _ _

theorem zonal_rotS_neg_left (l : ℕ) (x y : Sph N) :
    zonal N l (rotS (LinearIsometryEquiv.neg ℝ) x) y = (-1) ^ l * zonal N l x y := by
  rw [zonal, zonal, dot_rotS_neg_left, CConc_neg]
  ring

theorem zonalSC_rotC_neg_left (s : Fin 3 → ℕ) (x y : Col N) :
    zonalSC N s (rotC (LinearIsometryEquiv.neg ℝ) x, y) = (-1) ^ (s 0 + s 1 + s 2) * zonalSC N s (x, y) := by
  show ∏ τ, zonal N (s τ) (rotS (LinearIsometryEquiv.neg ℝ) (x τ)) (y τ) =
    (-1) ^ (s 0 + s 1 + s 2) * ∏ τ, zonal N (s τ) (x τ) (y τ)
  simp only [zonal_rotS_neg_left, Fin.prod_univ_three]
  ring

/-- -I acts on H_s by (-1)^{s0+s1+s2}: an O(N)-invariant vector of H_s with an odd label sum is 0 -/
theorem eq_zero_of_odd_sum (s : Fin 3 → ℕ) (hodd : ¬ Even (s 0 + s 1 + s 2)) {F : Lp ℝ 2 (mu3 N)}
    (hF : F ∈ Hinv N) (hPF : PiS N s F = F) : F = 0 := by
  have hsign : ((-1 : ℝ) ^ (s 0 + s 1 + s 2)) = -1 := (Nat.not_even_iff_odd.mp hodd).neg_one_pow
  have hrep : ∀ x, rep s F x = 0 := by
    intro x
    have h1 := rep_rot s hF (LinearIsometryEquiv.neg ℝ) x
    have h2 : rep s F (rotC (LinearIsometryEquiv.neg ℝ) x) = -rep s F x := by
      unfold rep
      rw [kint_apply, kint_apply]
      simp only [zonalSC_rotC_neg_left, hsign, neg_mul, one_mul, integral_neg]
    linarith
  have h := norm_sq_eq_int_rep s hPF
  have h0 : ∫ x, rep s F x ^ 2 ∂(mu3 N) = 0 := by simp [hrep]
  rw [h0] at h
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

end Parity

/-! ### Multiplicity one at N = 3 -/

theorem card_bound3 (s : Fin 3 → ℕ) {n : ℕ} (F : Fin n → Lp ℝ 2 (mu3 3)) (hF : Orthonormal ℝ F)
    (hW : ∀ j, F j ∈ Hinv 3 ∧ PiS 3 s (F j) = F j) :
    (n : ℝ) ≤ if s 0 ≤ s 1 + s 2 ∧ s 1 ≤ s 0 + s 2 ∧ s 2 ≤ s 0 + s 1 then 1 else 0 := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have h := card_le_int_trS (omega 4) (by norm_num) s cRot continuous_cRot qDiv cRot_symm_cRot mp_qDiv F hF hW
  rwa [int_trS_cRot] at h

theorem Theta3_pos_of_adm (s : Fin 3 → ℕ) (h : adm (s 0) (s 1) (s 2)) : 0 < Theta 3 s := by
  rw [Theta_N3]
  have hq : (0 : ℝ) < (G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) : ℝ) := by exact_mod_cast three0Sq_pos h
  exact mul_pos (by positivity) hq

theorem Theta3_eq_zero_of_not_adm (s : Fin 3 → ℕ) (h : ¬ adm (s 0) (s 1) (s 2)) : Theta 3 s = 0 := by
  have h0 : G2Num.SixJ.three0Sq (s 0) (s 1) (s 2) = 0 := by
    unfold G2Num.SixJ.three0Sq
    rw [if_neg]
    rintro ⟨he, hx, hy, hz⟩
    exact h (And.intro (Nat.even_iff.mpr he) ⟨hx, hy, hz⟩)
  rw [Theta_N3, h0, Rat.cast_zero, mul_zero]

/-- ★ T4 at N = 3: the O(3)-invariant vectors of H_s lie on the line through e_s -/
theorem MO3 (s : Fin 3 → ℕ) {F : Lp ℝ 2 (mu3 3)} (hF : F ∈ Hinv 3) (hPF : PiS 3 s F = F) :
    F = ⟪eS 3 s, F⟫_ℝ • eS 3 s := by
  by_cases hadm : adm (s 0) (s 1) (s 2)
  · obtain ⟨_, htri⟩ := id hadm
    refine eq_smul_eS_of_card (by norm_num) s (Theta3_pos_of_adm s hadm).ne' (fun n F hF hW => ?_) hF hPF
    have := card_bound3 s F hF hW
    rw [if_pos htri] at this
    exact_mod_cast this
  · have h0 : F = 0 := by
      by_cases htri : s 0 ≤ s 1 + s 2 ∧ s 1 ≤ s 0 + s 2 ∧ s 2 ≤ s 0 + s 1
      · exact eq_zero_of_odd_sum s (fun he => hadm (And.intro he htri)) hF hPF
      · refine eq_zero_of_card s (fun n F hF hW => ?_) hF hPF
        have := card_bound3 s F hF hW
        rw [if_neg htri] at this
        exact_mod_cast (le_antisymm this (Nat.cast_nonneg n) : (n : ℝ) = 0)
    rw [h0, inner_zero_right, zero_smul]

theorem hRec3_i_holds (L : ℕ) : hRec3_i L :=
  PL_eq_sum_of_MO (by norm_num) (fun s _ hF hPF => MO3 s hF hPF) Theta3_eq_zero_of_not_adm L

theorem hAdmVanish3_holds : hAdmVanish 3 :=
  hAdmVanish_of_MO (by norm_num) (fun s _ hF hPF => MO3 s hF hPF) Theta3_eq_zero_of_not_adm

/-- ★ with stages A and B, hRecoupling4 reduces to its part (ii) -/
theorem hRecoupling4_of_ii {sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} {L : ℕ} (h2 : hRec4_ii sixjSq L) :
    hRecoupling4 sixjSq L :=
  hRecoupling4_of (hRec4_i_holds L) h2

/-- ★ with stages A and B, hRecoupling3 reduces to its part (ii) -/
theorem hRecoupling3_of_ii {sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} {three0 : ℕ → ℕ → ℕ → ℝ} {L : ℕ}
    (h2 : hRec3_ii sixj three0 L) : hRecoupling3 sixj three0 L :=
  hRecoupling3_of (hRec3_i_holds L) h2

end G2S4a
