/-
G2S4a.RacD (Phase 3 stage C, §1 (D) and §2): assembly. The chain (A), (B), (C) gives Ycomb as an
explicit factorial multiple of racahSum when J2 is the largest vertex sum; squaring it and the factorial identity
(Cvert, delta2, edgeW in strand numbers) give Racah's identity there. The Klein group {flip12, flip13} is transitive on
the vertices and leaves both sides invariant (sixjSq: flips; left side: tet4_eq_Ycomb and the symmetry of
tet), which gives every admissible tuple; off the triads both sides vanish.
-/
import G2S4a.RacA2
import G2S4a.RecC
import G2S4a.Chain

noncomputable section
open MeasureTheory Filter Topology Set

namespace G2S4a

open G2Kernel

/-! ### Symmetries of tet -/

/-- integrals over a pi type are invariant under a permutation of the coordinates (every N; ω N is finite) -/
theorem integral_pi_permN {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (τ : ι ≃ ι) (F : (ι → Sph N) → ℝ) :
    ∫ t, F t ∂(Measure.pi fun _ : ι => omega N) = ∫ t, F (fun i => t (τ i)) ∂(Measure.pi fun _ : ι => omega N) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => omega N) τ.symm
  rw [← hmp.integral_comp (MeasurableEquiv.piCongrLeft (fun _ : ι => Sph N) τ.symm).measurableEmbedding F]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show F (MeasurableEquiv.piCongrLeft (fun _ : ι => Sph N) τ.symm t) = F (fun i => t (τ i))
  congr 1
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem tet_flip12 (N a b c d e f : ℕ) : tet N d e c a b f = tet N a b c d e f := by
  unfold tet
  rw [show freeMeasure N (Fin 4) = Measure.pi fun _ : Fin 4 => omega N from rfl,
    integral_pi_permN N ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 2))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Equiv.trans_apply]
  have h0 : (Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (0 : Fin 4) 3) 0) = 3 := by decide
  have h1 : (Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (0 : Fin 4) 3) 1) = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (0 : Fin 4) 3) 2) = 1 := by decide
  have h3 : (Equiv.swap (1 : Fin 4) 2) ((Equiv.swap (0 : Fin 4) 3) 3) = 0 := by decide
  rw [h0, h1, h2, h3, zonal_symm N d (x 3), zonal_symm N e (x 3), zonal_symm N c (x 3), zonal_symm N a (x 1),
    zonal_symm N b (x 2), zonal_symm N f (x 2)]
  ring

theorem tet_flip13 (N a b c d e f : ℕ) : tet N d b f a e c = tet N a b c d e f := by
  unfold tet
  rw [show freeMeasure N (Fin 4) = Measure.pi fun _ : Fin 4 => omega N from rfl,
    integral_pi_permN N ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Equiv.trans_apply]
  have h0 : (Equiv.swap (1 : Fin 4) 3) ((Equiv.swap (0 : Fin 4) 2) 0) = 2 := by decide
  have h1 : (Equiv.swap (1 : Fin 4) 3) ((Equiv.swap (0 : Fin 4) 2) 1) = 3 := by decide
  have h2 : (Equiv.swap (1 : Fin 4) 3) ((Equiv.swap (0 : Fin 4) 2) 2) = 0 := by decide
  have h3 : (Equiv.swap (1 : Fin 4) 3) ((Equiv.swap (0 : Fin 4) 2) 3) = 1 := by decide
  rw [h0, h1, h2, h3, zonal_symm N b (x 2), zonal_symm N f (x 2), zonal_symm N e (x 3), zonal_symm N c (x 3)]
  ring

/-! ### The left side of Racah's identity and its symmetry -/

/-- the left side of Racah's identity -/
def rL (a b c d e f : ℕ) : ℚ :=
  ((a + 1) ^ 2 * (b + 1) ^ 2 * (c + 1) ^ 2 * (d + 1) ^ 2 * (e + 1) ^ 2 * (f + 1) ^ 2 : ℚ) *
    (Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c) * Ycomb a b c d e f ^ 2

theorem rL_real (a b c d e f : ℕ) :
    ((rL a b c d e f : ℚ) : ℝ) * (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) *
      ((f : ℝ) + 1)) = tet 4 a b c d e f := by
  rw [tet4_eq_Ycomb, rL]
  push_cast
  generalize (a : ℝ) + 1 = A
  generalize (b : ℝ) + 1 = B
  generalize (c : ℝ) + 1 = C
  generalize (d : ℝ) + 1 = D
  generalize (e : ℝ) + 1 = E
  generalize (f : ℝ) + 1 = F
  ring

theorem rL_eq_of_tet {a b c d e f a' b' c' d' e' f' : ℕ}
    (hP : ((a' : ℝ) + 1) * ((b' : ℝ) + 1) * ((c' : ℝ) + 1) * ((d' : ℝ) + 1) * ((e' : ℝ) + 1) * ((f' : ℝ) + 1) =
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) * ((f : ℝ) + 1))
    (hT : tet 4 a' b' c' d' e' f' = tet 4 a b c d e f) : rL a' b' c' d' e' f' = rL a b c d e f := by
  have h1 := rL_real a' b' c' d' e' f'
  have h2 := rL_real a b c d e f
  rw [hP, hT, ← h2] at h1
  have hpos : ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) * ((f : ℝ) + 1) ≠ 0 := by
    positivity
  exact_mod_cast mul_right_cancel₀ hpos h1

theorem rL_flip12 (a b c d e f : ℕ) : rL d e c a b f = rL a b c d e f :=
  rL_eq_of_tet (by ring) (tet_flip12 4 a b c d e f)

theorem rL_flip13 (a b c d e f : ℕ) : rL d b f a e c = rL a b c d e f :=
  rL_eq_of_tet (by ring) (tet_flip13 4 a b c d e f)

/-! ### Racah's identity when J2 is the largest vertex sum -/

theorem sq_neg_one_pow (x : ℕ) : ((-1 : ℚ) ^ x) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem racah_identity_maxJ2 (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c)
    (hJ0 : jj a b c ≤ jj d b f) (hJ1 : jj a e f ≤ jj d b f) (hJ3 : jj d e c ≤ jj d b f) :
    rL a b c d e f = G2Num.SixJ.sixjSq a b c d e f := by
  have hA := Ycomb_eq_TSum a b c d e f h0 h1 h2 h3
  rw [TSum_eq_KSum a b c d e f h0 h1 h2 h3, KSum_eq_racah a b c d e f h0 h1 h2 h3 hJ0 hJ1 hJ3] at hA
  have hsq := congrArg (fun x : ℚ => x ^ 2) hA
  simp only [mul_pow, div_pow, sq_neg_one_pow, one_mul, mul_one] at hsq
  have hCv : Cvert d e c ≠ 0 := by
    unfold Cvert
    rw [if_pos h3]
    positivity
  have hY : Ycomb a b c d e f ^ 2 = (edgeW d d ^ 2 * edgeW e 0 ^ 2 / ((c : ℚ) + 1) ^ 2 *
      ((((kk1 d b f).factorial * (kk2 a e f).factorial * (kk3 d b f).factorial * (kk3 d b f + f + 1).factorial : ℕ) : ℚ) ^ 2 /
        (((a + 1).factorial * (b + 1).factorial * (f + 1).factorial : ℕ) : ℚ) ^ 2 *
      ((((kk1 a b c).factorial * (kk2 a b c).factorial * (kk3 a b c).factorial * (kk1 a e f).factorial *
        (kk3 a e f).factorial * (kk2 d b f).factorial : ℕ) : ℚ) ^ 2 /
        (((jj d e c + 1).factorial * (jj d b f + 1).factorial : ℕ) : ℚ) ^ 2 * G2Num.SixJ.racahSum a b c d e f ^ 2))) /
      Cvert d e c ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hCv)]
    rw [← hsq]
    ring
  unfold rL G2Num.SixJ.sixjSq
  rw [if_pos ⟨h0, h1, h2, h3⟩, hY]
  have h0' := h0
  have h1' := h1
  have h2' := h2
  have h3' := h3
  obtain ⟨p0, t0a, t0b, t0c⟩ := h0'
  obtain ⟨p1, t1a, t1b, t1c⟩ := h1'
  obtain ⟨p2, t2a, t2b, t2c⟩ := h2'
  obtain ⟨p3, t3a, t3b, t3c⟩ := h3'
  have eJ : kk3 d b f + f + 1 = jj d b f + 1 := by unfold kk3 jj; omega
  rw [eJ]
  unfold Cvert G2Num.SixJ.delta2 edgeW
  rw [if_pos h0, if_pos h1, if_pos h2, if_pos h3]
  unfold kk1 kk2 kk3 jj
  simp only [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, pow_zero, Nat.factorial_succ]
  push_cast
  field_simp
  ring_nf
  simp only [pow_mul', neg_one_sq, one_pow, mul_one, sq_neg_one_pow]

/-! ### Racah's identity for all labels -/

theorem rL_eq_zero_of_not (a b c d e f : ℕ)
    (h : ¬ (G2Num.SixJ.triad a b c ∧ G2Num.SixJ.triad a e f ∧ G2Num.SixJ.triad d b f ∧ G2Num.SixJ.triad d e c)) :
    rL a b c d e f = 0 := by
  have hz : Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c = 0 := by
    by_cases h0 : G2Num.SixJ.triad a b c
    · by_cases h1 : G2Num.SixJ.triad a e f
      · by_cases h2 : G2Num.SixJ.triad d b f
        · have h3 : ¬ G2Num.SixJ.triad d e c := fun h3 => h ⟨h0, h1, h2, h3⟩
          rw [show Cvert d e c = 0 by unfold Cvert; rw [if_neg h3]]
          ring
        · rw [show Cvert d b f = 0 by unfold Cvert; rw [if_neg h2]]
          ring
      · rw [show Cvert a e f = 0 by unfold Cvert; rw [if_neg h1]]
        ring
    · rw [show Cvert a b c = 0 by unfold Cvert; rw [if_neg h0]]
      ring
  unfold rL
  rw [hz]
  ring

theorem max4_cases (x0 x1 x2 x3 : ℕ) :
    (x0 ≤ x2 ∧ x1 ≤ x2 ∧ x3 ≤ x2) ∨ (x3 ≤ x1 ∧ x2 ≤ x1 ∧ x0 ≤ x1) ∨ (x2 ≤ x0 ∧ x3 ≤ x0 ∧ x1 ≤ x0) ∨
      (x1 ≤ x3 ∧ x0 ≤ x3 ∧ x2 ≤ x3) := by
  omega

theorem racah_identity_rL (a b c d e f : ℕ) : rL a b c d e f = G2Num.SixJ.sixjSq a b c d e f := by
  by_cases hT : G2Num.SixJ.triad a b c ∧ G2Num.SixJ.triad a e f ∧ G2Num.SixJ.triad d b f ∧ G2Num.SixJ.triad d e c
  · obtain ⟨h0, h1, h2, h3⟩ := hT
    rcases max4_cases (jj a b c) (jj a e f) (jj d b f) (jj d e c) with hm | hm | hm | hm
    · exact racah_identity_maxJ2 a b c d e f h0 h1 h2 h3 hm.1 hm.2.1 hm.2.2
    · rw [← rL_flip12, ← G2Num.SixJ.sixjSq_flip12]
      exact racah_identity_maxJ2 d e c a b f h3 h2 h1 h0 hm.1 hm.2.1 hm.2.2
    · rw [← rL_flip13, ← G2Num.SixJ.sixjSq_flip13]
      exact racah_identity_maxJ2 d b f a e c h2 h3 h0 h1 hm.1 hm.2.1 hm.2.2
    · rw [← rL_flip12, ← rL_flip13, ← G2Num.SixJ.sixjSq_flip12, ← G2Num.SixJ.sixjSq_flip13]
      exact racah_identity_maxJ2 a e f d b c h1 h0 h3 h2 hm.1 hm.2.1 hm.2.2
  · rw [rL_eq_zero_of_not a b c d e f hT]
    unfold G2Num.SixJ.sixjSq
    rw [if_neg hT]

/-- ★ Racah's identity (v12 §5, unchanged) -/
theorem racah_identity (a b c d e f : ℕ) :
    ((a + 1) ^ 2 * (b + 1) ^ 2 * (c + 1) ^ 2 * (d + 1) ^ 2 * (e + 1) ^ 2 * (f + 1) ^ 2 : ℚ) *
      (Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c) * Ycomb a b c d e f ^ 2 = G2Num.SixJ.sixjSq a b c d e f :=
  racah_identity_rL a b c d e f

/-- ★ signed Racah formula (admissible, all labels), squared -/
theorem Ycomb_racah (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    Ycomb a b c d e f ^ 2 = ((((kk1 a b c).factorial * (kk2 a b c).factorial * (kk3 a b c).factorial *
      (kk1 a e f).factorial * (kk2 a e f).factorial * (kk3 a e f).factorial * (kk1 d b f).factorial *
      (kk2 d b f).factorial * (kk3 d b f).factorial * (kk1 d e c).factorial * (kk2 d e c).factorial *
      (kk3 d e c).factorial : ℕ) : ℚ) / (((a + 1).factorial * (b + 1).factorial * (c + 1).factorial * (d + 1).factorial *
      (e + 1).factorial * (f + 1).factorial : ℕ) : ℚ)) ^ 2 * G2Num.SixJ.racahSum a b c d e f ^ 2 := by
  have h := racah_identity_rL a b c d e f
  unfold rL G2Num.SixJ.sixjSq at h
  rw [if_pos ⟨h0, h1, h2, h3⟩] at h
  have hC0 : Cvert a b c ≠ 0 := by
    unfold Cvert
    rw [if_pos h0]
    positivity
  have hC1 : Cvert a e f ≠ 0 := by
    unfold Cvert
    rw [if_pos h1]
    positivity
  have hC2 : Cvert d b f ≠ 0 := by
    unfold Cvert
    rw [if_pos h2]
    positivity
  have hC3 : Cvert d e c ≠ 0 := by
    unfold Cvert
    rw [if_pos h3]
    positivity
  have hP0 : ((a + 1) ^ 2 * (b + 1) ^ 2 * (c + 1) ^ 2 * (d + 1) ^ 2 * (e + 1) ^ 2 * (f + 1) ^ 2 : ℚ) ≠ 0 := by
    positivity
  have hP := mul_ne_zero hP0 (mul_ne_zero (mul_ne_zero (mul_ne_zero hC0 hC1) hC2) hC3)
  apply mul_left_cancel₀ hP
  rw [h]
  unfold Cvert G2Num.SixJ.delta2
  rw [if_pos h0, if_pos h1, if_pos h2, if_pos h3]
  unfold kk1 kk2 kk3
  simp only [Nat.factorial_succ]
  push_cast
  field_simp

theorem hRacahId_holds : hRacahId := racah_identity

/-! ### T5, T6 with no hypothesis (v12 §6 statements; the hR-forms of RecC stay) -/

/-- ★ T5 -/
theorem tet4_eq_racah (a b c d e f : ℕ) : tet 4 a b c d e f =
    ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) * ((f : ℝ) + 1) * sixjSqR a b c d e f :=
  tet4_eq hRacahId_holds a b c d e f

/-- ★ T6 -/
theorem hRec4_ii_proved (L : ℕ) : hRec4_ii sixjSqR L := hRec4_ii_holds hRacahId_holds L

theorem hRecoupling4_proved (L : ℕ) : hRecoupling4 sixjSqR L := hRecoupling4_holds hRacahId_holds L

end G2S4a
