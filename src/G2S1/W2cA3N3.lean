/-
G2S1.W2cA3N3 (W2c part 3, the N = 3 port of G2S1.W2cA3 by with hand patches for the
√N, β_0, γ_0 and unit steps;: Lemma A.3 at N = 3 (tex l.2847-2859), with one eigenbasis carrying
Lemma A.2(c); the h-type boxes enter as the named hypotheses BoxD2hN3, BoxD4hN3 until re-emission.
-/
import G2S1.W2cA3VEN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

theorem parseval43 {ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hon : Orthonormal ℝ ψ) (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪u, v⟫_ℝ = ∑ i, ⟪ψ i, u⟫_ℝ * ⟪ψ i, v⟫_ℝ := by
  conv_lhs => rw [ortho_expand ψ hon v]
  rw [inner_sum]
  congr 1; funext i
  rw [real_inner_smul_right, real_inner_comm u (ψ i)]; ring

theorem pair_sym3 (u v : EuclideanSpace ℝ (Fin 4)) : ⟪u, refl4 v⟫_ℝ = ⟪v, refl4 u⟫_ℝ := by
  rw [← inner_refl4, real_inner_comm]

theorem refl4_smul_v43 (c a b d : ℝ) : refl4 (c • v4 a b d b) = c • v4 a b d b := by
  rw [refl4_smul, refl4_v4]

set_option maxHeartbeats 4000000 in
/-- Lemma A.3 at N = 3 (with Lemma A.2(c) on the same eigenbasis) -/
theorem lemA3c3 (hd2h : BoxD2hN3) (hd4h : BoxD4hN3) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (hM : (Mw 3 J).IsSymmetric) :
    ∃ ψ : Fin 4 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ ψ ∧
      (∀ k, Mw 3 J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k) ∧
      (∃ β γ : ℝ, ψ 0 = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β ∧
        Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) ≤ β ∧ β ≤ Real.sqrt 3 / 9 * J ^ 2 * (10002 / 10000) ∧
        Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) ≤ γ ∧ γ ≤ Real.sqrt 3 / 27 * J ^ 3 * (10002 / 10000)) ∧
      ψ 2 = v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) ∧
      (∃ p2 p4 ε2 ε4 : ℝ,
        ψ 1 = v4 p2 (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2)
          (Real.sqrt (1 - p2 ^ 2) * Real.sin (Real.pi / 4 + ε2))
          (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) / Real.sqrt 2) ∧
        ψ 3 = v4 p4 (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2)
          (-(Real.sqrt (1 - p4 ^ 2) * Real.cos (Real.pi / 4 + ε4)))
          (Real.sqrt (1 - p4 ^ 2) * Real.sin (Real.pi / 4 + ε4) / Real.sqrt 2) ∧
        106020 / 1000000 * J ≤ ε2 ∧ ε2 ≤ 106115 / 1000000 * J ∧ 106020 / 1000000 * J ≤ ε4 ∧ ε4 ≤ 106115 / 1000000 * J ∧
        |p2| ≤ 2722 / 10000 * J ^ 2 ∧ |p4| ≤ 2722 / 10000 * J ^ 2 ∧
        1 - J ^ 4 / 26 ≤ Real.sqrt (1 - p2 ^ 2) ∧ 1 - J ^ 4 / 26 ≤ Real.sqrt (1 - p4 ^ 2)) ∧
      (∀ u ∈ [cvec (rhoE 3 J) Dt (ψ 0) (ψ 0), cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0)],
        36323 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ≤ 36633 / 100000 * J ∧
        -(36745 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ≤ -(36434 / 100000) * J) ∧
      (∀ u ∈ [uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0),
          refl4 (uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))],
        36210 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, u⟫_ℝ - 1 ≤ 36633 / 100000 * J ∧
        -(36856 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ∧ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, u⟫_ℝ - 1 ≤ -(36433 / 100000) * J) ∧
      (-(21546 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ∧
        18 / (Real.sqrt 3 * J) * ⟪ψ 1, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ≤ -(21203 / 100000) * J ∧
        20881 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ∧
        18 / (Real.sqrt 3 * J) * ⟪ψ 3, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2 ≤ 21223 / 100000 * J ∧
        ⟪ψ 2, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ = 0) ∧
      (∀ u ∈ [cvec (rhoE 3 J) Dt (ψ 0) (ψ 0), cvec (rhoE 3 J) Dt (ψ 0) (bEnd 3 J),
          uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0)],
        ∀ v ∈ [cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0), cvec (rhoE 3 J) Dbb (ψ 0) (bEnd 3 J),
          refl4 (uaE 3 J (hM.eigenvalues finrank_euclideanSpace_fin 0) (ψ 0))],
        ⟪ψ 1, u⟫_ℝ * ⟪ψ 1, v⟫_ℝ + ⟪ψ 2, u⟫_ℝ * ⟪ψ 2, v⟫_ℝ + ⟪ψ 3, u⟫_ℝ * ⟪ψ 3, v⟫_ℝ = ⟪u, v⟫_ℝ ∧
        9994 / 10000 * (J ^ 4 / 243) ≤ ⟪u, v⟫_ℝ) := by
  have h := rg3 hJ hJ1
  obtain ⟨t, zp, zm, ht, htfix, hzp, hzpfix, hzm, hzmfix, hid, ψ, hon, heig, h0, h2, h1, h3⟩ :=
    four_state_forms_N3 hJ hJ1 hM
  have hμ1 : hM.eigenvalues finrank_euclideanSpace_fin 0 = t := hid 0
  set ψ0 := (1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
    v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2) with hψ0
  have he : Mw 3 J ψ0 = t • ψ0 := by rw [← h0, heig 0, hμ1]
  have hr0 : refl4 ψ0 = ψ0 := refl4_smul_v43 _ _ _ _
  have hr1 : refl4 (ψ 1) = ψ 1 := by rw [h1]; rfl
  have hr3 : refl4 (ψ 3) = ψ 3 := by rw [h3]; rfl
  have hn1 : ‖ψ 0‖ = 1 := hon.1 0
  have ht1 : 1 ≤ t := by nlinarith [ht.1, h.d_lo, sq_nonneg J]
  -- the three top vectors are orthogonal to ψ_1
  have hb0 : ⟪ψ0, bEnd 3 J⟫_ℝ ≠ 0 := by
    have hk0 : 0 < momJ 3 0 J := by rw [momJ_zero_eq (by norm_num)]; exact kConc_pos (by norm_num) 0 hJ
    have hk1 : 0 < momJ 3 1 J := by rw [momJ_one_eq (by norm_num)]; exact kConc_pos (by norm_num) 1 hJ
    have hβ : 0 < x1T3 J t / Real.sqrt 2 := by
      have := (h.beta_bounds ht).1; have : 0 < Real.sqrt 3 / 9 * J ^ 2 * (9998 / 10000) := by positivity
      unfold x1T3; linarith
    have hγ : 0 < x2T3 J t := by
      have := (h.gamma_bounds ht).1; have : 0 < Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) := by positivity
      unfold x2T3; linarith
    have hs : 0 < (1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [hψ0, bEnd_eq3, v4_smul, inner_v4]; positivity
  have hψψ : ⟪ψ0, ψ0⟫_ℝ ≠ 0 := by rw [← h0, real_inner_self_eq_norm_sq, hn1]; norm_num
  have o_t : ⟪ψ 0, cvec (rhoE 3 J) Dt ψ0 ψ0⟫_ℝ = 0 := by rw [h0]; exact inner_cvec _ _ _ _ hψψ
  have o_t0 : ⟪ψ 0, cvec (rhoE 3 J) Dt ψ0 (bEnd 3 J)⟫_ℝ = 0 := by rw [h0]; exact inner_cvec _ _ _ _ hb0
  have o_a : ⟪ψ 0, uaE 3 J t ψ0⟫_ℝ = 0 := by
    rw [h0]; exact inner_uaE (by linarith) (by rw [← h0]; exact hn1) he
  -- the bottom vectors are reflections
  have hbb : cvec (rhoE 3 J) Dbb ψ0 ψ0 = refl4 (cvec (rhoE 3 J) Dt ψ0 ψ0) := cvec_refl _ _ _ hr0 hr0
  have hbb0 : cvec (rhoE 3 J) Dbb ψ0 (bEnd 3 J) = refl4 (cvec (rhoE 3 J) Dt ψ0 (bEnd 3 J)) :=
    cvec_refl _ _ _ hr0 (bEnd_refl 3 J)
  -- the boxes
  have dt := delta_t_box3 hJ hJ1 ht htfix hzp hzm
  have da := delta_a_box3 hJ hJ1 ht htfix hzp hzm he
  have dh := delta_h_box3 hd2h hd4h hJ hJ1 ht htfix hzp hzm
  have ft := f0_t_box3 hJ hJ1 ht htfix
  have fa := f0_a_box3 hJ hJ1 ht htfix he
  rw [← h1, ← h3, ← hψ0] at dt da dh
  rw [← hψ0] at ft fa
  obtain ⟨b1, b2⟩ := h.beta_bounds ht
  obtain ⟨g1, g2⟩ := h.gamma_bounds ht
  have c1 := Real.cos_sq_add_sin_sq (thZ3 J zp)
  have c2 : Real.sin (thZ3 J zm) ^ 2 + (-Real.cos (thZ3 J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  obtain ⟨pp1, pp2⟩ := h.psi0_nu hzp c1
  obtain ⟨pm1, pm2⟩ := h.psi0_nu hzm c2
  have ebp := eps_box3 hJ hJ1 hzp
  have ebm := eps_box3 hJ hJ1 hzm
  push_cast at ebp ebm
  rw [le_div_iff₀ hJ, div_le_iff₀ hJ] at ebp ebm
  obtain ⟨ep1, ep2⟩ := ebp
  obtain ⟨em1, em2⟩ := ebm
  have hPH : (272188377807 : ℝ) / 1000000000000 * J ^ 2 ≤ 2722 / 10000 * J ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg J)
  refine ⟨ψ, hon, heig, ⟨x1T3 J t / Real.sqrt 2, x2T3 J t, h0, b1, b2, g1, g2⟩, h2,
    ⟨x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2), x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2),
      epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
        (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp),
      epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
        (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm),
      by rw [sqrt_one_sub_div]; exact h1, by rw [sqrt_one_sub_div]; exact h3,
      by linarith [ep1], by linarith [ep2], by linarith [em1], by linarith [em2], le_trans pp1 hPH, le_trans pm1 hPH,
      pp2, pm2⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rw [h0] at hu
    rcases hu with rfl | rfl
    · exact dt
    · rw [hbb, inner_refl4_of_even hr1, inner_refl4_of_even hr3]; exact dt
  · intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rw [h0, hμ1] at hu
    rcases hu with rfl | rfl
    · exact da
    · rw [inner_refl4_of_even hr1, inner_refl4_of_even hr3]; exact da
  · rw [h0, h2]
    exact ⟨dh.1, dh.2.1, dh.2.2.1, dh.2.2.2, a3h_zero3 _ _ _⟩
  · intro u hu v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu hv
    rw [h0, hμ1] at hu hv
    have hpar : ∀ w, ⟪ψ 0, u⟫_ℝ = 0 → ⟪ψ 1, u⟫_ℝ * ⟪ψ 1, w⟫_ℝ + ⟪ψ 2, u⟫_ℝ * ⟪ψ 2, w⟫_ℝ +
        ⟪ψ 3, u⟫_ℝ * ⟪ψ 3, w⟫_ℝ = ⟪u, w⟫_ℝ := by
      intro w hw
      rw [parseval43 hon u w, Fin.sum_univ_four, hw]; ring
    have ho : ⟪ψ 0, u⟫_ℝ = 0 := by rcases hu with rfl | rfl | rfl <;> [exact o_t; exact o_t0; exact o_a]
    refine ⟨hpar v ho, ?_⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rw [hbb]; exact ft.1
    · rw [hbb0, pair_sym3]; exact ft.2.1
    · rw [pair_sym3]; exact fa.1
    · rw [hbb]; exact ft.2.1
    · rw [hbb0]; exact ft.2.2
    · exact fa.2.2
    · rw [hbb]; exact fa.1
    · rw [hbb0, pair_sym3]; exact fa.2.2
    · exact fa.2.1

end G2S1W
