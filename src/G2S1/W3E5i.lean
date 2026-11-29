/-
G2S1.W3E5i (W3d;: (E5) of Lemma A.4 at N = 3 and errE5 at both N. The h type uses
‖D_hψ_l‖ ≤ 0.708 in the boundary shift, which gives 0.2342J ≤ cDelH 3 · J = 0.24J (the plain composition gives 0.2407J).
-/
import G2S1.W3E5h

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

set_option maxHeartbeats 1000000 in
theorem errE5_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∃ s2 s3 s4 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧
      ∀ (ty : EType) (i : ℕ),
        ((ty.isTop ∨ ty.isBot) → |s2 * ahat 3 J ty i 2 / unitN 3 J - 1| ≤ cDel 3 * J ∧
            |s4 * ahat 3 J ty i 4 / unitN 3 J - 1| ≤ cDel 3 * J ∧
            cDmd 3 * J ≤ s2 * ahat 3 J ty i 2 / unitN 3 J - s4 * ahat 3 J ty i 4 / unitN 3 J) ∧
        (ty.isTop → |s3 * ahat 3 J ty i 3 / unitN 3 J - Real.sqrt 2| ≤ cDel 3 * J) ∧
        (ty.isBot → |s3 * ahat 3 J ty i 3 / unitN 3 J + Real.sqrt 2| ≤ cDel 3 * J) ∧
        (ty = EType.h → |s2 * ahat 3 J ty i 2 / unitN 3 J - 2| ≤ cDelH 3 * J ∧
            |s4 * ahat 3 J ty i 4 / unitN 3 J - 2| ≤ cDelH 3 * J ∧ ahat 3 J ty i 3 = 0) := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hM := Mw_isSymmetric (N := 3) hN hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by
    have := mul_le_mul hJ2 hJ1 hJ.le (by norm_num)
    have e : J ^ 3 = J ^ 2 * J := by ring
    linarith
  have hJ4 : J ^ 4 ≤ J * (1 / 1000000) := by
    have := mul_le_mul_of_nonneg_left hJ3 hJ.le
    have e : J ^ 4 = J * J ^ 3 := by ring
    linarith
  have hJ2q : J ^ 2 ≤ J / 100 := by
    have h := mul_le_mul_of_nonneg_left hJ1 hJ.le
    have e : J ^ 2 = J * J := by ring
    linarith
  have hs3u : Real.sqrt 3 ≤ 17321 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, hψ2, ⟨p2, p4, ε2, ε4, hψ1, hψ3, e2l, e2u, e4l, e4u, hp2, hp4,
    hr2, hr4⟩, htc, hac, hhc, -⟩ := lemA3_N3 hJ hJ1 hM
  have hr1' : refl4 (ψ 1) = ψ 1 := by rw [hψ1]; rfl
  have hr3' : refl4 (ψ 3) = ψ 3 := by rw [hψ3]; rfl
  have hr2' : refl4 (ψ 2) = -ψ 2 := by
    rw [hψ2, refl4_v4, show -(v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2))) =
      (-1 : ℝ) • v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) from (neg_one_smul ℝ _).symm, v4_smul]
    congr 1 <;> ring
  have hif : ∀ (P : Prop) [Decidable P], ((if P then (1 : ℝ) else -1) = 1 ∨ (if P then (1 : ℝ) else -1) = -1) := by
    intro P _; split_ifs <;> simp
  have hsgn : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (a * b = 1 ∨ a * b = -1) := by
    intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  refine ⟨(if 0 ≤ ⟪ψ 1, coordw 3 (phi 3 J 2)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1),
    (if 0 ≤ ⟪ψ 2, coordw 3 (phi 3 J 3)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1),
    (if 0 ≤ ⟪ψ 3, coordw 3 (phi 3 J 4)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1),
    hsgn _ _ (hif _) (hif _), hsgn _ _ (hif _) (hif _), hsgn _ _ (hif _) (hif _), ?_⟩
  intro ty i
  have hun : unitN 3 J = Real.sqrt 3 * J / 18 := if_pos rfl
  have hcD : cDel 3 = 4 / 10 := if_pos rfl
  have hcH : cDelH 3 = 24 / 100 := if_pos rfl
  have hcM : cDmd 3 = 67 / 100 := if_pos rfl
  rw [hun, hcD, hcH, hcM]
  -- the boundary factors ‖D_hψ_l‖
  have hp2s : p2 ^ 2 ≤ 1 := by
    have h1 : |p2| ≤ 1 := hp2.trans (by linarith)
    have h2 := pow_le_one₀ (n := 2) (abs_nonneg p2) h1
    rwa [sq_abs] at h2
  have hp4s : p4 ^ 2 ≤ 1 := by
    have h1 : |p4| ≤ 1 := hp4.trans (by linarith)
    have h2 := pow_le_one₀ (n := 2) (abs_nonneg p4) h1
    rwa [sq_abs] at h2
  obtain ⟨hDh1, hDh3⟩ := hDh3 (ε2 := ε2) (ε4 := ε4) hJ hJ1 (by linarith) (by linarith) (by linarith) e4u hp2s hp4s
  rw [← hψ1] at hDh1
  rw [← hψ3] at hDh3
  have hDh2 : ‖Drow 1 (ψ 2)‖ ≤ 1 := (norm_Drow_le 1 (ψ 2)).trans (hon.1 2).le
  have c1 := e5_cmp_N3 hJ hJ1 hM ψ hon heig hr1' hr2' hr3' ty i 1 (by decide) (708 / 1000) (by norm_num) hDh1
  have c2 := e5_cmp_N3 hJ hJ1 hM ψ hon heig hr1' hr2' hr3' ty i 2 (by decide) 1 le_rfl hDh2
  have c3 := e5_cmp_N3 hJ hJ1 hM ψ hon heig hr1' hr2' hr3' ty i 3 (by decide) (708 / 1000) (by norm_num) hDh3
  set μ0 := hM.eigenvalues finrank_euclideanSpace_fin 0 with hμ0d
  -- the shift bounds
  have hSa : 6 * Real.sqrt 3 * (215 / 1000) * J ^ 2 ≤ 224 / 10000 * J := by
    have h := mul_le_mul_of_nonneg_right hs3u (by positivity : (0 : ℝ) ≤ 6 * (215 / 1000) * J ^ 2)
    linarith
  have hSh : 6 * Real.sqrt 3 * (215 / 1000) * (708 / 1000) * J ^ 2 ≤ 159 / 10000 * J := by
    have h := mul_le_mul_of_nonneg_right hs3u (by positivity : (0 : ℝ) ≤ 6 * (215 / 1000) * (708 / 1000) * J ^ 2)
    linarith
  set S := 6 * Real.sqrt 3 * (215 / 1000) * 1 * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 with hSd
  have hS : S ≤ 224 / 10000 * J + 28 / 10000 * J + 7 * J ^ 4 := by rw [hSd]; linarith
  have hDif : ∀ X : ℝ, X ≤ 1 → 6 * Real.sqrt 3 * (215 / 1000) * X * J ^ 2 + 28 / 10000 * J + 7 * J ^ 4 ≤ S := by
    intro X hX
    rw [hSd]
    have h0 : 0 ≤ 6 * Real.sqrt 3 * (215 / 1000) * J ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hX h0
    linarith
  have hif1 : (if ty = EType.h then (708 / 1000 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
  have c1S := c1.trans (hDif _ hif1)
  have c3S := c3.trans (hDif _ hif1)
  have c2S := c2.trans (hDif _ (by split_ifs <;> norm_num))
  -- δ_3 of t (and bb) from the h value
  have hn0 : 0 < (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h00 : ⟪ψ 0, ψ 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hon.1 0, one_pow]
  have h10 : ⟪ψ 1, ψ 0⟫_ℝ = 0 := hon.2 (by decide)
  have h20 : ⟪ψ 2, ψ 0⟫_ℝ = 0 := hon.2 (by decide)
  rw [hψ0] at h00 h10 h20
  rw [hψ1] at h10
  rw [hψ2] at h20
  obtain ⟨rel1, rel2⟩ := d3_rel (rhoE 3 J) _ β γ p2 (Real.sqrt (1 - p2 ^ 2)) (Real.pi / 4 + ε2) h00 h10 h20
  rw [← hψ0, ← hψ1, ← hψ2] at rel1
  rw [← hψ0, ← hψ2] at rel2
  have hrc : 0 < Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) := by
    have hr0 : 0 < Real.sqrt (1 - p2 ^ 2) := lt_of_lt_of_le (by linarith [pow_pos hJ 4]) hr2
    have hc0 : 0 < Real.cos (Real.pi / 4 + ε2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    positivity
  have hd3t : |18 / (Real.sqrt 3 * J) * ⟪ψ 2, cvec (rhoE 3 J) Dt (ψ 0) (ψ 0)⟫_ℝ - Real.sqrt 2| ≤
      3 / 4 * (21546 / 100000 + 2 * J) * J := by
    have e : 18 / (Real.sqrt 3 * J) * ⟪ψ 2, cvec (rhoE 3 J) Dt (ψ 0) (ψ 0)⟫_ℝ =
        (2 + (18 / (Real.sqrt 3 * J) * ⟪ψ 1, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2)) /
          (2 * (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2))) := by
      rw [rel1, eq_div_iff (by positivity)]; ring
    rw [e]
    have hr1 : Real.sqrt (1 - p2 ^ 2) ≤ 1 := (Real.sqrt_le_sqrt (by linarith [sq_nonneg p2])).trans_eq Real.sqrt_one
    refine d3t_num hJ hJ1 (by linarith [pow_pos hJ 4]) hr1 (by linarith) (by linarith) (by norm_num) ?_ ?_
    · linarith [hhc.1]
    · linarith [hhc.2.1]
  -- the model values of a
  obtain ⟨a1, a2, -, -⟩ := lemA2_N3_a hJ hJ1 hM
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hJ2p := sq_nonneg J
  have hJ3p : 0 ≤ J ^ 3 := by positivity
  have hβ5 : β ≤ J ^ 2 / 5 := by
    have h := mul_le_mul_of_nonneg_right hs3u (by positivity : (0 : ℝ) ≤ J ^ 2 / 9 * (10002 / 10000))
    linarith
  have hγ15 : γ ≤ J ^ 3 / 15 := by
    have h := mul_le_mul_of_nonneg_right hs3u (by positivity : (0 : ℝ) ≤ J ^ 3 / 27 * (10002 / 10000))
    linarith
  have hsum : 1 + 2 * β ^ 2 + γ ^ 2 ≤ 1 + J ^ 4 / 2 := by
    have h1 := pow_le_pow_left₀ hβ0 hβ5 2
    have h2 := pow_le_pow_left₀ hγ0 hγ15 2
    have e1 : (J ^ 2 / 5) ^ 2 = J ^ 4 / 25 := by ring
    have e2 : (J ^ 3 / 15) ^ 2 = J ^ 4 * J ^ 2 / 225 := by ring
    have h4 : J ^ 4 * J ^ 2 ≤ J ^ 4 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 (by positivity)
    have h4p : 0 ≤ J ^ 4 := by positivity
    linarith
  have hs2 : ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (1 + 2 * β ^ 2 + γ ^ 2) = 1 := by
    rw [rpow_neg_half_sq (by positivity)]; field_simp
  set n := (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) with hnd
  have hs1 : 1 ≤ 1 + 2 * β ^ 2 + γ ^ 2 := by linarith [sq_nonneg β, sq_nonneg γ]
  have hn1 : n ≤ 1 := by
    by_contra hc
    push_neg at hc
    have h1 : 1 < n ^ 2 := by
      have h := one_lt_mul_of_lt_of_le hc hc.le
      have e : n ^ 2 = n * n := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg n)
    linarith
  have hn : 1 - J ^ 4 ≤ n := by
    have hn2 : n ^ 2 ≤ n := by
      have h := mul_le_of_le_one_left hn0.le hn1
      have e : n ^ 2 = n * n := by ring
      linarith
    have hn2le : n ^ 2 ≤ 1 := by linarith
    have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg n)
    have e : n ^ 2 * (1 + J ^ 4 / 2) = n ^ 2 + n ^ 2 * (J ^ 4 / 2) := by ring
    have h' : n ^ 2 * (J ^ 4 / 2) ≤ J ^ 4 / 2 := mul_le_of_le_one_left (by positivity) hn2le
    have h4p : 0 ≤ J ^ 4 := by positivity
    linarith
  have he : Mw 3 J (n • v4 1 β γ β) = μ0 • (n • v4 1 β γ β) := by rw [← hψ0]; exact heig 0
  have hd3a : |18 / (Real.sqrt 3 * J) * ⟪ψ 2, uaE 3 J μ0 (ψ 0)⟫_ℝ - Real.sqrt 2| ≤ J / 20 := by
    rw [hψ0, hψ2]
    exact d3a_N3 hJ hJ1 he (by linarith) a2 hn0 hn1 hn hβ0 hβ5 hγ0 hγ15
  -- the clauses
  have hmem1 : cvec (rhoE 3 J) Dt (ψ 0) (ψ 0) ∈
      [cvec (rhoE 3 J) Dt (ψ 0) (ψ 0), cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0)] := by simp
  have hmem2 : cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0) ∈
      [cvec (rhoE 3 J) Dt (ψ 0) (ψ 0), cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0)] := by simp
  have hmem3 : uaE 3 J μ0 (ψ 0) ∈ [uaE 3 J μ0 (ψ 0), refl4 (uaE 3 J μ0 (ψ 0))] := by simp
  have hmem4 : refl4 (uaE 3 J μ0 (ψ 0)) ∈ [uaE 3 J μ0 (ψ 0), refl4 (uaE 3 J μ0 (ψ 0))] := by simp
  have hpar := (errE0_parity (N := 3) (Or.inl rfl) hJ hJ1).2.2.1
  have c1' : |((if 0 ≤ ⟪ψ 1, coordw 3 (phi 3 J 2)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 3 J ty i 2 -
      ⟪ψ 1, mvec 3 J μ0 (ψ 0) ty⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤ S := c1S
  have c2' : |((if 0 ≤ ⟪ψ 2, coordw 3 (phi 3 J 3)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 3 J ty i 3 -
      ⟪ψ 2, mvec 3 J μ0 (ψ 0) ty⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤ S := c2S
  have c3' : |((if 0 ≤ ⟪ψ 3, coordw 3 (phi 3 J 4)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 3 J ty i 4 -
      ⟪ψ 3, mvec 3 J μ0 (ψ 0) ty⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤ S := c3S
  have c1h : ty = EType.h → |((if 0 ≤ ⟪ψ 1, coordw 3 (phi 3 J 2)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 3 J ty i 2 -
      ⟪ψ 1, mvec 3 J μ0 (ψ 0) ty⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤
        159 / 10000 * J + 28 / 10000 * J + 7 * J ^ 4 := by
    intro h
    have := c1
    rw [if_pos h] at this
    exact this.trans (by linarith)
  have c3h : ty = EType.h → |((if 0 ≤ ⟪ψ 3, coordw 3 (phi 3 J 4)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 3 J ty i 4 -
      ⟪ψ 3, mvec 3 J μ0 (ψ 0) ty⟫_ℝ) / (Real.sqrt 3 * J / 18)| ≤
        159 / 10000 * J + 28 / 10000 * J + 7 * J ^ 4 := by
    intro h
    have := c3
    rw [if_pos h] at this
    exact this.trans (by linarith)
  clear c1 c2 c3 c1S c2S c3S
  set s2 := (if 0 ≤ ⟪ψ 1, coordw 3 (phi 3 J 2)⟫_ℝ then (1 : ℝ) else -1) *
    (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) with hs2d
  set s3 := (if 0 ≤ ⟪ψ 2, coordw 3 (phi 3 J 3)⟫_ℝ then (1 : ℝ) else -1) *
    (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) with hs3d
  set s4 := (if 0 ≤ ⟪ψ 3, coordw 3 (phi 3 J 4)⟫_ℝ then (1 : ℝ) else -1) *
    (if 0 ≤ ⟪ψ 0, coordw 3 (G2S4a.phi1 3 J)⟫_ℝ then (1 : ℝ) else -1) with hs4d
  have tb : ∀ m : EuclideanSpace ℝ (Fin 4), m = mvec 3 J μ0 (ψ 0) ty →
      3621 / 10000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 1, m⟫_ℝ - 1 →
      18 / (Real.sqrt 3 * J) * ⟪ψ 1, m⟫_ℝ - 1 ≤ 36633 / 100000 * J →
      -(36856 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪ψ 3, m⟫_ℝ - 1 →
      18 / (Real.sqrt 3 * J) * ⟪ψ 3, m⟫_ℝ - 1 ≤ -(36433 / 100000) * J →
      |s2 * ahat 3 J ty i 2 / (Real.sqrt 3 * J / 18) - 1| ≤ 4 / 10 * J ∧
        |s4 * ahat 3 J ty i 4 / (Real.sqrt 3 * J / 18) - 1| ≤ 4 / 10 * J ∧
        67 / 100 * J ≤ s2 * ahat 3 J ty i 2 / (Real.sqrt 3 * J / 18) - s4 * ahat 3 J ty i 4 / (Real.sqrt 3 * J / 18) := by
    intro m hm q1 q2 q3 q4
    subst hm
    obtain ⟨b1, -, b3⟩ := G2Num.WeakE2E5N3.E5_bounds_N3 hJ hJ1
    refine ⟨(e5_one3 hJ c1' (δ := 36856 / 100000 * J) (by rw [abs_le]; constructor <;> linarith)).trans
      (by linarith), (e5_one3 hJ c3' (δ := 36856 / 100000 * J) (by rw [abs_le]; constructor <;> linarith)).trans
      (by linarith), ?_⟩
    have := e5_dd3 c1' c3'
    linarith
  have e3t : 3 / 4 * (21546 / 100000 + 2 * J) * J = 3 / 4 * (21546 / 100000) * J + 3 / 2 * J ^ 2 := by ring
  cases ty with
  | t =>
    obtain ⟨q1, q2, q3, q4⟩ := htc _ hmem1
    refine ⟨fun _ => tb (cvec (rhoE 3 J) Dt (ψ 0) (ψ 0)) rfl (by linarith) q2 (by linarith) (by linarith),
      fun _ => (e5_one3 hJ c2' hd3t).trans (by linarith), fun h => False.elim h, fun h => absurd h (by decide)⟩
  | h =>
    refine ⟨fun hh => by rcases hh with hh | hh <;> exact False.elim hh, fun h => False.elim h,
      fun h => False.elim h, fun _ => ⟨?_, ?_, ahat_h_three hN hJ hpar i⟩⟩
    · have hb1 : |18 / (Real.sqrt 3 * J) * ⟪ψ 1, mvec 3 J μ0 (ψ 0) EType.h⟫_ℝ - 2| ≤ 21546 / 100000 * J := by
        show |18 / (Real.sqrt 3 * J) * ⟪ψ 1, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2| ≤ _
        rw [abs_le]; constructor <;> linarith [hhc.1, hhc.2.1]
      exact (e5_one3 hJ (c1h rfl) hb1).trans (by linarith)
    · have hb3 : |18 / (Real.sqrt 3 * J) * ⟪ψ 3, mvec 3 J μ0 (ψ 0) EType.h⟫_ℝ - 2| ≤ 21223 / 100000 * J := by
        show |18 / (Real.sqrt 3 * J) * ⟪ψ 3, cvec (rhoE 3 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2| ≤ _
        rw [abs_le]; constructor <;> linarith [hhc.2.2.1, hhc.2.2.2.1]
      exact (e5_one3 hJ (c3h rfl) hb3).trans (by linarith)
  | bb =>
    obtain ⟨q1, q2, q3, q4⟩ := htc _ hmem2
    have hm3 : |18 / (Real.sqrt 3 * J) * ⟪ψ 2, mvec 3 J μ0 (ψ 0) EType.bb⟫_ℝ - -Real.sqrt 2| ≤
        3 / 4 * (21546 / 100000 + 2 * J) * J := by
      show |18 / (Real.sqrt 3 * J) * ⟪ψ 2, cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0)⟫_ℝ - -Real.sqrt 2| ≤ _
      rw [rel2, ← abs_neg]
      convert hd3t using 2
      ring
    refine ⟨fun _ => tb (cvec (rhoE 3 J) Dbb (ψ 0) (ψ 0)) rfl (by linarith) q2 (by linarith) (by linarith),
      fun h => False.elim h, fun _ => ?_, fun h => absurd h (by decide)⟩
    have := (e5_one3 hJ c2' hm3).trans (show _ ≤ 4 / 10 * J by linarith)
    rwa [sub_neg_eq_add] at this
  | a =>
    obtain ⟨q1, q2, q3, q4⟩ := hac _ hmem3
    refine ⟨fun _ => tb (uaE 3 J μ0 (ψ 0)) rfl (by linarith) q2 q3 q4,
      fun _ => (e5_one3 hJ c2' hd3a).trans (by linarith), fun h => False.elim h, fun h => absurd h (by decide)⟩
  | b =>
    obtain ⟨q1, q2, q3, q4⟩ := hac _ hmem4
    have hm3 : |18 / (Real.sqrt 3 * J) * ⟪ψ 2, mvec 3 J μ0 (ψ 0) EType.b⟫_ℝ - -Real.sqrt 2| ≤ J / 20 := by
      show |18 / (Real.sqrt 3 * J) * ⟪ψ 2, refl4 (uaE 3 J μ0 (ψ 0))⟫_ℝ - -Real.sqrt 2| ≤ _
      rw [← inner_refl4, hr2', inner_neg_left, ← abs_neg]
      convert hd3a using 2
      ring
    refine ⟨fun _ => tb (refl4 (uaE 3 J μ0 (ψ 0))) rfl (by linarith) q2 q3 q4, fun h => False.elim h,
      fun _ => ?_, fun h => absurd h (by decide)⟩
    have := (e5_one3 hJ c2' hm3).trans (show _ ≤ 4 / 10 * J by linarith)
    rwa [sub_neg_eq_add] at this

variable {N : ℕ}

/-- **(E5) of Lemma A.4 at N = 3 and N = 4** -/
theorem errE5 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∃ s2 s3 s4 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧
      ∀ (ty : EType) (i : ℕ),
        ((ty.isTop ∨ ty.isBot) → |s2 * ahat N J ty i 2 / unitN N J - 1| ≤ cDel N * J ∧
            |s4 * ahat N J ty i 4 / unitN N J - 1| ≤ cDel N * J ∧
            cDmd N * J ≤ s2 * ahat N J ty i 2 / unitN N J - s4 * ahat N J ty i 4 / unitN N J) ∧
        (ty.isTop → |s3 * ahat N J ty i 3 / unitN N J - Real.sqrt 2| ≤ cDel N * J) ∧
        (ty.isBot → |s3 * ahat N J ty i 3 / unitN N J + Real.sqrt 2| ≤ cDel N * J) ∧
        (ty = EType.h → |s2 * ahat N J ty i 2 / unitN N J - 2| ≤ cDelH N * J ∧
            |s4 * ahat N J ty i 4 / unitN N J - 2| ≤ cDelH N * J ∧ ahat N J ty i 3 = 0) := by
  rcases hN with rfl | rfl
  · exact errE5_N3 hJ hJ1
  · exact errE5_N4 hJ hJ1

end G2S1W
