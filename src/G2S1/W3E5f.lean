/-
G2S1.W3E5f (W3d;: (E5) of Lemma A.4 at N = 4 in the form of, from the
comparisons e5_cmp_N4 and the model values: Lemma A.3 for l = 2, 4, δ_3 of t and bb from the h value (d3_rel, d3t_num), δ_3 of a
from T_{X,4} (d3a_N4), b and bb by the top-bottom reflection, and â_3 = 0 for h by parity.
-/
import G2S1.W3E5e

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

theorem e5_one {J a m S δ c : ℝ} (hJ : 0 < J) (h1 : |(a - m) / (J / 16)| ≤ S) (h2 : |16 / J * m - c| ≤ δ) :
    |a / (J / 16) - c| ≤ S + δ := by
  have e : m / (J / 16) = 16 / J * m := by rw [div_div_eq_mul_div]; ring
  exact e5_combine (by positivity) h1 (by rw [e]; exact h2)

theorem e5_dd {J a2 a4 m2 m4 S : ℝ} (hJ : 0 < J) (h1 : |(a2 - m2) / (J / 16)| ≤ S)
    (h3 : |(a4 - m4) / (J / 16)| ≤ S) : 16 / J * m2 - 16 / J * m4 - 2 * S ≤ a2 / (J / 16) - a4 / (J / 16) := by
  have e : ∀ a m : ℝ, (a - m) / (J / 16) = a / (J / 16) - 16 / J * m := fun a m => by
    rw [sub_div, div_div_eq_mul_div m]; ring
  rw [e] at h1 h3
  rw [abs_le] at h1 h3
  linarith [h1.1, h3.2]

set_option maxHeartbeats 1000000 in
theorem errE5_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∃ s2 s3 s4 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧
      ∀ (ty : EType) (i : ℕ),
        ((ty.isTop ∨ ty.isBot) → |s2 * ahat 4 J ty i 2 / unitN 4 J - 1| ≤ cDel 4 * J ∧
            |s4 * ahat 4 J ty i 4 / unitN 4 J - 1| ≤ cDel 4 * J ∧
            cDmd 4 * J ≤ s2 * ahat 4 J ty i 2 / unitN 4 J - s4 * ahat 4 J ty i 4 / unitN 4 J) ∧
        (ty.isTop → |s3 * ahat 4 J ty i 3 / unitN 4 J - Real.sqrt 2| ≤ cDel 4 * J) ∧
        (ty.isBot → |s3 * ahat 4 J ty i 3 / unitN 4 J + Real.sqrt 2| ≤ cDel 4 * J) ∧
        (ty = EType.h → |s2 * ahat 4 J ty i 2 / unitN 4 J - 2| ≤ cDelH 4 * J ∧
            |s4 * ahat 4 J ty i 4 / unitN 4 J - 2| ≤ cDelH 4 * J ∧ ahat 4 J ty i 3 = 0) := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hM := Mw_isSymmetric (N := 4) hN hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by
    have := mul_le_mul hJ2 hJ1 hJ.le (by norm_num)
    have e : J ^ 3 = J ^ 2 * J := by ring
    linarith
  have hJ4 : J ^ 4 ≤ J * (1 / 1000000) := by
    have := mul_le_mul_of_nonneg_left hJ3 hJ.le
    have e : J ^ 4 = J * J ^ 3 := by ring
    linarith
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, bl, bu, gl, gu⟩, hψ2, ⟨p2, p4, ε2, ε4, hψ1, hψ3, e2l, e2u, e4l, e4u, hp2, hp4,
    hr2, hr4⟩, htc, hac, hhc, -⟩ := lemA3_N4 hJ hJ1 hM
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
  refine ⟨(if 0 ≤ ⟪ψ 1, coordw 4 (phi 4 J 2)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1),
    (if 0 ≤ ⟪ψ 2, coordw 4 (phi 4 J 3)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1),
    (if 0 ≤ ⟪ψ 3, coordw 4 (phi 4 J 4)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1),
    hsgn _ _ (hif _) (hif _), hsgn _ _ (hif _) (hif _), hsgn _ _ (hif _) (hif _), ?_⟩
  intro ty i
  have hun : unitN 4 J = J / 16 := if_neg (by norm_num)
  have hcD : cDel 4 = 29 / 100 := if_neg (by norm_num)
  have hcH : cDelH 4 = 20 / 100 := if_neg (by norm_num)
  have hcM : cDmd 4 = 48 / 100 := if_neg (by norm_num)
  rw [hun, hcD, hcH, hcM]
  set S := 164 / 10000 * J + 10 * J ^ 4 + 36 / 10000 * J with hSd
  have c1 := e5_cmp_N4 hJ hJ1 hM ψ hon heig hr1' hr2' hr3' ty i 1 (by decide)
  have c2 := e5_cmp_N4 hJ hJ1 hM ψ hon heig hr1' hr2' hr3' ty i 2 (by decide)
  have c3 := e5_cmp_N4 hJ hJ1 hM ψ hon heig hr1' hr2' hr3' ty i 3 (by decide)
  set μ0 := hM.eigenvalues finrank_euclideanSpace_fin 0 with hμ0d
  -- δ_3 of t (and bb) from the h value
  have hn0 : 0 < (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h00 : ⟪ψ 0, ψ 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hon.1 0, one_pow]
  have h10 : ⟪ψ 1, ψ 0⟫_ℝ = 0 := hon.2 (by decide)
  have h20 : ⟪ψ 2, ψ 0⟫_ℝ = 0 := hon.2 (by decide)
  rw [hψ0] at h00 h10 h20
  rw [hψ1] at h10
  rw [hψ2] at h20
  obtain ⟨rel1, rel2⟩ := d3_rel (rhoE 4 J) _ β γ p2 (Real.sqrt (1 - p2 ^ 2)) (Real.pi / 4 + ε2) h00 h10 h20
  rw [← hψ0, ← hψ1, ← hψ2] at rel1
  rw [← hψ0, ← hψ2] at rel2
  have hhc1 := hhc.1
  have hhc2 := hhc.2.1
  have hrc : 0 < Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2) := by
    have hr0 : 0 < Real.sqrt (1 - p2 ^ 2) := lt_of_lt_of_le (by linarith [pow_pos hJ 4]) hr2
    have hc0 : 0 < Real.cos (Real.pi / 4 + ε2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    positivity
  have hd3t : |16 / J * ⟪ψ 2, cvec (rhoE 4 J) Dt (ψ 0) (ψ 0)⟫_ℝ - Real.sqrt 2| ≤
      3 / 4 * (17902 / 100000 + 2 * J) * J := by
    have e : 16 / J * ⟪ψ 2, cvec (rhoE 4 J) Dt (ψ 0) (ψ 0)⟫_ℝ =
        (2 + (16 / J * ⟪ψ 1, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2)) /
          (2 * (Real.sqrt (1 - p2 ^ 2) * Real.cos (Real.pi / 4 + ε2))) := by
      rw [rel1, eq_div_iff (by positivity)]; ring
    rw [e]
    have hr1 : Real.sqrt (1 - p2 ^ 2) ≤ 1 := (Real.sqrt_le_sqrt (by linarith [sq_nonneg p2])).trans_eq Real.sqrt_one
    refine d3t_num hJ hJ1 (by linarith [pow_pos hJ 4]) hr1 (by linarith) (by linarith) (by norm_num) ?_ ?_
    · linarith
    · linarith
  -- the model values of a
  obtain ⟨a1, a2, -, -⟩ := lemA2_a hJ hJ1 hM
  have hβ0 : 0 ≤ β := le_trans (by positivity) bl
  have hγ0 : 0 ≤ γ := le_trans (by positivity) gl
  have hJ2p := sq_nonneg J
  have hJ3p : 0 ≤ J ^ 3 := by positivity
  have hβ7 : β ≤ J ^ 2 / 7 := by linarith
  have hγ30 : γ ≤ J ^ 3 / 30 := by linarith
  have hsum : 1 + 2 * β ^ 2 + γ ^ 2 ≤ 1 + J ^ 4 / 2 := by
    have h1 := pow_le_pow_left₀ hβ0 hβ7 2
    have h2 := pow_le_pow_left₀ hγ0 hγ30 2
    have e1 : (J ^ 2 / 7) ^ 2 = J ^ 4 / 49 := by ring
    have e2 : (J ^ 3 / 30) ^ 2 = J ^ 4 * J ^ 2 / 900 := by ring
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
  have he : Mw 4 J (n • v4 1 β γ β) = μ0 • (n • v4 1 β γ β) := by rw [← hψ0]; exact heig 0
  have hd3a : |16 / J * ⟪ψ 2, uaE 4 J μ0 (ψ 0)⟫_ℝ - Real.sqrt 2| ≤ J / 20 := by
    rw [hψ0, hψ2]
    exact d3a_N4 hJ hJ1 he (by linarith) a2 hn0 hn1 hn hβ0 hβ7 hγ0 hγ30
  -- the clauses
  have hmem1 : cvec (rhoE 4 J) Dt (ψ 0) (ψ 0) ∈
      [cvec (rhoE 4 J) Dt (ψ 0) (ψ 0), cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0)] := by simp
  have hmem2 : cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0) ∈
      [cvec (rhoE 4 J) Dt (ψ 0) (ψ 0), cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0)] := by simp
  have hmem3 : uaE 4 J μ0 (ψ 0) ∈ [uaE 4 J μ0 (ψ 0), refl4 (uaE 4 J μ0 (ψ 0))] := by simp
  have hmem4 : refl4 (uaE 4 J μ0 (ψ 0)) ∈ [uaE 4 J μ0 (ψ 0), refl4 (uaE 4 J μ0 (ψ 0))] := by simp
  have hpar := (errE0_parity (N := 4) (Or.inr rfl) hJ hJ1).2.2.1
  have c1' : |((if 0 ≤ ⟪ψ 1, coordw 4 (phi 4 J 2)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 4 J ty i 2 -
      ⟪ψ 1, mvec 4 J μ0 (ψ 0) ty⟫_ℝ) / (J / 16)| ≤ S := c1
  have c2' : |((if 0 ≤ ⟪ψ 2, coordw 4 (phi 4 J 3)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 4 J ty i 3 -
      ⟪ψ 2, mvec 4 J μ0 (ψ 0) ty⟫_ℝ) / (J / 16)| ≤ S := c2
  have c3' : |((if 0 ≤ ⟪ψ 3, coordw 4 (phi 4 J 4)⟫_ℝ then (1 : ℝ) else -1) *
      (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) * ahat 4 J ty i 4 -
      ⟪ψ 3, mvec 4 J μ0 (ψ 0) ty⟫_ℝ) / (J / 16)| ≤ S := c3
  clear c1 c2 c3
  set s2 := (if 0 ≤ ⟪ψ 1, coordw 4 (phi 4 J 2)⟫_ℝ then (1 : ℝ) else -1) *
    (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) with hs2d
  set s3 := (if 0 ≤ ⟪ψ 2, coordw 4 (phi 4 J 3)⟫_ℝ then (1 : ℝ) else -1) *
    (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) with hs3d
  set s4 := (if 0 ≤ ⟪ψ 3, coordw 4 (phi 4 J 4)⟫_ℝ then (1 : ℝ) else -1) *
    (if 0 ≤ ⟪ψ 0, coordw 4 (G2S4a.phi1 4 J)⟫_ℝ then (1 : ℝ) else -1) with hs4d
  have hS : S = 2 / 100 * J + 10 * J ^ 4 := by rw [hSd]; ring
  have hJ2q : J ^ 2 ≤ J / 100 := by
    have h := mul_le_mul_of_nonneg_left hJ1 hJ.le
    have e : J ^ 2 = J * J := by ring
    linarith
  have tb : ∀ m : EuclideanSpace ℝ (Fin 4), m = mvec 4 J μ0 (ψ 0) ty →
      26313 / 100000 * J ≤ 16 / J * ⟪ψ 1, m⟫_ℝ - 1 → 16 / J * ⟪ψ 1, m⟫_ℝ - 1 ≤ 26579 / 100000 * J →
      -(26719 / 100000) * J ≤ 16 / J * ⟪ψ 3, m⟫_ℝ - 1 → 16 / J * ⟪ψ 3, m⟫_ℝ - 1 ≤ -(26453 / 100000) * J →
      |s2 * ahat 4 J ty i 2 / (J / 16) - 1| ≤ 29 / 100 * J ∧ |s4 * ahat 4 J ty i 4 / (J / 16) - 1| ≤ 29 / 100 * J ∧
        48 / 100 * J ≤ s2 * ahat 4 J ty i 2 / (J / 16) - s4 * ahat 4 J ty i 4 / (J / 16) := by
    intro m hm q1 q2 q3 q4
    subst hm
    refine ⟨(e5_one hJ c1' (δ := 26719 / 100000 * J) (by rw [abs_le]; constructor <;> linarith)).trans
      (by linarith), (e5_one hJ c3' (δ := 26719 / 100000 * J) (by rw [abs_le]; constructor <;> linarith)).trans
      (by linarith), ?_⟩
    have := e5_dd hJ c1' c3'
    linarith
  have e3t : 3 / 4 * (17902 / 100000 + 2 * J) * J = 3 / 4 * (17902 / 100000) * J + 3 / 2 * J ^ 2 := by ring
  cases ty with
  | t =>
    obtain ⟨q1, q2, q3, q4⟩ := htc _ hmem1
    refine ⟨fun _ => tb (cvec (rhoE 4 J) Dt (ψ 0) (ψ 0)) rfl (by linarith) q2 (by linarith) q4,
      fun _ => (e5_one hJ c2' hd3t).trans (by linarith), fun h => False.elim h, fun h => absurd h (by decide)⟩
  | h =>
    refine ⟨fun hh => by rcases hh with hh | hh <;> exact False.elim hh, fun h => False.elim h,
      fun h => False.elim h, fun _ => ⟨?_, ?_, ahat_h_three hN hJ hpar i⟩⟩
    · have hb1 : |16 / J * ⟪ψ 1, mvec 4 J μ0 (ψ 0) EType.h⟫_ℝ - 2| ≤ 17902 / 100000 * J := by
        show |16 / J * ⟪ψ 1, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2| ≤ _
        rw [abs_le]; constructor <;> linarith [hhc.1, hhc.2.1]
      exact (e5_one hJ c1' hb1).trans (by linarith)
    · have hb3 : |16 / J * ⟪ψ 3, mvec 4 J μ0 (ψ 0) EType.h⟫_ℝ - 2| ≤ 17685 / 100000 * J := by
        show |16 / J * ⟪ψ 3, cvec (rhoE 4 J) Dh (ψ 0) (ψ 0)⟫_ℝ - 2| ≤ _
        rw [abs_le]; constructor <;> linarith [hhc.2.2.1, hhc.2.2.2.1]
      exact (e5_one hJ c3' hb3).trans (by linarith)
  | bb =>
    obtain ⟨q1, q2, q3, q4⟩ := htc _ hmem2
    have hm3 : |16 / J * ⟪ψ 2, mvec 4 J μ0 (ψ 0) EType.bb⟫_ℝ - -Real.sqrt 2| ≤
        3 / 4 * (17902 / 100000 + 2 * J) * J := by
      show |16 / J * ⟪ψ 2, cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0)⟫_ℝ - -Real.sqrt 2| ≤ _
      rw [rel2, ← abs_neg]
      convert hd3t using 2
      ring
    refine ⟨fun _ => tb (cvec (rhoE 4 J) Dbb (ψ 0) (ψ 0)) rfl (by linarith) q2 (by linarith) q4, fun h => False.elim h, fun _ => ?_,
      fun h => absurd h (by decide)⟩
    have := (e5_one hJ c2' hm3).trans (show _ ≤ 29 / 100 * J by linarith)
    rwa [sub_neg_eq_add] at this
  | a =>
    obtain ⟨q1, q2, q3, q4⟩ := hac _ hmem3
    refine ⟨fun _ => tb (uaE 4 J μ0 (ψ 0)) rfl q1 q2 q3 q4, fun _ => (e5_one hJ c2' hd3a).trans (by linarith),
      fun h => False.elim h, fun h => absurd h (by decide)⟩
  | b =>
    obtain ⟨q1, q2, q3, q4⟩ := hac _ hmem4
    have hm3 : |16 / J * ⟪ψ 2, mvec 4 J μ0 (ψ 0) EType.b⟫_ℝ - -Real.sqrt 2| ≤ J / 20 := by
      show |16 / J * ⟪ψ 2, refl4 (uaE 4 J μ0 (ψ 0))⟫_ℝ - -Real.sqrt 2| ≤ _
      rw [← inner_refl4, hr2', inner_neg_left, ← abs_neg]
      convert hd3a using 2
      ring
    refine ⟨fun _ => tb (refl4 (uaE 4 J μ0 (ψ 0))) rfl q1 q2 q3 q4, fun h => False.elim h, fun _ => ?_, fun h => absurd h (by decide)⟩
    have := (e5_one hJ c2' hm3).trans (show _ ≤ 29 / 100 * J by linarith)
    rwa [sub_neg_eq_add] at this

end G2S1W
