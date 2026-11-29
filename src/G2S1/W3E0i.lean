/-
G2S1.W3E0i (W3a;: the mode parities (errE0_parity). λ_1 > ... > λ_5 at both N, so each
φ_k (k ≤ 4) spans its eigenspace; the flip commutes with T, so flip φ_k = c·φ_k; the sign c is read off the four-state
eigenvector ψ_k (even for k = 1, 2, 4, odd for k = 3), because ψ̂_k = P_w φ_k lies close to the line of ψ_k.
-/
import G2S1.W3E0h

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

/-- S φ_k = λ_k φ_k for a good S -/
theorem good_dPhi (S : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hS : GoodOp S) (k : ℕ) :
    S (dPhi S k) = dLam S k • dPhi S k := by
  have h := deflOp_dPhi S hS k
  rwa [deflOp_apply_of_orth S k _ (fun j hj => by
    rw [real_inner_comm]; exact (deflOp_kills S hS k).2 j hj)] at h

theorem rank1_zero' : rank1 (0 : Lp ℝ 2 (mu3 N)) = 0 :=
  ContinuousLinearMap.ext fun x => by rw [rank1_apply, smul_zero]; rfl

/-- a strict drop λ_{m+2} < λ_{m+1} forces φ_{m+1} ≠ 0 -/
theorem dPhi_ne_zero_of_dec (S : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hS : GoodOp S) (m : ℕ)
    (hdec : dLam S (m + 1) < dLam S m) : dPhi S m ≠ 0 := by
  intro h0
  have h1 : deflOp S (m + 1) = deflOp S m := by
    rw [deflOp_succ, h0, rank1_zero', smul_zero, sub_zero]
  have e1 := dLam_eq_norm S hS (m + 1)
  have e2 := dLam_eq_norm S hS m
  rw [h1, ← e2] at e1
  linarith

/-- **simplicity**: an eigenvector of S at λ_{m+1}, strictly below the earlier λ's and strictly above λ_{m+2}, lies on
φ_{m+1} -/
theorem simple_mode (S : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hS : GoodOp S) (m : ℕ)
    (hdec : dLam S (m + 1) < dLam S m) (hprev : ∀ i < m, dLam S m < dLam S i)
    (v : Lp ℝ 2 (mu3 N)) (hv : S v = dLam S m • v) : v = ⟪dPhi S m, v⟫_ℝ • dPhi S m := by
  have hne := dPhi_ne_zero_of_dec S hS m hdec
  have hunit : ⟪dPhi S m, dPhi S m⟫_ℝ = 1 := inner_dPhi_self S hS m hne
  have horth : ∀ i < m, ⟪dPhi S i, v⟫_ℝ = 0 := by
    intro i hi
    have h1 : ⟪S (dPhi S i), v⟫_ℝ = ⟪dPhi S i, S v⟫_ℝ := sa_inner S hS.2.1 _ _
    rw [good_dPhi S hS i, hv, real_inner_smul_left, real_inner_smul_right] at h1
    have h2 : (dLam S i - dLam S m) * ⟪dPhi S i, v⟫_ℝ = 0 := by rw [sub_mul]; linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith [hprev i hi]
    · exact h
  have hkill : ∀ i < m, ⟪dPhi S i, dPhi S m⟫_ℝ = 0 := fun i hi => by
    rw [real_inner_comm]; exact (deflOp_kills S hS m).2 i hi
  set c := ⟪dPhi S m, v⟫_ℝ with hc
  set w := v - c • dPhi S m with hw
  have hwo : ∀ i < m + 1, ⟪dPhi S i, w⟫_ℝ = 0 := by
    intro i hi
    rw [hw, inner_sub_right, real_inner_smul_right]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [horth i h, hkill i h, mul_zero, sub_zero]
    · rw [h, hunit, mul_one, ← hc, sub_self]
  have hSw : S w = dLam S m • w := by
    rw [hw, map_sub, map_smul, hv, good_dPhi S hS m, smul_sub, smul_comm c (dLam S m) (dPhi S m)]
  have hdw : deflOp S (m + 1) w = dLam S m • w := by
    rw [deflOp_apply_of_orth S (m + 1) w hwo, hSw]
  by_contra hcon
  have hw0 : w ≠ 0 := fun h0 => hcon (sub_eq_zero.mp (by rw [← hw]; exact h0))
  have hle : ‖deflOp S (m + 1) w‖ ≤ dLam S (m + 1) * ‖w‖ := by
    rw [dLam_eq_norm S hS (m + 1)]; exact (deflOp S (m + 1)).le_opNorm w
  rw [hdw, norm_smul, Real.norm_of_nonneg (dLam_nonneg S hS m)] at hle
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  nlinarith

/-- the flip maps φ_{m+1} to a multiple of itself when λ_{m+1} is simple in the sense above -/
theorem flip_mode (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ)
    (hdec : dLam (S0op N J) (m + 1) < dLam (S0op N J) m)
    (hprev : ∀ i < m, dLam (S0op N J) m < dLam (S0op N J) i) :
    ∃ c : ℝ, flipL N (dPhi (S0op N J) m) = c • dPhi (S0op N J) m := by
  have hg := S0op_good hN hJ
  have hv : S0op N J (flipL N (dPhi (S0op N J) m)) = dLam (S0op N J) m • flipL N (dPhi (S0op N J) m) := by
    rw [← flipL_S0op hN hJ, good_dPhi _ hg m, map_smul]
  exact ⟨_, simple_mode _ hg m hdec hprev _ hv⟩

/-- the sign: if flip φ = c φ, refl4 e = ε e and ψ̂ = P_w φ lies close to the line of e, then c = ε -/
theorem flip_sign (hN : 2 ≤ N) (φ : Lp ℝ 2 (mu3 N)) (hφH : φ ∈ Hinv N) (hφ1 : ‖φ‖ = 1)
    (c : ℝ) (hflip : flipL N φ = c • φ) (e : EuclideanSpace ℝ (Fin 4)) (ε : ℝ) (he : refl4 e = ε • e)
    (r q : ℝ) (hr : ‖G2Num.Eigen.perpPart e (coordw N (Pw N φ))‖ ≤ r) (hq : ‖Qw N φ‖ ≤ q) (hrq : r + q < 1) :
    c = ε := by
  have hrx : refl4 (coordw N (Pw N φ)) = c • coordw N (Pw N φ) := by
    rw [← coordw_flipL hN, flipL_Pw hN, hflip, map_smul, coordw_smul]
  have hex : (ε - c) * ⟪e, coordw N (Pw N φ)⟫_ℝ = 0 := by
    have h1 := inner_refl4 e (coordw N (Pw N φ))
    rw [he, hrx, real_inner_smul_left, real_inner_smul_right] at h1
    rw [sub_mul]; linarith
  by_contra hne
  have h0 : ⟪e, coordw N (Pw N φ)⟫_ℝ = 0 := (mul_eq_zero.mp hex).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have hxp : coordw N (Pw N φ) = G2Num.Eigen.perpPart e (coordw N (Pw N φ)) := by
    have h := perp_decomp e (coordw N (Pw N φ))
    rw [h0, zero_smul, zero_add] at h
    exact h
  have hPw : ‖Pw N φ‖ ≤ r := by
    have h1 : ‖coordw N (Pw N φ)‖ = ‖Pw N φ‖ := by rw [norm_coordw hN, Pw_Pw hN]
    rw [← h1, hxp]; exact hr
  have hsplit : ‖φ‖ ≤ ‖Pw N φ‖ + ‖Qw N φ‖ := by
    have h := norm_add_le (Pw N φ) (Qw N φ)
    rwa [Pw_add_Qw φ hφH] at h
  linarith

/-- the parity of φ_{j+1} from the reflection parity of ψ_j -/
theorem parity_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw N J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k)
    (hinj : ∀ j k : Fin 4, j ≠ k → hM.eigenvalues finrank_euclideanSpace_fin j ≠ hM.eigenvalues finrank_euclideanSpace_fin k)
    (hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m) (r q : ℝ)
    (hr : ∀ j : Fin 4, ‖G2Num.Eigen.perpPart (hM.eigenvectorBasis finrank_euclideanSpace_fin j)
      (coordw N (Pw N (phi N J (j.val + 1))))‖ ≤ r)
    (hq : ∀ j : Fin 4, ‖Qw N (phi N J (j.val + 1))‖ ≤ q) (hrq : r + q < 1)
    (j : Fin 4) (ε : ℝ) (hrefl : refl4 (ψ j) = ε • ψ j) :
    flipL N (phi N J (j.val + 1)) = ε • phi N J (j.val + 1) := by
  have hg := S0op_good hN hJ
  have hanti : ∀ i m : ℕ, i < m → m ≤ 4 → dLam (S0op N J) m < dLam (S0op N J) i := by
    intro i m him hm4
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp him with h | h
      · exact (hdec m (by omega)).trans (ih h (by omega))
      · rw [h]; exact hdec m (by omega)
  have hphi : phi N J (j.val + 1) = dPhi (S0op N J) j.val := by
    rfl
  have hjl := j.isLt
  obtain ⟨c, hc⟩ := flip_mode hN hJ j.val (hdec j.val hjl) (fun i hi => hanti i j.val hi (by omega))
  have hne := dPhi_ne_zero_of_dec _ hg j.val (hdec j.val hjl)
  have hn1 : ‖dPhi (S0op N J) j.val‖ = 1 := (dPhi_unit_or_zero _ hg j.val).resolve_left hne
  obtain ⟨s, -, he⟩ := ebasis_eq_pm hM ψ hon heig j (fun i hi => hinj i j hi)
  have hre : refl4 (hM.eigenvectorBasis finrank_euclideanSpace_fin j) =
      ε • hM.eigenvectorBasis finrank_euclideanSpace_fin j := by
    rw [he, refl4_smul, hrefl, smul_comm]
  have hrj := hr j
  have hqj := hq j
  rw [hphi] at hrj hqj ⊢
  have hcε := flip_sign hN _ (dPhi_mem hN hJ j.val) hn1 c hc _ ε hre r q hrj hqj hrq
  rw [hc, hcε]

/-- the four parities from the shapes of ψ_1, ..., ψ_4 -/
theorem parity_from (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hM : (Mw N J).IsSymmetric)
    (ψ : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hon : Orthonormal ℝ ψ)
    (heig : ∀ k, Mw N J (ψ k) = hM.eigenvalues finrank_euclideanSpace_fin k • ψ k)
    (hinj : ∀ j k : Fin 4, j ≠ k → hM.eigenvalues finrank_euclideanSpace_fin j ≠ hM.eigenvalues finrank_euclideanSpace_fin k)
    (hψ0 : ∃ n β γ : ℝ, ψ 0 = n • v4 1 β γ β) (hψ1 : ∃ a b d : ℝ, ψ 1 = v4 a b d b)
    (hψ2 : ∃ a : ℝ, ψ 2 = v4 0 a 0 (-a)) (hψ3 : ∃ a b d : ℝ, ψ 3 = v4 a b d b)
    (hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m) (r q : ℝ)
    (hr : ∀ j : Fin 4, ‖G2Num.Eigen.perpPart (hM.eigenvectorBasis finrank_euclideanSpace_fin j)
      (coordw N (Pw N (phi N J (j.val + 1))))‖ ≤ r)
    (hq : ∀ j : Fin 4, ‖Qw N (phi N J (j.val + 1))‖ ≤ q) (hrq : r + q < 1) :
    flipL N (phi N J 1) = phi N J 1 ∧ flipL N (phi N J 2) = phi N J 2 ∧ flipL N (phi N J 3) = - phi N J 3 ∧
      flipL N (phi N J 4) = phi N J 4 := by
  obtain ⟨n, β, γ, h0⟩ := hψ0
  obtain ⟨a1, b1, d1, h1⟩ := hψ1
  obtain ⟨a2, h2⟩ := hψ2
  obtain ⟨a3, b3, d3, h3⟩ := hψ3
  have P := parity_core hN hJ hM ψ hon heig hinj hdec r q hr hq hrq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := P 0 1 (by rw [h0, refl4_smul, refl4_v4, one_smul])
    rw [one_smul] at h; exact h
  · have h := P 1 1 (by rw [h1, refl4_v4, one_smul])
    rw [one_smul] at h; exact h
  · have h := P 2 (-1) (by rw [h2, refl4_v4, v4_smul]; congr 1 <;> ring)
    rw [neg_one_smul] at h; exact h
  · have h := P 3 1 (by rw [h3, refl4_v4, one_smul])
    rw [one_smul] at h; exact h

/-- λ_1 > λ_2 > λ_3 > λ_4 > λ_5 at N = 4 -/
theorem lam_dec4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ m < 4, dLam (S0op 4 J) (m + 1) < dLam (S0op 4 J) m := by
  have hM := Mw_isSymmetric (N := 4) (by norm_num) hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hJ33 : J ^ 3 * J ^ 3 ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3 (pow_pos hJ 3).le
  have hJ44 : J ^ 4 * J ^ 4 ≤ J ^ 4 * (1 / 100000000) := mul_le_mul_of_nonneg_left hJ4 (pow_pos hJ 4).le
  have hJ24 : J ^ 2 * J ^ 4 ≤ J ^ 2 * (1 / 100000000) := mul_le_mul_of_nonneg_left hJ4 (sq_nonneg J)
  obtain ⟨l1, lk, l5⟩ := errE0_lam (N := 4) (Or.inr rfl) hJ hJ1 hM
  obtain ⟨-, hL, hL0⟩ := spec4 hJ hJ1 hM
  obtain ⟨g12, g23, b3, -⟩ := lemA2_b hJ hJ1 hM
  obtain ⟨k1, k2⟩ := kapE_bounds hJ hJ1
  have hk : 0 < kapE 4 J := lt_of_lt_of_le (by positivity) k1
  rw [cLam1_4] at l1
  rw [cTau_4] at l5
  have e1 : |lam 4 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 4 * J ^ 6 := lk 1 (by decide)
  have e2 : |lam 4 J 3 - hM.eigenvalues finrank_euclideanSpace_fin 2| ≤ cLam 4 * J ^ 6 := lk 2 (by decide)
  have e3 : |lam 4 J 4 - hM.eigenvalues finrank_euclideanSpace_fin 3| ≤ cLam 4 * J ^ 6 := lk 3 (by decide)
  rw [cLam_4] at e1 e2 e3
  rw [abs_le] at l1 e1 e2 e3
  obtain ⟨l1a, -⟩ := l1
  obtain ⟨e1a, e1b⟩ := e1
  obtain ⟨e2a, e2b⟩ := e2
  obtain ⟨e3a, e3b⟩ := e3
  have hb := b3 1 (by decide); rw [abs_le] at hb
  have hmu1 : hM.eigenvalues finrank_euclideanSpace_fin 1 ≤ 1 / 1000 := by
    have h2 := (div_le_iff₀ hk).mp (by linarith [hb.2] :
      hM.eigenvalues finrank_euclideanSpace_fin 1 / kapE 4 J ≤ 1 + 36 / 100 * J)
    nlinarith [mul_le_mul_of_nonneg_right hJ1 hk.le]
  have hg12 := (le_div_iff₀ hk).mp g12
  have hg23 := (le_div_iff₀ hk).mp g23
  have hJk : J * (1 / 16 * J ^ 2) ≤ J * kapE 4 J := mul_le_mul_of_nonneg_left k1 hJ.le
  have hL3 := hL 3 (by decide)
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hp4 := pow_pos hJ 4
  intro m hm
  interval_cases m
  · show lam 4 J 2 < lam 4 J 1
    linarith [e1b, l1a, hL0, hmu1, hJ33, hJ3, hJ44, hJ4, hp4]
  · show lam 4 J 3 < lam 4 J 2
    linarith [e2b, e1a, hg12, hJk, hJ33, hp3]
  · show lam 4 J 4 < lam 4 J 3
    linarith [e3b, e2a, hg23, hJk, hJ33, hp3]
  · show lam 4 J 5 < lam 4 J 4
    linarith [l5, e3a, hL3, hJ24, hp2]

/-- λ_1 > λ_2 > λ_3 > λ_4 > λ_5 at N = 3 -/
theorem lam_dec3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ m < 4, dLam (S0op 3 J) (m + 1) < dLam (S0op 3 J) m := by
  have hM := Mw_isSymmetric (N := 3) (by norm_num) hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hJ33 : J ^ 3 * J ^ 3 ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3 (pow_pos hJ 3).le
  have hJ44 : J ^ 4 * J ^ 4 ≤ J ^ 4 * (1 / 100000000) := mul_le_mul_of_nonneg_left hJ4 (pow_pos hJ 4).le
  have hJ24 : J ^ 2 * J ^ 4 ≤ J ^ 2 * (1 / 100000000) := mul_le_mul_of_nonneg_left hJ4 (sq_nonneg J)
  obtain ⟨l1, lk, l5⟩ := errE0_lam (N := 3) (Or.inl rfl) hJ hJ1 hM
  obtain ⟨-, hL, hL0⟩ := spec3 hJ hJ1 hM
  obtain ⟨g12, g23, b3, -⟩ := lemA2_N3_b hJ hJ1 hM
  obtain ⟨k1, k2⟩ := kapE_bounds3 hJ hJ1
  have hk : 0 < kapE 3 J := lt_of_lt_of_le (by positivity) k1
  rw [cLam1_3] at l1
  rw [cTau_3] at l5
  have e1 : |lam 3 J 2 - hM.eigenvalues finrank_euclideanSpace_fin 1| ≤ cLam 3 * J ^ 6 := lk 1 (by decide)
  have e2 : |lam 3 J 3 - hM.eigenvalues finrank_euclideanSpace_fin 2| ≤ cLam 3 * J ^ 6 := lk 2 (by decide)
  have e3 : |lam 3 J 4 - hM.eigenvalues finrank_euclideanSpace_fin 3| ≤ cLam 3 * J ^ 6 := lk 3 (by decide)
  rw [cLam_3] at e1 e2 e3
  rw [abs_le] at l1 e1 e2 e3
  obtain ⟨l1a, -⟩ := l1
  obtain ⟨e1a, e1b⟩ := e1
  obtain ⟨e2a, e2b⟩ := e2
  obtain ⟨e3a, e3b⟩ := e3
  have hb := b3 1 (by decide); rw [abs_le] at hb
  have hmu1 : hM.eigenvalues finrank_euclideanSpace_fin 1 ≤ 1 / 1000 := by
    have h2 := (div_le_iff₀ hk).mp (by linarith [hb.2] :
      hM.eigenvalues finrank_euclideanSpace_fin 1 / kapE 3 J ≤ 1 + 48 / 100 * J)
    nlinarith [mul_le_mul_of_nonneg_right hJ1 hk.le]
  have hg12 := (le_div_iff₀ hk).mp g12
  have hg23 := (le_div_iff₀ hk).mp g23
  have hJk : J * (111111 / 1000000 * J ^ 2) ≤ J * kapE 3 J := mul_le_mul_of_nonneg_left k1 hJ.le
  have hL3 := hL 3 (by decide)
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hp4 := pow_pos hJ 4
  intro m hm
  interval_cases m
  · show lam 3 J 2 < lam 3 J 1
    linarith [e1b, l1a, hL0, hmu1, hJ33, hJ3, hJ44, hJ4, hp4]
  · show lam 3 J 3 < lam 3 J 2
    linarith [e2b, e1a, hg12, hJk, hJ33, hp3]
  · show lam 3 J 4 < lam 3 J 3
    linarith [e3b, e2a, hg23, hJk, hJ33, hp3]
  · show lam 3 J 5 < lam 3 J 4
    linarith [l5, e3a, hL3, hJ24, hp2]

theorem parity_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    flipL 4 (phi 4 J 1) = phi 4 J 1 ∧ flipL 4 (phi 4 J 2) = phi 4 J 2 ∧ flipL 4 (phi 4 J 3) = - phi 4 J 3 ∧
      flipL 4 (phi 4 J 4) = phi 4 J 4 := by
  have hM := Mw_isSymmetric (N := 4) (by norm_num) hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ83 : J ^ 8 ≤ J ^ 3 := pow_le_pow_of_le_one hJ.le (by linarith) (by norm_num)
  have hJ42 : J ^ 4 ≤ J ^ 2 := pow_le_pow_of_le_one hJ.le (by linarith) (by norm_num)
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  obtain ⟨hinj, -, -⟩ := spec4 hJ hJ1 hM
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, -⟩, hψ2, ⟨p2, p4, ε2, ε4, hψ1, hψ3, -⟩⟩ := lemA2_c hJ hJ1 hM
  obtain ⟨w0, wk⟩ := errE0_w4 hJ hJ1 hM
  obtain ⟨c1, ck⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cW1_4] at w0
  rw [cChi1_4] at c1
  have hr : ∀ j : Fin 4, ‖G2Num.Eigen.perpPart (hM.eigenvectorBasis finrank_euclideanSpace_fin j)
      (coordw 4 (Pw 4 (phi 4 J (j.val + 1))))‖ ≤ 123 / 10 * J ^ 3 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact w0.trans (by nlinarith)
    · have := wk j hj; rwa [cW_4] at this
  have hq : ∀ j : Fin 4, ‖Qw 4 (phi 4 J (j.val + 1))‖ ≤ 415 / 1000 * J ^ 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact c1.trans (by nlinarith)
    · have hj1 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hjl := j.isLt
      have := ck (j.val + 1) (by omega) (by omega)
      rwa [cChi_4] at this
  exact parity_from (N := 4) (by norm_num) hJ hM ψ hon heig hinj ⟨_, β, γ, hψ0⟩ ⟨_, _, _, hψ1⟩
    ⟨1 / Real.sqrt 2, hψ2⟩ ⟨_, _, _, hψ3⟩ (lam_dec4 hJ hJ1) _ _ hr hq (by nlinarith)

theorem parity_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    flipL 3 (phi 3 J 1) = phi 3 J 1 ∧ flipL 3 (phi 3 J 2) = phi 3 J 2 ∧ flipL 3 (phi 3 J 3) = - phi 3 J 3 ∧
      flipL 3 (phi 3 J 4) = phi 3 J 4 := by
  have hM := Mw_isSymmetric (N := 3) (by norm_num) hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ3 : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ83 : J ^ 8 ≤ J ^ 3 := pow_le_pow_of_le_one hJ.le (by linarith) (by norm_num)
  have hJ42 : J ^ 4 ≤ J ^ 2 := pow_le_pow_of_le_one hJ.le (by linarith) (by norm_num)
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  obtain ⟨hinj, -, -⟩ := spec3 hJ hJ1 hM
  obtain ⟨ψ, hon, heig, ⟨β, γ, hψ0, -⟩, hψ2, ⟨p2, p4, ε2, ε4, hψ1, hψ3, -⟩⟩ := lemA2_N3_c hJ hJ1 hM
  obtain ⟨w0, wk⟩ := errE0_w3 hJ hJ1 hM
  obtain ⟨c1, ck⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cW1_3] at w0
  rw [cChi1_3] at c1
  have hr : ∀ j : Fin 4, ‖G2Num.Eigen.perpPart (hM.eigenvectorBasis finrank_euclideanSpace_fin j)
      (coordw 3 (Pw 3 (phi 3 J (j.val + 1))))‖ ≤ 93 / 10 * J ^ 3 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact w0.trans (by nlinarith)
    · have := wk j hj; rwa [cW_3] at this
  have hq : ∀ j : Fin 4, ‖Qw 3 (phi 3 J (j.val + 1))‖ ≤ 53 / 100 * J ^ 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact c1.trans (by nlinarith)
    · have hj1 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hjl := j.isLt
      have := ck (j.val + 1) (by omega) (by omega)
      rwa [cChi_3] at this
  exact parity_from (N := 3) (by norm_num) hJ hM ψ hon heig hinj ⟨_, β, γ, hψ0⟩ ⟨_, _, _, hψ1⟩
    ⟨1 / Real.sqrt 2, hψ2⟩ ⟨_, _, _, hψ3⟩ (lam_dec3 hJ hJ1) _ _ hr hq (by nlinarith)

/-- **the mode parities** (§A.8's mode-parity split; φ_1, φ_2, φ_4 even and φ_3 odd under the flip of the column) -/
theorem errE0_parity (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    flipL N (phi N J 1) = phi N J 1 ∧ flipL N (phi N J 2) = phi N J 2 ∧ flipL N (phi N J 3) = - phi N J 3 ∧
    flipL N (phi N J 4) = phi N J 4 := by
  rcases hN with rfl | rfl
  · exact parity_N3 hJ hJ1
  · exact parity_N4 hJ hJ1

end G2S1W
