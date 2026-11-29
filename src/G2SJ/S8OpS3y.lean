/- generated from G2SJ3.S8OpS f33deb04 -/
/-
G2SJ3.S8OpS (small-J S10 port, stage S8 part 2, new): the op-mode facts at one t of the interval, in matrix form (the
ruling N4: no operator spectral theory of the op-mode compression P_L S0v P_L). X~ = Xtil iv .S t = s M_L (M_L = MOp3 at Lv = L,
the replay matrix of the vertically cut kind S, with entries ⟨e_i, K^V e_j⟩, K^V = kOpV .S J L; s = c₊⁵ e^{-κ t}).
- matrix spectral facts from Mathlib's eigenvector basis (G2S4a.GenLA1): eigvecR is a unit eigenvector, eigenvalues are sorted,
  the Rayleigh quotient is at most eigR 0, and on the orthogonal complement of eigvecR 0 the norm is at most any bound of
  |eigR k|, k ≥ 1;
- the quadratic form of X~ is at least -s tailK ‖x‖² (S0 ≥ 0 on H and ‖Top - K^V‖ ≤ tailK), so every eigenvalue is ≥ -s tailK;
- s λ_0(P_L S0 P_L) ≤ eigR(X~, 0) + s tailK (Rayleigh at the top eigenvector of M3), hence with the monotone Schur bound
  (GenLA4) ‖S0‖ ≤ ρ eigR(X~, 0)/s, ρ = 1 + (epsVs + cQ²/(llo0 - τ))/llo0 of stage 10;
- the leak of the cut step: ‖S0 x - embS3(M_L c)‖ ≤ ‖Q_L S0 P_L‖ ‖c‖ + tailK ‖c‖ for x = embS3 c (PL_S0_embS3 for M3, Bessel's
  inequality for the orthonormal cut states, P14.norm_kOp_sub_le);
- φS := ±embS3(eigvecR X~ 0), oriented towards v̂_0: unit, ⟨φS, embS3(M_L c)⟩ = λS ⟨φS, embS3 c⟩ with λS = eigR(X~, 0)/s, and
  near v̂_0 by the D4 sines;
- the record bounds: epsVs < llo_3 (orderOk: llo_3 > lam5full ≥ lam5 + epsVs), epsVs ≤ lhi_1 (the radius of lamT_1 is ≥ epsVs
  and rlo_1 > τ ≥ 0), eigR(X~, k) ≤ lhi_k (stmt_S3_gaps and S1).
-/
import G2SJ.S8IterS3y
import G2SJ.StmtsS10b3y
import G2S4a.GenLA4

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

/-! ### matrices (Mathlib's eigenvector basis) -/

section Mat

variable {m : ℕ}

/-- hand block (N = 3): P14.inner_embS_embS takes hRecoupling3 at N = 3; this form needs only the enumeration (LinkN3A) -/
theorem inner_embS_embS3h {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y z : EuclideanSpace ℝ (Fin m)) :
    ⟪embS3 st y, embS3 st z⟫_ℝ = ⟪y, z⟫_ℝ :=
  inner_embE_embE (orthonormal_eS_enumN3 hst) y z

/-- hand block (N = 3): the two T3 facts behind plumbing class T3Iso are proved (T3Full3y2), so it has a global instance -/
instance t3Iso_full : T3Iso := ⟨T3.stE_isEnum3_full, T3.VF_encl3_full⟩


theorem s3_inner_toEL (A : Matrix (Fin m) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, Matrix.toEuclideanLin A y⟫_ℝ = ∑ i, x i * ∑ j, A i j * y j := by
  rw [inner_eucl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_apply_coord]

theorem s3_symm_of_entries {A : Matrix (Fin m) (Fin m) ℝ} (h : ∀ i j, A i j = A j i) :
    (Matrix.toEuclideanLin A).IsSymmetric := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  exact Matrix.IsHermitian.ext fun i j => by rw [star_trivial]; exact h j i

theorem s3_eigvec_spec {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {k : ℕ} (hk : k < m) :
    SM.eigvecR A k = hA.eigenvectorBasis finrank_euclideanSpace_fin ⟨k, hk⟩ ∧
      eigR A k = hA.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
  refine ⟨?_, ?_⟩
  · unfold SM.eigvecR; rw [dif_pos ⟨hA, hk⟩]
  · unfold eigR; rw [dif_pos ⟨hA, hk⟩]

theorem s3_eigvec_apply {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {k : ℕ} (hk : k < m) :
    Matrix.toEuclideanLin A (SM.eigvecR A k) = eigR A k • SM.eigvecR A k := by
  obtain ⟨e1, e2⟩ := s3_eigvec_spec hA hk
  rw [e1, e2, hA.apply_eigenvectorBasis]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

theorem s3_eigvec_norm {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {k : ℕ} (hk : k < m) :
    ‖SM.eigvecR A k‖ = 1 := by
  rw [(s3_eigvec_spec hA hk).1]
  exact norm_eigenvectorBasis _ hA _

theorem s3_eigR_anti {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {j k : ℕ} (hjk : j ≤ k)
    (hk : k < m) : eigR A k ≤ eigR A j := by
  rw [(s3_eigvec_spec hA hk).2, (s3_eigvec_spec hA (lt_of_le_of_lt hjk hk)).2]
  exact hA.eigenvalues_antitone finrank_euclideanSpace_fin (show (⟨j, lt_of_le_of_lt hjk hk⟩ : Fin m) ≤ ⟨k, hk⟩ from hjk)

/-- the Rayleigh quotient is at most the top eigenvalue -/
theorem s3_rayleigh_le {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin m)) : ⟪x, Matrix.toEuclideanLin A x⟫_ℝ ≤ eigR A 0 * ‖x‖ ^ 2 := by
  rw [inner_apply_eq_sum_eig finrank_euclideanSpace_fin hA x, norm_sq_eq_sum_eig finrank_euclideanSpace_fin hA x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := s3_eigR_anti hA (Nat.zero_le i.val) i.isLt
  rw [(s3_eigvec_spec hA i.isLt).2] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- on the orthogonal complement of the top eigenvector, the norm is at most a bound ν of |eigR k|, k ≥ 1 -/
theorem s3_norm_apply_le_of_orth {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) (hm : 0 < m)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ∀ k, 0 < k → k < m → |eigR A k| ≤ ν) (x : EuclideanSpace ℝ (Fin m))
    (hx : ⟪SM.eigvecR A 0, x⟫_ℝ = 0) : ‖Matrix.toEuclideanLin A x‖ ≤ ν * ‖x‖ := by
  have key : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (ν * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_sum_eig finrank_euclideanSpace_fin hA (Matrix.toEuclideanLin A x), mul_pow,
      norm_sq_eq_sum_eig finrank_euclideanSpace_fin hA x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_eig_apply finrank_euclideanSpace_fin hA x i, mul_pow]
    by_cases hi : i.val = 0
    · have h0 : ⟪hA.eigenvectorBasis finrank_euclideanSpace_fin i, x⟫_ℝ = 0 := by
        have e : i = ⟨0, hm⟩ := Fin.ext hi
        rw [e, ← (s3_eigvec_spec hA hm).1]
        exact hx
      rw [h0]
      simp
    · have h1 := hν i.val (Nat.pos_of_ne_zero hi) i.isLt
      rw [(s3_eigvec_spec hA i.isLt).2] at h1
      have h2 : (hA.eigenvalues finrank_euclideanSpace_fin i) ^ 2 ≤ ν ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hν0 (norm_nonneg _)) two_ne_zero).mp key

/-- a lower bound of the quadratic form bounds every eigenvalue below -/
theorem s3_eig_ge_of_quad {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {c : ℝ}
    (hq : ∀ x, -(c * ‖x‖ ^ 2) ≤ ⟪x, Matrix.toEuclideanLin A x⟫_ℝ) {k : ℕ} (hk : k < m) : -c ≤ eigR A k := by
  have h := hq (SM.eigvecR A k)
  rw [s3_eigvec_apply hA hk, real_inner_smul_right, real_inner_self_eq_norm_sq, s3_eigvec_norm hA hk] at h
  simpa using h

end Mat

/-- the sign lemma of G2S4a.GenLA5 (6990727e) norm_sub_sgn_smul_le, same text (GenLA5 is not in build) -/
theorem s3_norm_sub_sgn_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x u : E) (hx : ‖x‖ = 1)
    (hu : ‖u‖ = 1) : ‖x - (if 0 ≤ ⟪x, u⟫_ℝ then (1 : ℝ) else -1) • u‖ ≤ Real.sqrt 2 * ‖x - ⟪u, x⟫_ℝ • u‖ := by
  have hc : |⟪u, x⟫_ℝ| ≤ 1 := by
    have h := abs_real_inner_le_norm u x
    rw [hu, hx, mul_one] at h
    exact h
  have hsq : ∀ σ : ℝ, ‖x - σ • u‖ ^ 2 = 1 - 2 * σ * ⟪u, x⟫_ℝ + σ ^ 2 := by
    intro σ
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hu, real_inner_comm u x]
    ring
  have h2 : ‖x - ⟪u, x⟫_ℝ • u‖ ^ 2 = 1 - ⟪u, x⟫_ℝ ^ 2 := by
    rw [hsq]
    ring
  have hxu : ⟪x, u⟫_ℝ = ⟪u, x⟫_ℝ := real_inner_comm u x
  have key : ‖x - (if 0 ≤ ⟪x, u⟫_ℝ then (1 : ℝ) else -1) • u‖ ^ 2 ≤ (Real.sqrt 2 * ‖x - ⟪u, x⟫_ℝ • u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2, hsq, hxu]
    split_ifs with h0
    · have h1 : ⟪u, x⟫_ℝ ≤ 1 := (abs_le.mp hc).2
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    · push Not at h0
      have h1 : -1 ≤ ⟪u, x⟫_ℝ := (abs_le.mp hc).1
      nlinarith [mul_nonneg (neg_nonneg.mpr h0.le) (by linarith : (0 : ℝ) ≤ ⟪u, x⟫_ℝ + 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

/-! ### the cut states -/

theorem s3_hst (iv : IvData) : IsEnum iv.L (stE iv) := T3.stE_isEnum3_full iv

theorem s3_embS_sub {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y z : EuclideanSpace ℝ (Fin m)) :
    embS3 st (y - z) = embS3 st y - embS3 st z := by
  unfold embS3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, sub_smul]

/-- the coordinates of an operator applied to an embedded vector, through the entries of its matrix -/
theorem s3_coord_op {m : ℕ} (st : Fin m → Fin 3 → ℕ) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (M : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, M i j = ⟪eS3 (st i), Op (eS3 (st j))⟫_ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Matrix.toEuclideanLin M c i = ⟪eS3 (st i), Op (embS3 st c)⟫_ℝ := by
  rw [toEuclideanLin_apply_coord]
  unfold embS3
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, hent, mul_comm]

/-- the quadratic form of a matrix with operator entries -/
theorem s3_quad_op {m : ℕ} (st : Fin m → Fin 3 → ℕ) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (M : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, M i j = ⟪eS3 (st i), Op (eS3 (st j))⟫_ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : ⟪x, Matrix.toEuclideanLin M y⟫_ℝ = ⟪embS3 st x, Op (embS3 st y)⟫_ℝ := by
  rw [s3_inner_toEL, bil_embS st Op M hent]

/-- Bessel: a vector of inner products with the orthonormal cut states has norm at most ‖z‖ -/
theorem s3_norm_coord_le {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (z : Lp ℝ 2 (mu3 3))
    (d : EuclideanSpace ℝ (Fin m)) (hd : ∀ i, d i = ⟪eS3 (st i), z⟫_ℝ) : ‖d‖ ≤ ‖z‖ := by
  have hb := (orthonormal_eS_enumN3 hst).sum_inner_products_le (s := Finset.univ) (x := z)
  have h2 : ‖d‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hb
    rw [hd i]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-! ### the model at t -/

theorem s3_Xsymm (iv : IvData) (hH : HypSJ iv) (t : ℝ) : (Matrix.toEuclideanLin (Xtil iv .S t)).IsSymmetric :=
  s3_symm_of_entries ((T3.S0_applyK_full iv hH).1 t)

theorem s3_sR_nonneg (iv : IvData) (t : ℝ) : 0 ≤ sR iv t := by
  unfold sR
  have : 0 ≤ cP iv := le_max_right _ _
  positivity

theorem s3_sR_pos {iv : IvData} (hcR : 0 < cR iv) (t : ℝ) : 0 < sR iv t := by
  unfold sR
  have : 0 < cP iv := lt_of_lt_of_le hcR (le_max_left _ _)
  positivity

theorem s3_top_nonneg {J : ℝ} (hJ : 0 < J) {x : Lp ℝ 2 (mu3 3)} (hx : x ∈ Hinv 3) : 0 ≤ ⟪x, Top 3 J x⟫_ℝ := by
  have h := (S0op_good (N := 3) (by norm_num) hJ).2.2 x
  rwa [S0op, ContinuousLinearMap.comp_apply, PH_of_mem _ hx] at h

theorem s3_quad_tail {J : ℝ} (hJ : 0 < J) (A : ℕ) (y : Lp ℝ 2 (mu3 3)) :
    |⟪y, (Top 3 J - kOpV .S J A) y⟫_ℝ| ≤ tailK .S J A * ‖y‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm y ((Top 3 J - kOpV .S J A) y)
  have h2 := (Top 3 J - kOpV .S J A).le_opNorm y
  have h3 : ‖Top 3 J - kOpV .S J A‖ ≤ tailK .S J A := norm_kOp_sub_le hJ A .S
  calc _ ≤ ‖y‖ * ‖(Top 3 J - kOpV .S J A) y‖ := h1
    _ ≤ ‖y‖ * (tailK .S J A * ‖y‖) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _)
    _ = tailK .S J A * ‖y‖ ^ 2 := by ring

theorem s3_quad_X {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (x : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪x, Matrix.toEuclideanLin (Xtil iv .S t) x⟫_ℝ =
      sR iv t * ⟪embS3 (stE iv) x, kOpV .S (J0S3 iv + t) iv.L (embS3 (stE iv) x)⟫_ℝ := by
  rw [Xtil_S_eq, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    s3_quad_op (stE iv) (kOpV .S (J0S3 iv + t) iv.L) (ML iv t) (fun i j => MOp4_kind (hH.2.1 iv.L) (s3_hst iv) hJ .S i j)]

/-- **the quadratic form of X~ is at least -s tailK ‖x‖²** (S0 ≥ 0 on H, ‖Top - K^V‖ ≤ tailK) -/
theorem s3_quad_ge {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (x : EuclideanSpace ℝ (Fin (nSt iv))) :
    -(sR iv t * tailK .S (J0S3 iv + t) iv.L * ‖x‖ ^ 2) ≤ ⟪x, Matrix.toEuclideanLin (Xtil iv .S t) x⟫_ℝ := by
  have hst := s3_hst iv
  set J := J0S3 iv + t with hJdef
  set y := embS3 (stE iv) x with hy
  have hs0 := s3_sR_nonneg iv t
  have hT := s3_top_nonneg hJ (embS_mem_HinvN3 (stE iv) x)
  have hD := (abs_le.mp (s3_quad_tail hJ iv.L y)).2
  have e2 : ⟪y, kOpV .S J iv.L y⟫_ℝ = ⟪y, Top 3 J y⟫_ℝ - ⟪y, (Top 3 J - kOpV .S J iv.L) y⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right]; ring
  rw [s3_quad_X hH hJ x, e2, ← norm_embSN3 hst x]
  have h3 : sR iv t * (-(tailK .S J iv.L * ‖y‖ ^ 2)) ≤
      sR iv t * (⟪y, Top 3 J y⟫_ℝ - ⟪y, (Top 3 J - kOpV .S J iv.L) y⟫_ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  linarith

theorem s3_eig_ge {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) {k : ℕ} (hk : k < nSt iv) :
    -(sR iv t * tailK .S (J0S3 iv + t) iv.L) ≤ eigR (Xtil iv .S t) k :=
  s3_eig_ge_of_quad (s3_Xsymm iv hH t) (fun x => s3_quad_ge hH hJ x) hk

/-- **Weyl at the top**: s λ_0(P_L S0 P_L) ≤ eigR(X~, 0) + s tailK -/
theorem s3_dLam_PSP_le {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (hn : 0 < nSt iv) :
    sR iv t * dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) 0 ≤
      eigR (Xtil iv .S t) 0 + sR iv t * tailK .S (J0S3 iv + t) iv.L := by
  have hst := s3_hst iv
  set J := J0S3 iv + t with hJdef
  have hM := M3_isSymmetric G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hJ hst
  rw [dLam_PL_S0_eq_M3 G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hJ (stE iv) hst hM 0 hn]
  set u := hM.eigenvectorBasis finrank_euclideanSpace_fin ⟨0, hn⟩ with hu
  have hu1 : ‖u‖ = 1 := norm_eigenvectorBasis _ hM _
  have hMu : Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv)) u =
      hM.eigenvalues finrank_euclideanSpace_fin ⟨0, hn⟩ • u := by
    rw [hu, hM.apply_eigenvectorBasis]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hμ : hM.eigenvalues finrank_euclideanSpace_fin ⟨0, hn⟩ =
      ⟪u, Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv)) u⟫_ℝ := by
    rw [hMu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]; ring
  have e1 : ⟪u, Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv)) u⟫_ℝ =
      ⟪embS3 (stE iv) u, Top 3 J (embS3 (stE iv) u)⟫_ℝ :=
    s3_quad_op (stE iv) (Top 3 J) _ (M3_eq_inner_Top G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hJ hst) u u
  have hD := (abs_le.mp (s3_quad_tail hJ iv.L (embS3 (stE iv) u))).2
  have e2 : ⟪embS3 (stE iv) u, Top 3 J (embS3 (stE iv) u)⟫_ℝ =
      ⟪embS3 (stE iv) u, kOpV .S J iv.L (embS3 (stE iv) u)⟫_ℝ +
        ⟪embS3 (stE iv) u, (Top 3 J - kOpV .S J iv.L) (embS3 (stE iv) u)⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right]; ring
  have hR := s3_rayleigh_le (s3_Xsymm iv hH t) hn u
  rw [s3_quad_X hH hJ u, hu1] at hR
  rw [norm_embSN3 hst, hu1] at hD
  have hs0 := s3_sR_nonneg iv t
  rw [hμ, e1, e2]
  have h4 : sR iv t * ⟪embS3 (stE iv) u, (Top 3 J - kOpV .S J iv.L) (embS3 (stE iv) u)⟫_ℝ ≤
      sR iv t * tailK .S J iv.L := by
    have := mul_le_mul_of_nonneg_left hD hs0
    simpa using this
  nlinarith

/-- **the leak of the cut step**: ‖S0 x - embS3(M_L c)‖ ≤ ‖Q_L S0 P_L‖ ‖c‖ + tailK ‖c‖ for x = embS3 c -/
theorem s3_cut_leak {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (c : EuclideanSpace ℝ (Fin (nSt iv))) :
    ‖S0op 3 (J0S3 iv + t) (embS3 (stE iv) c) - embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) c)‖ ≤
      ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ * ‖c‖ + tailK .S (J0S3 iv + t) iv.L * ‖c‖ := by
  have hst := s3_hst iv
  set J := J0S3 iv + t with hJdef
  set x := embS3 (stE iv) c with hx
  have hPx : PL 3 iv.L x = x := PL_embSN3 hst c
  have hP : PL 3 iv.L (S0op 3 J x) = embS3 (stE iv) (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv)) c) :=
    PL_S0_embS3 G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hJ hst c
  have hQ : (QL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) x = S0op 3 J x - PL 3 iv.L (S0op 3 J x) := by
    show S0op 3 J (PL 3 iv.L x) - PL 3 iv.L (S0op 3 J (PL 3 iv.L x)) = _
    rw [hPx]
  have hsplit : S0op 3 J x - embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) c) =
      (QL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) x + embS3 (stE iv)
        (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv)) c - Matrix.toEuclideanLin (ML iv t) c) := by
    rw [hQ, s3_embS_sub, ← hP]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖(QL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) x‖ ≤ ‖QL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [hx, norm_embSN3 hst]
  · rw [norm_embSN3 hst]
    have hd : ∀ i, (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R J iv.L (stE iv)) c - Matrix.toEuclideanLin (ML iv t) c) i =
        ⟪eS3 (stE iv i), (Top 3 J - kOpV .S J iv.L) x⟫_ℝ := by
      intro i
      rw [PiLp.sub_apply, s3_coord_op (stE iv) (Top 3 J) _ (M3_eq_inner_Top G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hJ hst) c i,
        s3_coord_op (stE iv) (kOpV .S J iv.L) (ML iv t) (fun i j => MOp4_kind (hH.2.1 iv.L) hst hJ .S i j) c i,
        ContinuousLinearMap.sub_apply, inner_sub_right]
    calc _ ≤ ‖(Top 3 J - kOpV .S J iv.L) x‖ := s3_norm_coord_le hst _ _ hd
      _ ≤ ‖Top 3 J - kOpV .S J iv.L‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ tailK .S J iv.L * ‖x‖ := mul_le_mul_of_nonneg_right (norm_kOp_sub_le hJ iv.L .S) (norm_nonneg _)
      _ = _ := by rw [hx, norm_embSN3 hst]

/-! ### the top eigenvector of X~ in L² -/

/-- the top eigenvector of X~ embedded, its orientation towards v̂_0, and λS = eigR(X~, 0)/s -/
def phiS0 (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 3) := embS3 (stE iv) (SM.eigvecR (Xtil iv .S t) 0)
def sgnS (iv : IvData) (t : ℝ) : ℝ := if 0 ≤ ⟪vhatL iv 0 t, phiS0 iv t⟫_ℝ then 1 else -1
def phiS (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 3) := sgnS iv t • phiS0 iv t
def lamS (iv : IvData) (t : ℝ) : ℝ := eigR (Xtil iv .S t) 0 / sR iv t

theorem s3_sgnS_sq (iv : IvData) (t : ℝ) : sgnS iv t * sgnS iv t = 1 := by
  unfold sgnS; split_ifs <;> norm_num

theorem s3_phiS0_unit {iv : IvData} (hH : HypSJ iv) (t : ℝ) (hn : 0 < nSt iv) : ‖phiS0 iv t‖ = 1 := by
  unfold phiS0
  rw [norm_embSN3 (s3_hst iv), s3_eigvec_norm (s3_Xsymm iv hH t) hn]

theorem s3_phiS_unit {iv : IvData} (hH : HypSJ iv) (t : ℝ) (hn : 0 < nSt iv) : ‖phiS iv t‖ = 1 := by
  unfold phiS sgnS
  rw [norm_smul, s3_phiS0_unit hH t hn]
  split_ifs <;> simp

/-- **the eigenvector relation of the cut step**: ⟨φS, embS3(M_L c)⟩ = λS ⟨φS, embS3 c⟩ -/
theorem s3_phiS_cut {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hn : 0 < nSt iv) (hs : 0 < sR iv t)
    (c : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪phiS iv t, embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) c)⟫_ℝ = lamS iv t * ⟪phiS iv t, embS3 (stE iv) c⟫_ℝ := by
  have hst := s3_hst iv
  have hA := s3_Xsymm iv hH t
  set v0 := SM.eigvecR (Xtil iv .S t) 0 with hv0
  have e1 : ⟪v0, Matrix.toEuclideanLin (Xtil iv .S t) c⟫_ℝ = sR iv t * ⟪v0, Matrix.toEuclideanLin (ML iv t) c⟫_ℝ := by
    rw [Xtil_S_eq, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  have e2 : ⟪v0, Matrix.toEuclideanLin (Xtil iv .S t) c⟫_ℝ = eigR (Xtil iv .S t) 0 * ⟪v0, c⟫_ℝ := by
    rw [← hA v0 c, hv0, s3_eigvec_apply hA hn, real_inner_smul_left]
  have e3 : sR iv t * ⟪v0, Matrix.toEuclideanLin (ML iv t) c⟫_ℝ = eigR (Xtil iv .S t) 0 * ⟪v0, c⟫_ℝ := by
    rw [← e1, e2]
  unfold phiS phiS0 lamS
  rw [real_inner_smul_left, real_inner_smul_left, inner_embS_embS3h hst, inner_embS_embS3h hst, ← hv0,
    div_mul_eq_mul_div, eq_div_iff hs.ne']
  linear_combination sgnS iv t * e3

/-- φS near v̂_0 (the D4 sine at l = 0 and θ_0 = thDK_0 + thTr_0 with thTr_0 ≥ 0) -/
theorem phiS_near {iv : IvData} {t : ℝ} (hv1 : ‖vhatL iv 0 t‖ = 1) (hS1 : ‖phiS0 iv t‖ = 1)
    (hdk : ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q)
    (htr0 : 0 ≤ (thTrOf iv 0 : ℝ)) :
    ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3_norm_sub_sgn_smul_le (vhatL iv 0 t) (phiS0 iv t) hv1 hS1
  have hθ : (thDKOf iv 0 : ℝ) / 2 ^ Q ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := by
    unfold thDKOf; push_cast; rw [sub_div]
    have : (0 : ℝ) ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q := div_nonneg htr0 hQ0.le
    linarith
  unfold phiS sgnS
  calc _ ≤ Real.sqrt 2 * ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ := h
    _ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by gcongr; exact le_trans hdk hθ

end G2Num.CertSJ3Y.S10
