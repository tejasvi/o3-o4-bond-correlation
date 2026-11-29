/- generated from G2SJ3.Vt4bS 5a6bf25b -/
/- from S3S10Vt4.lean d73f76db with the revision of S3S10Vt4b.lean 81e46baf; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10Vt4b (S10b, the vertical classes, part 4; core 5c, model 3; the revision of S3S10Vt4 d73f76db that
states the common multiple μ = ⟨ψ, x_{i+1}⟩ / ⟨ψ, T^{i+1} b⟩ explicitly, for the deep classes): the fuzz of a vertical class below iv.II + 1
(UNIF 9.15-9.17; see S3S10Vt3's header for the argument). s3_vert_fuzz: for i ≤ iv.II and the kind T_X (typ 3) or T_Y (typ 4),
‖uT(ψ, T^{i+1} b, T_k T^i b) - uT(ψ, x_{i+1}, xE)‖ ≤ nfzv, and the deviation pair dvv of a common positive multiple.
Small-J, op mode (2026-11-28): with x = x_i = embS3 c, the cut vectors are y1 = embS3 (X~_S c) = s embS3 (M_L c) and
yE = embS3 (X~_k c) = s P_L K^V_k x (K^V_k: the kind with vertical labels at most L; s3_embS_kfunS). s3_vcoreS takes the cut
facts as inequalities in x: ‖s T x - y1‖ ≤ (epsVs + cQs) ‖x‖ (S8OpS.s3_cut_leak), ‖s T_k x - yE‖ ≤ (cQs + dTXs) ‖x‖
(s3_kind_leak), ‖y1‖ ≤ eigR(X~, 0) ‖x‖ ≤ lhi_0 ‖x‖ (the spectrum of X~ lies in [-s tailK, eigR(X~, 0)]; eigR(X~, 0) ≤ lhi_0 is
the hypothesis h0u, from S3 and S1 by S8OpRS.s3_eig_le_lhi), ‖yE‖ ≤ (lhi_0 + dTXs) ‖x‖, and |⟨ψ, yE⟩| ≤ Tqa ‖x‖ (K^V_k is
symmetric, P_L ψ = v̂_0 + P_L(ψ - v̂_0), vnorm bounds ‖s P_L K^V_k v̂_0‖, ‖s K^V_k‖ ≤ lhi_0 + dTXs on H, √2 θ_0 ≤ 1).
-/
import G2NumX.Vt3S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

theorem s3_geo2 {E R dn : ℝ} (hE : 0 ≤ E) (hR : 1 ≤ R) (hd0 : 0 < dn) (hd1 : dn ≤ 1) :
    2 * E ≤ 2 * (1 + E) * R * E / dn := by
  rw [le_div_iff₀ hd0]
  nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg zero_le_two hE),
    mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ 1 + E)) hE),
    mul_nonneg hE hE]

theorem s3_norm_vecAt (n : ℕ) (g : ℝ → ℕ → ℝ) (t : ℝ) :
    ‖vecAt n g t‖ = Real.sqrt (∑ i ∈ Finset.range n, g t i ^ 2) := norm_toLp_eq n (g t)

/-! ### small helpers (op mode) -/

theorem s3_inv_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c B : ℝ} (hc : 0 < c) {z : E}
    (h : ‖z‖ ≤ B * c) : ‖c⁻¹ • z‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc]
  linarith [h]

theorem s3_chain {nz nx p B Yv U : ℝ} (h1 : nz ≤ B * nx) (h2 : nx ≤ Yv * p) (hB : 0 ≤ B) (hU : B * Yv ≤ U)
    (hp : 0 ≤ p) : nz ≤ U * p :=
  calc nz ≤ B * nx := h1
    _ ≤ B * (Yv * p) := mul_le_mul_of_nonneg_left h2 hB
    _ = (B * Yv) * p := by ring
    _ ≤ U * p := mul_le_mul_of_nonneg_right hU hp

theorem s3_bE_le {c d y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) : (c + d) * y ≤ (d + 2 * c) * y := by
  nlinarith [mul_nonneg hc hy]

theorem s3_add_mul_le {a e y U : ℝ} (he : 0 ≤ e) (hy : 0 ≤ y) (hU : (a + e) * y ≤ U) : a * y ≤ U := by
  nlinarith [mul_nonneg he hy]

theorem s3_sqrt2_le_two : Real.sqrt 2 ≤ 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- a symmetric matrix whose eigenvalues all have modulus at most ν has norm at most ν -/
theorem s3_norm_apply_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ∀ k, k < m → |eigR A k| ≤ ν) (x : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ν * ‖x‖ := by
  have key : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (ν * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_sum_eig finrank_euclideanSpace_fin hA (Matrix.toEuclideanLin A x), mul_pow,
      norm_sq_eq_sum_eig finrank_euclideanSpace_fin hA x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_eig_apply finrank_euclideanSpace_fin hA x i, mul_pow]
    have h1 := hν i.val i.isLt
    rw [(s3_eigvec_spec hA i.isLt).2] at h1
    have h2 : (hA.eigenvalues finrank_euclideanSpace_fin i) ^ 2 ≤ ν ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hν0 (norm_nonneg _)) two_ne_zero).mp key

/-! ### the kinds with vertical labels at most A -/

theorem s3_kOpV_mem {J : ℝ} (hJ : 0 < J) (k : Kind) (A : ℕ) (y : Lp ℝ 2 (mu3 3)) (hy : y ∈ Hinv 3) :
    kOpV k J A y ∈ Hinv 3 := by
  show Khalf 3 J (mop (mu3 3) (vertC 3 A (wA k J) (wB k J)) (Khalf 3 J y)) ∈ Hinv 3
  exact Khalf_mem (by norm_num) hJ _ (mop_mem_Hinv _ (fun B x => by simp only [vertC_apply, rotC, zonal_rotS]) _
    (Khalf_mem (by norm_num) hJ y hy))

theorem s3_kOpV_sa {J : ℝ} (hJ : 0 < J) (k : Kind) (A : ℕ) (f g : Lp ℝ 2 (mu3 3)) :
    ⟪kOpV k J A f, g⟫_ℝ = ⟪f, kOpV k J A g⟫_ℝ := by
  have hK := Khalf_isSelfAdjoint (N := 3) (by norm_num) hJ
  have hV : IsSelfAdjoint (mop (mu3 3) (vertC 3 A (wA k J) (wB k J))) := mop_isSelfAdjoint (mu3 3) _
  show ⟪Khalf 3 J (mop (mu3 3) (vertC 3 A (wA k J) (wB k J)) (Khalf 3 J f)), g⟫_ℝ =
    ⟪f, Khalf 3 J (mop (mu3 3) (vertC 3 A (wA k J) (wB k J)) (Khalf 3 J g))⟫_ℝ
  rw [inner_map_sa _ hK, inner_map_sa _ hV, inner_map_sa _ hK]

/-- on H, ‖K z‖ ≤ (λ + tl) ‖z‖ when ‖Op z‖ ≤ λ ‖z‖ there and ‖Op - K‖ ≤ tl -/
theorem s3_KV_norm {Op KV : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)} {lam tl : ℝ}
    (hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam * ‖z‖) (hK : ‖Op - KV‖ ≤ tl) (z : Lp ℝ 2 (mu3 3)) (hz : z ∈ Hinv 3) :
    ‖KV z‖ ≤ (lam + tl) * ‖z‖ := by
  have e : KV z = Op z - (Op - KV) z := by rw [ContinuousLinearMap.sub_apply]; abel
  have h2 : ‖(Op - KV) z‖ ≤ tl * ‖z‖ :=
    ((Op - KV).le_opNorm z).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rw [e]
  calc ‖Op z - (Op - KV) z‖ ≤ ‖Op z‖ + ‖(Op - KV) z‖ := norm_sub_le _ _
    _ ≤ lam * ‖z‖ + tl * ‖z‖ := add_le_add (hOpN z hz) h2
    _ = (lam + tl) * ‖z‖ := by ring

/-- **the leak of a kind on the cut space**: ‖Op x - P_L K x‖ ≤ ‖Q_L Op P_L‖ ‖x‖ + tl ‖x‖ for x ∈ P_L H, ‖Op - K‖ ≤ tl -/
theorem s3_kind_leak (L : ℕ) (Op KV : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) {x : Lp ℝ 2 (mu3 3)} (hxH : x ∈ Hinv 3)
    (hPx : PL 3 L x = x) {tl : ℝ} (hK : ‖Op - KV‖ ≤ tl) :
    ‖Op x - PL 3 L (KV x)‖ ≤ ‖QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L‖ * ‖x‖ + tl * ‖x‖ := by
  have hq : (QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) x = Op x - PL 3 L (Op x) := by
    show QL 3 L (Op (PH 3 (PL 3 L x))) = _
    rw [hPx, PH_of_mem _ hxH, QL_apply]
  have e : Op x - PL 3 L (KV x) = (QL 3 L ∘L (Op ∘L PH 3) ∘L PL 3 L) x + PL 3 L ((Op - KV) x) := by
    rw [hq, ContinuousLinearMap.sub_apply, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_)
  exact (s3_PL_norm_le L _).trans (((Op - KV).le_opNorm x).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))

/-- the replay matrix applied to an iterate's coordinates -/
theorem s3_vecAt_X (iv : IvData) (k : Kind) (φ : ℝ → ℕ → ℝ) (t : ℝ) :
    vecAt (nSt iv) (fun t j => if h : j < nSt iv then ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * φ t k'.val else 0) t =
      Matrix.toEuclideanLin (Xtil iv k t) (vecAt (nSt iv) φ t) := by
  ext j
  rw [toEuclideanLin_apply_coord]
  show (if h : j.val < nSt iv then ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j.val, h⟩ k' * φ t k'.val else 0) =
    ∑ k' : Fin (nSt iv), Xtil iv k t j k' * φ t k'.val
  rw [dite_eq_left j.isLt]

/-- **the cut kind vector** (op mode, MOp4_kind): embS3 (X~_k c) = s P_L K^V_k (embS3 c) -/
theorem s3_embS_kfunS {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (k : Kind) (φ : ℝ → ℕ → ℝ) :
    embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * φ t k'.val else 0) t) =
      sR iv t • PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (embS3 (stE iv) (vecAt (nSt iv) φ t))) := by
  have e : Xtil iv k t =
      sR iv t • MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0S3 iv + t) iv.L iv.L (wA k (J0S3 iv + t)) (wB k (J0S3 iv + t)) (stE iv) := rfl
  rw [s3_vecAt_X, e, map_smul, LinearMap.smul_apply, embS_smul,
    PL_op_embS3 G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) (s3_hst iv) _ (s3_kOpV_mem hJ k iv.L) _
      (fun i j => MOp4_kind (hH.2.1 iv.L) (s3_hst iv) hJ k i j)]

/-- the vector algebra of a vertical class (op mode), with free vectors and scalars (the facts come from s3_vert_fuzz):
T1 = T^{i+1} b, TE = T_k T^i b, XM = M T^i b, x = x_i, y1 = embS3 (X~_S c), yE = embS3 (X~_k c), x1 = q y1, xE = q yE -/
theorem s3_vcoreS {J : ℝ} (hJ : 0 < J) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (ψ x XM T1 TE y1 yE x1 xE : Lp ℝ 2 (mu3 3))
    {sR lam lhi D bK bE alo am d1 dE L1n LEn eab qq M nf dv1 dv2 : ℝ}
    (hTopN : ∀ z ∈ Hinv 3, ‖Top 3 J z‖ ≤ lam * ‖z‖) (hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam * ‖z‖)
    (hTψ : Top 3 J ψ = lam • ψ) (hψ1 : ‖ψ‖ = 1) (hxH : x ∈ Hinv 3) (hXH : XM ∈ Hinv 3)
    (hψx : 0 < ⟪ψ, x⟫_ℝ) (hψX : 0 < ⟪ψ, XM⟫_ℝ) (hdev : ‖eT ψ XM - eT ψ x‖ ≤ D)
    (halo : alo * ⟪ψ, x⟫_ℝ ≤ ⟪ψ, y1⟫_ℝ)
    (hl1 : ‖sR • Top 3 J x - y1‖ ≤ bK * ⟪ψ, x⟫_ℝ) (hlE : ‖sR • Op x - yE‖ ≤ bE * ⟪ψ, x⟫_ℝ)
    (hy1 : ‖y1‖ ≤ L1n * ⟪ψ, x⟫_ℝ) (hyE : ‖yE‖ ≤ LEn * ⟪ψ, x⟫_ℝ) (hyEψ : |⟪ψ, yE⟫_ℝ| ≤ eab * ⟪ψ, x⟫_ℝ)
    (hs0 : 0 < sR) (hSn : sR * lam ≤ lhi) (hlam : 0 ≤ lam)
    (hd1 : lhi * D + bK ≤ d1) (hdE : lhi * D + bE ≤ dE) (ham : am = alo - d1) (halo0 : 0 < alo) (ham0 : 0 < am)
    (hT1 : Top 3 J XM = M • T1) (hTE : Op XM = M • TE) (hM : 0 < M)
    (hx1 : x1 = qq • y1) (hxE : xE = qq • yE) (hqq : 0 < qq)
    (hnf : dE / am + LEn * d1 / alo / am + dE * (L1n + d1) / am / am + eab * d1 / am / am +
      eab * L1n * d1 * (2 * alo + d1) / alo / alo / am / am ≤ nf)
    (hdv1 : (d1 + L1n * d1 / alo) / am ≤ dv1) (hdv2 : (dE + LEn * d1 / alo) / am ≤ dv2) :
    ‖uT ψ T1 TE - uT ψ x1 xE‖ ≤ nf ∧ 0 < ⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ ∧
      ‖(⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • T1 - x1‖ ≤ dv1 * ‖x1‖ ∧ ‖(⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • TE - xE‖ ≤ dv2 * ‖x1‖ := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hlhi : 0 ≤ lhi := le_trans (mul_nonneg hs0.le hlam) hSn
  have hinψ : ∀ z : Lp ℝ 2 (mu3 3), |⟪ψ, z⟫_ℝ| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm ψ z; rwa [hψ1, one_mul] at this
  obtain ⟨Y, hYd⟩ : ∃ Y : Lp ℝ 2 (mu3 3), Y = (⟪ψ, XM⟫_ℝ)⁻¹ • XM := ⟨_, rfl⟩
  obtain ⟨y', hy'd⟩ : ∃ y' : Lp ℝ 2 (mu3 3), y' = (⟪ψ, x⟫_ℝ)⁻¹ • x := ⟨_, rfl⟩
  have hYH : Y ∈ Hinv 3 := by rw [hYd]; exact (Hinv 3).smul_mem _ hXH
  have hy'H : y' ∈ Hinv 3 := by rw [hy'd]; exact (Hinv 3).smul_mem _ hxH
  have hψY : ⟪ψ, Y⟫_ℝ = 1 := by rw [hYd, real_inner_smul_right, inv_mul_cancel₀ hψX.ne']
  have hYy : ‖Y - y'‖ ≤ D := by
    have e : eT ψ XM - eT ψ x = Y - y' := by
      rw [eT_eq ψ XM hψX.ne', eT_eq ψ x hψx.ne', hYd, hy'd, sub_sub_sub_cancel_right]
    rw [← e]; exact hdev
  obtain ⟨a, had⟩ : ∃ a : Lp ℝ 2 (mu3 3), a = (⟪ψ, x⟫_ℝ)⁻¹ • y1 := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b : Lp ℝ 2 (mu3 3), b = (⟪ψ, x⟫_ℝ)⁻¹ • yE := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : Lp ℝ 2 (mu3 3), A = sR • Top 3 J Y := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Lp ℝ 2 (mu3 3), B = sR • Op Y := ⟨_, rfl⟩
  have hc'0 : 0 < sR * ((⟪ψ, XM⟫_ℝ)⁻¹ * M) := mul_pos hs0 (mul_pos (inv_pos.mpr hψX) hM)
  have hAL : A = (sR * ((⟪ψ, XM⟫_ℝ)⁻¹ * M)) • T1 := by
    rw [hAd, hYd, map_smul, hT1, smul_smul, smul_smul, mul_assoc]
  have hBL : B = (sR * ((⟪ψ, XM⟫_ℝ)⁻¹ * M)) • TE := by
    rw [hBd, hYd, map_smul, hTE, smul_smul, smul_smul, mul_assoc]
  have hu : alo ≤ ⟪ψ, a⟫_ℝ := by
    rw [had, real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hψx]; exact halo
  have hUA : ⟪ψ, A⟫_ℝ = sR * lam := by
    rw [hAd, real_inner_smul_right, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left, hψY,
      mul_one]
  have hD1 : ‖A - a‖ ≤ d1 := by
    have e : A - a = sR • Top 3 J (Y - y') + (⟪ψ, x⟫_ℝ)⁻¹ • (sR • Top 3 J x - y1) := by
      rw [hAd, had, hy'd, map_sub, map_smul, smul_sub, smul_sub, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹]
      abel
    rw [e]
    have h1 : ‖sR • Top 3 J (Y - y')‖ ≤ lhi * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖Top 3 J (Y - y')‖ ≤ sR * (lam * ‖Y - y'‖) :=
            mul_le_mul_of_nonneg_left (hTopN _ ((Hinv 3).sub_mem hYH hy'H)) hs0.le
        _ = sR * lam * ‖Y - y'‖ := by ring
        _ ≤ lhi * D := mul_le_mul hSn hYy (norm_nonneg _) hlhi
    have h2 : ‖(⟪ψ, x⟫_ℝ)⁻¹ • (sR • Top 3 J x - y1)‖ ≤ bK := s3_inv_smul_le hψx hl1
    linarith [norm_add_le (sR • Top 3 J (Y - y')) ((⟪ψ, x⟫_ℝ)⁻¹ • (sR • Top 3 J x - y1))]
  have hU : am ≤ ⟪ψ, A⟫_ℝ := by
    have h1 : ⟪ψ, a⟫_ℝ - ⟪ψ, A⟫_ℝ ≤ ‖A - a‖ := by
      have h := hinψ (a - A)
      rw [inner_sub_right, norm_sub_rev] at h
      exact le_trans (le_abs_self _) h
    rw [ham]; linarith
  have hDE : ‖B - b‖ ≤ dE := by
    have e : B - b = sR • Op (Y - y') + (⟪ψ, x⟫_ℝ)⁻¹ • (sR • Op x - yE) := by
      rw [hBd, hbd, hy'd, map_sub, map_smul, smul_sub, smul_sub, smul_comm sR (⟪ψ, x⟫_ℝ)⁻¹]
      abel
    rw [e]
    have h1 : ‖sR • Op (Y - y')‖ ≤ lhi * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      calc sR * ‖Op (Y - y')‖ ≤ sR * (lam * ‖Y - y'‖) :=
            mul_le_mul_of_nonneg_left (hOpN _ ((Hinv 3).sub_mem hYH hy'H)) hs0.le
        _ = sR * lam * ‖Y - y'‖ := by ring
        _ ≤ lhi * D := mul_le_mul hSn hYy (norm_nonneg _) hlhi
    have h2 : ‖(⟪ψ, x⟫_ℝ)⁻¹ • (sR • Op x - yE)‖ ≤ bE := s3_inv_smul_le hψx hlE
    linarith [norm_add_le (sR • Op (Y - y')) ((⟪ψ, x⟫_ℝ)⁻¹ • (sR • Op x - yE))]
  have hL1n : ‖a‖ ≤ L1n := by rw [had]; exact s3_inv_smul_le hψx hy1
  have hLEn : ‖b‖ ≤ LEn := by rw [hbd]; exact s3_inv_smul_le hψx hyE
  have heab' : |⟪ψ, b⟫_ℝ| ≤ eab := by
    rw [hbd, real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hψx, inv_mul_le_iff₀ hψx]
    linarith [hyEψ]
  have hfive := s3_five ψ A B a b hψ1 halo0 ham0 hu hU hD1 hDE hL1n hLEn heab'
  have hU1 : uT ψ T1 TE = uT ψ A B := by rw [hAL, hBL, s3_uT_smul _ _ _ hc'0.ne']
  have hκ : 0 < qq * ⟪ψ, x⟫_ℝ := mul_pos hqq hψx
  have hy1a : y1 = ⟪ψ, x⟫_ℝ • a := by rw [had, smul_smul, mul_inv_cancel₀ hψx.ne', one_smul]
  have hyEb : yE = ⟪ψ, x⟫_ℝ • b := by rw [hbd, smul_smul, mul_inv_cancel₀ hψx.ne', one_smul]
  have hx1' : x1 = (qq * ⟪ψ, x⟫_ℝ) • a := by rw [hx1, hy1a, smul_smul]
  have hxE' : xE = (qq * ⟪ψ, x⟫_ℝ) • b := by rw [hxE, hyEb, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [hU1, hx1', hxE', s3_uT_smul _ _ _ hκ.ne']
    exact le_trans hfive hnf
  · obtain ⟨hdv1', hdv2'⟩ := s3_dvv ψ A B a b hψ1 halo0 ham0 hu hU hD1 hDE hL1n hLEn
    have hua : 0 < ⟪ψ, a⟫_ℝ := lt_of_lt_of_le halo0 hu
    have hUA0 : 0 < ⟪ψ, A⟫_ℝ := lt_of_lt_of_le ham0 hU
    have hT1p : 0 < ⟪ψ, T1⟫_ℝ := by
      rw [hAL, real_inner_smul_right] at hUA0; exact pos_of_mul_pos_right hUA0 hc'0.le
    have hx1p : 0 < ⟪ψ, x1⟫_ℝ := by rw [hx1', real_inner_smul_right]; exact mul_pos hκ hua
    have hx1n : ⟪ψ, x1⟫_ℝ ≤ ‖x1‖ := le_trans (le_abs_self _) (hinψ _)
    have hnrm : ∀ (c : ℝ) (z w : Lp ℝ 2 (mu3 3)), c ≠ 0 → (⟪ψ, c • z⟫_ℝ)⁻¹ • (c • w) = (⟪ψ, z⟫_ℝ)⁻¹ • w := by
      intro c z w hc
      rw [real_inner_smul_right, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    refine ⟨div_pos hx1p hT1p, ?_, ?_⟩
    · have e : (⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • T1 - x1 = ⟪ψ, x1⟫_ℝ • ((⟪ψ, A⟫_ℝ)⁻¹ • A - (⟪ψ, a⟫_ℝ)⁻¹ • a) := by
        rw [hAL, hnrm _ _ _ hc'0.ne', ← hnrm _ a a hκ.ne', ← hx1', smul_sub, smul_smul, smul_smul,
          mul_inv_cancel₀ hx1p.ne', one_smul, div_eq_mul_inv]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hx1p, mul_comm]
      exact mul_le_mul (le_trans hdv1' hdv1) hx1n hx1p.le (le_trans (norm_nonneg _) (le_trans hdv1' hdv1))
    · have e : (⟪ψ, x1⟫_ℝ / ⟪ψ, T1⟫_ℝ) • TE - xE = ⟪ψ, x1⟫_ℝ • ((⟪ψ, A⟫_ℝ)⁻¹ • B - (⟪ψ, a⟫_ℝ)⁻¹ • b) := by
        rw [hAL, hBL, hnrm _ _ _ hc'0.ne', ← hnrm _ a b hκ.ne', ← hx1', ← hxE', smul_sub, smul_smul, smul_smul,
          mul_inv_cancel₀ hx1p.ne', one_smul, div_eq_mul_inv]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hx1p, mul_comm]
      exact mul_le_mul (le_trans hdv2' hdv2) hx1n hx1p.le (le_trans (norm_nonneg _) (le_trans hdv2' hdv2))

set_option maxHeartbeats 1000000 in
theorem s3_vert_fuzz (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s) {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (hvn : vertNormOk iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    (h0u : eigR (Xtil iv .S t) 0 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q)
    {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0) {i : ℕ} (hi : i ≤ iv.II)
    (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (hk : (k = Kind.TX ∧ Op = TX 3 (J0S3 iv + t)) ∨ (k = Kind.TY ∧ Op = TY 3 (J0S3 iv + t))) :
    ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)))
        (Op ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)))) -
      uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t (i + 1)) (embS3 (stE iv) (vecAt (nSt iv)
        (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t))‖ ≤
        (nfzvOf iv s data0 : ℝ) / 2 ^ Q ∧
    ∀ a b : ℤ, dvvOf iv s data0 = (a, b) → 0 < (⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t (i + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ) ∧
      ‖(⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t (i + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ) • (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)) - xIt iv s q0 t (i + 1)‖ ≤
        (a : ℝ) / 2 ^ Q * ‖xIt iv s q0 t (i + 1)‖ ∧
      ‖(⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t (i + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ) • Op ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) - embS3 (stE iv) (vecAt (nSt iv)
        (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t)‖ ≤
        (b : ℝ) / 2 ^ Q * ‖xIt iv s q0 t (i + 1)‖ := by
  have hpt0 := hpt
  obtain ⟨⟨h5c, h5t, h5l, h5l3, hu1, htl5, hdk, htr⟩, hS6, hl1, hl2, hlh0, hTX, hTY, htX, htY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := S0b.InI_pos3 iv hH ht
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tco htco
  obtain ⟨hdAl, ham, hal⟩ := s3_vn hvn
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, -⟩ := s3_vsetup h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  obtain ⟨hux, hMx, hXx, hex⟩ := hit i (by omega)
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl hH hq0 hx0 hok
  obtain ⟨qj, hqj, -, f2, -⟩ := hok i (by omega)
  have h2i := itOf_spec2 hs i (by omega)
  -- the kind
  have hOp : (∀ y ∈ Hinv 3, Op y ∈ Hinv 3) ∧
      (∀ f g, f ∈ Hinv 3 → g ∈ Hinv 3 → |⟪f, Op g⟫_ℝ| ≤ lam 3 (J0S3 iv + t) 1 * (‖f‖ * ‖g‖)) ∧
      ‖Op - kOpV k (J0S3 iv + t) iv.L‖ ≤ tailK k (J0S3 iv + t) iv.L ∧
      sR iv t * ‖QL 3 iv.L ∘L (Op ∘L PH 3) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      sR iv t * tailK k (J0S3 iv + t) iv.L ≤ (dTXsOf iv : ℝ) / 2 ^ Q ∧
      ∃ q < 2, (#[Kind.TX, Kind.TY])[q]! = k := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s3_TX_mem hJ, fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).2.1, norm_kOp_sub_le hJ iv.L .TX,
        hTX, htX, 0, by norm_num, rfl⟩
    · exact ⟨s3_TY_mem hJ, fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).2.2.1, norm_kOp_sub_le hJ iv.L .TY,
        hTY, htY, 1, by norm_num, rfl⟩
  obtain ⟨hOpH, hOpM, hOpK, hleak, htlk, q, hq, hqk⟩ := hOp
  -- scalars
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h := hdk0; unfold thDKOf at h; push_cast at h; linarith
  have hθ0 : 0 ≤ thetaOf iv 0 := by exact_mod_cast hth0
  have hθ' : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := div_nonneg hth0 hQ0.le
  have he : 0 ≤ epsVsOf iv := IR.s3_epsVs_nonneg h4 hH htc hcR
  obtain ⟨hcq, hqb⟩ := IR.s3_tc_rows h4 hH htc
  have hcQ : 0 ≤ cQsOf iv :=
    IR.s3_cQs_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv) hcq (IR.s3_sc_nonneg hcR)
  have htrel := s3_trel_nonneg s data0 hllo hu0b (rho_ge_one htl ht0 he) (by exact_mod_cast hqb)
    (le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (IR.s3_inI_zero iv)))
    (add_nonneg (div_nonneg (by exact_mod_cast he) hQ0.le) (div_nonneg (by exact_mod_cast hcQ) hQ0.le))
  have hTr0 : (0 : ℝ) ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOf iv s data0 < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s data0) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  have hdy0' : (0 : ℝ) ≤ (dyF iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdy0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYv0 : (0 : ℝ) ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (by linarith) hK0.le) hYv
  have hsR0 : 0 ≤ sR iv t := s3_sR_nonneg iv t
  have hsl : 0 < sR iv t * lam 3 (J0S3 iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hla1 : 0 < lam 3 (J0S3 iv + t) 1 := lam1_pos hN hJ
  have hlhi0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q := le_trans hsl.le hlh0
  have hlh0i : 0 ≤ lhiOf iv 0 := s3_int_nonneg_of_div hlhi0
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  have hEv0 : (0 : ℝ) ≤ (epsVsOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he) hQ0.le
  have hdT0 : (0 : ℝ) ≤ (dTXsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (le_trans (norm_nonneg _) hOpK)) htlk
  -- the unit vectors and the angles
  have hv1 := vhatL_unit hH hF (k := 0) (by norm_num) ht
  have hl0p : 0 < eigR (Xtil iv .S t) 0 := lt_of_lt_of_le hlo0 h5l
  have hn := s3_nSt_pos hl0p
  have hS1 : ‖phiS0 iv t‖ = 1 := s3_phiS0_unit hH t hn
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφS1 : ‖phiS iv t‖ = 1 := s3_phiS_unit hH t hn
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 3 (J0S3 iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hψ1 : ‖sigF iv 0 t • phi 3 (J0S3 iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  -- ve, dene: θ_0 < 1/2 and the condition of s3_nratio
  have hef : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyF iv s data := rfl
  have hef' : eps0fOf iv s data0 = eps0Of data0 + dyF iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hvf : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl
  have hvf' : veOf iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hde' : (s10Of iv s data0).dene = (veOf iv s data0 * veOf iv s data0).lo := dene_def iv s data0
  have hE0 : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOf iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  have hdene' : 0 < (s10Of iv s data0).dene := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  have hdene2 := hdene
  rw [hde'] at hdene2
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene2 hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hw : 0 < 1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hve) hQ0) (s3_lo_le_of_mem hm)
  have hsq : 1 / 2 < (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) ^ 2 := by
    have h' : ((veOf iv s data0 * veOf iv s data0).lo : ℝ) / 2 ^ Q ≤
        (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) *
          (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := s3_lo_le_of_mem (SI.mem_mul hm hm)
    rw [← hde'] at h'
    rw [sq]; linarith
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyF iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  have hcond := s3_cond hθ' hEp (show (eps0Of data0 : ℝ) / 2 ^ Q ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q by
    rw [hEf]; linarith) hw hsq
  -- the orientation of φS and its sine against ψ
  have horient : 0 ≤ ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, phiS iv t⟫_ℝ := s3_orient hψ1 hφS1 hθh hθ' hS6 hnear
  have hsga : |sgnS iv t| = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsθ : ‖phiS iv t - ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF iv 0 t * (sgnS iv t * ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ) * sigF iv 0 t =
        sgnS iv t * ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ := by
      linear_combination (sgnS iv t * ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ) * hσ
    have e : phiS iv t - ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) =
        sgnS iv t • (phiS0 iv t - ⟪phi 3 (J0S3 iv + t) 1, phiS0 iv t⟫_ℝ • phi 3 (J0S3 iv + t) 1) := by
      show sgnS iv t • phiS0 iv t - ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, sgnS iv t • phiS0 iv t⟫_ℝ •
        (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- the iterate x_i: κ0, yv0, the normalized deviation, the normalization at v̂_0
  have hexE : ‖eT (phiS iv t) (xIt iv s q0 t i)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    le_trans hex (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1))
  obtain ⟨hk1, hk2⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t i⟫_ℝ :=
    le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
  have hψx : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t i⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
  have hYx : ‖xIt iv s q0 t i‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t i⟫_ℝ := by
    calc ‖xIt iv s q0 t i‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ := hk2
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t i⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t i⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx.le
  obtain ⟨hpos, hdev⟩ := s3_norm_dev hψ1 hux hTr0 (by linarith) hKu hXx hYx
  have hψX : 0 < ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1,
      MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))⟫_ℝ :=
    lt_of_lt_of_le (mul_pos (by linarith) hux) hpos
  obtain ⟨hvx0, hN1⟩ := s3_nratio hφS1 hv1 hnear hux hexE hcond
  -- yvf ≥ 1 + 2 eps0 + √2 θ0
  have hr21 : 0 ≤ r21Of iv := s3_r21_nonneg hllo (s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0
    (dLam_nonneg _ (S0op_good hN hJ) 1)) hl2))
  have hR0 : (1 : ℝ) ≤ (r21POf iv 0 : ℝ) / 2 ^ Q := by
    have h := s3_r21P_ge iv (by exact_mod_cast hr21) 0
    rw [pow_zero, one_mul] at h
    rw [le_div_iff₀ hQ0, one_mul]; exact h
  have hgeo := s3_geo_ge hdene' 0
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  have hyvf : 1 + 2 * ((eps0Of data0 : ℝ) / 2 ^ Q) + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤
      (yvfOf iv s data0 : ℝ) / 2 ^ Q := by
    have hdp : (0 : ℝ) < ((s10Of iv s data0).dene : ℝ) / 2 ^ Q := by linarith
    have hE' : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
    have h1 : 2 * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) ≤ 2 * (1 + (eps0fOf iv s data0 : ℝ) / 2 ^ Q) *
        ((r21POf iv 0 : ℝ) / 2 ^ Q) * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) / (((s10Of iv s data0).dene : ℝ) / 2 ^ Q) := by
      exact s3_geo2 hE' hR0 hdp hDe1
    have h2 : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q :=
      le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' hθ') (s3_umul_ge2 _ _)
    have h3 : (yvfOf iv s data0 : ℝ) / 2 ^ Q = 1 + (geoOf iv s data0 0 : ℝ) / 2 ^ Q +
        (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
      unfold yvfOf; push_cast; rw [add_div, add_div, SQ_cast, div_self hQ0.ne']
    have h4 : 0 ≤ (thtr0Of iv : ℝ) / 2 ^ Q := div_nonneg hthtr hQ0.le
    rw [h3]
    linarith [h1, hgeo, h2, h4, hEf, hdy0']
  have hyvf0 : 0 ≤ yvfOf iv s data0 := by
    have h0' : (0 : ℝ) ≤ 1 + 2 * ((eps0Of data0 : ℝ) / 2 ^ Q) + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by
      have := mul_nonneg (Real.sqrt_nonneg 2) hθ'
      linarith
    exact s3_int_nonneg_of_div (le_trans h0' hyvf)
  have hNb : ‖xIt iv s q0 t i‖ ≤ (yvfOf iv s data0 : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ :=
    le_trans hN1 (mul_le_mul_of_nonneg_right hyvf hvx0.le)
  -- the cut vectors (op mode): x = embS3 c, y1 = embS3 (X~_S c), yE = embS3 (X~_k c)
  obtain ⟨y1, hy1d⟩ : ∃ y1 : Lp ℝ 2 (mu3 3), y1 = embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0) t) := ⟨_, rfl⟩
  obtain ⟨yE, hyEd⟩ : ∃ yE : Lp ℝ 2 (mu3 3), yE = embS3 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0) t) := ⟨_, rfl⟩
  have hxH : xIt iv s q0 t i ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hPx : PL 3 iv.L (xIt iv s q0 t i) = xIt iv s q0 t i := PL_embSN3 hst _
  have hxe : xIt iv s q0 t i = embS3 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 i) t) := rfl
  have hxn : ‖xIt iv s q0 t i‖ = ‖vecAt (nSt iv) (phiIt iv s q0 i) t‖ := by rw [hxe, norm_embSN3 hst]
  have hy1X : y1 = embS3 (stE iv) (Matrix.toEuclideanLin (Xtil iv .S t) (vecAt (nSt iv) (phiIt iv s q0 i) t)) := by
    rw [hy1d, s3_vecAt_X]
  have hy1M : y1 = sR iv t • embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t)) := by
    rw [hy1X, Xtil_S_eq, map_smul, LinearMap.smul_apply, embS_smul]
  have hyE' : yE = sR iv t • PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (xIt iv s q0 t i)) := by
    rw [hyEd, hxe]; exact s3_embS_kfunS hH hJ k (phiIt iv s q0 i)
  -- ‖y1‖ ≤ eigR(X~, 0) ‖x‖: the spectrum of X~ lies in [-s tailK, eigR(X~, 0)]
  have hel := s3_eps_le_lhi1 hH hF hgp hs1 he
  have hν := s3_nu_le hH hs1 hord h5l3 hu1 htl5 hel
  have hy1n : ‖y1‖ ≤ eigR (Xtil iv .S t) 0 * ‖xIt iv s q0 t i‖ := by
    rw [hy1X, norm_embSN3 hst, hxn]
    refine s3_norm_apply_le (s3_Xsymm iv hH t) hl0p.le (fun j hj => ?_) _
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · rw [hj0, abs_of_pos hl0p]
    · exact le_trans (s3_nu_bound hH hJ j hjp hj) hν.1
  -- the cut ratio at v̂_0 and at ψ
  have hnst := s3_nst_le hH hF h2i (hφi i (by omega)) ht
  rw [← hy1d] at hnst
  have hafr : (afrOf iv s : ℝ) ≤ (TM.lower (ctxOf iv) s.2.2.1[i + 1]! : ℝ) := by
    exact_mod_cast s3_afr_le iv s (j := i) (by omega)
  have hab : (afrOf iv s : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ ≤ ⟪vhatL iv 0 t, y1⟫_ℝ := by
    have h1 := le_trans hafr hnst
    have h2 : (afrOf iv s : ℝ) / 2 ^ Q ≤ ⟪vhatL iv 0 t, y1⟫_ℝ / ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ := by
      rw [div_le_iff₀ hQ0]; exact h1
    calc (afrOf iv s : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ ≤
        ⟪vhatL iv 0 t, y1⟫_ℝ / ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ * ⟪vhatL iv 0 t, xIt iv s q0 t i⟫_ℝ :=
        mul_le_mul_of_nonneg_right h2 hvx0.le
      _ = _ := div_mul_cancel₀ _ hvx0.ne'
  have hAi : ((s10Of iv s data0).alo : ℝ) / 2 ^ Q * (1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((yvfOf iv s data0 : ℝ) / 2 ^ Q))
      ≤ (afrOf iv s : ℝ) / 2 ^ Q - Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((lhiOf iv 0 : ℝ) / 2 ^ Q) *
        ((yvfOf iv s data0 : ℝ) / 2 ^ Q) := by
    have h1 := s3_alo_ge hdAl
    have h2 := s3_sq2u (thetaOf iv 0) (yvfOf iv s data0) hθ0 hyvf0
    have h3 := s3_sq2u3 (thetaOf iv 0) (lhiOf iv 0) (yvfOf iv s data0) hθ0 hlh0i hyvf0
    have hal' : (0 : ℝ) ≤ ((s10Of iv s data0).alo : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hal.le) hQ0.le
    have h4 := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) *
      ((yvfOf iv s data0 : ℝ) / 2 ^ Q) ≤ 1 + (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data0) : ℝ) / 2 ^ Q by
        linarith) hal'
    linarith
  have hal0 : (0 : ℝ) < ((s10Of iv s data0).alo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hal) hQ0
  have hcut := s3_alo (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (vhatL iv 0 t) (xIt iv s q0 t i) y1
    (by rw [norm_sub_rev]; exact hS6) hvx0 hy1n hab hNb h0u hl0p.le hal0.le hAi
  -- the leaks of the cut step and of the kind (op mode)
  have hS0x : ∀ z ∈ Hinv 3, S0op 3 (J0S3 iv + t) z = Top 3 (J0S3 iv + t) z := fun z hz => by
    show Top 3 (J0S3 iv + t) (PH 3 z) = _; rw [PH_of_mem _ hz]
  have hlS : ‖sR iv t • Top 3 (J0S3 iv + t) (xIt iv s q0 t i) - y1‖ ≤
      ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * ‖xIt iv s q0 t i‖ := by
    have hcl := s3_cut_leak hH hJ (vecAt (nSt iv) (phiIt iv s q0 i) t)
    rw [← hxe, ← hxn, hS0x _ hxH] at hcl
    rw [hy1M, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR iv t * ‖Top 3 (J0S3 iv + t) (xIt iv s q0 t i) -
          embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t))‖ ≤
        sR iv t * (‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ * ‖xIt iv s q0 t i‖ +
          tailK .S (J0S3 iv + t) iv.L * ‖xIt iv s q0 t i‖) := mul_le_mul_of_nonneg_left hcl hs0.le
      _ = sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ * ‖xIt iv s q0 t i‖ +
          sR iv t * tailK .S (J0S3 iv + t) iv.L * ‖xIt iv s q0 t i‖ := by ring
      _ ≤ (cQsOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ + (epsVsOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h5c (norm_nonneg _)) (mul_le_mul_of_nonneg_right htl5 (norm_nonneg _))
      _ = _ := by ring
  have hlE : ‖sR iv t • Op (xIt iv s q0 t i) - yE‖ ≤
      ((cQsOf iv : ℝ) / 2 ^ Q + (dTXsOf iv : ℝ) / 2 ^ Q) * ‖xIt iv s q0 t i‖ := by
    rw [hyE', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have hkl := s3_kind_leak iv.L Op (kOpV k (J0S3 iv + t) iv.L) hxH hPx hOpK
    calc sR iv t * ‖Op (xIt iv s q0 t i) - PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (xIt iv s q0 t i))‖ ≤
        sR iv t * (‖QL 3 iv.L ∘L (Op ∘L PH 3) ∘L PL 3 iv.L‖ * ‖xIt iv s q0 t i‖ +
          tailK k (J0S3 iv + t) iv.L * ‖xIt iv s q0 t i‖) := mul_le_mul_of_nonneg_left hkl hs0.le
      _ = sR iv t * ‖QL 3 iv.L ∘L (Op ∘L PH 3) ∘L PL 3 iv.L‖ * ‖xIt iv s q0 t i‖ +
          sR iv t * tailK k (J0S3 iv + t) iv.L * ‖xIt iv s q0 t i‖ := by ring
      _ ≤ (cQsOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ + (dTXsOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hleak (norm_nonneg _)) (mul_le_mul_of_nonneg_right htlk (norm_nonneg _))
      _ = _ := by ring
  -- ‖yE‖ and |⟨ψ, yE⟩|
  have hOpN : ∀ z ∈ Hinv 3, ‖Op z‖ ≤ lam 3 (J0S3 iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le Op z hz (hOpH z hz) hOpM
  have hKVn := s3_KV_norm hOpN hOpK
  have hyEn : ‖yE‖ ≤ ((lhiOf iv 0 : ℝ) / 2 ^ Q + (dTXsOf iv : ℝ) / 2 ^ Q) * ‖xIt iv s q0 t i‖ := by
    rw [hyE', norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR iv t * ‖PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (xIt iv s q0 t i))‖ ≤
        sR iv t * ((lam 3 (J0S3 iv + t) 1 + tailK k (J0S3 iv + t) iv.L) * ‖xIt iv s q0 t i‖) :=
        mul_le_mul_of_nonneg_left ((s3_PL_norm_le _ _).trans (hKVn _ hxH)) hs0.le
      _ = (sR iv t * lam 3 (J0S3 iv + t) 1 + sR iv t * tailK k (J0S3 iv + t) iv.L) * ‖xIt iv s q0 t i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hlh0 htlk) (norm_nonneg _)
  have hψH : sigF iv 0 t • phi 3 (J0S3 iv + t) 1 ∈ Hinv 3 := (Hinv 3).smul_mem _ (dPhi_mem hN hJ 0)
  have hvH : vhatL iv 0 t ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hPv : PL 3 iv.L (vhatL iv 0 t) = vhatL iv 0 t := PL_embSN3 hst _
  have hvln : VTEncl ((s0Of iv).hq) (vlnOf iv 0) (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j) :=
    vln_encl iv hH hF (k := 0) (by norm_num) (frDen_encl hH hF (by norm_num))
  have hres := T3.S0_vtmv_full iv hH #[Kind.TX, Kind.TY] (vlnOf iv 0) _ hvln q (lt_of_lt_of_eq hq rfl)
  rw [hqk] at hres
  have hkv := s3_embS_kfunS hH hJ k (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j)
  rw [← s3_vhat0_vec iv t] at hkv
  have hPOv : ‖sR iv t • PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (vhatL iv 0 t))‖ ≤
      (vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! : ℝ) / 2 ^ Q := by
    rw [← hkv, norm_embSN3 hst, s3_norm_vecAt, le_div_iff₀ hQ0]
    exact vnorm_ge hres ht
  have hs2 : Real.sqrt 2 ≤ 2 := s3_sqrt2_le_two
  have hδ1 : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ 1 := by
    have := mul_le_mul hs2 hθh.le hθ' (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hPψ : PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) =
      vhatL iv 0 t + PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1 - vhatL iv 0 t) := by
    rw [map_sub, hPv]; abel
  have hmv : PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1 - vhatL iv 0 t) ∈ Hinv 3 :=
    PL_mem iv.L _ ((Hinv 3).sub_mem hψH hvH)
  have hKψ : sR iv t * ‖PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)))‖ ≤
      (TqaOf iv : ℝ) / 2 ^ Q := by
    rw [hPψ, map_add, map_add]
    have h1 : sR iv t * ‖PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L
        (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1 - vhatL iv 0 t)))‖ ≤
        (lhiOf iv 0 : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) +
          (dTXsOf iv : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) := by
      calc _ ≤ sR iv t * ((lam 3 (J0S3 iv + t) 1 + tailK k (J0S3 iv + t) iv.L) *
            ‖PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1 - vhatL iv 0 t)‖) :=
          mul_le_mul_of_nonneg_left ((s3_PL_norm_le _ _).trans (hKVn _ hmv)) hs0.le
        _ = (sR iv t * lam 3 (J0S3 iv + t) 1 + sR iv t * tailK k (J0S3 iv + t) iv.L) *
            ‖PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1 - vhatL iv 0 t)‖ := by ring
        _ ≤ ((lhiOf iv 0 : ℝ) / 2 ^ Q + (dTXsOf iv : ℝ) / 2 ^ Q) * (Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :=
          mul_le_mul (add_le_add hlh0 htlk) ((s3_PL_norm_le _ _).trans (by rw [norm_sub_rev]; exact hS6))
            (norm_nonneg _) (add_nonneg hlhi0 hdT0)
        _ = _ := by ring
    have h2 : sR iv t * ‖PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (vhatL iv 0 t))‖ =
        ‖sR iv t • PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (vhatL iv 0 t))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have h3 := mul_le_mul_of_nonneg_left (norm_add_le (PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (vhatL iv 0 t)))
      (PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1 - vhatL iv 0 t))))) hs0.le
    rw [mul_add] at h3
    have htq := s3_tqa_ge iv hq
    have htq2 := s3_sq2u' (lhiOf iv 0) (thetaOf iv 0) hlh0i hθ0
    have h4 := div_le_div_of_nonneg_right (show ((vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv)
      #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv 0) + 2 * cQsOf iv +
        dTXsOf iv : ℤ) : ℝ) ≤ (TqaOf iv : ℝ) by exact_mod_cast htq) hQ0.le
    push_cast at h4
    rw [add_div, add_div, add_div] at h4
    have h5 : (2 : ℝ) * (cQsOf iv : ℝ) / 2 ^ Q = 2 * ((cQsOf iv : ℝ) / 2 ^ Q) := by ring
    rw [h5] at h4
    have h6 : (dTXsOf iv : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) ≤ (dTXsOf iv : ℝ) / 2 ^ Q :=
      mul_le_of_le_one_right hdT0 hδ1
    linarith [hPOv, h1, h2, h3, h4, htq2, h6, hcQ0]
  have hyEψ : |⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, yE⟫_ℝ| ≤ (TqaOf iv : ℝ) / 2 ^ Q * ‖xIt iv s q0 t i‖ := by
    have ei : ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (xIt iv s q0 t i))⟫_ℝ =
        ⟪PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1))), xIt iv s q0 t i⟫_ℝ := by
      calc _ = ⟪PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1), kOpV k (J0S3 iv + t) iv.L (xIt iv s q0 t i)⟫_ℝ :=
            (inner_map_sa _ (PL_isSelfAdjoint iv.L) _ _).symm
        _ = ⟪kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)), xIt iv s q0 t i⟫_ℝ :=
            (s3_kOpV_sa hJ k iv.L _ _).symm
        _ = ⟪kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)),
              PL 3 iv.L (xIt iv s q0 t i)⟫_ℝ := by rw [hPx]
        _ = _ := (inner_map_sa _ (PL_isSelfAdjoint iv.L) _ _).symm
    rw [hyE', real_inner_smul_right, ei, abs_mul, abs_of_pos hs0]
    calc sR iv t * |⟪PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1))),
          xIt iv s q0 t i⟫_ℝ| ≤
        sR iv t * (‖PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)))‖ *
          ‖xIt iv s q0 t i‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hs0.le
      _ = sR iv t * ‖PL 3 iv.L (kOpV k (J0S3 iv + t) iv.L (PL 3 iv.L (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)))‖ *
          ‖xIt iv s q0 t i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKψ (norm_nonneg _)
  -- the cut facts in ⟨ψ, x⟩
  have hTq0 : (0 : ℝ) ≤ (TqaOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) hKψ
  have hbK := s3_chain hlS hYx (add_nonneg hEv0 hcQ0) le_rfl hψx.le
  have hbE := s3_chain hlE hYx (add_nonneg hcQ0 hdT0) (s3_bE_le hcQ0 hYv0) hψx.le
  have hL1 := s3_umul_ge2 (lhiOf iv 0 + epsVsOf iv) (yv0Of iv data0)
  push_cast at hL1
  rw [add_div] at hL1
  have hy1c := s3_chain (le_trans hy1n (mul_le_mul_of_nonneg_right h0u (norm_nonneg _))) hYx hlhi0
    (s3_add_mul_le hEv0 hYv0 hL1) hψx.le
  have hLE := s3_umul_ge2 (lhiOf iv 0 + dTXsOf iv) (yv0Of iv data0)
  push_cast at hLE
  rw [add_div] at hLE
  have hyEc := s3_chain hyEn hYx (add_nonneg hlhi0 hdT0) hLE hψx.le
  have hyEψc := s3_chain hyEψ hYx hTq0 (s3_umul_ge2 (TqaOf iv) (yv0Of iv data0)) hψx.le
  -- the remaining facts for s3_vcoreS
  have hTopN : ∀ z ∈ Hinv 3, ‖Top 3 (J0S3 iv + t) z‖ ≤ lam 3 (J0S3 iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le _ z hz (Top_mem hN hJ z hz) (fun f g hf hg => (stmt_M1H_holds 3 hN _ hJ f g hf hg).1)
  have hXH : MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) ∈ Hinv 3 :=
    (Hinv 3).smul_mem _ (topPow_mem hJ i)
  have hTψ : Top 3 (J0S3 iv + t) (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) =
      lam 3 (J0S3 iv + t) 1 • (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) := by
    rw [map_smul, show phi 3 (J0S3 iv + t) 1 = dPhi (S0op 3 (J0S3 iv + t)) 0 from rfl, Top_dPhi hN hJ 0, smul_comm]; rfl
  have ham' : (amOf iv s data0 : ℝ) / 2 ^ Q = ((s10Of iv s data0).alo : ℝ) / 2 ^ Q - (d1Of iv s data0 : ℝ) / 2 ^ Q := by
    unfold amOf; push_cast; rw [sub_div]
  have ham0 : (0 : ℝ) < (amOf iv s data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast ham) hQ0
  have hqq : 0 < qFn s.2.1[i + 1]! t := by rw [f2]; exact qpoly_pos hqj ht
  have hT1 : Top 3 (J0S3 iv + t) (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) =
      MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)) := by rw [map_smul, pow_apply_succ]
  have hTE : Op (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) =
      MIt iv s q0 t i • Op ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) := map_smul Op _ _
  have hx1 : xIt iv s q0 t (i + 1) = qFn s.2.1[i + 1]! t • y1 := by
    rw [hy1M, smul_smul]; exact embS_phiIt_succ iv s q0 i t
  have hxE : embS3 (stE iv) (vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t) = qFn s.2.1[i + 1]! t • yE := by
    have e : vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t * (if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t =
        qFn s.2.1[i + 1]! t • vecAt (nSt iv) (fun t j => if h : j < nSt iv then
          ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0) t := s3_vecAt_smul _ _ _ _
    rw [e, embS_smul, ← hyEd]
  obtain ⟨a', b', hv', hv1', hv2'⟩ := s3_dvv_ge hal ham
  have hcore := s3_vcoreS hJ Op (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t i)
    (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)))
    ((Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t))) (Op ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))))
    y1 yE (xIt iv s q0 t (i + 1)) (embS3 (stE iv) (vecAt (nSt iv) (fun t j => qFn s.2.1[i + 1]! t *
      (if h : j < nSt iv then ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i t k'.val else 0)) t))
    hTopN hOpN hTψ hψ1 hxH hXH hψx hψX (le_trans hdev hD) hcut hbK hbE hy1c hyEc hyEψc hs0 hlh0 hla1.le
    (s3_d1_ge iv s data0) (s3_dE_ge iv s data0) ham' hal0 ham0 hT1 hTE hMx hx1 hxE hqq (s3_nfzv_ge hal ham) hv1' hv2'
  refine ⟨hcore.1, fun a0 b0 hab0 => ?_⟩
  rw [hab0] at hv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  exact hcore.2

end G2Num.CertSJ3Y.S10
