/- patched from CertS6bH.lean 9c3ab093 with (3 replacements) -/
/- generated from G2Num.SJ4.CertS6bH 766cff40 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS6bH (S6 of the small-J cert chain, N = 4, route (A), part 2): generic facts and the
Davis-Kahan half of the single-mode angles over G2SJ.Spec4i. With x = v̂_l in coordinates and u = eigvecR (X~) l (Mathlib's
eigenvector basis, so no simplicity of the eigenvalue is needed), ‖v̂_l - ⟨φS, v̂_l⟩ φS‖ = ‖x - ⟨u, x⟩ u‖ ≤ ‖X~ x - ρ_l x‖/gap_l
≤ (frRk_l/√denlo_l)/gap_l ≤ thDK_l/2^Q: S1 (the Rayleigh quotient minimizes the residual), S3 (every other eigenvalue of X~ is
gap_l/2^Q from ρ_l), 4 ≤ nSt from llo_3 ≤ eig_3(X~) (S5). The stage-6 record enters through theta_rec and thTr_rec at symbolic
arguments.
-/
import G2Num.SJ3Y.CertS6aH
import G2Num.SJ3Y.CertS5iH
import G2S4a.GenLA5

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### generic facts -/

section Gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sin_symm (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u - ⟪v, u⟫_ℝ • v‖ = ‖v - ⟪u, v⟫_ℝ • u‖ := by
  have h1 : ‖u - ⟪v, u⟫_ℝ • v‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, hu, real_inner_smul_right, real_inner_comm v u]
    rw [mul_one, sq_abs]
    ring
  have h2 : ‖v - ⟪u, v⟫_ℝ • u‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, hu, real_inner_smul_right]
    rw [mul_one, sq_abs]
    rw [real_inner_comm u v]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)

theorem norm_PSQ_eq [CompleteSpace E] (P S : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hS : IsSelfAdjoint S) :
    ‖P ∘L S ∘L ((1 : E →L[ℝ] E) - P)‖ = ‖((1 : E →L[ℝ] E) - P) ∘L S ∘L P‖ := by
  have hQ : IsSelfAdjoint ((1 : E →L[ℝ] E) - P) := by
    rw [IsSelfAdjoint, star_sub, star_one, hPsa.star_eq]
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (P ∘L S ∘L ((1 : E →L[ℝ] E) - P)),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hPsa.adjoint_eq, hS.adjoint_eq,
    hQ.adjoint_eq, ContinuousLinearMap.comp_assoc]

theorem norm_proj_le [CompleteSpace E] (P : E →L[ℝ] E) (hPsa : IsSelfAdjoint P) (hPP : P ∘L P = P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have h1 : ‖P x‖ ^ 2 = ⟪x, P x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sa_inner P hPsa x (P x), proj_idem P hPP x]
  have h2 : ⟪x, P x⟫_ℝ ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm x (P x)
  rcases eq_or_lt_of_le (norm_nonneg (P x)) with h0 | h0
  · rw [← h0]
    exact norm_nonneg x
  · nlinarith

end Gen

section Fin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

/-- ★ Davis-Kahan for a vector of Mathlib's eigenvector basis: every other eigenvalue at least δ from ρ -/
theorem sin_basis_le (l : Fin n) (x : E) (ρ δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ j, j ≠ l → δ ≤ |hT.eigenvalues hn j - ρ|) :
    ‖x - ⟪hT.eigenvectorBasis hn l, x⟫_ℝ • hT.eigenvectorBasis hn l‖ ≤ ‖T x - ρ • x‖ / δ := by
  have hu := norm_eigenvectorBasis hn hT l
  have hnorm : ‖x - ⟪hT.eigenvectorBasis hn l, x⟫_ℝ • hT.eigenvectorBasis hn l‖ ^ 2 =
      ‖x‖ ^ 2 - ⟪hT.eigenvectorBasis hn l, x⟫_ℝ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, real_inner_smul_right,
      real_inner_comm x (hT.eigenvectorBasis hn l)]
    rw [mul_one, sq_abs]
    ring
  have hx2 := norm_sq_eq_sum_eig hn hT x
  have hsplit : ∑ i, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 =
      ⟪hT.eigenvectorBasis hn l, x⟫_ℝ ^ 2 +
        ∑ i ∈ ({l} : Finset (Fin n))ᶜ, ⟪hT.eigenvectorBasis hn i, x⟫_ℝ ^ 2 := by
    rw [← Finset.sum_add_sum_compl {l}, Finset.sum_singleton]
  have hdk := sin_theta_vec_set hn hT x ρ {l} hδ (fun i hi => hgap i (fun h => hi (Finset.mem_singleton.mpr h)))
  have key : ‖x - ⟪hT.eigenvectorBasis hn l, x⟫_ℝ • hT.eigenvectorBasis hn l‖ ^ 2 ≤ (‖T x - ρ • x‖ / δ) ^ 2 := by
    rw [hnorm, hx2, hsplit]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hδ.le) two_ne_zero).mp key

include hn hT in
/-- a symmetric map whose quadratic form is at most ε ‖x‖² in absolute value has norm at most ε -/
theorem norm_apply_le_of_quad (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, |⟪x, T x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) (x : E) :
    ‖T x‖ ≤ ε * ‖x‖ := by
  have hlam : ∀ i, |hT.eigenvalues hn i| ≤ ε := fun i => by
    have h1 := h (hT.eigenvectorBasis hn i)
    rw [hT.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eigenvectorBasis hn hT i] at h1
    simpa using h1
  have e := inner_sub_sub_eq_sum_eig hn hT x 0 0
  simp only [zero_smul, sub_zero] at e
  have hsq : ‖T x‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, e, mul_pow, norm_sq_eq_sum_eig hn hT x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : hT.eigenvalues hn i * hT.eigenvalues hn i ≤ ε ^ 2 := by
      have := abs_le.mp (hlam i)
      nlinarith [abs_nonneg (hT.eigenvalues hn i)]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _)) two_ne_zero).mp hsq

end Fin

/-! ### the matrix family at t -/

theorem xsym (h0b : stmt_S0_applyK) {iv : IvData} (hH : HypSJ iv) (t : ℝ) :
    (Matrix.toEuclideanLin (Xtil iv .S t)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact (h0b iv hH).1 t j i)

theorem eigvecR_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {k : ℕ}
    (hk : k < m) : eigvecR A k = hA.eigenvectorBasis finrank_euclideanSpace_fin ⟨k, hk⟩ := by
  unfold eigvecR
  rw [dif_pos ⟨hA, hk⟩]

theorem eigR_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : (Matrix.toEuclideanLin A).IsSymmetric) {k : ℕ}
    (hk : k < m) : eigR A k = hA.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
  unfold eigR
  rw [dif_pos ⟨hA, hk⟩]

/-- four frames need four cut states: llo_3 ≤ eig_3(X~) and llo_3 > τ_s ≥ 0 (eig_3 = 0 beyond nSt) -/
theorem four_le_nSt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) : 4 ≤ nSt iv := by
  by_contra hn
  have h3 := (P5.S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).2.2.2.2 3 (by norm_num)
  have he : eigR (Xtil iv .S t) 3 = 0 := by
    unfold eigR
    rw [dif_neg (fun h => hn (by have := h.2; omega))]
  rw [he] at h3
  obtain ⟨ht0, -⟩ := IR.s3_schur1 hs1
  have hl := IR.s3_schur2 hs2 3 (by norm_num)
  have hpos : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast ht0.trans_lt hl) (by positivity)
  linarith

/-! ### the stage-6 record (symbolic arguments) -/

theorem thTr_rec (r : R0) (f : R1) (g : R3) (s : R5) {k : ℕ} (hk : k < 4) :
    (anglesS r f g s).thTr[k]! = (SI.pt s.cQs / (SI.pt s.llo[k]! - SI.pt s.taus) +
      SI.pt ((SI.pt s.epsVs + s.cQ2 / (SI.pt s.llo[k]! - SI.pt s.taus)) / SI.pt g.gaps[k]!).hi).hi := by
  unfold anglesS
  dsimp only
  simp only [M.get_range_map _ hk]

theorem theta_rec (r : R0) (f : R1) (g : R3) (s : R5) {k : ℕ} (hk : k < 4) :
    (anglesS r f g s).theta[k]! = (SI.pt f.rkh[k]! / SI.pt g.gaps[k]! / g.sqd[k]!).hi + (anglesS r f g s).thTr[k]! := by
  unfold anglesS
  dsimp only
  simp only [M.get_range_map _ hk]

theorem thTr_get (iv : IvData) {k : ℕ} (hk : k < 4) :
    thTrOf iv k = (SI.pt (s5Of iv).cQs / (SI.pt (s5Of iv).llo[k]! - SI.pt (s5Of iv).taus) +
      SI.pt ((SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).llo[k]! - SI.pt (s5Of iv).taus)) /
        SI.pt (s3Of iv).gaps[k]!).hi).hi :=
  thTr_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) hk

theorem thDK_get (iv : IvData) {k : ℕ} (hk : k < 4) :
    thDKOf iv k = (SI.pt (s1Of iv).rkh[k]! / SI.pt (s3Of iv).gaps[k]! / (s3Of iv).sqd[k]!).hi := by
  have h := theta_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) hk
  have e1 : thetaOf iv k = (anglesS (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)).theta[k]! := rfl
  have e2 : thTrOf iv k = (anglesS (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)).thTr[k]! := rfl
  unfold thDKOf
  rw [e1, e2, h]
  ring

/-- the Davis-Kahan radius of frame k at scale 2^Q -/
theorem dk_gen (fr g d : ℤ) (s : SI) (hs : s.Mem (Real.sqrt ((d : ℝ) / 2 ^ Q))) (hlo : 0 < s.lo) (hg : 0 < g) :
    ((fr : ℝ) / 2 ^ Q) / Real.sqrt ((d : ℝ) / 2 ^ Q) / ((g : ℝ) / 2 ^ Q) ≤
      ((SI.pt fr / SI.pt g / s).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_div (SI.mem_pt fr) (SI.mem_pt g) (Or.inl (show (0 : ℤ) < (SI.pt g).lo from hg))
  have h2 := SI.mem_div h1 hs (Or.inl hlo)
  have h3 := P5.divQ_le_of_mem h2
  calc ((fr : ℝ) / 2 ^ Q) / Real.sqrt ((d : ℝ) / 2 ^ Q) / ((g : ℝ) / 2 ^ Q)
      = ((fr : ℝ) / 2 ^ Q) / ((g : ℝ) / 2 ^ Q) / Real.sqrt ((d : ℝ) / 2 ^ Q) := by ring
    _ ≤ _ := h3

/-! ### the Davis-Kahan half -/

/-- the normalized frame in coordinates is the frame vector over its norm -/
theorem vhat_eq (iv : IvData) (l : ℕ) (t : ℝ) :
    (WithLp.toLp 2 (vhat iv l t) : EuclideanSpace ℝ (Fin (nSt iv))) = ‖P3.vE iv l t‖⁻¹ • P3.vE iv l t := by
  have hn : normR (vFr iv l t) = ‖P3.vE iv l t‖ := by
    unfold normR
    rw [← P3.normsq_vE, Real.sqrt_sq (norm_nonneg _)]
  refine PiLp.ext fun i => ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  show vFr iv l t i / normR (vFr iv l t) = ‖P3.vE iv l t‖⁻¹ * vFr iv l t i
  rw [hn, div_eq_inv_mul]

/-- ★ the Davis-Kahan half: ‖v̂_l - ⟨φS, v̂_l⟩ φS‖ ≤ thDK_l/2^Q with φS = phiS iv l t (route A) -/
theorem dk_pt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) {l : ℕ} (hl : l < 4) :
    ‖vhatL iv l t - ⟪phiS iv l t, vhatL iv l t⟫_ℝ • phiS iv l t‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  have hln : l < nSt iv := lt_of_lt_of_le hl h4n
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hT := xsym h0b hH t
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  -- S3 at t: the gap from ρ_l
  have hρ := P3.rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht
  have hS3 := P3.s3_core h0b h1 h2 hH hfr hpt hgp (P3.sepOk_of_X hX) ht hρ l hl
  obtain ⟨hden, hgap⟩ := IR.s3_gaps hgp
  have hg : (0 : ℝ) < (gapOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hgap l hl) hQp
  have hgapE : ∀ j : Fin (nSt iv), j ≠ ⟨l, hln⟩ →
      (gapOf iv l : ℝ) / 2 ^ Q ≤ |hT.eigenvalues hn j - rhoR iv l t| := fun j hj => by
    have h := hS3.2 j j.isLt (fun h => hj (Fin.ext h))
    rwa [eigR_eq hT j.isLt] at h
  -- coordinates
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin (nSt iv)), x = WithLp.toLp 2 (vhat iv l t) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (nSt iv)), u = hT.eigenvectorBasis hn ⟨l, hln⟩ := ⟨_, rfl⟩
  have hb := orthonormal_eS3_enum sixjR three0R (hH.2.1 iv.L) hst
  have hvx : vhatL iv l t = embS3 (stE iv) x := by
    rw [hx]
    rfl
  have hphi : phiS iv l t = embS3 (stE iv) u := by
    unfold phiS
    rw [eigvecR_eq hT hln, hu]
  have hin : ⟪phiS iv l t, vhatL iv l t⟫_ℝ = ⟪u, x⟫_ℝ := by
    rw [hphi, hvx]
    exact inner_embE_embE hb u x
  have hlin : embS3 (stE iv) (x - ⟪u, x⟫_ℝ • u) = embS3 (stE iv) x - ⟪u, x⟫_ℝ • embS3 (stE iv) u := by
    show embL (fun i => eS3 (stE iv i)) (x - ⟪u, x⟫_ℝ • u) =
      embL (fun i => eS3 (stE iv i)) x - ⟪u, x⟫_ℝ • embL (fun i => eS3 (stE iv i)) u
    rw [map_sub, map_smul]
  have hnorm : ‖vhatL iv l t - ⟪phiS iv l t, vhatL iv l t⟫_ℝ • phiS iv l t‖ = ‖x - ⟪u, x⟫_ℝ • u‖ := by
    rw [hin, hvx, hphi, ← hlin, norm_embS3 sixjR three0R (hH.2.1 iv.L) hst]
  rw [hnorm]
  -- Davis-Kahan in coordinates
  have hDK := sin_basis_le hn hT ⟨l, hln⟩ x (rhoR iv l t) ((gapOf iv l : ℝ) / 2 ^ Q) hg hgapE
  rw [← hu] at hDK
  -- the residual of the normalized frame
  have hS1l := h1 iv hH hfr l hl
  have hnv : (denloOf iv l : ℝ) / 2 ^ Q ≤ ‖P3.vE iv l t‖ ^ 2 := by
    rw [P3.normsq_vE, div_le_iff₀ hQp, P3.denlo_eq iv hl]
    exact TM.lower_le hS1l.1 ht
  have hdR : (0 : ℝ) < (denloOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hden l hl) hQp
  have hvpos : 0 < ‖P3.vE iv l t‖ := by
    have h0 := hdR.trans_le hnv
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at h0; norm_num at h0)
  have hsq : Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) ≤ ‖P3.vE iv l t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (P3.vE iv l t))]
    exact Real.sqrt_le_sqrt hnv
  have hrk0 : (0 : ℝ) ≤ (frRk iv l : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) (hS1l.2.2.1 t ht)
  have hmin := norm_sub_rayleigh_le (Matrix.toEuclideanLin (Xtil iv Kind.S t)) (P3.vE iv l t)
    (midPoly (TM.midTM (frRho iv l)) t)
  rw [P3.res_vE iv l t (midPoly (TM.midTM (frRho iv l)) t), P3.rho_vE] at hmin
  have hresv := hmin.trans (hS1l.2.2.1 t ht)
  have hres : ‖Matrix.toEuclideanLin (Xtil iv .S t) x - rhoR iv l t • x‖ ≤
      ((frRk iv l : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) := by
    have e : Matrix.toEuclideanLin (Xtil iv .S t) x - rhoR iv l t • x =
        ‖P3.vE iv l t‖⁻¹ • (Matrix.toEuclideanLin (Xtil iv .S t) (P3.vE iv l t) - rhoR iv l t • P3.vE iv l t) := by
      rw [hx, vhat_eq, map_smul, smul_sub, smul_comm (rhoR iv l t)]
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
    calc ‖Matrix.toEuclideanLin (Xtil iv .S t) (P3.vE iv l t) - rhoR iv l t • P3.vE iv l t‖ / ‖P3.vE iv l t‖
        ≤ ((frRk iv l : ℝ) / 2 ^ Q) / ‖P3.vE iv l t‖ := div_le_div_of_nonneg_right hresv (norm_nonneg _)
      _ ≤ ((frRk iv l : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_left hrk0 (Real.sqrt_pos.mpr hdR) hsq
  -- the interval side
  have hsqd := P3.sqd_eq iv hl
  have hsm : (sqdOf iv l).Mem (Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q)) := by
    rw [hsqd]
    exact SI.mem_sqrt (SI.mem_pt (denloOf iv l)) hdR.le
  have hslo : 0 < (sqdOf iv l).lo := by
    rw [hsqd]
    exact P3.sqrtSI_lo_pos (SI.pt (denloOf iv l)) (hden l hl)
  have hthd : ((frRk iv l : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) / ((gapOf iv l : ℝ) / 2 ^ Q) ≤
      (thDKOf iv l : ℝ) / 2 ^ Q := by
    rw [thDK_get iv hl]
    exact dk_gen ((s1Of iv).rkh[l]!) ((s3Of iv).gaps[l]!) (denloOf iv l) (sqdOf iv l) hsm hslo (hgap l hl)
  calc ‖x - ⟪u, x⟫_ℝ • u‖ ≤ ‖Matrix.toEuclideanLin (Xtil iv .S t) x - rhoR iv l t • x‖ / ((gapOf iv l : ℝ) / 2 ^ Q) :=
        hDK
    _ ≤ ((frRk iv l : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) / ((gapOf iv l : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_right hres hg.le
    _ ≤ _ := hthd

end G2Num.CertSJ3Y.P6

#print axioms G2Num.CertSJ3Y.P6.dk_pt
