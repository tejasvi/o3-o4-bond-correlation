/- N = 3 port of G2S4a.CertS6b generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6b (kernel-only; S6 of the cert chain for core 5c, model 4, part 2): the Davis-Kahan half of the single-mode
angles. At a t of a certified interval and l < 4, with φS = dPhi (P_L S0 P_L) l:
‖v̂_l - ⟨φS, v̂_l⟩ φS‖ ≤ thDK_l/2^Q. In coordinates: the residual of v̂_l is at most frRk_l/(2^Q ‖v_l‖) (S1, the Rayleigh
quotient minimizes the residual), every other eigenvalue of X~ is at least gap_l/2^Q from ρ_l (S3), the eigenvalue s μ_l
is simple (mu_simple_posN3) and φS is embS3 of its unit eigenvector (phiS_coordN3).
-/
import G2S4a.CertS6aN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

theorem thDKOf_defN3 : thDKOf = fun iv k => (SI.pt (frRk iv k) / SI.pt (gapOf iv k) / sqdOf iv k).hi := rfl

theorem thDKOf_eqN3 (iv : IvData) (k : ℕ) : thDKOf iv k = (SI.pt (frRk iv k) / SI.pt (gapOf iv k) / sqdOf iv k).hi :=
  congrFun (congrFun thDKOf_defN3 iv) k

/-- the Davis-Kahan radius frRk/(gap √denlo) held by the interval quotient -/
theorem thdk_genN3 (fr g d : ℤ) (s : SI) (hs : s.Mem (Real.sqrt ((d : ℝ) / 2 ^ Q))) (hlo : 0 < s.lo) (hg : 0 < g) :
    ((fr : ℝ) / 2 ^ Q) / Real.sqrt ((d : ℝ) / 2 ^ Q) / ((g : ℝ) / 2 ^ Q) ≤
      ((SI.pt fr / SI.pt g / s).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_div (SI.mem_pt fr) (SI.mem_pt g) (Or.inl (by rw [pt_loN3]; exact hg))
  have h2 := SI.mem_div h1 hs (Or.inl hlo)
  have h3 := divQ_le_of_memN3 h2
  rw [div_right_comm]
  exact h3

theorem embS_sub'N3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (x z : EuclideanSpace ℝ (Fin m)) :
    embS3 st (x - z) = embS3 st x - embS3 st z := by
  unfold embS3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, sub_smul]

/-- the normalized frame vector in coordinates -/
theorem xhat_eqN3 (iv : IvData) (l : ℕ) (t : ℝ) :
    (WithLp.toLp 2 (vhat iv l t) : EuclideanSpace ℝ (Fin (nSt iv))) = ‖vEN3 iv l t‖⁻¹ • vEN3 iv l t := by
  have hn : normR (vFr iv l t) = ‖vEN3 iv l t‖ := by
    unfold normR
    rw [← normsq_vEN3, Real.sqrt_sq (norm_nonneg _)]
  ext i
  show vhat iv l t i = ‖vEN3 iv l t‖⁻¹ * vFr iv l t i
  unfold vhat
  rw [hn, div_eq_inv_mul]

/-- ★ the Davis-Kahan half thDK of the single-mode angle -/
theorem thDK_ptN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) {t : ℝ} (ht : InI iv t)
    {l : ℕ} (hl : l < 4) :
    ‖vhatL3 iv l t - ⟪dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l, vhatL3 iv l t⟫_ℝ •
        dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l‖ ≤ (thDKOf iv l : ℝ) / 2 ^ Q := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  have hρ := rho_orderN3 h1 hC2 hfr hgp hs1 hord ht
  have hS3 := s3_coreN3 h1 h2 hC2 hfr hgp hsep ht hρ l hl
  obtain ⟨hpos, hsim⟩ := mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hl
  obtain ⟨hemb, hy1, hMy⟩ := phiS_coordN3 hC hJ l hpos
  have hln : l < nSt iv := by
    by_contra hc
    have := dLam_PSP_zeroN3 hC hJ l (not_lt.mp hc)
    linarith
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hX : Xtil3 iv .S t = sFN3 iv t • M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv) := by
    ext i j
    rw [Xs_entryN3, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hH : (Xtil3 iv Kind.S t).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact Xs_symmN3 hC t hJ j i
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have heig : ∀ j (hj : j < nSt iv), eigR (Xtil3 iv .S t) j = hT.eigenvalues hn ⟨j, hj⟩ := fun j hj => by
    unfold eigR
    rw [dif_pos ⟨hT, hj⟩]
  have hlink := eigR_XtilN3 hC ht hs
  have hTy : Matrix.toEuclideanLin (Xtil3 iv .S t)
      (coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l)) =
      hT.eigenvalues hn ⟨l, hln⟩ •
        coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l) := by
    rw [← heig l hln, hlink l, hX, map_smul, LinearMap.smul_apply, hMy, smul_smul]
  have hsim' : ∀ j : Fin (nSt iv), j ≠ ⟨l, hln⟩ → hT.eigenvalues hn j ≠ hT.eigenvalues hn ⟨l, hln⟩ := by
    intro j hj
    rw [← heig j j.isLt, ← heig l hln, hlink j, hlink l]
    intro he
    have hjl : (j : ℕ) ≠ l := fun h => hj (Fin.ext h)
    exact hsim j hjl (mul_left_cancel₀ hs.ne' he)
  obtain ⟨hgg, hdd, _⟩ := (checks_atN3 hgp hs1).1 l hl
  have hδ : (0 : ℝ) < (gapOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hgg) hQp
  have hgap : ∀ j : Fin (nSt iv), j ≠ ⟨l, hln⟩ → (gapOf iv l : ℝ) / 2 ^ Q ≤ |hT.eigenvalues hn j - rhoR3 iv l t| := by
    intro j hj
    have hjl : (j : ℕ) ≠ l := fun h => hj (Fin.ext h)
    have := hS3.2 j j.isLt hjl
    rwa [heig j j.isLt] at this
  have hdk := sin_eigvec_leN3 hn hT ⟨l, hln⟩ _ hy1 hTy hsim' (WithLp.toLp 2 (vhat iv l t)) (rhoR3 iv l t) _ hδ hgap
  -- back to L²
  have hvL : vhatL3 iv l t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv l t)) := rfl
  have hinner : ⟪dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l, vhatL3 iv l t⟫_ℝ =
      ⟪coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l),
        WithLp.toLp 2 (vhat iv l t)⟫_ℝ := by
    rw [hvL]
    conv_lhs => rw [← hemb]
    exact inner_embE_embE (orthonormal_eS_enumN3 hst) _ _
  have hdiff : vhatL3 iv l t - ⟪dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l, vhatL3 iv l t⟫_ℝ •
        dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l =
      embS3 (stE iv) (WithLp.toLp 2 (vhat iv l t) -
        ⟪coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l),
          WithLp.toLp 2 (vhat iv l t)⟫_ℝ •
          coordS3 (stE iv) (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) l)) := by
    rw [embS_sub'N3, embS_smul'N3, hemb, ← hvL, hinner]
  rw [hdiff, norm_embSN3 hst]
  -- the residual of the normalized frame
  have hnorm : (denloOf iv l : ℝ) / 2 ^ Q ≤ ‖vEN3 iv l t‖ ^ 2 := by
    rw [normsq_vEN3, div_le_iff₀ hQp]
    exact TM.lower_le (h1 iv hC2 hfr l hl).1 ht
  have hdposR : (0 : ℝ) < (denloOf iv l : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdd) hQp
  have hsq : Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) ≤ ‖vEN3 iv l t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (vEN3 iv l t))]
    exact Real.sqrt_le_sqrt hnorm
  have hvpos : 0 < ‖vEN3 iv l t‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr hdposR) hsq
  have hrk0 : (0 : ℝ) ≤ (frRk iv l : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) ((h1 iv hC2 hfr l hl).2.2 t ht)
  have hmin := norm_sub_rayleigh_le (Matrix.toEuclideanLin (Xtil3 iv Kind.S t)) (vEN3 iv l t)
    (midPoly (TM.midTM (frRho iv l)) t)
  rw [res_vEN3 iv l t (midPoly (TM.midTM (frRho iv l)) t), rho_vEN3] at hmin
  have hres : ‖Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv l t) - rhoR3 iv l t • vEN3 iv l t‖ ≤
      (frRk iv l : ℝ) / 2 ^ Q := hmin.trans ((h1 iv hC2 hfr l hl).2.2 t ht)
  have hresx : ‖Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (WithLp.toLp 2 (vhat iv l t)) -
      rhoR3 iv l t • WithLp.toLp 2 (vhat iv l t)‖ ≤ ((frRk iv l : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) := by
    rw [xhat_eqN3, map_smul, smul_comm, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
    calc _ ≤ ((frRk iv l : ℝ) / 2 ^ Q) / ‖vEN3 iv l t‖ := div_le_div_of_nonneg_right hres (norm_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left hrk0 (Real.sqrt_pos.mpr hdposR) hsq
  have hsqd : (sqdOf iv l).Mem (Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q)) :=
    SI.mem_sqrt (SI.mem_pt (denloOf iv l)) hdposR.le
  have hlo : 0 < (sqdOf iv l).lo := sqrtSI_lo_posN3 (SI.pt (denloOf iv l)) (by rw [pt_loN3]; exact hdd)
  rw [thDKOf_eqN3]
  calc _ ≤ _ := hdk
    _ ≤ ((frRk iv l : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv l : ℝ) / 2 ^ Q) / ((gapOf iv l : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_right hresx hδ.le
    _ ≤ _ := thdk_genN3 (frRk iv l) (gapOf iv l) (denloOf iv l) (sqdOf iv l) hsqd hlo hgg

end G2S4a.Cert

#check @G2S4a.Cert.thDK_ptN3
