/- N = 3 port of G2S4a.CertS6i generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6i (kernel-only; S6 of the cert chain, part 9): the frame half of the block angle. At a t of a certified
interval, with V = span{φS_1, φS_2, φS_3} (compressed eigenvectors) and W = span{v̂_1, v̂_2, v̂_3} (frames):
every z ∈ V has ‖z - P_W z‖ ≤ thBDK/2^Q ‖z‖. Each frame is within rr_k/deltaB of V (Davis-Kahan in the coordinates of M3
with I = {1, 2, 3}: the other eigenvalues are deltaB/2^Q from ρ_k, lamT-based), the frames have Gram deviation ≤ ef < 1
(frame_compl_bound), and the bound turns around between the two 3-dimensional spans (dist_proj_symm).
-/
import G2S4a.CertS6hN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem embS_sum'N3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (s : Finset (Fin m)) (c : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin m)) :
    embS3 st (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • embS3 st (u i) := by
  show embL (fun i => eS3 (st i)) (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • embL (fun i => eS3 (st i)) (u i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

theorem aux_divN3 (s A B : ℝ) (hs : s ≠ 0) (hB : B ≠ 0) : (s⁻¹ * A) / (B / s) = A / B := by
  field_simp

/-- ★ the frame half of the block angle -/
theorem frames_blockN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) (hang : angleOk iv = true)
    {t : ℝ} (ht : InI iv t) :
    ∀ z ∈ Submodule.span ℝ (Set.range (fun a : Fin 3 =>
        dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a.val + 1))),
      Metric.infDist z (Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL3 iv (a.val + 1) t)) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBDKOf iv : ℝ) / 2 ^ Q * ‖z‖ := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have hM := M3_isSymmetric G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hGc := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  have hanti := dLam_antitone _ hGc
  have hρ := rho_orderN3 h1 hC2 hfr hgp hs1 hord ht
  have hμ3 := (mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := 3) (by norm_num)).1
  have hn4 : 4 ≤ nSt iv := by
    by_contra hc
    have := dLam_PSP_zeroN3 hC hJ 3 (by omega)
    linarith
  have hmeig : ∀ i : Fin (nSt iv), hM.eigenvalues hn i =
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i := fun i =>
    (dLam_PL_S0_eq_M3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ (stE iv) hst hM i i.isLt).symm
  simp only [angleOk, Bool.and_eq_true, decide_eq_true_eq] at hang
  obtain ⟨hdB, hef⟩ := hang
  have hdBR : (0 : ℝ) < (deltaBOf iv : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdB) hQp
  -- the index set {1, 2, 3}
  set I : Finset (Fin (nSt iv)) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} with hI
  have hImem : ∀ i : Fin (nSt iv), i ∈ I ↔ 1 ≤ i.val ∧ i.val < 4 := by
    intro i
    constructor
    · intro h
      simp only [hI, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h <;> rw [h] <;> simp
    · intro h
      simp only [hI, Finset.mem_insert, Finset.mem_singleton]
      have : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases this with h' | h' | h'
      · left; exact Fin.ext h'
      · right; left; exact Fin.ext h'
      · right; right; exact Fin.ext h'
  set V := Submodule.span ℝ (Set.range (fun a : Fin 3 =>
    dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a.val + 1))) with hV
  haveI hVfd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hVop : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have hφSV : ∀ a : ℕ, 1 ≤ a → a < 4 → dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) a ∈ V := by
    intro a ha1 ha4
    refine Submodule.subset_span ⟨⟨a - 1, by omega⟩, ?_⟩
    show dPhi _ (a - 1 + 1) = _
    rw [Nat.sub_add_cancel ha1]
  -- the basis eigenvectors of I lie in V
  have heV : ∀ i ∈ I, embS3 (stE iv) (hM.eigenvectorBasis hn i) ∈ V := by
    intro i hi
    obtain ⟨hi1, hi4⟩ := (hImem i).mp hi
    obtain ⟨hpos, hsim⟩ := mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := i.val) hi4
    obtain ⟨hemb, hy1, hMy⟩ := phiS_coordN3 hC hJ i.val hpos
    have hpm := eigvec_pmN3 hn hM i _ hy1 (by rw [hmeig]; exact hMy)
      (fun j hj => by rw [hmeig, hmeig]; exact hsim j (fun h => hj (Fin.ext h)))
    rw [hpm, embS_smul'N3, hemb]
    exact Submodule.smul_mem _ _ (hφSV i.val hi1 hi4)
  -- the gaps of the block from ρ_k
  have hll3 : (lloOf iv 3 : ℝ) ≤ rhoR3 iv 3 t * 2 ^ Q := by
    rw [lloOf_eqN3]
    exact lower_le_memAtN3 (rho_memAtN3 h1 hC2 hfr hgp hs1 ht (k := 3) (by norm_num)) ht
  have hl0 : (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) ≤
      (sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 0 - rhoR3 iv 1 t) * 2 ^ Q :=
    lower_le_memAtN3 (memAt_subN3 (smu_memAtN3 h1 h2 hC2 hfr hgp hs1 hord hsep ht (k := 0) (by norm_num))
      (rho_memAtN3 h1 hC2 hfr hgp hs1 ht (k := 1) (by norm_num))) ht
  obtain ⟨hdB1, hdB2⟩ := (deltaB_leN3 (iv := iv))
  have h2t := h2 iv hC2 hfr t ht
  rw [eigR_XtilN3 hC ht hs 4] at h2t
  obtain ⟨_, hl5, _⟩ := checks_atN3 hgp hs1
  have hfull : (lam5Of iv : ℝ) / 2 ^ Q ≤ (lam5fullOf iv : ℝ) / 2 ^ Q := by
    have hl := l5_genN3 (lam5Of iv) (tausOf iv) (cQ2Of iv) _ (cQ2_memN3 iv) hl5
    have hy0 : 0 ≤ ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q) := by
      have : ((tausOf iv : ℤ) : ℝ) < (lam5Of iv : ℝ) := by exact_mod_cast hl5
      exact div_nonneg (mul_self_nonneg _) (div_nonneg (by linarith) hQp.le)
    rw [lam5fullOf_eqN3, Int.cast_max]
    exact le_trans (by linarith) (div_le_div_of_nonneg_right (le_max_left _ _) hQp.le)
  have hgapk : ∀ k : ℕ, 1 ≤ k → k < 4 → ∀ i : Fin (nSt iv), i ∉ I →
      (deltaBOf iv : ℝ) / 2 ^ Q ≤ |sFN3 iv t * hM.eigenvalues hn i - rhoR3 iv k t| := by
    intro k hk1 hk4 i hi
    rw [hmeig]
    have hi' : i.val = 0 ∨ 4 ≤ i.val := by
      by_contra hc
      push_neg at hc
      exact hi ((hImem i).mpr ⟨by omega, by omega⟩)
    rcases hi' with h0 | h4
    · -- the top eigenvalue
      have hρk : rhoR3 iv k t ≤ rhoR3 iv 1 t := by
        rcases Nat.lt_or_ge 1 k with h | h
        · exact (hρ 1 k h hk4).le
        · have : k = 1 := by omega
          rw [this]
      have hi0 : (i : ℕ) = 0 := h0
      rw [hi0]
      have : (deltaBOf iv : ℝ) ≤ (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) := by exact_mod_cast hdB1
      rw [div_le_iff₀ hQp]
      refine le_trans (le_trans this hl0) (mul_le_mul_of_nonneg_right ?_ hQp.le)
      exact le_trans (by linarith) (le_abs_self _)
    · -- the eigenvalues from the fifth on
      have hρk : rhoR3 iv 3 t ≤ rhoR3 iv k t := by
        rcases Nat.lt_or_ge k 3 with h | h
        · exact (hρ k 3 h (by norm_num)).le
        · have : k = 3 := by omega
          rw [this]
      have hμi : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i ≤
          sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 4 :=
        mul_le_mul_of_nonneg_left (hanti h4) hs.le
      have : (deltaBOf iv : ℝ) ≤ (lloOf iv 3 : ℝ) - (lam5fullOf iv : ℝ) := by exact_mod_cast hdB2
      rw [div_le_iff₀ hQp, abs_sub_comm]
      have h5' : (lam5fullOf iv : ℝ) / 2 ^ Q * 2 ^ Q = (lam5fullOf iv : ℝ) := div_mul_cancel₀ _ hQp.ne'
      have hle : (deltaBOf iv : ℝ) ≤ (rhoR3 iv k t - sFN3 iv t *
          dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i) * 2 ^ Q := by
        have e1 := mul_le_mul_of_nonneg_right (le_trans h2t hfull) hQp.le
        rw [h5'] at e1
        have a1 := mul_le_mul_of_nonneg_right hρk hQp.le
        have a2 := mul_le_mul_of_nonneg_right hμi hQp.le
        rw [sub_mul]
        linarith
      exact le_trans hle (mul_le_mul_of_nonneg_right (le_abs_self _) hQp.le)
  -- each frame is within rr_k/deltaB of V
  have hframe : ∀ k : ℕ, 1 ≤ k → k < 4 →
      ‖vhatL3 iv k t - V.starProjection (vhatL3 iv k t)‖ ≤ ((rrOf iv k : ℝ) / 2 ^ Q) / ((deltaBOf iv : ℝ) / 2 ^ Q) := by
    intro k hk1 hk4
    have hw : embS3 (stE iv) (WithLp.toLp 2 (vhat iv k t) - projIN3 (hM.eigenvectorBasis hn) I (WithLp.toLp 2 (vhat iv k t))) ∈ V := by
      rw [sub_projI_eqN3, embS_sum'N3]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (heV i hi)
    have h1' := norm_sub_proj_le V (vhatL3 iv k t) _ hw
    have hdiff : vhatL3 iv k t - embS3 (stE iv) (WithLp.toLp 2 (vhat iv k t) -
        projIN3 (hM.eigenvectorBasis hn) I (WithLp.toLp 2 (vhat iv k t))) =
        embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I (WithLp.toLp 2 (vhat iv k t))) := by
      rw [embS_sub'N3, show vhatL3 iv k t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv k t)) from rfl, sub_sub_cancel]
    rw [hdiff, norm_embSN3 hst] at h1'
    refine le_trans h1' ?_
    -- Davis-Kahan against the indices outside I
    have hδ' : (0 : ℝ) < ((deltaBOf iv : ℝ) / 2 ^ Q) / sFN3 iv t := div_pos hdBR hs
    have hgap' : ∀ i, i ∉ I → ((deltaBOf iv : ℝ) / 2 ^ Q) / sFN3 iv t ≤ |hM.eigenvalues hn i - rhoR3 iv k t / sFN3 iv t| := by
      intro i hi
      have h := hgapk k hk1 hk4 i hi
      rw [div_le_iff₀ hs]
      have e : |hM.eigenvalues hn i - rhoR3 iv k t / sFN3 iv t| * sFN3 iv t = |sFN3 iv t * hM.eigenvalues hn i - rhoR3 iv k t| := by
        rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
        congr 1
        rw [sub_mul, div_mul_cancel₀ _ hs.ne', mul_comm]
      rw [e]
      exact h
    have hdk := sin_theta_vec_set hn hM (WithLp.toLp 2 (vhat iv k t)) (rhoR3 iv k t / sFN3 iv t) I hδ' hgap'
    rw [← norm_sq_projIN3] at hdk
    have hres := resid_hatN3 h1 hC2 hfr hgp hs1 ht hk4
    have hX : Xtil3 iv .S t = sFN3 iv t • M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv) := by
      ext i j
      rw [Xs_entryN3, Matrix.smul_apply, smul_eq_mul]
      rfl
    have hT : Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv))
        (WithLp.toLp 2 (vhat iv k t)) - (rhoR3 iv k t / sFN3 iv t) • WithLp.toLp 2 (vhat iv k t) =
        (sFN3 iv t)⁻¹ • (Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (WithLp.toLp 2 (vhat iv k t)) -
          rhoR3 iv k t • WithLp.toLp 2 (vhat iv k t)) := by
      rw [hX, map_smul, LinearMap.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, smul_smul,
        div_eq_inv_mul]
    have hTn : ‖Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv))
        (WithLp.toLp 2 (vhat iv k t)) - (rhoR3 iv k t / sFN3 iv t) • WithLp.toLp 2 (vhat iv k t)‖ ≤
        (sFN3 iv t)⁻¹ * ((rrOf iv k : ℝ) / 2 ^ Q) := by
      rw [hT, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr hs.le)
    have hq : ‖projIN3 (hM.eigenvectorBasis hn) I (WithLp.toLp 2 (vhat iv k t))‖ ≤
        ((sFN3 iv t)⁻¹ * ((rrOf iv k : ℝ) / 2 ^ Q)) / (((deltaBOf iv : ℝ) / 2 ^ Q) / sFN3 iv t) :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (mul_nonneg (inv_nonneg.mpr hs.le)
        (le_trans (norm_nonneg _) hres)) hδ'.le) two_ne_zero).mp
        (le_trans hdk (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hδ'.le) (div_le_div_of_nonneg_right hTn hδ'.le) 2))
    refine le_trans hq (le_of_eq (aux_divN3 _ _ _ hs.ne' hdBR.ne'))
  -- the frames: Gram deviation, the sum of squares, frame_compl_bound
  set w : Fin 3 → Lp ℝ 2 (mu3 3) := fun a => vhatL3 iv (a.val + 1) t with hw_def
  have hεR : (efOf iv : ℝ) / 2 ^ Q < 1 := by
    have h0 : 0 ≤ efOf iv := by
      have e : efOf iv = (SI.sqrt (SI.pt (ef2Of iv))).hi := congrFun efOf_defN3 iv
      rw [e]
      exact Int.natCast_nonneg _
    have : (efOf iv : ℝ) < ((SQ : ℤ) : ℝ) := by exact_mod_cast (by omega : efOf iv < SQ)
    rw [SQ_cast] at this
    rwa [div_lt_one hQp]
  have hgw := gram3N3 h1 hC2 hfr ht
  have hη : Real.sqrt (∑ a, ‖w a - V.starProjection (w a)‖ ^ 2) ≤
      ((resBOf iv : ℝ) / 2 ^ Q) / ((deltaBOf iv : ℝ) / 2 ^ Q) := by
    have hsum : ∑ a, ‖w a - V.starProjection (w a)‖ ^ 2 ≤
        (((rrOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 3 : ℝ) / 2 ^ Q) ^ 2) /
          ((deltaBOf iv : ℝ) / 2 ^ Q) ^ 2 := by
      rw [Fin.sum_univ_three, add_div, add_div]
      have f1 := pow_le_pow_left₀ (norm_nonneg _) (hframe 1 le_rfl (by norm_num)) 2
      have f2 := pow_le_pow_left₀ (norm_nonneg _) (hframe 2 (by norm_num) (by norm_num)) 2
      have f3 := pow_le_pow_left₀ (norm_nonneg _) (hframe 3 (by norm_num) (by norm_num)) 2
      rw [div_pow] at f1 f2 f3
      exact add_le_add (add_le_add f1 f2) f3
    have hrb := resB_geN3 iv
    refine le_trans (Real.sqrt_le_sqrt hsum) ?_
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hdBR.le]
    exact div_le_div_of_nonneg_right hrb hdBR.le
  have hcomp := frame_compl_bound V w hgw hεR hη
  -- the two spans have dimension 3
  set W := Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL3 iv (a.val + 1) t)) with hW
  have honS : Orthonormal ℝ (fun a : Fin 3 => dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a.val + 1)) := by
    refine orthonormal_iff_ite.mpr fun a b => ?_
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, real_inner_self_eq_norm_sq,
        dPhi_unit_of_pos _ hGc _ (mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := a.val + 1) (by omega)).1]
      norm_num
    · rw [if_neg hab]
      exact inner_dPhi_ne _ hGc (fun h => hab (Fin.ext (by omega)))
  have hliW : LinearIndependent ℝ (fun a : Fin 3 => vhatL3 iv (a.val + 1) t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hlow := frame_gram_lower w _ hgw c
    rw [show (∑ a, c a • w a) = 0 from hc, norm_zero] at hlow
    have hsum0 : ∑ a, c a ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ a, c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hpos : 0 < 1 - (efOf iv : ℝ) / 2 ^ Q := by linarith
      have h3 : (1 - (efOf iv : ℝ) / 2 ^ Q) * ∑ a, c a ^ 2 ≤ (1 - (efOf iv : ℝ) / 2 ^ Q) * 0 := by
        rw [mul_zero]
        simpa using hlow
      exact le_antisymm (le_of_mul_le_mul_left h3 hpos) h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (c a))).mp hsum0 a (Finset.mem_univ a)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  haveI hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hdim : Module.finrank ℝ V = Module.finrank ℝ W := by
    rw [hV, hW, finrank_span_eq_card honS.linearIndependent, finrank_span_eq_card hliW]
  have hθ0 : 0 ≤ ((resBOf iv : ℝ) / 2 ^ Q) / ((deltaBOf iv : ℝ) / 2 ^ Q) / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (div_nonneg (by exact_mod_cast resB_nonnegN3 iv) hQp.le) hdBR.le) (Real.sqrt_nonneg _)
  have hsym := dist_proj_symm V W hdim hθ0 (fun x hx => hcomp x hx)
  -- the side of thBDK
  have hs1m : (s1efOf iv).Mem (Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q)) := by
    have e : s1efOf iv = SI.sqrt (SI.one - SI.pt (efOf iv)) := congrFun s1efOf_defN3 iv
    rw [e]
    exact SI.mem_sqrt (SI.mem_sub mem_one' (SI.mem_pt _)) (by linarith)
  have hs1lo : 0 < (s1efOf iv).lo := by
    have e : s1efOf iv = SI.sqrt (SI.one - SI.pt (efOf iv)) := congrFun s1efOf_defN3 iv
    have h0 : 0 ≤ efOf iv := by
      have e2 : efOf iv = (SI.sqrt (SI.pt (ef2Of iv))).hi := congrFun efOf_defN3 iv
      rw [e2]
      exact Int.natCast_nonneg _
    rw [e]
    refine sqrtSI_lo_posN3 _ ?_
    show (0 : ℤ) < 1 * SQ - efOf iv
    omega
  have hbd := thbdk_genN3 (resBOf iv) (deltaBOf iv) (s1efOf iv) _ hs1m hs1lo hdB
  have e : thBDKOf iv = (SI.pt (resBOf iv) / s1efOf iv / SI.pt (deltaBOf iv)).hi := congrFun thBDKOf_defN3 iv
  intro z hz
  rw [infDist_eq_norm_sub_proj W z]
  refine le_trans (hsym z hz) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [e]
  exact hbd

end G2S4a.Cert

#check @G2S4a.Cert.frames_blockN3
