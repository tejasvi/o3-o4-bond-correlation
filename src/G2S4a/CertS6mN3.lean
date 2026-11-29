/- N = 3 port of G2S4a.CertS6m generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6m (kernel-only; S6 of the cert chain, part 13): the truncation half of the block angle. At a t of a certified
interval, with U = span{φ_2, φ_3, φ_4} (true eigenvectors) and V = span{φS_1, φS_2, φS_3}: every y ∈ U has
infDist y V ≤ thBtr/2^Q ‖y‖. For y = Φ c: y - w = Q y + embS3(projIN3 coordS3(P y)) with w ∈ V, so the distance is at most
(‖Q Φ‖ + ‖Z'‖)‖c‖; ‖Q Φ‖ ≤ ‖(Q S P)Φ‖/(λ_4 - τ) (blockQ_genN3; crude ‖(Q S P)Φ‖ ≤ c, refined by the leaks of V and Z'),
‖Z'‖ ≤ c ‖Q Φ‖/δ' (blockPN3, δ' = deltaB/(2^Q s), lamT-based), and thtr_arithN3 gives the certificate's thBtr.
-/
import G2S4a.CertS6lN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem embS_add'N3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (x z : EuclideanSpace ℝ (Fin m)) :
    embS3 st (x + z) = embS3 st x + embS3 st z := embE_add _ x z

theorem projI_complN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (I : Finset (Fin n)) (x : E) : projIN3 b Iᶜ x = x - projIN3 b I x := by
  rw [sub_projI_eqN3, projI_applyN3, compl_compl]

theorem aux_eN3 (s X1 X2 D : ℝ) (hs : s ≠ 0) : X1 * X2 / (D / s) = s * X1 * X2 / D := by
  rw [div_div_eq_mul_div]
  ring

theorem schurBOf_defN3 : schurBOf = fun iv =>
    (cQ2Of iv / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) / SI.pt (deltaBOf iv)).hi := rfl
theorem thBtrOf_defN3 : thBtrOf = fun iv =>
    ((SI.pt (bBOf iv) + SI.pt (cQsOf iv) * (SI.pt (thBDKOf iv) + SI.pt (schurBOf iv))) /
      (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) + SI.pt (schurBOf iv)).hi := rfl

/-- the basis eigenvectors 1, 2, 3 of M4 embed into V -/
theorem basisI_mem_VN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true) (htr : truncOk iv = true)
    (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hsep : sepOkOf iv = true) {t : ℝ} (ht : InI iv t)
    (hM : (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv))).IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv) (i : Fin (nSt iv)) (hi1 : 1 ≤ i.val)
    (hi4 : i.val < 4) :
    embS3 (stE iv) (hM.eigenvectorBasis hn i) ∈ Submodule.span ℝ (Set.range (fun a : Fin 3 =>
      dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a.val + 1))) := by
  have hC := hC2.1
  have hJ := pos_of_InIN3 hC ht
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hmeig : ∀ j : Fin (nSt iv), hM.eigenvalues hn j =
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j := fun j =>
    (dLam_PL_S0_eq_M3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ (stE iv) hst hM j j.isLt).symm
  obtain ⟨hpos, hsim⟩ := mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := i.val) hi4
  obtain ⟨hemb, hy1, hMy⟩ := phiS_coordN3 hC hJ i.val hpos
  have hpm := eigvec_pmN3 hn hM i _ hy1 (by rw [hmeig]; exact hMy)
    (fun j hj => by rw [hmeig, hmeig]; exact hsim j (fun h => hj (Fin.ext h)))
  rw [hpm, embS_smul'N3, hemb]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, ?_⟩)
  show dPhi _ (i.val - 1 + 1) = _
  rw [Nat.sub_add_cancel hi1]

/-- ★ the truncation half of the block angle -/
theorem true_blockN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) (htau : G2Num.L5.stmt_tauInf3) (hcq : G2Num.L5.stmt_cQ3)
    (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true) (hord : orderOkOf iv = true)
    (hsep : sepOkOf iv = true) (hang : angleOk iv = true) (hgrid : iv.grid.signed = false)
    (hbeta : ∀ k, 1 ≤ k → k < 4 → beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv k)).absMax < SI.BIG) {t : ℝ}
    (ht : InI iv t) :
    ∀ y ∈ Submodule.span ℝ (Set.range (phiBN3 iv t)),
      Metric.infDist y (Submodule.span ℝ (Set.range (fun a : Fin 3 =>
        dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (a.val + 1))) : Set (Lp ℝ 2 (mu3 3))) ≤
        (thBtrOf iv : ℝ) / 2 ^ Q * ‖y‖ := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := pos_of_InIN3 hC ht
  have hs := s6_baseN3 h1 hC2 hfr hgp hs1 hord ht
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have hM := M3_isSymmetric G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hGc := good_compress (PL 3 iv.L) hPsa (S0op 3 (G2Num.Link5c.J0F iv + t)) hG
  have hanti := dLam_antitone _ hGc
  obtain ⟨hmemT, h5, hCQ, hTau, _⟩ := S5_ptN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht
  obtain ⟨_, _, _, htl3, hlo3, hl3pos⟩ := s6_unitsN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hs2 hord hsep ht (l := 3) (by norm_num)
  obtain ⟨honB, hφB, hHB, hrangeB⟩ := phiB_factsN3 hC ht hl3pos
  have hμ3 := (mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := 3) (by norm_num)).1
  have hn4 : 4 ≤ nSt iv := by
    by_contra hc
    have := dLam_PSP_zeroN3 hC hJ 3 (by omega)
    linarith
  have hmeig : ∀ j : Fin (nSt iv), hM.eigenvalues hn j =
      dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) j := fun j =>
    (dLam_PL_S0_eq_M3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ (stE iv) hst hM j j.isLt).symm
  have hang' := hang
  simp only [angleOk, Bool.and_eq_true, decide_eq_true_eq] at hang'
  obtain ⟨hdB, hef⟩ := hang'
  have hDR : (0 : ℝ) < (deltaBOf iv : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdB) hQp
  obtain ⟨hdB1, hdB2⟩ := (deltaB_leN3 (iv := iv))
  obtain ⟨_, hl5, htau0⟩ := checks_atN3 hgp hs1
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
  set W := Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL3 iv (a.val + 1) t)) with hW
  haveI hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  -- the scaled constants
  set c := ((cQsOf iv : ℝ) / 2 ^ Q) / sFN3 iv t with hc_def
  set τ := ((tausOf iv : ℝ) / 2 ^ Q) / sFN3 iv t with hτ_def
  set δ' := ((deltaBOf iv : ℝ) / 2 ^ Q) / sFN3 iv t with hδ_def
  have hc : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ ≤ c := by
    rw [hc_def, le_div_iff₀ hs, mul_comm]
    exact hCQ
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) hc
  have hτ : ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ τ := by
    rw [hτ_def, le_div_iff₀ hs, mul_comm]
    exact hTau
  have hlt : τ < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 := by
    rw [hτ_def, div_lt_iff₀ hs, mul_comm]
    exact htl3
  have hδ' : 0 < δ' := div_pos hDR hs
  have hPSQ : ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ ≤ c := by
    rw [show ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ =
      ‖QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L‖ from norm_PSQ_eqN3 _ _ hPsa hG.2.1]
    exact hc
  -- the outside eigenvalues are δ' away from [λ_4, λ_2]
  have hout : ∀ i, i ∉ I → dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1 + δ' ≤ hM.eigenvalues hn i ∨
      hM.eigenvalues hn i ≤ dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - δ' := by
    intro i hi
    rw [hmeig]
    have hi' : i.val = 0 ∨ 4 ≤ i.val := by
      by_contra hcn
      push_neg at hcn
      exact hi ((hImem i).mpr ⟨by omega, by omega⟩)
    rcases hi' with h0 | h4
    · left
      have hl0 : (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) ≤
          (sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 0 -
            sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1) * 2 ^ Q :=
        lower_le_memAtN3 (memAt_subN3 (smu_memAtN3 h1 h2 hC2 hfr hgp hs1 hord hsep ht (k := 0) (by norm_num))
          (hmemT 1 (by norm_num))) ht
      have hd1 : (deltaBOf iv : ℝ) ≤ (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) := by exact_mod_cast hdB1
      have hi0 : (i : ℕ) = 0 := h0
      rw [hi0]
      have hkey : (deltaBOf iv : ℝ) / 2 ^ Q ≤ sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 0 -
          sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1 := by
        rw [div_le_iff₀ hQp]
        linarith
      have hδle : δ' ≤ dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 0 -
          dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1 := by
        rw [hδ_def, div_le_iff₀ hs]
        have e : (dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 0 -
            dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1) * sFN3 iv t =
            sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 0 -
              sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1 := by ring
        rw [e]
        exact hkey
      linarith
    · right
      have hμi : dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i ≤
          dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 4 :=
        le_trans (hanti h4) (dLam_PL_le (by norm_num) hJ iv.L 4)
      have hd2 : (deltaBOf iv : ℝ) ≤ (lloOf iv 3 : ℝ) - (lam5fullOf iv : ℝ) := by exact_mod_cast hdB2
      have hl3' : (lloOf iv 3 : ℝ) / 2 ^ Q ≤ sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 := hlo3
      have hsμ : sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i ≤
          (lam5fullOf iv : ℝ) / 2 ^ Q := le_trans (mul_le_mul_of_nonneg_left hμi hs.le) h5
      have hkey : (deltaBOf iv : ℝ) / 2 ^ Q ≤ sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 -
          sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i := by
        have : (deltaBOf iv : ℝ) / 2 ^ Q ≤ (lloOf iv 3 : ℝ) / 2 ^ Q - (lam5fullOf iv : ℝ) / 2 ^ Q := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right hd2 hQp.le
        linarith
      have hδle : δ' ≤ dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 -
          dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i := by
        rw [hδ_def, div_le_iff₀ hs]
        have e : (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 -
            dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i) * sFN3 iv t =
            sFN3 iv t * dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 -
              sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) i := by ring
        rw [e]
        exact hkey
      linarith
  -- the block map
  have hΦ1 : ‖blockLN3 (phiBN3 iv t)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [blockL_applyN3, norm_embE honB, one_mul]
  -- crude bound on Q Φ
  have hQ0 := blockQ_genN3 (PL 3 iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) hPP (phiBN3 iv t) (lamBN3 iv t) hφB _ _ τ
    (le_trans (hrangeB 0).1 (hrangeB 0).2) hrangeB hτ hlt
  have hD3 : 0 < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ := sub_pos.mpr hlt
  have hQcrude : ‖QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ ≤ c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ) := by
    refine le_trans hQ0 (div_le_div_of_nonneg_right ?_ hD3.le)
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    calc _ ≤ c * 1 := mul_le_mul hc hΦ1 (norm_nonneg _) hc0
      _ = c := mul_one c
  -- the P-part
  have hP0 := blockPN3 hC ht hl3pos hM hn I δ' hδ' hout
  have hZ' : ‖projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ ≤
      c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ' := by
    refine le_trans hP0 (div_le_div_of_nonneg_right ?_ hδ'.le)
    exact mul_le_mul hPSQ hQcrude (norm_nonneg _) hc0
  -- the leak on V (through the frames)
  have hfb := frames_blockN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep hang ht
  have hVW : ∀ z ∈ V, ‖z - W.starProjection z‖ ≤ (thBDKOf iv : ℝ) / 2 ^ Q * ‖z‖ := by
    intro z hz
    rw [← infDist_eq_norm_sub_proj W z]
    exact hfb z hz
  have hεR : (efOf iv : ℝ) / 2 ^ Q < 1 := by
    have : (efOf iv : ℝ) < ((SQ : ℤ) : ℝ) := by
      have h0 : 0 ≤ efOf iv := by
        have e2 : efOf iv = (SI.sqrt (SI.pt (ef2Of iv))).hi := congrFun efOf_defN3 iv
        rw [e2]
        exact Int.natCast_nonneg _
      exact_mod_cast (by omega : efOf iv < SQ)
    rw [SQ_cast] at this
    rwa [div_lt_one hQp]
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
  have hlW := leakWN3 h1 hbV hC2 hfr htr hgrid hbeta hs1m hs1lo hεR ht
  have hPV : ∀ z ∈ V, PL 3 iv.L z = z := by
    intro z hz
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    obtain ⟨hemb, _, _⟩ := phiS_coordN3 hC hJ (a.val + 1)
      (mu_simple_posN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht (l := a.val + 1) (by omega)).1
    rw [← hemb, PL_embSN3 hst]
  have hPW : ∀ x ∈ W, PL 3 iv.L x = x := by
    intro x hx
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, show vhatL3 iv (a.val + 1) t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv (a.val + 1) t)) from rfl,
      PL_embSN3 hst]
  have hbB0 : (0 : ℝ) ≤ (bBOf iv : ℝ) / 2 ^ Q := by
    have h := hlW (vhatL3 iv 1 t) (Submodule.subset_span ⟨0, rfl⟩)
    have hv1 := (s6_unitsN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hs2 hord hsep ht (l := 1) (by norm_num)).1
    rw [hv1, mul_one] at h
    exact le_trans (mul_nonneg hs.le (norm_nonneg _)) h
  have hθ0 : (0 : ℝ) ≤ (thBDKOf iv : ℝ) / 2 ^ Q := by
    have hv1 := (s6_unitsN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hs2 hord hsep ht (l := 1) (by norm_num)).2.1
    have h := hVW (dPhi (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) 1) (Submodule.subset_span ⟨0, rfl⟩)
    rw [hv1, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have hlV := leakV_genN3 V W (PL 3 iv.L) (S0op 3 (G2Num.Link5c.J0F iv + t)) (QL 3 iv.L) (sFN3 iv t)
    ((bBOf iv : ℝ) / 2 ^ Q) ((cQsOf iv : ℝ) / 2 ^ Q) ((thBDKOf iv : ℝ) / 2 ^ Q) hs.le hθ0 hVW hlW hCQ hPV hPW hbB0
  -- the refined bound on (Q S P) Φ
  set K := ((bBOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q * ((thBDKOf iv : ℝ) / 2 ^ Q)) / sFN3 iv t with hK
  have hQSP : ‖(QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) ∘L blockLN3 (phiBN3 iv t)‖ ≤
      K + c * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ') := by
    have hK0 : 0 ≤ K := div_nonneg (add_nonneg hbB0 (mul_nonneg (le_trans (mul_nonneg hs.le (norm_nonneg _)) hCQ) hθ0)) hs.le
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hK0 (mul_nonneg hc0 (le_trans (norm_nonneg _) hZ'))) fun x => ?_
    set v := coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x)) with hv
    have hPmem : PL 3 iv.L (blockLN3 (phiBN3 iv t) x) ∈ Hinv 3 := PL_mem iv.L _ (blockL_phiB_memN3 hC ht hl3pos x)
    have hemb := embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R hR hst _ hPmem (proj_idem _ hPP _)
    have hwV : embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v) ∈ V := by
      rw [sub_projI_eqN3, embS_sum'N3]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (basisI_mem_VN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hM hn i ((hImem i).mp hi).1 ((hImem i).mp hi).2)
    have hsplit : PL 3 iv.L (blockLN3 (phiBN3 iv t) x) = embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v) +
        embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I v) := by
      rw [← embS_add'N3, sub_add_cancel, hv, hemb]
    have hw_le : ‖embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v)‖ ≤ ‖x‖ := by
      rw [norm_embSN3 hst, ← projI_complN3]
      refine le_trans (norm_projI_leN3 _ _ _) ?_
      rw [hv, coordS_PLN3 hst]
      refine le_trans (norm_coordS_leN3 hst _) ?_
      rw [blockL_applyN3, norm_embE honB]
    have hz : embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I v) =
        embS3 (stE iv) ((projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) x) := by
      simp only [ContinuousLinearMap.comp_apply, coordSL_applyN3, hv]
    have hPz : PL 3 iv.L (embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I v)) = embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I v) :=
      PL_embSN3 hst _
    have e : ((QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) ∘L blockLN3 (phiBN3 iv t)) x =
        QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v))) +
          (QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I v)) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hPz, hsplit, map_add, map_add]
    rw [e]
    have hA := hlV _ hwV
    have hB : ‖(QL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) (embS3 (stE iv) (projIN3 (hM.eigenvectorBasis hn) I v))‖ ≤
        c * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ' * ‖x‖) := by
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul hc ?_ (norm_nonneg _) hc0)
      rw [hz, norm_embSN3 hst]
      exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hZ' (norm_nonneg _))
    have hA' : ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v)))‖ ≤ K * ‖x‖ := by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm]
      exact le_trans hA (mul_le_mul_of_nonneg_left hw_le (add_nonneg hbB0 (mul_nonneg (le_trans (mul_nonneg hs.le (norm_nonneg _)) hCQ) hθ0)))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ K * ‖x‖ + c * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ' * ‖x‖) := add_le_add hA' hB
      _ = (K + c * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ')) * ‖x‖ := by ring
  have hQref : ‖QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ ≤
      (K + c * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ')) / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ) :=
    le_trans hQ0 (div_le_div_of_nonneg_right hQSP hD3.le)
  -- the distance of y from V
  intro y hy
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  obtain ⟨cE, hyΦ⟩ : ∃ cE : EuclideanSpace ℝ (Fin 3), ∑ a, d a • phiBN3 iv t a = blockLN3 (phiBN3 iv t) cE :=
    ⟨WithLp.toLp 2 d, rfl⟩
  rw [hyΦ]
  obtain ⟨v, hv⟩ : ∃ v, v = coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) cE)) := ⟨_, rfl⟩
  have hPmem : PL 3 iv.L (blockLN3 (phiBN3 iv t) cE) ∈ Hinv 3 := PL_mem iv.L _ (blockL_phiB_memN3 hC ht hl3pos cE)
  have hemb := embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R hR hst _ hPmem (proj_idem _ hPP _)
  have hwV : embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v) ∈ V := by
    rw [sub_projI_eqN3, embS_sum'N3]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (basisI_mem_VN3 h1 h2 htau hcq hC2 hfr hgp htr hs1 hord hsep ht hM hn i ((hImem i).mp hi).1 ((hImem i).mp hi).2)
  have hdist := Metric.infDist_le_dist_of_mem (x := blockLN3 (phiBN3 iv t) cE) hwV
  rw [dist_eq_norm] at hdist
  have hdec : blockLN3 (phiBN3 iv t) cE - embS3 (stE iv) (v - projIN3 (hM.eigenvectorBasis hn) I v) =
      QL 3 iv.L (blockLN3 (phiBN3 iv t) cE) +
        embS3 (stE iv) ((projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) cE) := by
    simp only [ContinuousLinearMap.comp_apply, coordSL_applyN3]
    have hemb' : embS3 (stE iv) v = PL 3 iv.L (blockLN3 (phiBN3 iv t) cE) := by rw [hv]; exact hemb
    rw [← hv, embS_sub'N3, hemb']
    have hq : blockLN3 (phiBN3 iv t) cE - PL 3 iv.L (blockLN3 (phiBN3 iv t) cE) = QL 3 iv.L (blockLN3 (phiBN3 iv t) cE) := by
      unfold QL
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    rw [← hq]
    abel
  rw [hdec] at hdist
  have hyn : ‖blockLN3 (phiBN3 iv t) cE‖ = ‖cE‖ := by rw [blockL_applyN3, norm_embE honB]
  have hfin : Metric.infDist (blockLN3 (phiBN3 iv t) cE) (V : Set (Lp ℝ 2 (mu3 3))) ≤
      (‖QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ +
        ‖projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖) * ‖cE‖ := by
    refine le_trans hdist (le_trans (norm_add_le _ _) ?_)
    rw [norm_embSN3 hst, add_mul]
    exact add_le_add (ContinuousLinearMap.le_opNorm (QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) cE)
      (ContinuousLinearMap.le_opNorm _ _)
  rw [hyn]
  refine le_trans hfin (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- the certificate's numbers
  have hC0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hs.le (norm_nonneg _)) hCQ
  have hLo3 : (tausOf iv : ℝ) / 2 ^ Q < (lloOf iv 3 : ℝ) / 2 ^ Q := by
    have h := of_decide_eq_true (List.all_eq_true.mp hs2 3 (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
    exact div_lt_div_of_pos_right (by exact_mod_cast h) hQp
  have hllo3 : tausOf iv < lloOf iv 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs2 3 (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  have hsch : (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) /
      ((lloOf iv 3 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) / ((deltaBOf iv : ℝ) / 2 ^ Q) ≤ (schurBOf iv : ℝ) / 2 ^ Q := by
    have e : schurBOf iv = (cQ2Of iv / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) / SI.pt (deltaBOf iv)).hi :=
      congrFun schurBOf_defN3 iv
    rw [e, ← sub_div]
    exact schur_genN3 (cQ2Of iv) _ (cQ2_memN3 iv) (lloOf iv 3) (tausOf iv) (deltaBOf iv) hllo3 hdB
  have arith := thtr_arithN3 (sFN3 iv t) (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3) ((cQsOf iv : ℝ) / 2 ^ Q)
    ((tausOf iv : ℝ) / 2 ^ Q) ((bBOf iv : ℝ) / 2 ^ Q) ((thBDKOf iv : ℝ) / 2 ^ Q) ((deltaBOf iv : ℝ) / 2 ^ Q)
    ((lloOf iv 3 : ℝ) / 2 ^ Q) ((schurBOf iv : ℝ) / 2 ^ Q) hs hDR hLo3 hlo3 hC0 hbB0 hθ0 hsch
  have hfin2 : ((bBOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q * ((thBDKOf iv : ℝ) / 2 ^ Q + (schurBOf iv : ℝ) / 2 ^ Q)) /
        ((lloOf iv 3 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) + (schurBOf iv : ℝ) / 2 ^ Q ≤ (thBtrOf iv : ℝ) / 2 ^ Q := by
    have e : thBtrOf iv = ((SI.pt (bBOf iv) + SI.pt (cQsOf iv) * (SI.pt (thBDKOf iv) + SI.pt (schurBOf iv))) /
        (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) + SI.pt (schurBOf iv)).hi := congrFun thBtrOf_defN3 iv
    rw [e, ← sub_div]
    exact thtr_genN3 (bBOf iv) (cQsOf iv) (thBDKOf iv) (schurBOf iv) (lloOf iv 3) (tausOf iv) hllo3
  -- match the forms
  have eZ : c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ' =
      sFN3 iv t * ((cQsOf iv : ℝ) / 2 ^ Q / sFN3 iv t) * (((cQsOf iv : ℝ) / 2 ^ Q / sFN3 iv t) /
        (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - (tausOf iv : ℝ) / 2 ^ Q / sFN3 iv t)) / ((deltaBOf iv : ℝ) / 2 ^ Q) := by
    rw [hc_def, hτ_def, hδ_def]
    exact aux_eN3 _ _ _ _ hs.ne'
  have eK : K = (bBOf iv : ℝ) / 2 ^ Q / sFN3 iv t + (cQsOf iv : ℝ) / 2 ^ Q / sFN3 iv t * ((thBDKOf iv : ℝ) / 2 ^ Q) := by
    rw [hK, add_div, mul_div_right_comm]
  calc ‖QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ +
        ‖projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖
      ≤ (K + c * (c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ')) /
          (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ) + c * (c / (dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - τ)) / δ' :=
        add_le_add hQref hZ'
    _ = _ := by rw [eZ, eK, hc_def, hτ_def]
    _ ≤ _ := arith
    _ ≤ _ := hfin2

end G2S4a.Cert

#check @G2S4a.Cert.true_blockN3
