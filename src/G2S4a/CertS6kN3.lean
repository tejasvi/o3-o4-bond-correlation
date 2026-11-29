/- N = 3 port of G2S4a.CertS6k generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6k (kernel-only; S6 of the cert chain, part 11): the P-part of the true block and the two leak bounds.
- coordS_PLN3: the coordinates do not see P_L; coordS_subN3: linearity;
- blockPN3: ‖projIN3 ∘ coordS3 ∘ P Φ‖ ≤ ‖P S Q‖ ‖Q Φ‖/δ' (dk_opN3 with A = M3, the outside eigenvalues δ' away from [λ_3, λ_1]);
- leakWN3: s‖Q S x‖ ≤ bB/2^Q ‖x‖ on the frame span (frame_gram_lower, Cauchy-Schwarz, leak_vhatN3 for the frames 1..3);
- leakV: s‖Q S z‖ ≤ (bB/2^Q + cQs/2^Q thBDK/2^Q) ‖z‖ on the compressed span (through P_W and frames_blockN3).
-/
import G2S4a.CertS6jN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem coordS_PLN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (v : Lp ℝ 2 (mu3 3)) :
    coordS3 st (PL 3 L v) = coordS3 st v := by
  ext i
  show ⟪eS3 (st i), PL 3 L v⟫_ℝ = ⟪eS3 (st i), v⟫_ℝ
  have hP : PL 3 L (eS3 (st i)) = eS3 (st i) := by
    unfold eS3
    rw [map_smul, PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst i)).1]
  rw [← inner_map_sa (PL 3 L) (PL_isSelfAdjoint L), hP]

theorem coordS_subN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a b : Lp ℝ 2 (mu3 3)) :
    coordS3 st (a - b) = coordS3 st a - coordS3 st b := by
  rw [← coordSL_applyN3, ← coordSL_applyN3, ← coordSL_applyN3, map_sub]

theorem coordS_negN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a : Lp ℝ 2 (mu3 3)) : coordS3 st (-a) = -coordS3 st a := by
  rw [← coordSL_applyN3, ← coordSL_applyN3, map_neg]

/-- ★ the P-part of the true block, in the coordinates of M4 -/
theorem blockPN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (ht : InI iv t)
    (hpos : 0 < dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3)
    (hM : (Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv))).IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv) (I : Finset (Fin (nSt iv))) (δ' : ℝ)
    (hδ' : 0 < δ')
    (hout : ∀ i, i ∉ I → dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1 + δ' ≤ hM.eigenvalues hn i ∨
      hM.eigenvalues hn i ≤ dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 - δ') :
    ‖projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ ≤
      ‖PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L‖ * ‖QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)‖ / δ' := by
  have hJ := pos_of_InIN3 hC ht
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  obtain ⟨_, hφ, _, hrange⟩ := phiB_factsN3 hC ht hpos
  set l1 := dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 1 with hl1
  set l3 := dLam (S0op 3 (G2Num.Link5c.J0F iv + t)) 3 with hl3
  have hl13 : l3 ≤ l1 := le_trans (hrange 0).1 (hrange 0).2
  have hr : 0 ≤ (l1 - l3) / 2 := by linarith
  set T := Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv)) with hT
  set A' : EuclideanSpace ℝ (Fin (nSt iv)) →L[ℝ] EuclideanSpace ℝ (Fin (nSt iv)) := LinearMap.toContinuousLinearMap T with hA'
  -- the shift bound outside I
  have hA : ∀ x, ((l1 - l3) / 2 + δ') * ‖(projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) x‖ ≤
      ‖A' ((projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) x) -
        ((l1 + l3) / 2) • (projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) x‖ := by
    intro x
    set z := (projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) x with hz
    have hzI : ∀ j ∈ I, ⟪hM.eigenvectorBasis hn j, z⟫_ℝ = 0 := by
      intro j hj
      rw [hz, ContinuousLinearMap.comp_apply, inner_projIN3, if_pos hj]
    have hcomp : ∀ j, ⟪hM.eigenvectorBasis hn j, A' z - ((l1 + l3) / 2) • z⟫_ℝ =
        (hM.eigenvalues hn j - (l1 + l3) / 2) * ⟪hM.eigenvectorBasis hn j, z⟫_ℝ := by
      intro j
      rw [inner_sub_right, real_inner_smul_right]
      have := inner_eig_apply hn hM z j
      rw [show A' z = T z from rfl, this]
      ring
    have h1 : ((l1 - l3) / 2 + δ') ^ 2 * ‖z‖ ^ 2 ≤ ‖A' z - ((l1 + l3) / 2) • z‖ ^ 2 := by
      rw [norm_sq_obasisN3 (hM.eigenvectorBasis hn) z, norm_sq_obasisN3 (hM.eigenvectorBasis hn), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hcomp j, mul_pow]
      by_cases hj : j ∈ I
      · rw [hzI j hj]
        norm_num
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rcases hout j hj with h | h
        · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        · rw [← neg_sq (hM.eigenvalues hn j - (l1 + l3) / 2)]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h0 : 0 ≤ (l1 - l3) / 2 + δ' := by linarith
    rw [← mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (mul_nonneg h0 (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp h1
  have hL : ∀ x, ‖diagLN3 (lamBN3 iv t) x - ((l1 + l3) / 2) • x‖ ≤ (l1 - l3) / 2 * ‖x‖ :=
    diagL_boundN3 _ _ _ hr (fun a => abs_le.mpr ⟨by linarith [(hrange a).1, (hrange a).2],
      by linarith [(hrange a).1, (hrange a).2]⟩)
  have key := dk_opN3 _ A' (diagLN3 (lamBN3 iv t)) _ _ _ hδ' hr hA hL
  refine le_trans key (div_le_div_of_nonneg_right ?_ hδ'.le)
  -- the commutator is -projIN3 coordS3 (P S Q) Φ
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
  have hPmem : PL 3 iv.L (blockLN3 (phiBN3 iv t) x) ∈ Hinv 3 := PL_mem iv.L _ (blockL_phiB_memN3 hC ht hpos x)
  have hemb := embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R hR hst _ hPmem (proj_idem _ hPP _)
  have hTy : T (coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x))) =
      coordS3 (stE iv) (PL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x)))) := by
    have h1 := PL_S0_embS3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst (coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x)))
    rw [hemb] at h1
    rw [h1, coordS_embSN3 hst]
  have hcomm := projI_commN3 (hM.eigenvectorBasis hn) I T hM (hM.eigenvalues hn)
    (fun i => hM.apply_eigenvectorBasis hn i) (coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x)))
  have hsplit : blockLN3 (phiBN3 iv t) x = PL 3 iv.L (blockLN3 (phiBN3 iv t) x) + QL 3 iv.L (blockLN3 (phiBN3 iv t) x) :=
    proj_add_compl _ _
  have e : (A' ∘L (projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) -
      (projIN3 (hM.eigenvectorBasis hn) I ∘L coordSLN3 (stE iv) ∘L PL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) ∘L diagLN3 (lamBN3 iv t)) x =
      -(projIN3 (hM.eigenvectorBasis hn) I (coordS3 (stE iv) ((PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L QL 3 iv.L)
        (QL 3 iv.L (blockLN3 (phiBN3 iv t) x))))) := by
    rw [ContinuousLinearMap.sub_apply]
    simp only [ContinuousLinearMap.comp_apply, coordSL_applyN3]
    rw [show A' (projIN3 (hM.eigenvectorBasis hn) I (coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x)))) =
      T (projIN3 (hM.eigenvectorBasis hn) I (coordS3 (stE iv) (PL 3 iv.L (blockLN3 (phiBN3 iv t) x)))) from rfl]
    rw [hcomm, hTy, ← blockL_eigN3 _ (phiBN3 iv t) (lamBN3 iv t) hφ x, ← map_sub, ← map_neg, ← coordS_subN3, ← coordS_negN3]
    congr 2
    rw [show QL 3 iv.L (QL 3 iv.L (blockLN3 (phiBN3 iv t) x)) = QL 3 iv.L (blockLN3 (phiBN3 iv t) x) from compl_apply_idem _ hPP _]
    conv_lhs => arg 2; rw [hsplit, map_add, map_add]
    abel
  rw [e, norm_neg]
  refine le_trans (norm_projI_leN3 _ _ _) (le_trans (norm_coordS_leN3 hst _) ?_)
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (QL 3 iv.L ∘L blockLN3 (phiBN3 iv t)) x) (norm_nonneg _)

end G2S4a.Cert

#check @G2S4a.Cert.blockPN3
