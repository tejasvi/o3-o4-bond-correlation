/-
G2S4a.CertS6k (kernel-only; S6 of the cert chain, part 11): the P-part of the true block and the two leak bounds.
- coordS_PL: the coordinates do not see P_L; coordS_sub: linearity;
- blockP: ‖projI ∘ coordS ∘ P Φ‖ ≤ ‖P S Q‖ ‖Q Φ‖/δ' (dk_op with A = M4, the outside eigenvalues δ' away from [λ_3, λ_1]);
- leakW: s‖Q S x‖ ≤ bB/2^Q ‖x‖ on the frame span (frame_gram_lower, Cauchy-Schwarz, leak_vhat for the frames 1..3);
- leakV: s‖Q S z‖ ≤ (bB/2^Q + cQs/2^Q thBDK/2^Q) ‖z‖ on the compressed span (through P_W and frames_block).
-/
import G2S4a.CertS6j

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem coordS_PL {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (v : Lp ℝ 2 (mu3 4)) :
    coordS 4 st (PL 4 L v) = coordS 4 st v := by
  ext i
  show ⟪eS 4 (st i), PL 4 L v⟫_ℝ = ⟪eS 4 (st i), v⟫_ℝ
  rw [← inner_map_sa (PL 4 L) (PL_isSelfAdjoint L), PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst i)).1]

theorem coordS_sub {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a b : Lp ℝ 2 (mu3 4)) :
    coordS 4 st (a - b) = coordS 4 st a - coordS 4 st b := by
  rw [← coordSL_apply, ← coordSL_apply, ← coordSL_apply, map_sub]

theorem coordS_neg {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a : Lp ℝ 2 (mu3 4)) : coordS 4 st (-a) = -coordS 4 st a := by
  rw [← coordSL_apply, ← coordSL_apply, map_neg]

/-- ★ the P-part of the true block, in the coordinates of M4 -/
theorem blockP {iv : IvData} (hC : HypC iv) {t : ℝ} (ht : InI iv t)
    (hpos : 0 < dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 3)
    (hM : (Matrix.toEuclideanLin (M4 G2Num.Link.sixjSqR (G2Num.Link5c.J0F iv + t) iv.L (stE iv))).IsSymmetric)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv) (I : Finset (Fin (nSt iv))) (δ' : ℝ)
    (hδ' : 0 < δ')
    (hout : ∀ i, i ∉ I → dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 1 + δ' ≤ hM.eigenvalues hn i ∨
      hM.eigenvalues hn i ≤ dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 3 - δ') :
    ‖projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)‖ ≤
      ‖PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L‖ * ‖QL 4 iv.L ∘L blockL (phiB iv t)‖ / δ' := by
  have hJ := pos_of_InI hC ht
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hPP := PL_idem (N := 4) (by norm_num) iv.L
  obtain ⟨_, hφ, _, hrange⟩ := phiB_facts hC ht hpos
  set l1 := dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 1 with hl1
  set l3 := dLam (S0op 4 (G2Num.Link5c.J0F iv + t)) 3 with hl3
  have hl13 : l3 ≤ l1 := le_trans (hrange 0).1 (hrange 0).2
  have hr : 0 ≤ (l1 - l3) / 2 := by linarith
  set T := Matrix.toEuclideanLin (M4 G2Num.Link.sixjSqR (G2Num.Link5c.J0F iv + t) iv.L (stE iv)) with hT
  set A' : EuclideanSpace ℝ (Fin (nSt iv)) →L[ℝ] EuclideanSpace ℝ (Fin (nSt iv)) := LinearMap.toContinuousLinearMap T with hA'
  -- the shift bound outside I
  have hA : ∀ x, ((l1 - l3) / 2 + δ') * ‖(projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)) x‖ ≤
      ‖A' ((projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)) x) -
        ((l1 + l3) / 2) • (projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)) x‖ := by
    intro x
    set z := (projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)) x with hz
    have hzI : ∀ j ∈ I, ⟪hM.eigenvectorBasis hn j, z⟫_ℝ = 0 := by
      intro j hj
      rw [hz, ContinuousLinearMap.comp_apply, inner_projI, if_pos hj]
    have hcomp : ∀ j, ⟪hM.eigenvectorBasis hn j, A' z - ((l1 + l3) / 2) • z⟫_ℝ =
        (hM.eigenvalues hn j - (l1 + l3) / 2) * ⟪hM.eigenvectorBasis hn j, z⟫_ℝ := by
      intro j
      rw [inner_sub_right, real_inner_smul_right]
      have := inner_eig_apply hn hM z j
      rw [show A' z = T z from rfl, this]
      ring
    have h1 : ((l1 - l3) / 2 + δ') ^ 2 * ‖z‖ ^ 2 ≤ ‖A' z - ((l1 + l3) / 2) • z‖ ^ 2 := by
      rw [norm_sq_obasis (hM.eigenvectorBasis hn) z, norm_sq_obasis (hM.eigenvectorBasis hn), Finset.mul_sum]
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
  have hL : ∀ x, ‖diagL (lamB iv t) x - ((l1 + l3) / 2) • x‖ ≤ (l1 - l3) / 2 * ‖x‖ :=
    diagL_bound _ _ _ hr (fun a => abs_le.mpr ⟨by linarith [(hrange a).1, (hrange a).2],
      by linarith [(hrange a).1, (hrange a).2]⟩)
  have key := dk_op _ A' (diagL (lamB iv t)) _ _ _ hδ' hr hA hL
  refine le_trans key (div_le_div_of_nonneg_right ?_ hδ'.le)
  -- the commutator is -projI coordS (P S Q) Φ
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
  have hPmem : PL 4 iv.L (blockL (phiB iv t) x) ∈ Hinv 4 := PL_mem iv.L _ (blockL_phiB_mem hC ht hpos x)
  have hemb := embS_coordS G2Num.Link.sixjSqR hR hst _ hPmem (proj_idem _ hPP _)
  have hTy : T (coordS 4 (stE iv) (PL 4 iv.L (blockL (phiB iv t) x))) =
      coordS 4 (stE iv) (PL 4 iv.L (S0op 4 (G2Num.Link5c.J0F iv + t) (PL 4 iv.L (blockL (phiB iv t) x)))) := by
    have h1 := PL_S0_embS G2Num.Link.sixjSqR hR hJ hst (coordS 4 (stE iv) (PL 4 iv.L (blockL (phiB iv t) x)))
    rw [hemb] at h1
    rw [h1, coordS_embS hst]
  have hcomm := projI_comm (hM.eigenvectorBasis hn) I T hM (hM.eigenvalues hn)
    (fun i => hM.apply_eigenvectorBasis hn i) (coordS 4 (stE iv) (PL 4 iv.L (blockL (phiB iv t) x)))
  have hsplit : blockL (phiB iv t) x = PL 4 iv.L (blockL (phiB iv t) x) + QL 4 iv.L (blockL (phiB iv t) x) :=
    proj_add_compl _ _
  have e : (A' ∘L (projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)) -
      (projI (hM.eigenvectorBasis hn) I ∘L coordSL (stE iv) ∘L PL 4 iv.L ∘L blockL (phiB iv t)) ∘L diagL (lamB iv t)) x =
      -(projI (hM.eigenvectorBasis hn) I (coordS 4 (stE iv) ((PL 4 iv.L ∘L S0op 4 (G2Num.Link5c.J0F iv + t) ∘L QL 4 iv.L)
        (QL 4 iv.L (blockL (phiB iv t) x))))) := by
    rw [ContinuousLinearMap.sub_apply]
    simp only [ContinuousLinearMap.comp_apply, coordSL_apply]
    rw [show A' (projI (hM.eigenvectorBasis hn) I (coordS 4 (stE iv) (PL 4 iv.L (blockL (phiB iv t) x)))) =
      T (projI (hM.eigenvectorBasis hn) I (coordS 4 (stE iv) (PL 4 iv.L (blockL (phiB iv t) x)))) from rfl]
    rw [hcomm, hTy, ← blockL_eig _ (phiB iv t) (lamB iv t) hφ x, ← map_sub, ← map_neg, ← coordS_sub, ← coordS_neg]
    congr 2
    rw [show QL 4 iv.L (QL 4 iv.L (blockL (phiB iv t) x)) = QL 4 iv.L (blockL (phiB iv t) x) from compl_apply_idem _ hPP _]
    conv_lhs => arg 2; rw [hsplit, map_add, map_add]
    abel
  rw [e, norm_neg]
  refine le_trans (norm_projI_le _ _ _) (le_trans (norm_coordS_le hst _) ?_)
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (QL 4 iv.L ∘L blockL (phiB iv t)) x) (norm_nonneg _)

end G2S4a.Cert

#check @G2S4a.Cert.blockP
