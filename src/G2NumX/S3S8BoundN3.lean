/-
G2NumX.S3S8BoundN3 (kernel-only; generated from G2NumX.S3S8BoundM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S8BoundM used by S10. Hand blocks
scripts/n3s10hand/S3S8BoundN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S8BoundM.
-/
import G2NumX.S3S8BoundM
import G2NumX.S3S8ModelN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem stEnum_stOfN3 (iv : IvData) (hm : iv.model = 3) : StEnum (stOf iv) (stE iv) := by
  intro j
  have ht : (stOf iv).t.size = nSt iv := labA_sizeN3 iv hm 0
  have hh : (stOf iv).h.size = nSt iv := labA_sizeN3 iv hm 1
  have hb : (stOf iv).b.size = nSt iv := labA_sizeN3 iv hm 2
  refine ⟨by rw [ht]; exact j.isLt, by rw [hh]; exact j.isLt, by rw [hb]; exact j.isLt, ?_⟩
  funext τ
  fin_cases τ
  · exact (labA_getN3 iv hm 0 j.isLt).symm
  · exact (labA_getN3 iv hm 1 j.isLt).symm
  · exact (labA_getN3 iv hm 2 j.isLt).symm

/-- **the leak of iterate i**: ‖Q_L S0 x_i‖ ≤ (bx_i/2^Q)/s · ⟨φS, x_i⟩ -/
theorem trunc_hbN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) (htc : (tcC iv).ok = true)
    (hgrid : iv.grid.signed = false) {s : ItSt} {q0 : TM} {i : ℕ}
    (hxi : VT.Encl (G2Num.L5.hQ iv) s.1[i]! (nSt iv) (phiItN3 iv s q0 i))
    (hcxl : 0 < cxlOf iv s i) (hbeta : beta (ctOf iv) (vrange (ctxOf iv) s.1[i]!).absMax < SI.BIG)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL3 iv 0 t - phiSN3 iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hs0 : 0 < sR iv t) :
    ‖S0op 3 (J0F iv + t) (xItN3 iv s q0 t i) - PL 3 iv.L (S0op 3 (J0F iv + t) (xItN3 iv s q0 t i))‖ ≤
      (bxOf iv s i : ℝ) / 2 ^ Q / sR iv t * ⟪phiSN3 iv t, xItN3 iv s q0 t i⟫_ℝ ∧ 0 ≤ (bxOf iv s i : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  set x := xItN3 iv s q0 t i with hx
  set xa := (vrange (ctxOf iv) s.1[i]!).absMax with hxa
  have hxaB : ∀ j : Fin (nSt iv), |⟪eS3 (stE iv j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ) := by
    intro j
    rw [hx, xItN3, inner_eS_embSN3 hst]
    exact IVec.mem_absMax (mem_vrange hxi ht) j.isLt
  have hβ : ‖QL 3 iv.L (S0op 3 (J0F iv + t) x)‖ ≤ (beta (ctOf iv) xa : ℝ) / 2 ^ Q :=
    G2Num.L5.betaV3_holds (fun L => hC.2.2.1 L) G2S4a.Cert.three0R_link_admN3
      iv (cfOf iv) (stOf iv) (stE iv) (hyp4_of_hypCN3 iv hC) htc hgrid hst (stEnum_stOfN3 iv hC.1) (J0F iv + t)
      (ivl_of_abs iv (inI_absN3 iv hC ht)) x (embS_mem_HinvN3 _ _) (PL_embSN3 hst _) xa
      (fun j => by rw [abs_inner_eS_eS3N3]; exact hxaB j) hbeta
  rw [QL_applyN3] at hβ
  set β := beta (ctOf iv) xa with hβdef
  set lk := ‖S0op 3 (J0F iv + t) x - PL 3 iv.L (S0op 3 (J0F iv + t) x)‖ with hlk
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := by
    have := le_trans (norm_nonneg _) hβ
    have h2 := mul_nonneg this hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  -- the scaled leak below umul(β, sc)/2^Q
  have hsc := sR_le_scN3 hC2 ht
  have hU := s3eps_umul_ge β (scOf iv)
  have hleak : sR iv t * lk ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q := by
    calc sR iv t * lk ≤ sR iv t * ((β : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_left hβ hs0.le
      _ ≤ (scOf iv : ℝ) / 2 ^ Q * ((β : ℝ) / 2 ^ Q) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hβ0 hQ0.le)
          rw [le_div_iff₀ hQ0]; exact hsc
      _ = (β : ℝ) * (scOf iv : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hU hQ0.le
  have hU0 : (0 : ℝ) ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q := le_trans (mul_nonneg hs0.le (norm_nonneg _)) hleak
  -- cxl below ⟨φS, x⟩
  have hcx : (cxlOf iv s i : ℝ) / 2 ^ Q ≤ ⟪phiSN3 iv t, x⟫_ℝ := cxl_leN3 h0 hC2 hF hxi ht (phiSN3 iv t) hnear
  have hcxr : (0 : ℝ) < (cxlOf iv s i : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hcxl) hQ0
  -- bx
  have hc' : TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!) -
      umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[i]!) > 0 := hcxl
  have hbx : bxOf iv s i = (SI.pt (umul β (scOf iv)) / SI.pt (cxlOf iv s i)).hi := by
    unfold bxOf
    dsimp only
    rw [ite_eq_left hc']
    rfl
  have hbxge : (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (bxOf iv s i : ℝ) := by
    rw [hbx]
    exact (SI.mem_div (SI.mem_pt (umul β (scOf iv))) (SI.mem_pt (cxlOf iv s i))
      (Or.inl (show (0 : ℤ) < (SI.pt (cxlOf iv s i)).lo from hcxl))).2
  have hbxq : (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) ≤ (bxOf iv s i : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ0]; exact hbxge
  have hr0 : (0 : ℝ) ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) := div_nonneg hU0 hcxr.le
  refine ⟨?_, ?_⟩
  · have hu := lt_of_lt_of_le hcxr hcx
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
    calc lk * sR iv t = sR iv t * lk := by ring
      _ ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q := hleak
      _ = (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) * ((cxlOf iv s i : ℝ) / 2 ^ Q) := by
          field_simp
      _ ≤ (umul β (scOf iv) : ℝ) / 2 ^ Q / ((cxlOf iv s i : ℝ) / 2 ^ Q) * ⟪phiSN3 iv t, x⟫_ℝ :=
          mul_le_mul_of_nonneg_left hcx hr0
      _ ≤ (bxOf iv s i : ℝ) / 2 ^ Q * ⟪phiSN3 iv t, x⟫_ℝ := mul_le_mul_of_nonneg_right hbxq hu.le
  · have := le_trans hr0 hbxq
    have h2 := mul_nonneg this hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2

theorem topPow_memN3 {J : ℝ} (hJ : 0 < J) : ∀ i : ℕ, (Top 3 J ^ i) (bvec 3 J) ∈ Hinv 3
  | 0 => by rw [pow_zero]; exact bvec_mem (by norm_num) hJ
  | i + 1 => by rw [pow_apply_succ]; exact Top_mem (by norm_num) hJ _ (topPow_memN3 hJ i)

theorem MIt_succ_smulN3 {iv : IvData} (s : ItSt) (q0 : TM) {t : ℝ} (hJ : 0 < J0F iv + t) (i : ℕ) :
    MIt iv s q0 t (i + 1) • (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)) =
      (qFn s.2.1[i + 1]! t * sR iv t) • S0op 3 (J0F iv + t) (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) := by
  have hmem := topPow_memN3 hJ i
  have e1 : S0op 3 (J0F iv + t) (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t))) =
      MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)) := by
    show Top 3 (J0F iv + t) (PH 3 (MIt iv s q0 t i • (Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))) = _
    rw [map_smul, PH_of_mem _ hmem, map_smul, pow_apply_succ]
  rw [e1, smul_smul]
  rfl

end G2Num.Cert5c
