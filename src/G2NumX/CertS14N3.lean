/-
G2NumX.CertS14N3 (kernel-only; generated from G2NumX.CertS14 with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertS14 in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertS14N3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertS14.
-/
import G2NumX.CertS14
import G2Num.CertStmtsSt3
import G2NumX.CertStmtsN3
import G2NumX.CertStmtsIR3
import G2S4a.LinkN3A
import G2S4a.Link3
import G2S4a.VecN3a
import G2S4a.L53Va

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
theorem inI_of_memN3 {iv : IvData} (hC : HypC3 iv) {J : ℝ} (hJ : J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv)) :
    InI iv (J - J0F iv) := by
  have hE : iv.hExp ≤ Q := hC.2.1.1.2.1
  unfold InI
  rw [hQ_castS8 iv hE]
  have h1 : |J - J0F iv| ≤ hF iv := abs_le.mpr ⟨by linarith [hJ.1], by linarith [hJ.2]⟩
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- hand block (N = 3): the configuration of a model-3 interval uses buildStruct3 -/
theorem cfOf_m4S8N3 (iv : IvData) (hm : iv.model = 3) :
    cfOf iv = ⟨iv.L, (G2Num.StripS3.buildStruct3 iv.L P).nS, (G2Num.StripS3.buildStruct3 iv.L P).nH⟩ := by
  simp [cfOf, hm]

/-- hand block (N = 3): buildStruct3's state count is the strip's (L53V.buildStruct3_nS, L53.buildStruct_nS) -/
theorem cf_nSN3 (iv : IvData) (hm : iv.model = 3) : (cfOf iv).nS = nSt iv := by
  rw [cfOf_m4S8N3 iv hm]
  show (G2Num.StripS3.buildStruct3 iv.L P).nS = (G2Num.StripS.buildStruct iv.L 0).nS
  rw [G2S4a.L53V.buildStruct3_nS, G2S4a.L53.buildStruct_nS]

/-- hand block (N = 3): DataSize's frame count at model 3 (nSF takes its model-3 branch) -/
theorem frames_sizeN3 (iv : IvData) (hC : HypC3 iv) : (unpackI iv.frames).size = 12 * (cfOf iv).nS := by
  have h := hC.2.1.1.2.2.1
  unfold nSF at h
  rw [if_pos hC.1] at h
  rw [cfOf_m4S8N3 iv hC.1]
  exact h

theorem VF_enclN3 (iv : IvData) (hC : HypC3 iv) {k : ℕ} (hk : k < 4) :
    VT.Encl (G2Num.L5.hQ iv) (VFOf iv)[k]! (nSt iv) (vFrN iv k) := by
  have hsz := frames_sizeN3 iv hC
  have e := cf_nSN3 iv hC.1
  rw [VFOf_get iv hk]
  have m0 := IVec.mem_ofPoint ((VOf iv)[k]!)[0]!
  have m1 := IVec.mem_ofPoint ((VOf iv)[k]!)[1]!
  have m2 := IVec.mem_ofPoint ((VOf iv)[k]!)[2]!
  rw [VOf_size iv hsz hk (b := 0) (by norm_num), e] at m0
  rw [VOf_size iv hsz hk (b := 1) (by norm_num), e] at m1
  rw [VOf_size iv hsz hk (b := 2) (by norm_num), e] at m2
  have mz : (IVec.zero (cfOf iv).nS).Mem (nSt iv) (fun _ => 0) := by
    have h := IVec.mem_zero (cfOf iv).nS
    rw [e] at h ⊢
    exact h
  refine ⟨_, _, _, m0, m1, m2, fun t _ => ⟨_, mz, fun i _ => ?_⟩⟩
  unfold vFrN
  ring

/-- the normalized frame vector vln_k = nrm2_k · VF_k encloses |v_k|⁻¹ v_k -/
theorem vln_enclN3 (iv : IvData) (hC : HypC3 iv) (hfr : frameOk iv = true) {k : ℕ} (hk : k < 4)
    (hden : TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t))) :
    VT.Encl (G2Num.L5.hQ iv) (vlnOf iv k) (nSt iv)
      (fun t i => 1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t)) * vFrN iv k t i) := by
  have hmar : (2 : ℤ) ^ 128 ≤ (TM.range (mkCtx (G2Num.L5.hQ iv)) (frDen iv k)).lo := by
    unfold frameOk at hfr
    rw [List.all_eq_true] at hfr
    have h := hfr k (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
    unfold TM.rangePos at h
    exact of_decide_eq_true h
  exact encl_vsmul (TM.encl_invsqrt (hQ_nonneg iv) hden hmar) (VF_enclN3 iv hC hk)

theorem inner_embS_embSN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y z : EuclideanSpace ℝ (Fin m)) :
    ⟪embS3 st y, embS3 st z⟫_ℝ = ⟪y, z⟫_ℝ :=
  inner_embE_embE (orthonormal_eS_enumN3 hst) y z

theorem norm_phi_leN3 (J : ℝ) (k : ℕ) : ‖phi 3 J k‖ ≤ 1 := by
  unfold phi dPhi
  exact norm_topPairS8 _

theorem sigF_sqN3 (iv : IvData) (l : ℕ) (t : ℝ) : sigF3 iv l t * sigF3 iv l t = 1 := by
  unfold sigF3 sgnR; split_ifs <;> norm_num

theorem abs_sigFN3 (iv : IvData) (l : ℕ) (t : ℝ) : |sigF3 iv l t| = 1 := by
  unfold sigF3 sgnR; split_ifs <;> norm_num

/-- ⟨v̂_2, F v̂_2⟩ is the enclosed dot product of vln_2 and its permutation by the flip: at most parOf/2^Q -/
theorem inner_vhat_flip_leN3 (iv : IvData) (hC : HypC3 iv) (hfr : frameOk iv = true)
    (hden : TM.Encl (G2Num.L5.hQ iv) (frDen iv 2) (fun t => dotR (vFr iv 2 t) (vFr iv 2 t)))
    (hFl : FlipFacts3 iv) (hE : IsEnum iv.L (stE iv)) {t : ℝ} (hI : InI iv t) :
    ⟪vhatL3 iv 2 t, flipL 3 (vhatL3 iv 2 t)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q := by
  obtain ⟨hps, hpl, hpe⟩ := hFl
  have hv := vln_enclN3 iv hC hfr (k := 2) (by norm_num) hden
  have hp : ∀ i < (stOf iv).flip.size, (stOf iv).flip[i]! < nSt iv := by rw [hps]; exact hpl
  have hperm := VT.encl_perm hv (stOf iv).flip hp
  rw [hps] at hperm
  have hup := TM.le_upper (encl_vdot hv hperm) hI
  have e : ⟪vhatL3 iv 2 t, flipL 3 (vhatL3 iv 2 t)⟫_ℝ =
      ∑ i ∈ range (nSt iv), (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t)) * vFrN iv 2 t i) *
        (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t)) * vFrN iv 2 t (stOf iv).flip[i]!) := by
    unfold vhatL3
    rw [hpe, inner_embS_embSN3 hE, inner_eucl, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only
    rw [dif_pos (hpl i i.2)]
    unfold vhat normR
    show vFrN iv 2 t i.val / _ * (vFrN iv 2 t (stOf iv).flip[i.val]! / _) = _
    ring
  rw [e, le_div_iff₀ (by positivity)]
  exact hup

/-- the first bound of S14 at one J, from S6 at l = 2 and the parity reading -/
theorem parity_boundN3 (iv : IvData) (hC : HypC3 iv) (hfr : frameOk iv = true)
    (hden : TM.Encl (G2Num.L5.hQ iv) (frDen iv 2) (fun t => dotR (vFr iv 2 t) (vFr iv 2 t)))
    (hFl : FlipFacts3 iv) (hE : IsEnum iv.L (stE iv)) {J : ℝ} (hI : InI iv (J - J0F iv))
    (h6 : ‖vhatL3 iv 2 (J - J0F iv) - sigF3 iv 2 (J - J0F iv) • phi 3 J 3‖ ≤
      Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q)) :
    ⟪phi 3 J 3, flipL 3 (phi 3 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
  have hpb := inner_vhat_flip_leN3 iv hC hfr hden hFl hE hI
  have hσ2 := sigF_sqN3 iv 2 (J - J0F iv)
  have hna : ‖sigF3 iv 2 (J - J0F iv) • phi 3 J 3‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_sigFN3, one_mul]; exact norm_phi_leN3 J 3
  have hnb : ‖vhatL3 iv 2 (J - J0F iv)‖ ≤ 1 := by
    unfold vhatL3; rw [norm_embSN3 hE]; exact norm_vhat_le iv 2 _
  have key := inner_flip_le hna hnb
  have hsig : ⟪sigF3 iv 2 (J - J0F iv) • phi 3 J 3, flipL 3 (sigF3 iv 2 (J - J0F iv) • phi 3 J 3)⟫_ℝ =
      ⟪phi 3 J 3, flipL 3 (phi 3 J 3)⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hσ2, one_mul]
  have h6' : ‖sigF3 iv 2 (J - J0F iv) • phi 3 J 3 - vhatL3 iv 2 (J - J0F iv)‖ ≤
      Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
    rw [norm_sub_rev]; exact h6
  linarith

/-- S6's single-mode angles at t = J - J0, read at l = 2 -/
theorem angle2_atN3 {iv : IvData} {J : ℝ}
    (h : ∀ l < 4, ‖vhatL3 iv l (J - J0F iv) - sigF3 iv l (J - J0F iv) • phi 3 (J0F iv + (J - J0F iv)) (l + 1)‖ ≤
      Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) :
    ‖vhatL3 iv 2 (J - J0F iv) - sigF3 iv 2 (J - J0F iv) • phi 3 J 3‖ ≤ Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
  have h2 := h 2 (by norm_num)
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  rw [hJt] at h2
  exact h2

end G2Num.Cert5c
