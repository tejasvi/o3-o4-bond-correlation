/-
G2NumX.S3S9UtN3 (kernel-only; generated from G2NumX.S3S9UtM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S9UtM used by S10. Hand blocks
scripts/n3s10hand/S3S9UtN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S9UtM.
-/
import G2NumX.S3S9UtM
import G2NumX.S3S10IterN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s3_inner_vhat_vecN3 (iv : IvData) (l : ℕ) (t : ℝ) (g : ℝ → ℕ → ℝ) :
    ⟪vhatL3 iv l t, embS3 (stE iv) (vecAt (nSt iv) g t)⟫_ℝ =
      (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv l t j * g t j) / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) := by
  unfold vhatL3
  rw [s3eps_inner_embS_embSN3, Finset.sum_div,
    Finset.sum_range (fun j => G2Num.S3L.vFn iv l t j * g t j / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)))]
  refine Finset.sum_congr rfl (fun (i : Fin (nSt iv)) _ => ?_)
  show vFr iv l t i / normR (vFr iv l t) * g t i.val =
    G2Num.S3L.vFn iv l t i.val * g t i.val / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))
  rw [show normR (vFr iv l t) = Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) from rfl, div_mul_eq_mul_div]
  rfl

theorem vhat0_inner_memAtN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {L : VT}
    {φ : ℝ → ℕ → ℝ} (hL : VT.Encl (G2Num.L5.hQ iv) L (nSt iv) φ) {t : ℝ} (ht : InI iv t) :
    TMMemAt (TM.mul (ctxOf iv) (vdot (ctxOf iv) (VFOf iv)[0]! L) (nrm2Of iv 0)) t
      ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ := by
  rw [s3_inner_vhat_vecN3, div_eq_mul_one_div]
  exact s3_memAt_of_encl (TM.encl_mul (encl_vdot (G2S4a.Cert.frame_enclN3 iv hC2.1 0 (by norm_num)) hL)
    (nrm2_enclN3 h0 hC2 hF (k := 0) (by norm_num))) ht

theorem ut_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {L1 LE : VT}
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ1)
    (hLE : VT.Encl (G2Num.L5.hQ iv) LE (nSt iv) φE) (hNZ : TM.rangeNZ (ctxOf iv) (cdU iv L1) = true) :
    VT.Encl (G2Num.L5.hQ iv) (cdUt iv L1 LE) (nSt iv) (fun t i =>
      Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) *
        (φE t i - (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φE t j) *
          (1 / ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) * φ1 t i)) := by
  have hVF := G2S4a.Cert.frame_enclN3 iv hC2.1 0 (by norm_num)
  have hU := encl_vdot hVF hL1
  have hE1 := encl_vdot hVF hLE
  have hUi := TM.encl_inv (hF_nonneg iv) hU (rangeNZ_spec hNZ)
  exact encl_vsmul (TM.encl_mul (sq0_enclN3 h0 hC2 hF) hUi) (VT.encl_sub hLE (encl_vsmul (TM.encl_mul hE1 hUi) hL1))

/-- the vector enclosed by ut is uT(v̂0, x1, xE) -/
theorem ut_vecN3 (iv : IvData) {φ1 φE : ℝ → ℕ → ℝ} (t : ℝ)
    (hU : (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) ≠ 0)
    (hN : 0 < dotR (vFr iv 0 t) (vFr iv 0 t)) :
    embS3 (stE iv) (vecAt (nSt iv) (fun t i =>
      Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) *
        (φE t i - (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φE t j) *
          (1 / ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) * φ1 t i)) t) =
      uT (vhatL3 iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t)) := by
  rw [s3_uT_eq, s3_inner_vhat_vecN3, s3_inner_vhat_vecN3, ← embS_smulN3, ← embS_smulN3, ← embS_subN3]
  congr 1
  set U := ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j with hUd
  set E1 := ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φE t j with hEd
  set N := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNd
  have hN0 : N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have c1 : (U / N)⁻¹ = N * (1 / U) := by rw [inv_div]; ring
  have c2 : E1 / N / (U / N) ^ 2 = N * (1 / U) * (E1 * (1 / U)) := by field_simp
  rw [c1, c2]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  show N * (1 / U) * (φE t i.val - E1 * (1 / U) * φ1 t i.val) =
    N * (1 / U) * φE t i.val - N * (1 / U) * (E1 * (1 / U)) * φ1 t i.val
  ring

theorem cl_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {L1 LE : VT}
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ1)
    (hLE : VT.Encl (G2Num.L5.hQ iv) LE (nSt iv) φE) (hNZ : TM.rangeNZ (ctxOf iv) (cdU iv L1) = true)
    {l : ℕ} (hl : l < 4) :
    TM.Encl (G2Num.L5.hQ iv) (cdClv iv L1 LE)[l]! (fun t =>
      (∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv l t i *
        (Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) *
          (φE t i - (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φE t j) *
            (1 / ∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) * φ1 t i))) *
        (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)))) := by
  unfold cdClv
  rw [s3_range_map_get _ hl]
  exact TM.encl_mul (encl_vdot (G2S4a.Cert.frame_enclN3 iv hC2.1 l hl) (ut_enclN3 h0 hC2 hF hL1 hLE hNZ))
    (nrm2_enclN3 h0 hC2 hF hl)

theorem s3_theta_nonnegN3 {y z : Lp ℝ 2 (mu3 3)} {θ : ℤ} (h : ‖y - z‖ ≤ Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q)) :
    0 ≤ (θ : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h1 : 0 ≤ Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) h
  have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 (by positivity)) hQ0.le
  rwa [div_mul_cancel₀ _ hQ0.ne'] at h2

/-- **the class data at ψ** (stage 9): for ψ within √2 θ0 of v̂0, the cut vectors x1, xE of a class satisfy
‖uT(v̂0, x1, xE)‖ ≤ nutf, ‖uT(ψ, x1, xE) - uT(v̂0, x1, xE)‖ ≤ du, ‖uT(ψ, x1, xE)‖ ≤ nut, alf_l holds ⟨v̂_{l+1}, uT(v̂0, x1, xE)⟩
and al_l holds ⟨w, uT(ψ, x1, xE)⟩ for every w within √2 θ_{l+1} of v̂_{l+1} -/
theorem class_utN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {s : ItSt}
    {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ1)
    (hLE : VT.Encl (G2Num.L5.hQ iv) LE (nSt iv) φE) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 3))
    (hψ : ‖vhatL3 iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ‖uT (vhatL3 iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
        (d.nutf : ℝ) / 2 ^ Q ∧
      ‖uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t)) -
        uT (vhatL3 iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
          (d.du : ℝ) / 2 ^ Q ∧
      ‖uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤ (d.nut : ℝ) / 2 ^ Q ∧
      (∀ l < 3, TMMemAt d.alf[l]! t
        ⟪vhatL3 iv (l + 1) t, uT (vhatL3 iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ) ∧
      (∀ l < 3, ∀ w : Lp ℝ 2 (mu3 3), ‖vhatL3 iv (l + 1) t - w‖ ≤ Real.sqrt 2 * ((thetaOf iv (l + 1) : ℝ) / 2 ^ Q) →
        TMMemAt d.al[l]! t ⟪w, uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ) := by
  obtain ⟨hNZ, hlt, hdU0, -, -, -, -, -⟩ := classData_neps hd
  obtain ⟨hfa, hfal, hfnut, -, hfnutf, hfdu⟩ := classData_fields hd
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hNpos := frDen_posN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hu0 : (0 : ℤ) < cdUun iv L1 := lt_of_le_of_lt hdU0 hlt
  -- the facts from the enclosures, before abbreviating
  have hmU : TMMemAt (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) t
      ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ := vhat0_inner_memAtN3 h0 hC2 hF hL1 ht
  have hmE : TMMemAt (cdEN iv LE) t ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φE t)⟫_ℝ :=
    vhat0_inner_memAtN3 h0 hC2 hF hLE ht
  have huU := s3_lower_le_at hmU ht
  have eU1 : cdUun iv L1 = TM.lower (ctxOf iv) (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) := rfl
  rw [← eU1] at huU
  have hvx1 : 0 < ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hu0) hQ0) huU
  have hUt : (∑ j ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv 0 t j * φ1 t j) ≠ 0 := by
    intro h
    have e := s3_inner_vhat_vecN3 iv 0 t φ1
    rw [h, zero_div] at e
    linarith
  have hut := ut_enclN3 h0 hC2 hF hL1 hLE hNZ
  have hvec := ut_vecN3 iv t hUt hNpos (φE := φE)
  have hcl : ∀ l < 4, TMMemAt (cdClv iv L1 LE)[l]! t
      ⟪vhatL3 iv l t, uT (vhatL3 iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
        (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ := fun l hl => by
    have hm := s3_memAt_of_encl (cl_enclN3 h0 hC2 hF hL1 hLE hNZ hl) ht
    rw [← hvec, s3_inner_vhat_vecN3, div_eq_mul_one_div]
    exact hm
  have hnorm : ∀ g : ℝ → ℕ → ℝ, ∀ L : VT, VT.Encl (G2Num.L5.hQ iv) L (nSt iv) g →
      ‖embS3 (stE iv) (vecAt (nSt iv) g t)‖ ≤ (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q := fun g L hg => by
    rw [le_div_iff₀ hQ0, norm_embSN3 hst]
    show ‖(WithLp.toLp 2 (fun i : Fin (nSt iv) => g t i.val) : EuclideanSpace ℝ (Fin (nSt iv)))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact vnorm_ge hg ht
  have hutn := hnorm _ _ hut
  rw [hvec] at hutn
  have hx1n := hnorm φ1 L1 hL1
  have hxEn := hnorm φE LE hLE
  have hθ0 : 0 ≤ (thetaOf iv 0 : ℝ) := s3_theta_nonnegN3 hψ
  -- abbreviations
  set x1 := embS3 (stE iv) (vecAt (nSt iv) φ1 t) with hx1
  set xE := embS3 (stE iv) (vecAt (nSt iv) φE t) with hxE
  set v := vhatL3 iv 0 t with hv
  have heU : |⟪v, xE⟫_ℝ| ≤ ((cdEU iv LE : ℤ) : ℝ) / 2 ^ Q := by
    have hl := s3_lower_le_at hmE ht
    have hu := s3_le_upper_at hmE ht
    have hl2 : |TM.lower (ctxOf iv) (cdEN iv LE)| ≤ cdEU iv LE := by
      unfold cdEU; rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]; exact le_max_left _ _
    have hu2 : |TM.upper (ctxOf iv) (cdEN iv LE)| ≤ cdEU iv LE := by
      unfold cdEU; rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]; exact le_max_right _ _
    have hl3 : (|(TM.lower (ctxOf iv) (cdEN iv LE) : ℝ)|) ≤ (cdEU iv LE : ℝ) := by exact_mod_cast hl2
    have hu3 : (|(TM.upper (ctxOf iv) (cdEN iv LE) : ℝ)|) ≤ (cdEU iv LE : ℝ) := by exact_mod_cast hu2
    have hl4 := neg_abs_le (TM.lower (ctxOf iv) (cdEN iv LE) : ℝ)
    have hu4 := le_abs_self (TM.upper (ctxOf iv) (cdEN iv LE) : ℝ)
    have hl5 : -((cdEU iv LE : ℝ) / 2 ^ Q) ≤ ⟪v, xE⟫_ℝ := by
      rw [← neg_div]; exact le_trans (div_le_div_of_nonneg_right (by linarith) hQ0.le) hl
    have hu5 : ⟪v, xE⟫_ℝ ≤ (cdEU iv LE : ℝ) / 2 ^ Q :=
      le_trans hu (div_le_div_of_nonneg_right (by linarith) hQ0.le)
    exact abs_le.mpr ⟨hl5, hu5⟩
  have hsθ : ∀ (θ : ℤ) (L : VT) (y : Lp ℝ 2 (mu3 3)), 0 ≤ (θ : ℝ) → ‖y‖ ≤ (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q →
      Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) * ‖y‖ ≤ ((umul (umul sq2C θ) (vnorm (ctxOf iv) L) : ℤ) : ℝ) / 2 ^ Q := by
    intro θ L y hθ hy
    have hm1 := s3_sq2_le θ hθ
    have hm0 : 0 ≤ Real.sqrt 2 * (θ : ℝ) := mul_nonneg (Real.sqrt_nonneg 2) hθ
    have h2 := s3eps_umul_ge (umul sq2C θ) (vnorm (ctxOf iv) L)
    calc Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) * ‖y‖ = (Real.sqrt 2 * (θ : ℝ)) * ‖y‖ / 2 ^ Q := by ring
      _ ≤ (umul sq2C θ : ℝ) * ((vnorm (ctxOf iv) L : ℝ) / 2 ^ Q) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hy (norm_nonneg y) (le_trans hm0 hm1)) hQ0.le
      _ = (umul sq2C θ : ℝ) * (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hQ0.le
  -- (a) ‖uT(v, x1, xE)‖ ≤ nutf
  have ha : ‖uT v x1 xE‖ ≤ (d.nutf : ℝ) / 2 ^ Q := by rw [hfnutf]; exact hutn
  -- (b) the change to ψ
  have hdU : |⟪v, x1⟫_ℝ - ⟪ψ, x1⟫_ℝ| ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by
    unfold cdDU
    rw [← inner_sub_left]
    exact le_trans (abs_real_inner_le_norm _ _) (le_trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))
      (hsθ (thetaOf iv 0) L1 x1 hθ0 hx1n))
  have hdE : |⟪v, xE⟫_ℝ - ⟪ψ, xE⟫_ℝ| ≤ ((cdDE iv LE : ℤ) : ℝ) / 2 ^ Q := by
    unfold cdDE
    rw [← inner_sub_left]
    exact le_trans (abs_real_inner_le_norm _ _) (le_trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))
      (hsθ (thetaOf iv 0) LE xE hθ0 hxEn))
  have hud : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) hQ0
  have hdi : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) /
      (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) ≤ (cdDinv iv L1 : ℝ) / 2 ^ Q := by
    have h1 := SI.mem_div (SI.mem_pt (cdDU iv L1)) (SI.mem_pt (cdUun iv L1))
      (Or.inl (show (0 : ℤ) < (SI.pt (cdUun iv L1)).lo from hu0))
    have h2 := SI.mem_div h1 (SI.mem_sub (SI.mem_pt (cdUun iv L1)) (SI.mem_pt (cdDU iv L1)))
      (Or.inl (show (0 : ℤ) < (SI.sub (SI.pt (cdUun iv L1)) (SI.pt (cdDU iv L1))).lo by
        show (0 : ℤ) < cdUun iv L1 - cdDU iv L1; omega))
    have hdinvf : cdDinv = fun (iv : IvData) (L1 : VT) =>
        (SI.pt (cdDU iv L1) / SI.pt (cdUun iv L1) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1))).hi := rfl
    rw [congrFun (congrFun hdinvf iv) L1, le_div_iff₀ hQ0]
    simp only [s3_si_div, s3_si_sub]
    exact h2.2
  have hdqf : cdDq = fun (iv : IvData) (L1 LE : VT) =>
      (SI.pt (cdDE iv LE) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) +
        SI.pt (cdEU iv LE) * SI.pt (cdDU iv L1) * (SI.smulN 2 (SI.pt (cdUun iv L1)) + SI.pt (cdDU iv L1)) /
          SI.pt (cdUun iv L1) / SI.pt (cdUun iv L1) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) /
          (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1))).hi := rfl
  have hdq : ((cdDE iv LE : ℤ) : ℝ) / 2 ^ Q / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) /
      (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) +
      ((cdEU iv LE : ℤ) : ℝ) / 2 ^ Q * (((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) *
        (2 * (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) + ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) /
        (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) /
        (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) ≤ (cdDq iv L1 LE : ℝ) / 2 ^ Q := by
    have e := congrFun (congrFun (congrFun hdqf iv) L1) LE
    rw [e]
    exact s3_dq_gen _ _ _ _ hlt hu0
  have hchg := s3_uT_change v ψ x1 xE huU hdU hdE heU hud hdi hdq
  have hdi0 : (0 : ℝ) ≤ (cdDinv iv L1 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hdU0) hQ0.le)
      (div_pos (by exact_mod_cast hu0) hQ0).le) (by linarith)) hdi
  have hdq0 : (0 : ℝ) ≤ (cdDq iv L1 LE : ℝ) / 2 ^ Q := by
    refine le_trans ?_ hdq
    have hw : (0 : ℝ) < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by linarith
    have hdE0 : (0 : ℝ) ≤ ((cdDE iv LE : ℤ) : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) hdE
    have heU0 : (0 : ℝ) ≤ ((cdEU iv LE : ℤ) : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) heU
    have hdU0' : (0 : ℝ) ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdU0) hQ0.le
    have hu0' : (0 : ℝ) < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hu0) hQ0
    have hA := div_nonneg (div_nonneg hdE0 hw.le) hw.le
    have hB := div_nonneg (div_nonneg (div_nonneg (div_nonneg (mul_nonneg (mul_nonneg heU0 hdU0')
      (by linarith : (0 : ℝ) ≤ 2 * (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) + ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q))
      hu0'.le) hu0'.le) hw.le) hw.le
    linarith
  have hb : ‖uT ψ x1 xE - uT v x1 xE‖ ≤ (d.du : ℝ) / 2 ^ Q := by
    rw [hfdu]
    refine le_trans hchg ?_
    have h1 := s3eps_umul_ge (vnorm (ctxOf iv) LE) (cdDinv iv L1)
    have h2 := s3eps_umul_ge (vnorm (ctxOf iv) L1) (cdDq iv L1 LE)
    unfold cdDu
    push_cast
    rw [add_div]
    have k1 : ‖xE‖ * ((cdDinv iv L1 : ℝ) / 2 ^ Q) ≤ (umul (vnorm (ctxOf iv) LE) (cdDinv iv L1) : ℝ) / 2 ^ Q := by
      calc ‖xE‖ * ((cdDinv iv L1 : ℝ) / 2 ^ Q) ≤ (vnorm (ctxOf iv) LE : ℝ) / 2 ^ Q * ((cdDinv iv L1 : ℝ) / 2 ^ Q) :=
            mul_le_mul_of_nonneg_right hxEn hdi0
        _ = (vnorm (ctxOf iv) LE : ℝ) * (cdDinv iv L1 : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hQ0.le
    have k2 : ‖x1‖ * ((cdDq iv L1 LE : ℝ) / 2 ^ Q) ≤ (umul (vnorm (ctxOf iv) L1) (cdDq iv L1 LE) : ℝ) / 2 ^ Q := by
      calc ‖x1‖ * ((cdDq iv L1 LE : ℝ) / 2 ^ Q) ≤ (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q * ((cdDq iv L1 LE : ℝ) / 2 ^ Q) :=
            mul_le_mul_of_nonneg_right hx1n hdq0
        _ = (vnorm (ctxOf iv) L1 : ℝ) * (cdDq iv L1 LE : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h2 hQ0.le
    linarith
  -- (c) ‖uT(ψ, x1, xE)‖ ≤ nut
  have hc : ‖uT ψ x1 xE‖ ≤ (d.nut : ℝ) / 2 ^ Q := by
    have h1 := norm_sub_norm_le (uT ψ x1 xE) (uT v x1 xE)
    have ha' := ha
    have hb' := hb
    rw [hfnutf] at ha'
    rw [hfdu] at hb'
    rw [hfnut]; push_cast; rw [add_div]
    linarith
  -- (d) alf
  have hd' : ∀ l < 3, TMMemAt d.alf[l]! t ⟪vhatL3 iv (l + 1) t, uT v x1 xE⟫_ℝ := fun l hl => by
    rw [hfa]
    interval_cases l
    · rw [(s3_lit3_get _ _ _).1]; exact hcl 1 (by norm_num)
    · rw [(s3_lit3_get _ _ _).2.1]; exact hcl 2 (by norm_num)
    · rw [(s3_lit3_get _ _ _).2.2]; exact hcl 3 (by norm_num)
  refine ⟨ha, hb, hc, hd', ?_⟩
  -- (e) al
  intro l hl w hw
  have hal : d.al[l]! = TM.addball d.alf[l]! (cdRot iv L1 LE)[l]! := by
    rw [hfal, s3_range_map_get _ hl, hfa]
  rw [hal]
  have hv1 := vhatL_unitN3 h0 hC2 hF (k := l + 1) (by omega) ht
  have hθl : 0 ≤ (thetaOf iv (l + 1) : ℝ) := s3_theta_nonnegN3 hw
  have hnut0 : (0 : ℝ) ≤ ((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) := by
    have h1 := le_trans (norm_nonneg _) hc
    rw [hfnut] at h1
    have h2 := mul_nonneg h1 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have k1 : |⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ| * 2 ^ Q ≤
      (umul (umul sq2C (thetaOf iv (l + 1))) (vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE) : ℝ) := by
    have hc' := hc
    rw [hfnut] at hc'
    have hk : |⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ| ≤
        Real.sqrt 2 * ((thetaOf iv (l + 1) : ℝ) / 2 ^ Q) *
          (((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q) := by
      refine le_trans (abs_real_inner_le_norm _ _) (mul_le_mul ?_ hc' (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg 2) (div_nonneg hθl hQ0.le)))
      rw [norm_sub_rev]; exact hw
    have hm1 := s3_sq2_le (thetaOf iv (l + 1)) hθl
    have h3 := s3eps_umul_ge (umul sq2C (thetaOf iv (l + 1))) (vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE)
    calc |⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ| * 2 ^ Q ≤ Real.sqrt 2 * ((thetaOf iv (l + 1) : ℝ) / 2 ^ Q) *
          (((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q :=
          mul_le_mul_of_nonneg_right hk hQ0.le
      _ = Real.sqrt 2 * (thetaOf iv (l + 1) : ℝ) *
          ((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q := by
          field_simp
      _ ≤ (umul sq2C (thetaOf iv (l + 1)) : ℝ) *
          ((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 hnut0) hQ0.le
      _ ≤ _ := h3
  have k2 : |⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| * 2 ^ Q ≤ (cdDu iv L1 LE : ℝ) := by
    have hb' := hb
    rw [hfdu] at hb'
    have hk : |⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| ≤ (cdDu iv L1 LE : ℝ) / 2 ^ Q := by
      refine le_trans (abs_real_inner_le_norm _ _) ?_
      rw [hv1, one_mul]; exact hb'
    have h2 := mul_le_mul_of_nonneg_right hk hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hrot : |⟪w, uT ψ x1 xE⟫_ℝ - ⟪vhatL3 iv (l + 1) t, uT v x1 xE⟫_ℝ| * 2 ^ Q ≤ ((cdRot iv L1 LE)[l]! : ℝ) := by
    have e1 : ⟪w, uT ψ x1 xE⟫_ℝ - ⟪vhatL3 iv (l + 1) t, uT v x1 xE⟫_ℝ =
        ⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ + ⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have habs := abs_add_le (⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ) (⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ)
    rw [e1]
    unfold cdRot
    rw [s3_range_map_get _ hl]
    push_cast
    calc |⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ + ⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| * 2 ^ Q
        ≤ (|⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ| + |⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ|) * 2 ^ Q :=
          mul_le_mul_of_nonneg_right habs hQ0.le
      _ = |⟪w - vhatL3 iv (l + 1) t, uT ψ x1 xE⟫_ℝ| * 2 ^ Q +
          |⟪vhatL3 iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| * 2 ^ Q := by ring
      _ ≤ _ := add_le_add k1 k2
  have hmem := s3_memAt_addball_c (hd' l hl) hrot
  have e2 : ⟪vhatL3 iv (l + 1) t, uT v x1 xE⟫_ℝ + (⟪w, uT ψ x1 xE⟫_ℝ - ⟪vhatL3 iv (l + 1) t, uT v x1 xE⟫_ℝ) =
      ⟪w, uT ψ x1 xE⟫_ℝ := by ring
  rw [e2] at hmem
  exact hmem

end G2Num.Cert5c
