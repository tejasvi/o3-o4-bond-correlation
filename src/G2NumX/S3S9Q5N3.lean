/-
G2NumX.S3S9Q5N3 (kernel-only; generated from G2NumX.S3S9Q5M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S9Q5M used by S10. Hand blocks
scripts/n3s10hand/S3S9Q5N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S9Q5M.
-/
import G2NumX.S3S9Q5M
import G2NumX.S3S9UtN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- Q5 is a contraction on H -/
theorem s3_Q5_norm_leN3 {J : ℝ} {y : Lp ℝ 2 (mu3 3)} (hJ : 0 < J) (hy : y ∈ Hinv 3) : ‖Q5 3 J y‖ ≤ ‖y‖ := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hdec := decomp_H J y hy
  have horth : ⟪∑ j ∈ Finset.range 4, ⟪dPhi (S0op 3 J) j, y⟫_ℝ • dPhi (S0op 3 J) j, Q5 3 J y⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [real_inner_smul_left, inner_dPhi_Q5 hN hJ j (Finset.mem_range.mp hj), mul_zero]
  have h := norm_add_sq_real (∑ j ∈ Finset.range 4, ⟪dPhi (S0op 3 J) j, y⟫_ℝ • dPhi (S0op 3 J) j) (Q5 3 J y)
  rw [horth, mul_zero, add_zero, ← hdec] at h
  have h2 : ‖Q5 3 J y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg ‖∑ j ∈ Finset.range 4, ⟪dPhi (S0op 3 J) j, y⟫_ℝ • dPhi (S0op 3 J) j‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- Q5 kills φ_1, ..., φ_4 -/
theorem s3_Q5_dPhiN3 {J : ℝ} (hJ : 0 < J) {j : ℕ} (hj : j < 4) : Q5 3 J (dPhi (S0op 3 J) j) = 0 := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hg := S0op_good hN hJ
  have hdec := decomp_H J (dPhi (S0op 3 J) j) (dPhi_mem hN hJ j)
  rcases dPhi_unit_or_zero _ hg j with h0 | h1
  · rw [h0, map_zero]
  · have hs : ∑ k ∈ Finset.range 4, ⟪dPhi (S0op 3 J) k, dPhi (S0op 3 J) j⟫_ℝ • dPhi (S0op 3 J) k =
        dPhi (S0op 3 J) j := by
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, h1, one_pow, one_smul]
      · intro k _ hkj; rw [dPhi_orth hN hJ k j hkj, zero_smul]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [hs] at hdec
    have h2 : Q5 3 J (dPhi (S0op 3 J) j) =
        dPhi (S0op 3 J) j + Q5 3 J (dPhi (S0op 3 J) j) - dPhi (S0op 3 J) j := by abel
    rw [← hdec, sub_self] at h2
    exact h2

theorem proj_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {L1 LE : VT}
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ1)
    (hLE : VT.Encl (G2Num.L5.hQ iv) LE (nSt iv) φE) (hNZ : TM.rangeNZ (ctxOf iv) (cdU iv L1) = true) :
    VT.Encl (G2Num.L5.hQ iv) (cdProj iv L1 LE) (nSt iv) (fun t i =>
      utFn iv φ1 φE t i - clFn iv φ1 φE 0 t * (1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) * G2Num.S3L.vFn iv 0 t i -
        clFn iv φ1 φE 1 t * (1 / Real.sqrt (dotR (vFr iv 1 t) (vFr iv 1 t))) * G2Num.S3L.vFn iv 1 t i -
        clFn iv φ1 φE 2 t * (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t))) * G2Num.S3L.vFn iv 2 t i -
        clFn iv φ1 φE 3 t * (1 / Real.sqrt (dotR (vFr iv 3 t) (vFr iv 3 t))) * G2Num.S3L.vFn iv 3 t i) := by
  rw [cdProj_eq]
  have hut := ut_enclN3 h0 hC2 hF hL1 hLE hNZ
  have hA : ∀ l < 4, VT.Encl (G2Num.L5.hQ iv)
      (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[l]! (nrm2Of iv l)) (VFOf iv)[l]!) (nSt iv)
      (fun t i => clFn iv φ1 φE l t * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) * G2Num.S3L.vFn iv l t i) :=
    fun l hl => encl_vsmul (TM.encl_mul (cl_enclN3 h0 hC2 hF hL1 hLE hNZ hl) (nrm2_enclN3 h0 hC2 hF hl))
      (G2S4a.Cert.frame_enclN3 iv hC2.1 l hl)
  exact VT.encl_sub (VT.encl_sub (VT.encl_sub (VT.encl_sub hut (hA 0 (by norm_num))) (hA 1 (by norm_num)))
    (hA 2 (by norm_num))) (hA 3 (by norm_num))

/-- an embedded frame-coordinate vector: embS3 (c (1/|v_l|) v_l) = c v̂_l -/
theorem s3_embS_vhatN3 (iv : IvData) (l : ℕ) (t c : ℝ) :
    embS3 (stE iv) (vecAt (nSt iv) (fun _t' i => c * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) *
      G2Num.S3L.vFn iv l t i) t) = c • vhatL3 iv l t := by
  unfold vhatL3
  rw [← embS_smulN3]
  congr 1
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  show c * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) * G2Num.S3L.vFn iv l t i.val =
    c * (vFr iv l t i / normR (vFr iv l t))
  rw [show normR (vFr iv l t) = Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) from rfl,
    show vFr iv l t i = G2Num.S3L.vFn iv l t i.val from rfl]
  ring

/-- the norm of an embedded enclosed vector -/
theorem s3_embS_norm_leN3 (iv : IvData) {g : ℝ → ℕ → ℝ} {L : VT} (hg : VT.Encl (G2Num.L5.hQ iv) L (nSt iv) g)
    {t : ℝ} (ht : InI iv t) : ‖embS3 (stE iv) (vecAt (nSt iv) g t)‖ ≤ (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [le_div_iff₀ hQ0, norm_embSN3 hst]
  show ‖(WithLp.toLp 2 (fun i : Fin (nSt iv) => g t i.val) : EuclideanSpace ℝ (Fin (nSt iv)))‖ * 2 ^ Q ≤ _
  rw [norm_toLp_eq]; exact vnorm_ge hg ht

/-- **the Q5 bound of a class** (stage 9): ‖Q5 uT(ψ, x1, xE)‖ ≤ q5 for ψ within √2 θ0 of v̂0, from the frame's Gram deviation and
the sine forms of the single-mode angles (S6) -/
theorem class_q5N3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) (hA : angleOk iv = true)
    {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ1)
    (hLE : VT.Encl (G2Num.L5.hQ iv) LE (nSt iv) φE) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 3))
    (hψ : ‖vhatL3 iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL3 iv l t - ⟪phi 3 (J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) :
    ‖Q5 3 (J0F iv + t) (uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t)))‖ ≤
      (d.q5 : ℝ) / 2 ^ Q := by
  obtain ⟨hNZ, hlt, hdU0, -, -, -, -, -⟩ := classData_neps hd
  obtain ⟨-, -, -, hfq5, hfnutf, hfdu⟩ := classData_fields hd
  obtain ⟨hua, hub, -, -, -⟩ := class_utN3 h0 hC2 hF hd hL1 hLE ht ψ hψ
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_absN3 iv hC (inI_absN3 iv hC ht)
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hNpos := frDen_posN3 h0 hC2 hF (k := 0) (by norm_num) ht
  have hu0 : (0 : ℤ) < cdUun iv L1 := lt_of_le_of_lt hdU0 hlt
  -- U ≠ 0 at t
  have hmU : TMMemAt (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) t
      ⟪vhatL3 iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ := vhat0_inner_memAtN3 h0 hC2 hF hL1 ht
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
  -- the projection vector
  have hvec := ut_vecN3 iv t hUt hNpos (φE := φE)
  have hutv : embS3 (stE iv) (vecAt (nSt iv) (utFn iv φ1 φE) t) = uT (vhatL3 iv 0 t)
      (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t)) := hvec
  have hcoef : ∀ l < 4, clFn iv φ1 φE l t = ⟪vhatL3 iv l t, uT (vhatL3 iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
      (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ := fun l hl => by
    rw [← hutv, s3_inner_vhat_vecN3, div_eq_mul_one_div]
    rfl
  have hpe := proj_enclN3 h0 hC2 hF hL1 hLE hNZ
  have hpn := s3_embS_norm_leN3 iv hpe ht
  have hpvec : embS3 (stE iv) (vecAt (nSt iv) (fun t i =>
      utFn iv φ1 φE t i - clFn iv φ1 φE 0 t * (1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) * G2Num.S3L.vFn iv 0 t i -
        clFn iv φ1 φE 1 t * (1 / Real.sqrt (dotR (vFr iv 1 t) (vFr iv 1 t))) * G2Num.S3L.vFn iv 1 t i -
        clFn iv φ1 φE 2 t * (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t))) * G2Num.S3L.vFn iv 2 t i -
        clFn iv φ1 φE 3 t * (1 / Real.sqrt (dotR (vFr iv 3 t) (vFr iv 3 t))) * G2Num.S3L.vFn iv 3 t i) t) =
      embS3 (stE iv) (vecAt (nSt iv) (utFn iv φ1 φE) t) - clFn iv φ1 φE 0 t • vhatL3 iv 0 t -
        clFn iv φ1 φE 1 t • vhatL3 iv 1 t - clFn iv φ1 φE 2 t • vhatL3 iv 2 t - clFn iv φ1 φE 3 t • vhatL3 iv 3 t := by
    rw [← s3_embS_vhatN3 iv 0 t, ← s3_embS_vhatN3 iv 1 t, ← s3_embS_vhatN3 iv 2 t, ← s3_embS_vhatN3 iv 3 t,
      ← embS_subN3, ← embS_subN3, ← embS_subN3, ← embS_subN3]
    rfl
  rw [hpvec, hutv] at hpn
  -- abbreviations
  set x1 := embS3 (stE iv) (vecAt (nSt iv) φ1 t) with hx1
  set xE := embS3 (stE iv) (vecAt (nSt iv) φE t) with hxE
  set u := uT (vhatL3 iv 0 t) x1 xE with hu
  have hx1H : x1 ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hxEH : xE ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have huT_H : ∀ φ : Lp ℝ 2 (mu3 3), uT φ x1 xE ∈ Hinv 3 := fun φ => by
    rw [s3_uT_eq]; exact (Hinv 3).sub_mem ((Hinv 3).smul_mem _ hxEH) ((Hinv 3).smul_mem _ hx1H)
  have hvH : ∀ l : ℕ, vhatL3 iv l t ∈ Hinv 3 := fun l => embS_mem_HinvN3 _ _
  -- Q5 of the frame vectors
  have hQv : ∀ l < 4, ‖Q5 3 (J0F iv + t) (vhatL3 iv l t)‖ ≤ (thetaOf iv l : ℝ) / 2 ^ Q := fun l hl => by
    have hphi : phi 3 (J0F iv + t) (l + 1) = dPhi (S0op 3 (J0F iv + t)) l := rfl
    have e : Q5 3 (J0F iv + t) (vhatL3 iv l t) = Q5 3 (J0F iv + t) (vhatL3 iv l t -
        ⟪phi 3 (J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (J0F iv + t) (l + 1)) := by
      rw [map_sub, map_smul, hphi, s3_Q5_dPhiN3 hJ hl, smul_zero, sub_zero]
    rw [e]
    refine le_trans (s3_Q5_norm_leN3 hJ ?_) (hsin l hl)
    rw [hphi]
    exact (Hinv 3).sub_mem (hvH l) ((Hinv 3).smul_mem _ (dPhi_mem hN hJ l))
  -- Q5 u
  have hdecomp : u = (u - clFn iv φ1 φE 0 t • vhatL3 iv 0 t - clFn iv φ1 φE 1 t • vhatL3 iv 1 t -
      clFn iv φ1 φE 2 t • vhatL3 iv 2 t - clFn iv φ1 φE 3 t • vhatL3 iv 3 t) +
      (clFn iv φ1 φE 0 t • vhatL3 iv 0 t + clFn iv φ1 φE 1 t • vhatL3 iv 1 t + clFn iv φ1 φE 2 t • vhatL3 iv 2 t +
        clFn iv φ1 φE 3 t • vhatL3 iv 3 t) := by abel
  have hpH : u - clFn iv φ1 φE 0 t • vhatL3 iv 0 t - clFn iv φ1 φE 1 t • vhatL3 iv 1 t -
      clFn iv φ1 φE 2 t • vhatL3 iv 2 t - clFn iv φ1 φE 3 t • vhatL3 iv 3 t ∈ Hinv 3 :=
    (Hinv 3).sub_mem ((Hinv 3).sub_mem ((Hinv 3).sub_mem ((Hinv 3).sub_mem (huT_H _) ((Hinv 3).smul_mem _ (hvH 0)))
      ((Hinv 3).smul_mem _ (hvH 1))) ((Hinv 3).smul_mem _ (hvH 2))) ((Hinv 3).smul_mem _ (hvH 3))
  have hQu : ‖Q5 3 (J0F iv + t) u‖ ≤ (vnorm (ctxOf iv) (cdProj iv L1 LE) : ℝ) / 2 ^ Q +
      (|clFn iv φ1 φE 0 t| * ((thetaOf iv 0 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 1 t| * ((thetaOf iv 1 : ℝ) / 2 ^ Q) +
        |clFn iv φ1 φE 2 t| * ((thetaOf iv 2 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 3 t| * ((thetaOf iv 3 : ℝ) / 2 ^ Q)) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    have k0 := le_trans (s3_Q5_norm_leN3 hJ hpH) hpn
    have q : ∀ l < 4, ‖clFn iv φ1 φE l t • Q5 3 (J0F iv + t) (vhatL3 iv l t)‖ ≤
        |clFn iv φ1 φE l t| * ((thetaOf iv l : ℝ) / 2 ^ Q) := fun l hl => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hQv l hl) (abs_nonneg _)
    have q0 := q 0 (by norm_num)
    have q1 := q 1 (by norm_num)
    have q2 := q 2 (by norm_num)
    have q3 := q 3 (by norm_num)
    have t1 := norm_add_le (Q5 3 (J0F iv + t) (u - clFn iv φ1 φE 0 t • vhatL3 iv 0 t - clFn iv φ1 φE 1 t • vhatL3 iv 1 t -
      clFn iv φ1 φE 2 t • vhatL3 iv 2 t - clFn iv φ1 φE 3 t • vhatL3 iv 3 t))
      (clFn iv φ1 φE 0 t • Q5 3 (J0F iv + t) (vhatL3 iv 0 t) + clFn iv φ1 φE 1 t • Q5 3 (J0F iv + t) (vhatL3 iv 1 t) +
        clFn iv φ1 φE 2 t • Q5 3 (J0F iv + t) (vhatL3 iv 2 t) + clFn iv φ1 φE 3 t • Q5 3 (J0F iv + t) (vhatL3 iv 3 t))
    have t2 := norm_add_le (clFn iv φ1 φE 0 t • Q5 3 (J0F iv + t) (vhatL3 iv 0 t) +
      clFn iv φ1 φE 1 t • Q5 3 (J0F iv + t) (vhatL3 iv 1 t) + clFn iv φ1 φE 2 t • Q5 3 (J0F iv + t) (vhatL3 iv 2 t))
      (clFn iv φ1 φE 3 t • Q5 3 (J0F iv + t) (vhatL3 iv 3 t))
    have t3 := norm_add_le (clFn iv φ1 φE 0 t • Q5 3 (J0F iv + t) (vhatL3 iv 0 t) +
      clFn iv φ1 φE 1 t • Q5 3 (J0F iv + t) (vhatL3 iv 1 t)) (clFn iv φ1 φE 2 t • Q5 3 (J0F iv + t) (vhatL3 iv 2 t))
    have t4 := norm_add_le (clFn iv φ1 φE 0 t • Q5 3 (J0F iv + t) (vhatL3 iv 0 t))
      (clFn iv φ1 φE 1 t • Q5 3 (J0F iv + t) (vhatL3 iv 1 t))
    linarith
  -- Σ |c_l| θ_l ≤ √(Σ c_l²) √(Σ θ_l²)
  have hθ : ∀ k < 4, 0 ≤ (thetaOf iv k : ℝ) := fun k hk => by
    have h1 := le_trans (norm_nonneg _) (hsin k hk)
    have h2 := mul_nonneg h1 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hcs : |clFn iv φ1 φE 0 t| * ((thetaOf iv 0 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 1 t| * ((thetaOf iv 1 : ℝ) / 2 ^ Q) +
      |clFn iv φ1 φE 2 t| * ((thetaOf iv 2 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 3 t| * ((thetaOf iv 3 : ℝ) / 2 ^ Q) ≤
      Real.sqrt (clFn iv φ1 φE 0 t ^ 2 + clFn iv φ1 φE 1 t ^ 2 + clFn iv φ1 φE 2 t ^ 2 + clFn iv φ1 φE 3 t ^ 2) *
        Real.sqrt (((thetaOf iv 0 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 1 : ℝ) / 2 ^ Q) ^ 2 +
          ((thetaOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 3 : ℝ) / 2 ^ Q) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l : Fin 4 => |clFn iv φ1 φE l t|)
      (fun l : Fin 4 => (thetaOf iv l : ℝ) / 2 ^ Q)
    simp only [Fin.sum_univ_four, sq_abs] at h1
    have h2 := Real.abs_le_sqrt h1
    rw [Real.sqrt_mul (by positivity)] at h2
    exact le_trans (le_abs_self _) h2
  -- Bessel for the frame
  have hG : ∀ a b : Fin 4, ⟪vhatL3 iv a t, vhatL3 iv b t⟫_ℝ = dotR (vhat iv a t) (vhat iv b t) := fun a b => by
    unfold vhatL3; rw [s3eps_inner_embS_embSN3]; rfl
  have hef' : Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4,
      (⟪vhatL3 iv a t, vhatL3 iv b t⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ (efOf iv : ℝ) / 2 ^ Q := by
    simp only [hG]; exact hef
  have hef0 : 0 ≤ (efOf iv : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) hef
  have hbes := s3_bessel_upper (fun a : Fin 4 => vhatL3 iv a t) _ hef' (by linarith) u
  simp only [Fin.sum_univ_four] at hbes
  have hc2 : clFn iv φ1 φE 0 t ^ 2 + clFn iv φ1 φE 1 t ^ 2 + clFn iv φ1 φE 2 t ^ 2 + clFn iv φ1 φE 3 t ^ 2 =
      ⟪vhatL3 iv ((0 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 + ⟪vhatL3 iv ((1 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 +
        ⟪vhatL3 iv ((2 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 + ⟪vhatL3 iv ((3 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 := by
    rw [hcoef 0 (by norm_num), hcoef 1 (by norm_num), hcoef 2 (by norm_num), hcoef 3 (by norm_num)]; rfl
  rw [← hc2] at hbes
  -- thq
  have hAo : (efOf iv : ℝ) / 2 ^ Q < 1 / 2 := by
    rw [div_lt_iff₀ hQ0]
    have h2 : ((2 * efOf iv : ℤ) : ℝ) < ((SQ : ℤ) : ℝ) := by exact_mod_cast s3_angle_ef hA
    push_cast at h2; rw [SQ_cast] at h2; linarith
  have hthq := s3_thq_ge hA hθ
  have hs1 : 0 < Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + (efOf iv : ℝ) / 2 ^ Q) ≤ 1 / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) := by
    rw [le_div_iff₀ hs1, ← Real.sqrt_mul (by linarith)]
    calc Real.sqrt ((1 + (efOf iv : ℝ) / 2 ^ Q) * (1 - (efOf iv : ℝ) / 2 ^ Q)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (s3_one_add_mul_one_sub _)
      _ = 1 := Real.sqrt_one
  have hthq0 : 0 ≤ (thqOf iv : ℝ) / 2 ^ Q := le_trans (div_nonneg (Real.sqrt_nonneg _) hs1.le) hthq
  have hua' : ‖u‖ ≤ (vnorm (ctxOf iv) (cdUt iv L1 LE) : ℝ) / 2 ^ Q := by rw [← hfnutf]; exact hua
  have hthsum : |clFn iv φ1 φE 0 t| * ((thetaOf iv 0 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 1 t| * ((thetaOf iv 1 : ℝ) / 2 ^ Q) +
      |clFn iv φ1 φE 2 t| * ((thetaOf iv 2 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 3 t| * ((thetaOf iv 3 : ℝ) / 2 ^ Q) ≤
      (umul (thqOf iv) (vnorm (ctxOf iv) (cdUt iv L1 LE)) : ℝ) / 2 ^ Q := by
    set Sθ := Real.sqrt (((thetaOf iv 0 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 1 : ℝ) / 2 ^ Q) ^ 2 +
      ((thetaOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 3 : ℝ) / 2 ^ Q) ^ 2) with hSθ
    have hSθ0 : 0 ≤ Sθ := Real.sqrt_nonneg _
    have h1 := s3eps_umul_ge (thqOf iv) (vnorm (ctxOf iv) (cdUt iv L1 LE))
    calc _ ≤ _ * Sθ := hcs
      _ ≤ (Real.sqrt (1 + (efOf iv : ℝ) / 2 ^ Q) * ‖u‖) * Sθ := mul_le_mul_of_nonneg_right hbes hSθ0
      _ ≤ (1 / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) * ‖u‖) * Sθ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)) hSθ0
      _ = ‖u‖ * (Sθ / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q)) := by ring
      _ ≤ (vnorm (ctxOf iv) (cdUt iv L1 LE) : ℝ) / 2 ^ Q * ((thqOf iv : ℝ) / 2 ^ Q) :=
          mul_le_mul hua' hthq (div_nonneg hSθ0 hs1.le) (le_trans (norm_nonneg _) hua')
      _ = (thqOf iv : ℝ) * (vnorm (ctxOf iv) (cdUt iv L1 LE) : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hQ0.le
  -- the change to ψ
  have hQd : ‖Q5 3 (J0F iv + t) (uT ψ x1 xE) - Q5 3 (J0F iv + t) u‖ ≤ (cdDu iv L1 LE : ℝ) / 2 ^ Q := by
    rw [← map_sub]
    refine le_trans (s3_Q5_norm_leN3 hJ ((Hinv 3).sub_mem (huT_H _) (huT_H _))) ?_
    rw [← hfdu]; exact hub
  have htri := norm_sub_norm_le (Q5 3 (J0F iv + t) (uT ψ x1 xE)) (Q5 3 (J0F iv + t) u)
  rw [hfq5]
  push_cast
  rw [add_div, add_div]
  linarith

end G2Num.Cert5c
