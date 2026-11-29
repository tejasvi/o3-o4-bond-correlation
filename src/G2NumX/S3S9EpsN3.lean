/-
G2NumX.S3S9EpsN3 (kernel-only; generated from G2NumX.S3S9EpsM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S9EpsM used by S10. Hand blocks
scripts/n3s10hand/S3S9EpsN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S9EpsM.
-/
import G2NumX.S3S9EpsM
import G2NumX.S3S8IterN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem frDen_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) :=
  (G2S4a.Cert.S1_frame2_of_vtmv2N3 h0 iv hC2 hF k hk).1

theorem nrm2_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl (G2Num.L5.hQ iv) (nrm2Of iv k) (fun t => 1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t))) :=
  TM.encl_invsqrt (hF_nonneg iv) (frDen_enclN3 h0 hC2 hF hk) (rangePos_frDen hF hk)

theorem sq0_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) :
    TM.Encl (G2Num.L5.hQ iv) (sq0Of iv) (fun t => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) :=
  TM.encl_sqrt (hF_nonneg iv) (frDen_enclN3 h0 hC2 hF (by norm_num))
    (lt_of_lt_of_le (by positivity) (rangePos_frDen hF (k := 0) (by norm_num)))

/-- the frame vector 0 is nonzero on the interval -/
theorem frDen_posN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4)
    {t : ℝ} (ht : InI iv t) : 0 < dotR (vFr iv k t) (vFr iv k t) := by
  have hm := (TM.mem_range (frDen_enclN3 h0 hC2 hF hk) ht).1
  have hr := rangePos_frDen hF hk
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 : (0 : ℝ) < ((TM.range (ctxOf iv) (frDen iv k)).lo : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hr
  have h3 : (0 : ℝ) < dotR (vFr iv k t) (vFr iv k t) * 2 ^ Q := lt_of_lt_of_le h2 hm
  exact (mul_pos_iff_of_pos_right hQ0).mp h3

theorem s3eps_inner_embS_embSN3 (iv : IvData) (a b : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪embS3 (stE iv) a, embS3 (stE iv) b⟫_ℝ = ∑ i, a i * b i := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  conv_lhs => rw [show embS3 (stE iv) a = ∑ i, a i • eS3 (stE iv i) from rfl]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_eS_embSN3 hst]

/-- the frame-0 inner product of an embedded cut vector -/
theorem inner_vhat0N3 (iv : IvData) (t : ℝ) (y : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪vhatL3 iv 0 t, embS3 (stE iv) y⟫_ℝ = ∑ i, vhat iv 0 t i * y i := by
  unfold vhatL3; rw [s3eps_inner_embS_embSN3]

theorem embS_subN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a b : EuclideanSpace ℝ (Fin m)) :
    embS3 st (a - b) = embS3 st a - embS3 st b := by
  unfold embS3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, sub_smul]

/-- **the eps bound of a class**: for a class whose L1 encloses φ, at t of the interval and every ψ within √2 θ_0 of v̂_0 -/
theorem class_epsN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {s : ItSt}
    {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ) {t : ℝ} (ht : InI iv t)
    (ψ : Lp ℝ 2 (mu3 3)) (hψ : ‖vhatL3 iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ((cdUun iv L1 - cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q ≤ ⟪ψ, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ ∧
      ‖eT ψ (embS3 (stE iv) (vecAt (nSt iv) φ t))‖ ≤ (d.neps : ℝ) / 2 ^ Q := by
  obtain ⟨hNZ, hlt, hdU0, hneps, -, -, -, -⟩ := classData_neps hd
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  set n := nSt iv with hn
  set y : EuclideanSpace ℝ (Fin n) := vecAt n φ t with hy
  set x := embS3 (stE iv) y with hx
  set Nv := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNv'
  have hNv : 0 < Nv := Real.sqrt_pos.mpr (frDen_posN3 h0 hC2 hF (k := 0) (by norm_num) ht)
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) hψ
    have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 hsq2) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  -- the frame vector, U and the products
  have hVF := G2S4a.Cert.frame_enclN3 iv hC2.1 0 (by norm_num)
  have hU : TM.Encl (G2Num.L5.hQ iv) (cdU iv L1) (fun t => ∑ i ∈ Finset.range n, G2Num.S3L.vFn iv 0 t i * φ t i) :=
    encl_vdot hVF hL1
  set Uv := ∑ i ∈ Finset.range n, G2Num.S3L.vFn iv 0 t i * φ t i with hUv
  have ha : ⟪vhatL3 iv 0 t, x⟫_ℝ = Uv / Nv := by
    rw [hx, inner_vhat0N3, hUv, Finset.sum_div, Finset.sum_range (fun i => G2Num.S3L.vFn iv 0 t i * φ t i / Nv)]
    refine Finset.sum_congr rfl (fun (i : Fin n) _ => ?_)
    show vFr iv 0 t i / normR (vFr iv 0 t) * φ t i.val = G2Num.S3L.vFn iv 0 t i.val * φ t i.val / Nv
    rw [show normR (vFr iv 0 t) = Nv from rfl, div_mul_eq_mul_div]
    rfl
  have hUN := TM.lower_le (TM.encl_mul hU (nrm2_enclN3 h0 hC2 hF (k := 0) (by norm_num))) ht
  have hu : ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q ≤ ⟪vhatL3 iv 0 t, x⟫_ℝ := by
    rw [ha, div_le_iff₀ hQ0]
    have e : Uv / Nv = Uv * (1 / Nv) := by ring
    rw [e]; exact hUN
  -- the norm of x and dU
  have hxn : ‖x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) L1 : ℝ) := by
    have h := vnorm_ge hL1 ht
    rw [hx, norm_embSN3 hst, hy]
    show ‖(WithLp.toLp 2 (fun i : Fin n => φ t i.val) : EuclideanSpace ℝ (Fin n))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact h
  have hs2 := s3eps_sq2C_ge
  have hm1 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (umul sq2C (thetaOf iv 0) : ℝ) := by
    have h1 := s3eps_umul_ge sq2C (thetaOf iv 0)
    have h2 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := by
      calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q = (Real.sqrt 2 * 2 ^ Q) * (thetaOf iv 0 : ℝ) := by ring
        _ ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := mul_le_mul_of_nonneg_right hs2 hθ
    calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact h2
      _ ≤ _ := h1
  have hm0 : 0 ≤ Real.sqrt 2 * (thetaOf iv 0 : ℝ) := mul_nonneg hsq2.le hθ
  have hxq : ‖x‖ ≤ (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hxn
  have hdUge : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by
    have h2 := s3eps_umul_ge (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) L1)
    unfold cdDU
    calc Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ = (Real.sqrt 2 * (thetaOf iv 0 : ℝ)) * ‖x‖ / 2 ^ Q := by ring
      _ ≤ (umul sq2C (thetaOf iv 0) : ℝ) * ((vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hxq (norm_nonneg x) (le_trans hm0 hm1)) hQ0.le
      _ = (umul sq2C (thetaOf iv 0) : ℝ) * (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ (umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) L1) : ℝ) / 2 ^ Q := div_le_div_of_nonneg_right h2 hQ0.le
  have hd : ‖vhatL3 iv 0 t - ψ‖ * ‖x‖ ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg x)) hdUge
  have hud : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) hQ0
  obtain ⟨hb, hpert⟩ := eT_perturb (vhatL3 iv 0 t) ψ x hd hu hud
  refine ⟨by push_cast; rw [sub_div]; exact hb, ?_⟩
  -- ‖eT(v̂0, x)‖ from the eps vector
  have hdU0r : (0 : ℝ) ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdU0) hQ0.le
  have ha0 : 0 < Uv / Nv := by rw [← ha]; linarith
  have hU0 : 0 < Uv := (div_pos_iff_of_pos_right hNv).mp ha0
  have hiu := TM.encl_mul (sq0_enclN3 h0 hC2 hF) (TM.encl_inv (hF_nonneg iv) hU (rangeNZ_spec hNZ))
  have heps := VT.encl_sub (encl_vsmul hiu hL1) (encl_vsmul (nrm2_enclN3 h0 hC2 hF (k := 0) (by norm_num)) hVF)
  have hepsn := vnorm_ge heps ht
  have hev : ‖eT (vhatL3 iv 0 t) x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) := by
    refine le_trans (le_of_eq ?_) hepsn
    rw [eT_eq _ x (by rw [ha]; exact ha0.ne'), ha]
    have e : (Uv / Nv)⁻¹ • x - vhatL3 iv 0 t = embS3 (stE iv)
        (WithLp.toLp 2 (fun i : Fin n => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / Uv) * φ t i.val -
          1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t i.val)) := by
      rw [hx, ← embS_smulN3, show vhatL3 iv 0 t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv 0 t)) from rfl, ← embS_subN3]
      congr 1
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      show (Uv / Nv)⁻¹ * φ t i.val - vFr iv 0 t i / normR (vFr iv 0 t) = Nv * (1 / Uv) * φ t i.val -
        1 / Nv * G2Num.S3L.vFn iv 0 t i.val
      rw [show normR (vFr iv 0 t) = Nv from rfl, show vFr iv 0 t i = G2Num.S3L.vFn iv 0 t i.val from rfl]
      field_simp
    rw [e, norm_embSN3 hst, norm_toLp_eq n (fun j => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / Uv) * φ t j -
      1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j)]
  -- dinv
  have hu0 : (0 : ℤ) < cdUun iv L1 := lt_of_le_of_lt hdU0 hlt
  have hdinv : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) /
      (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (cdDinv iv L1 : ℝ) := by
    have h1 := SI.mem_div (SI.mem_pt (cdDU iv L1)) (SI.mem_pt (cdUun iv L1))
      (Or.inl (show (0 : ℤ) < (SI.pt (cdUun iv L1)).lo from hu0))
    have h2 := SI.mem_div h1 (SI.mem_sub (SI.mem_pt (cdUun iv L1)) (SI.mem_pt (cdDU iv L1)))
      (Or.inl (show (0 : ℤ) < (SI.sub (SI.pt (cdUun iv L1)) (SI.pt (cdDU iv L1))).lo by
        show (0 : ℤ) < cdUun iv L1 - cdDU iv L1; omega))
    exact h2.2
  set u := ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q with hu'
  set dU := ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q with hdU'
  have hw : 0 < u - dU := by linarith
  have hupos : 0 < u := by linarith
  have hterm : ‖x‖ * (dU / (u * (u - dU))) ≤ (umul (vnorm (ctxOf iv) L1) (cdDinv iv L1) : ℝ) / 2 ^ Q := by
    have h1 := s3eps_umul_ge (vnorm (ctxOf iv) L1) (cdDinv iv L1)
    have e : dU / (u * (u - dU)) = dU / u / (u - dU) := (div_div dU u (u - dU)).symm
    have hq0 : 0 ≤ dU / u / (u - dU) := div_nonneg (div_nonneg hdU0r hupos.le) hw.le
    have hdq : dU / u / (u - dU) ≤ (cdDinv iv L1 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hdinv
    rw [e]
    calc ‖x‖ * (dU / u / (u - dU)) ≤ ((vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q) * ((cdDinv iv L1 : ℝ) / 2 ^ Q) :=
          mul_le_mul hxq hdq hq0 (le_trans (norm_nonneg x) hxq)
      _ = (vnorm (ctxOf iv) L1 : ℝ) * (cdDinv iv L1 : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hQ0.le
  have hlast : ‖vhatL3 iv 0 t - ψ‖ ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
    refine le_trans hψ ?_
    calc Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) = Real.sqrt 2 * (thetaOf iv 0 : ℝ) / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hm1 hQ0.le
  have hev' : ‖eT (vhatL3 iv 0 t) x‖ ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ0]; exact hev
  rw [hneps]
  push_cast
  calc ‖eT ψ x‖ ≤ ‖eT (vhatL3 iv 0 t) x‖ + ‖x‖ * (dU / (u * (u - dU))) + ‖vhatL3 iv 0 t - ψ‖ := hpert
    _ ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) / 2 ^ Q + (umul (vnorm (ctxOf iv) L1) (cdDinv iv L1) : ℝ) / 2 ^ Q +
        (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by linarith
    _ = _ := by ring

end G2Num.Cert5c
