/-
G2NumX.S3S10As4N3 (kernel-only; generated from G2NumX.S3S10As4M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10As4M used by S10. Hand blocks
scripts/n3s10hand/S3S10As4N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10As4M.
-/
import G2NumX.S3S10As4M
import G2NumX.S3S10As3N3F

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the final data of a class (d0 from classDataOf with L1 = s.1[p]) from its package -/
theorem s3_cls_finN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) (hA : angleOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t)
    (hS6 : ∀ l < 4, ‖vhatL3 iv l t - sigF3 iv l t • phi 3 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL3 iv l t - ⟪phi 3 (J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q)
    {etav av amv : Int} {typ p : ℕ} {LEv : VT} {d0 : CData} (hcd : classDataOf iv s (typ, p, s.1[p]!, LEv) = some d0)
    (ty : EType) (i : ℕ) (hpo : posOf ty i = p)
    (hP : s3_pkgN3 iv t ty i s.1[p]! LEv (s3_devN3F iv s data0 av amv typ p).1 (s3_devN3F iv s data0 av amv typ p).2
      (s3_nfzN3F iv s data0 typ + s3_etadN3F iv s data0 etav av amv typ p)
      (s3_tfzN3F iv s data0 typ + s3_etadN3F iv s data0 etav av amv typ p)) :
    (∀ l < 3, TMMemAt (d0.al.map (fun a => TM.addball a (s3_tfzN3F iv s data0 d0.typ +
      s3_etadN3F iv s data0 etav av amv d0.typ d0.pos)))[l]! t (sigF3 iv 0 t * sigF3 iv (l + 1) t * ahat 3 (J0F iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0F iv + t) ty i‖ ≤
      ((d0.nut + s3_nfzN3F iv s data0 d0.typ + s3_etadN3F iv s data0 etav av amv d0.typ d0.pos : ℤ) : ℝ) / 2 ^ Q ∧
    ‖epsL 3 (J0F iv + t) ty i‖ ≤ (((if d0.pos == II + 1 then geoOfF iv s data0 (II + 1)
      else min d0.neps (geoOfF iv s data0 d0.pos)) + dyOfF iv s data0 : ℤ) : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) ty i)‖ ≤
      ((d0.q5 + s3_nfzN3F iv s data0 d0.typ + s3_etadN3F iv s data0 etav av amv d0.typ d0.pos : ℤ) : ℝ) / 2 ^ Q ∧
    (∃ u : Lp ℝ 2 (mu3 3), (∀ l < 3, TMMemAt d0.alf[l]! t ⟪vhatL3 iv (l + 1) t, u⟫_ℝ) ∧ ‖u‖ ≤ (d0.nutf : ℝ) / 2 ^ Q ∧
      ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) - u‖ ≤
        ((d0.du + s3_nfzN3F iv s data0 d0.typ + s3_etadN3F iv s data0 etav av amv d0.typ d0.pos : ℤ) : ℝ) / 2 ^ Q) ∧
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VT.Encl (G2Num.L5.hQ iv) d0.L1 (nSt iv) φ1 ∧
      VT.Encl (G2Num.L5.hQ iv) d0.LE (nSt iv) φE ∧
      ‖μ • L1 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((umul (s3_devN3F iv s data0 av amv d0.typ d0.pos).1 (vnorm (ctxOf iv) d0.L1) : ℤ) : ℝ) / 2 ^ Q ∧
      ‖μ • LE 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((umul (s3_devN3F iv s data0 av amv d0.typ d0.pos).2 (vnorm (ctxOf iv) d0.L1) : ℤ) : ℝ) / 2 ^ Q := by
  obtain ⟨-, hlt, -, -, htyp, hpos, hL1e, hLEe⟩ := classData_neps hcd
  rw [htyp, hpos, hL1e, hLEe]
  obtain ⟨φ1, φE, μ, hE1, hEE, hμ, hd1, hd2, hnf, htf⟩ := hP
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := pos_of_absN3 iv hC2.1 (inI_absN3 iv hC2.1 ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hal, hnut, hq5, hblk⟩ := s3_finN3 h0 hC2 hF hA hcd ht hS6 hef hsin ty i hE1 hEE hnf htf
  have hk : (p < II + 1 ∧ pos ty i = p) ∨ (p = II + 1 ∧ II + 1 ≤ pos ty i) := by unfold posOf at hpo; omega
  have hne := s3_nepsN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hcd hk
  have hψ1 : ‖sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, show |sigF3 iv 0 t| = 1 by unfold sigF3 sgnR; split_ifs <;> norm_num, one_mul]
    exact dPhi_unit_of_pos _ (S0op_good hN hJ) 0 (lam1_pos hN hJ)
  obtain ⟨hU, -⟩ := class_epsN3 h0 hC2 hF hcd hE1 ht _ (hS6 0 (by norm_num))
  have hx1 : 0 < ‖vecAt (nSt iv) φ1 t‖ := by
    rw [← norm_embSN3 hst]
    have h1 : (0 : ℝ) < ((cdUun iv s.1[p]! - cdDU iv s.1[p]! : ℤ) : ℝ) / 2 ^ Q :=
      div_pos (by exact_mod_cast sub_pos.mpr hlt) hQ0
    have h2 := real_inner_le_norm (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
    rw [hψ1, one_mul] at h2; linarith
  have hxV := s3_embS_norm_leN3 iv hE1 ht
  rw [norm_embSN3 hst] at hxV
  have hrad : ∀ (A : ℤ) (y : ℝ), 0 ≤ y → y ≤ (A : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ →
      y ≤ (umul A (vnorm (ctxOf iv) s.1[p]!) : ℝ) / 2 ^ Q := fun A y hy0 hy => by
    have hA : 0 ≤ (A : ℝ) / 2 ^ Q := le_of_mul_le_mul_right (by rw [zero_mul]; exact le_trans hy0 hy) hx1
    exact s3_rel_umul (by have := mul_nonneg hA hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this) hxV hy
  have e : (if p == II + 1 then geoOfF iv s data0 (II + 1) else min d0.neps (geoOfF iv s data0 p)) =
      (if p = II + 1 then geoOfF iv s data0 (II + 1) else min d0.neps (geoOfF iv s data0 p)) := by
    by_cases hpl : p = II + 1 <;> simp [hpl]
  refine ⟨hal, by rw [add_assoc]; exact hnut, by rw [e]; exact hne, by rw [add_assoc]; exact hq5, ?_, μ, φ1, φE, hμ, hE1,
    hEE, hrad _ _ (norm_nonneg _) hd1, hrad _ _ (norm_nonneg _) hd2⟩
  obtain ⟨u, h1, h2, h3⟩ := hblk
  exact ⟨u, h1, h2, by rw [add_assoc]; exact h3⟩

/-- **the final data of every class of dataFOfF** at t, for every type and distance it stands for -/
theorem s3_clsN3F (h0 : stmt_S0_vtmv2_3) (hhz : stmt_S10_horiz_3F) {iv : IvData} (hC2 : HypC2_3 iv) (hX : XOKF iv)
    (hv : verdictOfF iv = true) (hF : frameOk iv = true) (hA : angleOk iv = true) (htc : (tcC iv).ok = true)
    (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s) {data0 : Array CData}
    (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (hvn : vertNormOkF iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {etav av amv : Int}
    (hdf : deepFoldOfF iv s data0 = some (etav, av, amv)) (hav : 0 < av) (hamv : 0 < amv)
    (hdeep : ∃ a am' η, deepOfF iv s data0 (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am') {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t)
    (hS6 : ∀ l < 4, ‖vhatL3 iv l t - sigF3 iv l t • phi 3 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL3 iv l t - ⟪phi 3 (J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q)
    (hw1 : ∀ l < 3, ‖sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2)‖ = 1)
    {dF : CData} (hdF : dF ∈ dataFOfF iv s data0 etav av amv) (ty : EType) (i : ℕ) (hty : typOf ty = dF.typ)
    (hpo : posOf ty i = dF.pos) :
    (∀ l < 3, TMMemAt dF.al[l]! t (sigF3 iv 0 t * sigF3 iv (l + 1) t * ahat 3 (J0F iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0F iv + t) ty i‖ ≤ (dF.nut : ℝ) / 2 ^ Q ∧ ‖epsL 3 (J0F iv + t) ty i‖ ≤ (dF.neps : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) ty i)‖ ≤ (dF.q5 : ℝ) / 2 ^ Q ∧
    (∃ u : Lp ℝ 2 (mu3 3), (∀ l < 3, TMMemAt dF.alf[l]! t ⟪vhatL3 iv (l + 1) t, u⟫_ℝ) ∧ ‖u‖ ≤ (dF.nutf : ℝ) / 2 ^ Q ∧
      ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) - u‖ ≤
        (dF.dB : ℝ) / 2 ^ Q) ∧
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VT.Encl (G2Num.L5.hQ iv) dF.L1 (nSt iv) φ1 ∧
      VT.Encl (G2Num.L5.hQ iv) dF.LE (nSt iv) φE ∧
      ‖μ • L1 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((umul (s3_devN3F iv s data0 av amv dF.typ dF.pos).1 (vnorm (ctxOf iv) dF.L1) : ℤ) : ℝ) / 2 ^ Q ∧
      ‖μ • LE 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((umul (s3_devN3F iv s data0 av amv dF.typ dF.pos).2 (vnorm (ctxOf iv) dF.L1) : ℤ) : ℝ) / 2 ^ Q := by
  obtain ⟨d1, hd1, rfl⟩ := Array.mem_map.mp hdF
  obtain ⟨d0, hd0, rfl⟩ := Array.mem_map.mp hd1
  obtain ⟨cl, hcl, hcd⟩ := (s3_memD0 hd).1 d0 hd0
  rcases s3_memCls hcl with ⟨τ, hτ, p, hp, rfl⟩ | ⟨q, hq, j, hj1, hj2, rfl⟩
  · obtain ⟨-, -, -, -, htyp, hpos, -, -⟩ := classData_neps hcd
    have hty' : typOf ty = τ := by rw [← htyp]; exact hty
    have hpo' : posOf ty i = p := by rw [← hpos]; exact hpo
    refine s3_cls_finN3F h0 hC2 hF hA htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hS6 hef hsin hcd ty i hpo' ?_
    have hP := hhz iv hC2 hX hv s hs data0 hd etav av amv hdf t ht ty i (by omega)
    rw [hty', hpo'] at hP
    have hv3 : ¬ (τ ≥ 3) := by omega
    have e1 : s3_devN3F iv s data0 av amv τ p = (dyOfF iv s data0 + (if p = II + 1 then edOfF iv s data0 else 0),
        RdYOfF iv s data0 + (if p = II + 1 then dRyOfF iv s data0 av amv else 0)) := by
      unfold s3_devN3F; by_cases hpl : p = II + 1 <;> simp [hpl, hv3]
    have e2 : s3_nfzN3F iv s data0 τ = nfzhOfF iv s data0 := by unfold s3_nfzN3F; simp [hv3]
    have e3 : s3_tfzN3F iv s data0 τ = tfzhOfF iv s data0 := by unfold s3_tfzN3F; simp [hv3]
    have e4 : s3_etadN3F iv s data0 etav av amv τ p = if p = II + 1 then etahOfF iv s data0 av amv else 0 := by
      unfold s3_etadN3F; by_cases hpl : p = II + 1 <;> simp [hpl, hv3]
    rw [e1, e2, e3, e4]; exact hP
  · obtain ⟨-, -, -, -, htyp, hpos, -, -⟩ := classData_neps hcd
    have hty' : typOf ty = q := by rw [← htyp]; exact hty
    have hpo' : posOf ty i = j := by rw [← hpos]; exact hpo
    refine s3_cls_finN3F h0 hC2 hF hA htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hS6 hef hsin hcd ty i hpo' ?_
    have hP := s3_vpkgN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco hvn htl ht0 ht hpt hav hamv hdeep hw1 ty i (by omega)
    rw [hty', hpo'] at hP
    exact hP

/-- every type and distance has its class in dataFOfF -/
theorem s3_exFN3F {iv : IvData} {s : ItSt} {data0 : Array CData} (hd : data0Of iv s = some data0) (etav av amv : Int)
    (ty : EType) (i : ℕ) : ∃ d ∈ dataFOfF iv s data0 etav av amv, d.typ = typOf ty ∧ d.pos = posOf ty i := by
  have hpi : posOf ty i ≤ II + 1 := min_le_right _ _
  obtain ⟨cl, hcl, h1, h2⟩ : ∃ cl ∈ clsOf iv s, cl.1 = typOf ty ∧ cl.2.1 = posOf ty i := by
    unfold clsOf
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases ty with _ | _ | _ | _ | _
    · exact ⟨_, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, posOf EType.t i, ⟨Nat.zero_le _, by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inl ⟨1, ⟨by norm_num, by norm_num⟩, posOf EType.h i, ⟨Nat.zero_le _, by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inl ⟨2, ⟨by norm_num, by norm_num⟩, posOf EType.bb i, ⟨Nat.zero_le _, by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨(3, 1), Or.inl rfl, posOf EType.a i,
        ⟨le_min (show 1 ≤ i + 1 by omega) (by omega), by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨(4, 2), Or.inr rfl, posOf EType.b i,
        ⟨le_min (show 1 ≤ i + 1 by omega) (by omega), by omega⟩, rfl⟩, rfl, rfl⟩
  obtain ⟨d0, hd0, hcd⟩ := (s3_memD0 hd).2 cl hcl
  obtain ⟨c1, c2, c3, c4⟩ := cl
  obtain ⟨-, -, -, -, ht1, ht2, -, -⟩ := classData_neps hcd
  exact ⟨_, Array.mem_map.mpr ⟨_, Array.mem_map.mpr ⟨d0, hd0, rfl⟩, rfl⟩, ht1.trans h1, ht2.trans h2⟩

/-- **S10 (N = 4): stmt_S10_classes4_3F** from S0 (vtmv2), S5 (schur5), S6 (angles5), D8 (vertLeak) and 
stmt_S10_blockPair_3 and stmt_S10_horiz_3F -/
theorem s3_classes4N3F (h0 : stmt_S0_vtmv2_3) (h5 : stmt_S5_schur5_3F) (h6 : stmt_S6_angles5_3F) (hvL : stmt_S5_vertLeak_3F)
    (hbp : stmt_S10_blockPair_3) (hhz : stmt_S10_horiz_3F) : stmt_S10_classes4_3F := by
  intro iv hC2 hX hv s hs data0 hd etav av amv hdf
  obtain ⟨hF, hG, hT, hS1, hS2, htco⟩ := s3_verdict_partsIR3F hv hs hd
  obtain ⟨hA, hvn, hav, hamv, hO⟩ := s3_verdict_moreN3F hv hs hd hdf
  obtain ⟨hsc, hgrid, hbeta⟩ := s3_xokN3F hX hs
  have htc := s3_truncOk_tc hT
  obtain ⟨ht0, -⟩ := s3_schur1 hS1
  have hll := s3_schur2 hS2
  have htl : tausOf iv < lloOf iv 0 := hll 0 (by norm_num)
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hpt : ∀ t, InI iv t → s3PtN3 iv t := fun t ht => s3_pt_ofN3F h5 h6 hvL hC2 hX hF hG hT hS1 hS2 hA hO ht
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by
    exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) (hpt 0 (s3_inI_zero iv)).2.2.2.2.1)
  have hcxl := s3_cxl_posN3F hC2 htc htco htl ht0 hsc htr0
  have hdeep : ∃ a am' η, deepOfF iv s data0 (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am' := by
    have hcl : (3, II + 1, s.1[II + 1]!, vsmul (ctxOf iv) s.2.1[II + 1]! ((s.2.2.2[II + 1 - 1]!)[1]!)) ∈ clsOf iv s := by
      unfold clsOf
      simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inr ⟨(3, 1), Or.inl rfl, II + 1, ⟨by omega, by omega⟩, rfl⟩
    obtain ⟨d0, hd0, hcd⟩ := (s3_memD0 hd).2 _ hcl
    have har := s3_carep hcd
    simp only [ge_iff_le, le_refl, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at har
    exact s3_deepFoldN3F hdf (Array.mem_toList_iff.mpr hd0) har
  have hl4 : ∀ t, InI iv t → 0 < lam 3 (J0F iv + t) 4 := fun t ht => by
    obtain ⟨hlam, -, -⟩ := h5 iv hC2 hX hF hG hT hS1 hS2 hO
    have h1 := s3_lower_le_at (hlam 3 (by norm_num) t ht) ht
    have h2 : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 3 by
      have := hll 3 (by norm_num); omega)) hQ0
    have hs0 : 0 ≤ cR iv ^ 5 * Real.exp (-(kapR iv * t)) := mul_nonneg (pow_nonneg (by
      unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le) 5) (Real.exp_pos _).le
    exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) hs0
  have hw1 : ∀ t, InI iv t → ∀ l < 3, ‖sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2)‖ = 1 := fun t ht l hl => by
    have hJ := pos_of_absN3 iv hC2.1 (inI_absN3 iv hC2.1 ht)
    have hg := S0op_good hN hJ
    have h4 : 0 < dLam (S0op 3 (J0F iv + t)) 3 := hl4 t ht
    have e1 := dLam_succ_le _ hg 1
    have e2 := dLam_succ_le _ hg 2
    have hpos : 0 < dLam (S0op 3 (J0F iv + t)) (l + 1) := by
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      · show 0 < dLam (S0op 3 (J0F iv + t)) 1; linarith
      · show 0 < dLam (S0op 3 (J0F iv + t)) 2; linarith
      · exact h4
    rw [norm_smul, Real.norm_eq_abs, show |sigF3 iv (l + 1) t| = 1 by unfold sigF3 sgnR; split_ifs <;> norm_num, one_mul]
    exact dPhi_unit_of_pos _ hg (l + 1) hpos
  refine ⟨fun t ht ty i => ?_, fun t ht tyX tyY iX iY _ => ?_, fun t ht k hk ty i hty hpo => ?_,
    s3_iterFactsN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 (fun t ht => ?_)⟩
  · obtain ⟨hef, hS6, -, hsin, -⟩ := h6 iv hC2 hX hF hG hT hS1 hS2 hA hO t ht
    obtain ⟨hm, h1, h2⟩ := s3_findC (s3_exFN3F hd etav av amv ty i)
    obtain ⟨a1, a2, a3, a4, -, -⟩ := s3_clsN3F h0 hhz hC2 hX hv hF hA htc hgrid hs hd hcxl hbeta htco hvn htl ht0 hdf hav
      hamv hdeep ht (hpt t ht) hS6 hef hsin (hw1 t ht) hm ty i h1.symm h2.symm
    exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨hef, hS6, hthB, hsin, -⟩ := h6 iv hC2 hX hF hG hT hS1 hS2 hA hO t ht
    obtain ⟨hmX, hX1, hX2⟩ := s3_findC (s3_exFN3F hd etav av amv tyX iX)
    obtain ⟨hmY, hY1, hY2⟩ := s3_findC (s3_exFN3F hd etav av amv tyY iY)
    obtain ⟨-, -, -, -, ⟨uX, hfX, hnX, hdX⟩, -⟩ := s3_clsN3F h0 hhz hC2 hX hv hF hA htc hgrid hs hd hcxl hbeta htco hvn htl
      ht0 hdf hav hamv hdeep ht (hpt t ht) hS6 hef hsin (hw1 t ht) hmX tyX iX hX1.symm hX2.symm
    obtain ⟨-, -, -, -, ⟨uY, hfY, hnY, hdY⟩, -⟩ := s3_clsN3F h0 hhz hC2 hX hv hF hA htc hgrid hs hd hcxl hbeta htco hvn htl
      ht0 hdf hav hamv hdeep ht (hpt t ht) hS6 hef hsin (hw1 t ht) hmY tyY iY hY1.symm hY2.symm
    have h := hbp iv hC2 hA t ht (hl4 t ht) hef hthB _ _ uX uY _ _ _ _ _ _ hfX hfY hnX hnY hdX hdY
    have hσ : sigF3 iv 0 t * sigF3 iv 0 t = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
    have e : ∀ (ty : EType) (i l : ℕ), ⟪phi 3 (J0F iv + t) l, uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1)
        (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i)⟫_ℝ = sigF3 iv 0 t * ahat 3 (J0F iv + t) ty i l := fun ty i l => by
      rw [s3_uT_sig hσ, real_inner_smul_right]; rfl
    simp only [e] at h
    refine le_trans h (le_of_eq ?_)
    linear_combination (ahat 3 (J0F iv + t) tyX iX 2 * ahat 3 (J0F iv + t) tyY iY 2 +
      ahat 3 (J0F iv + t) tyX iX 4 * ahat 3 (J0F iv + t) tyY iY 4 +
      ahat 3 (J0F iv + t) tyX iX 3 * ahat 3 (J0F iv + t) tyY iY 3) * hσ
  · obtain ⟨hef, hS6, -, hsin, -⟩ := h6 iv hC2 hX hF hG hT hS1 hS2 hA hO t ht
    have hm : (dataFOfF iv s data0 etav av amv)[k]! ∈ dataFOfF iv s data0 etav av amv := by
      rw [getElem!_pos _ k hk]; exact Array.getElem_mem _
    obtain ⟨-, -, -, -, -, μ, φ1, φE, hμ, hE1, hEE, hd1, hd2⟩ := s3_clsN3F h0 hhz hC2 hX hv hF hA htc hgrid hs hd hcxl hbeta
      htco hvn htl ht0 hdf hav hamv hdeep ht (hpt t ht) hS6 hef hsin (hw1 t ht) hm ty i hty hpo
    refine ⟨μ, φ1, φE, hμ, hE1, hEE, ?_, ?_⟩
    · rw [s3_devOf_eqN3F]; exact hd1
    · rw [s3_devOf_eqN3F]; exact hd2
  · obtain ⟨a, b, c, d, e, f, g, h, -, -, -⟩ := hpt t ht
    exact ⟨a, b, c, d, e, f, g, h⟩

end G2Num.Cert5c
