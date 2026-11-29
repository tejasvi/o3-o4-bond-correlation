/- generated from G2SJ3.As4S 779cecd4 -/
/- generated from S3S10As4.lean c9c9d769; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10As4 (S10b assembly part 4; core 5c, model 3): the final data of every class of dataFF (ClassFacts2, the
block inputs, ClassVecFacts) from its package (stmt_S10_horiz for the horizontal classes, s3_vpkg for the vertical ones),
the classes findCOf finds, and the S10 statement from the named stage statements.
Small-J, op mode (2026-11-28): **s3_classes3_SJ3 : stmt_S10_classes3** (Spec4h) from S4, stmt_S5_schur4i and
stmt_S6_angles4i (Spec4i) and the four SJ statements of StmtsS10a (D8-SJ vertLeak, the block pair, the horizontal classes);
the staged records of the target (deepFoldOf, dataFOf, devS) meet my formula getters through BridgeFS; eigR(X~, 0) ≤ lhi0
(the input of the vertical classes) is the upper half of stmt_S5_schur4i (BridgeS4iS.s3_eig_le_lhi_i); cR > 0 from S1 (closed
in world, T3.S1_frame_full) by IR.s3_cR_pos.
-/
import G2NumX.As3S3yM
import G2SJ.BridgeFS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- the final data of a class (d0 from classDataOf with L1 = s.1[p]) from its package -/
theorem s3_cls_fin (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) (hA : angleOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    (hS6 : ∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q)
    {etav av amv : Int} {typ p : ℕ} {LEv : VT} {d0 : CData} (hcd : classDataOf iv s (typ, p, s.1[p]!, LEv) = some d0)
    (ty : EType) (i : ℕ) (hpo : posOf iv ty i = p)
    (hP : s3_pkg iv t ty i s.1[p]! LEv (s3_dev iv s data0 av amv typ p).1 (s3_dev iv s data0 av amv typ p).2
      (s3_nfz iv s data0 typ + s3_etad iv s data0 etav av amv typ p)
      (s3_tfz iv s data0 typ + s3_etad iv s data0 etav av amv typ p)) :
    (∀ l < 3, TMMemAt (d0.al.map (fun a => TM.addball a (s3_tfz iv s data0 d0.typ +
      s3_etad iv s data0 etav av amv d0.typ d0.pos)))[l]! t (sigF iv 0 t * sigF iv (l + 1) t * ahat 3 (J0S3 iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0S3 iv + t) ty i‖ ≤
      ((d0.nut + s3_nfz iv s data0 d0.typ + s3_etad iv s data0 etav av amv d0.typ d0.pos : ℤ) : ℝ) / 2 ^ Q ∧
    ‖epsL 3 (J0S3 iv + t) ty i‖ ≤ (((if d0.pos == iv.II + 1 then geoOf iv s data0 (iv.II + 1)
      else min d0.neps (geoOf iv s data0 d0.pos)) + dyF iv s data0 : ℤ) : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i)‖ ≤
      ((d0.q5 + s3_nfz iv s data0 d0.typ + s3_etad iv s data0 etav av amv d0.typ d0.pos : ℤ) : ℝ) / 2 ^ Q ∧
    (∃ u : Lp ℝ 2 (mu3 3), (∀ l < 3, TMMemAt d0.alf[l]! t ⟪vhatL iv (l + 1) t, u⟫_ℝ) ∧ ‖u‖ ≤ (d0.nutf : ℝ) / 2 ^ Q ∧
      ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) - u‖ ≤
        ((d0.du + s3_nfz iv s data0 d0.typ + s3_etad iv s data0 etav av amv d0.typ d0.pos : ℤ) : ℝ) / 2 ^ Q) ∧
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VTEncl ((s0Of iv).hq) d0.L1 (nSt iv) φ1 ∧
      VTEncl ((s0Of iv).hq) d0.LE (nSt iv) φE ∧
      ‖μ • L1 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((umul (s3_dev iv s data0 av amv d0.typ d0.pos).1 (vnorm (ctxOf iv) d0.L1) : ℤ) : ℝ) / 2 ^ Q ∧
      ‖μ • LE 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((umul (s3_dev iv s data0 av amv d0.typ d0.pos).2 (vnorm (ctxOf iv) d0.L1) : ℤ) : ℝ) / 2 ^ Q := by
  obtain ⟨-, hlt, -, -, htyp, hpos, hL1e, hLEe⟩ := classData_neps hcd
  rw [htyp, hpos, hL1e, hLEe]
  obtain ⟨φ1, φE, μ, hE1, hEE, hμ, hd1, hd2, hnf, htf⟩ := hP
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := S0b.InI_pos3 iv hH ht
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  obtain ⟨hal, hnut, hq5, hblk⟩ := s3_fin hH hF hA hcd ht hS6 hef hsin ty i hE1 hEE hnf htf
  have hk : (p < iv.II + 1 ∧ pos ty i = p) ∨ (p = iv.II + 1 ∧ iv.II + 1 ≤ pos ty i) := by unfold posOf at hpo; omega
  have hne := s3_neps h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hcd hk
  have hψ1 : ‖sigF iv 0 t • phi 3 (J0S3 iv + t) 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, show |sigF iv 0 t| = 1 by unfold sigF sgnR; split_ifs <;> norm_num, one_mul]
    exact dPhi_unit_of_pos _ (S0op_good hN hJ) 0 (lam1_pos hN hJ)
  obtain ⟨hU, -⟩ := class_eps hH hF hcd hE1 ht _ (hS6 0 (by norm_num))
  have hx1 : 0 < ‖vecAt (nSt iv) φ1 t‖ := by
    rw [← norm_embSN3 hst]
    have h1 : (0 : ℝ) < ((cdUun iv s.1[p]! - cdDU iv s.1[p]! : ℤ) : ℝ) / 2 ^ Q :=
      div_pos (by exact_mod_cast sub_pos.mpr hlt) hQ0
    have h2 := real_inner_le_norm (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
    rw [hψ1, one_mul] at h2; linarith
  have hxV := s3_embS_norm_le iv hE1 ht
  rw [norm_embSN3 hst] at hxV
  have hrad : ∀ (A : ℤ) (y : ℝ), 0 ≤ y → y ≤ (A : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ →
      y ≤ (umul A (vnorm (ctxOf iv) s.1[p]!) : ℝ) / 2 ^ Q := fun A y hy0 hy => by
    have hA : 0 ≤ (A : ℝ) / 2 ^ Q := le_of_mul_le_mul_right (by rw [zero_mul]; exact le_trans hy0 hy) hx1
    exact s3_rel_umul (by have := mul_nonneg hA hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this) hxV hy
  have e : (if p == iv.II + 1 then geoOf iv s data0 (iv.II + 1) else min d0.neps (geoOf iv s data0 p)) =
      (if p = iv.II + 1 then geoOf iv s data0 (iv.II + 1) else min d0.neps (geoOf iv s data0 p)) := by
    by_cases hpl : p = iv.II + 1 <;> simp [hpl]
  refine ⟨hal, by rw [add_assoc]; exact hnut, by rw [e]; exact hne, by rw [add_assoc]; exact hq5, ?_, μ, φ1, φE, hμ, hE1,
    hEE, hrad _ _ (norm_nonneg _) hd1, hrad _ _ (norm_nonneg _) hd2⟩
  obtain ⟨u, h1, h2, h3⟩ := hblk
  exact ⟨u, h1, h2, by rw [add_assoc]; exact h3⟩

/-- the deep fuzz term of the horizontal classes (StmtsS10a.etahS on the records) is my getter etahOf -/
theorem s3_etahS_eq (iv : IvData) (s : ItSt) (d : Array CData) (av amv : Int) :
    etahS (s5Of iv) (s10Of iv s d) av amv = etahOf iv s d av amv := by
  unfold etahS etahOf
  rw [s3_dRy_eq, yh_eq, rTf_eq, yv_eq, show (s5Of iv).lhi[0]! = lhiOf iv 0 from rfl]

/-- **the final data of every class of dataFF** at t, for every type and distance it stands for -/
theorem s3_cls (h4 : stmt_S4_L5) (hhz : stmt_S10_horiz_SJ3) {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv)
    (hv : verdictOfB iv = true) (hF : frameOk iv = true) (hA : angleOk iv = true) (htc : truncOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hcR : 0 < cR iv)
    {s : ItSt} (hs : itOf iv = some s) {data0 : Array CData}
    (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (hvn : vertNormOk iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {etav av amv : Int}
    (hdf : deepFoldOf iv s data0 = some (etav, av, amv)) (hav : 0 < av) (hamv : 0 < amv)
    (hdeep : ∃ a am' η, deepOf iv s data0 (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am') {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    (h0u : eigR (Xtil iv .S t) 0 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q)
    (hS6 : ∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q)
    (hw1 : ∀ l < 3, ‖sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2)‖ = 1)
    {dF : CData} (hdF : dF ∈ dataFF iv s data0 etav av amv) (ty : EType) (i : ℕ) (hty : typOf ty = dF.typ)
    (hpo : posOf iv ty i = dF.pos) :
    (∀ l < 3, TMMemAt dF.al[l]! t (sigF iv 0 t * sigF iv (l + 1) t * ahat 3 (J0S3 iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0S3 iv + t) ty i‖ ≤ (dF.nut : ℝ) / 2 ^ Q ∧ ‖epsL 3 (J0S3 iv + t) ty i‖ ≤ (dF.neps : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i)‖ ≤ (dF.q5 : ℝ) / 2 ^ Q ∧
    (∃ u : Lp ℝ 2 (mu3 3), (∀ l < 3, TMMemAt dF.alf[l]! t ⟪vhatL iv (l + 1) t, u⟫_ℝ) ∧ ‖u‖ ≤ (dF.nutf : ℝ) / 2 ^ Q ∧
      ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) - u‖ ≤
        (dF.dB : ℝ) / 2 ^ Q) ∧
    ∃ (μ : ℝ) (φ1 φE : ℝ → ℕ → ℝ), 0 < μ ∧ VTEncl ((s0Of iv).hq) dF.L1 (nSt iv) φ1 ∧
      VTEncl ((s0Of iv).hq) dF.LE (nSt iv) φE ∧
      ‖μ • L1 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤
        ((umul (s3_dev iv s data0 av amv dF.typ dF.pos).1 (vnorm (ctxOf iv) dF.L1) : ℤ) : ℝ) / 2 ^ Q ∧
      ‖μ • LE 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤
        ((umul (s3_dev iv s data0 av amv dF.typ dF.pos).2 (vnorm (ctxOf iv) dF.L1) : ℤ) : ℝ) / 2 ^ Q := by
  obtain ⟨d1, hd1, rfl⟩ := Array.mem_map.mp hdF
  obtain ⟨d0, hd0, rfl⟩ := Array.mem_map.mp hd1
  obtain ⟨cl, hcl, hcd⟩ := (s3_memD0 hd).1 d0 hd0
  rcases s3_memCls hcl with ⟨τ, hτ, p, hp, rfl⟩ | ⟨q, hq, j, hj1, hj2, rfl⟩
  · obtain ⟨-, -, -, -, htyp, hpos, -, -⟩ := classData_neps hcd
    have hty' : typOf ty = τ := by rw [← htyp]; exact hty
    have hpo' : posOf iv ty i = p := by rw [← hpos]; exact hpo
    refine s3_cls_fin h4 hH hF hA htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hS6 hef hsin hcd ty i hpo' ?_
    have hP := hhz iv hH hX hv s hs data0 hd etav av amv hdf t ht ty i (by omega)
    rw [hty', hpo', dy_eq, RdY_eq, s3_dRy_eq, nfzh_eq, tfzh_eq, s3_etahS_eq] at hP
    have hv3 : ¬ (τ ≥ 3) := by omega
    have e1 : s3_dev iv s data0 av amv τ p = (dyF iv s data0 + (if p = iv.II + 1 then (s10Of iv s data0).ed else 0),
        RdYOf iv s data0 + (if p = iv.II + 1 then dRyOf iv s data0 av amv else 0)) := by
      unfold s3_dev; by_cases hpl : p = iv.II + 1 <;> simp [hpl, hv3]
    have e2 : s3_nfz iv s data0 τ = nfzhOf iv s data0 := by unfold s3_nfz; simp [hv3]
    have e3 : s3_tfz iv s data0 τ = tfzhOf iv s data0 := by unfold s3_tfz; simp [hv3]
    have e4 : s3_etad iv s data0 etav av amv τ p = if p = iv.II + 1 then etahOf iv s data0 av amv else 0 := by
      unfold s3_etad; by_cases hpl : p = iv.II + 1 <;> simp [hpl, hv3]
    rw [e1, e2, e3, e4]; exact hP
  · obtain ⟨-, -, -, -, htyp, hpos, -, -⟩ := classData_neps hcd
    have hty' : typOf ty = q := by rw [← htyp]; exact hty
    have hpo' : posOf iv ty i = j := by rw [← hpos]; exact hpo
    refine s3_cls_fin h4 hH hF hA htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hS6 hef hsin hcd ty i hpo' ?_
    have hP := s3_vpkg h4 hH hF htc hgp hs1 hord hcR hs hd htco hvn htl ht0 ht hpt h0u hav hamv hdeep hw1 ty i (by omega)
    rw [hty', hpo'] at hP
    exact hP

/-- every type and distance has its class in dataFF -/
theorem s3_exF {iv : IvData} {s : ItSt} {data0 : Array CData} (hd : data0Of iv s = some data0) (etav av amv : Int)
    (ty : EType) (i : ℕ) : ∃ d ∈ dataFF iv s data0 etav av amv, d.typ = typOf ty ∧ d.pos = posOf iv ty i := by
  have hpi : posOf iv ty i ≤ iv.II + 1 := min_le_right _ _
  obtain ⟨cl, hcl, h1, h2⟩ : ∃ cl ∈ clsOf iv s, cl.1 = typOf ty ∧ cl.2.1 = posOf iv ty i := by
    unfold clsOf clsS
    rw [show (s0Of iv).II = iv.II from rfl]
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases ty with _ | _ | _ | _ | _
    · exact ⟨_, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, posOf iv EType.t i, ⟨Nat.zero_le _, by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inl ⟨1, ⟨by norm_num, by norm_num⟩, posOf iv EType.h i, ⟨Nat.zero_le _, by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inl ⟨2, ⟨by norm_num, by norm_num⟩, posOf iv EType.bb i, ⟨Nat.zero_le _, by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨(3, 1), Or.inl rfl, posOf iv EType.a i,
        ⟨le_min (show 1 ≤ i + 1 by omega) (by omega), by omega⟩, rfl⟩, rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨(4, 2), Or.inr rfl, posOf iv EType.b i,
        ⟨le_min (show 1 ≤ i + 1 by omega) (by omega), by omega⟩, rfl⟩, rfl, rfl⟩
  obtain ⟨d0, hd0, hcd⟩ := (s3_memD0 hd).2 cl hcl
  obtain ⟨c1, c2, c3, c4⟩ := cl
  obtain ⟨-, -, -, -, ht1, ht2, -, -⟩ := classData_neps hcd
  exact ⟨_, Array.mem_map.mpr ⟨_, Array.mem_map.mpr ⟨d0, hd0, rfl⟩, rfl⟩, ht1.trans h1, ht2.trans h2⟩

/-- **S10 (small J, N = 3): stmt_S10_classes3** (Spec4h) from S4, stmt_S5_schur4i and stmt_S6_angles4i (Spec4i) and
the four SJ statements of StmtsS10a: D8-SJ (stmt_S5_vertLeak_SJ3), the block pair (stmt_S10_blockPair_SJ3) and the horizontal
classes (stmt_S10_horiz_SJ3) -/
theorem s3_classes3_SJ3 (h4 : stmt_S4_L5) (h5 : stmt_S5_schur4i) (h6 : stmt_S6_angles4i) (hvL : stmt_S5_vertLeak_SJ3)
    (hbp : stmt_S10_blockPair_SJ3) (hhz : stmt_S10_horiz_SJ3) : stmt_S10_classes3 := by
  intro iv hH hX hv s hs data0 hd etav av amv hdf
  obtain ⟨hF, hP, hG, hT, hS1, hS2, hA, hO, -⟩ := verdict_parts hv
  obtain ⟨-, -, -, -, -, htcoR⟩ := IR.s3_verdict_parts hv hs hd
  have htco := s3_truncClassOk_of htcoR
  obtain ⟨-, hvnR, hav, hamv, -⟩ := s3_verdict_more hv hs hd hdf
  have hvn := s3_vertNorm_of hvnR
  have hcR : 0 < cR iv := IR.s3_cR_pos T3.S1_frame_full hH hF hS1
  obtain ⟨ht0, -⟩ := IR.s3_schur1 hS1
  have hll := IR.s3_schur2 hS2
  have htl : tausOf iv < lloOf iv 0 := hll 0 (by norm_num)
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hpt : ∀ t, InI iv t → s3Pt iv t := fun t ht => s3_pt_of h4 h5 h6 hvL hH hX hF hP hG hT hS1 hS2 hA hO hcR ht
  have h0u : ∀ t, InI iv t → eigR (Xtil iv .S t) 0 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q := fun t ht =>
    s3_eig_le_lhi_i h5 hH hX hF hP hG hT hS1 hS2 hO ht (k := 0) (by norm_num)
  have hdfF : deepFoldF iv s data0 = some (etav, av, amv) := by rw [← s3_deepFold_eq]; exact hdf
  have hdeep : ∃ a am' η, deepOf iv s data0 (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am' := by
    have hcl : (3, iv.II + 1, s.1[iv.II + 1]!, vsmul (ctxOf iv) s.2.1[iv.II + 1]! ((s.2.2.2[iv.II + 1 - 1]!)[1]!)) ∈ clsOf iv s := by
      unfold clsOf clsS
      rw [show (s0Of iv).II = iv.II from rfl]
      simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inr ⟨(3, 1), Or.inl rfl, iv.II + 1, ⟨by omega, by omega⟩, rfl⟩
    obtain ⟨d0, hd0, hcd⟩ := (s3_memD0 hd).2 _ hcl
    have har := s3_carep hcd
    simp only [ge_iff_le, le_refl, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at har
    exact s3_deepFold hdfF (Array.mem_toList_iff.mpr hd0) har
  have hl4 : ∀ t, InI iv t → 0 < lam 3 (J0S3 iv + t) 4 := fun t ht => by
    obtain ⟨hlam, -, -⟩ := h5 iv hH hX hF hP hG hT hS1 hS2 hO
    have h1 := IR.s3_lower_le_at (hlam 3 (by norm_num) t ht) ht
    rw [show lamTOf iv 3 = (s5Of iv).lamT[3]! from rfl, ← (llo_eq iv (k := 3) (by norm_num)).1] at h1
    have h2 : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 3 by
      have h3 := hll 3 (by norm_num); show (0 : ℤ) < (s5Of iv).llo[3]!; omega)) hQ0
    exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) (s3_sR_nonneg iv t)
  have hw1 : ∀ t, InI iv t → ∀ l < 3, ‖sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2)‖ = 1 := fun t ht l hl => by
    have hJ := S0b.InI_pos3 iv hH ht
    have hg := S0op_good hN hJ
    have h4' : 0 < dLam (S0op 3 (J0S3 iv + t)) 3 := hl4 t ht
    have e1 := dLam_succ_le _ hg 1
    have e2 := dLam_succ_le _ hg 2
    have hpos : 0 < dLam (S0op 3 (J0S3 iv + t)) (l + 1) := by
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      · show 0 < dLam (S0op 3 (J0S3 iv + t)) 1; linarith
      · show 0 < dLam (S0op 3 (J0S3 iv + t)) 2; linarith
      · exact h4'
    rw [norm_smul, Real.norm_eq_abs, show |sigF iv (l + 1) t| = 1 by unfold sigF sgnR; split_ifs <;> norm_num, one_mul]
    exact dPhi_unit_of_pos _ hg (l + 1) hpos
  rw [s3_dataF_eq]
  refine ⟨fun t ht ty i => ?_, fun t ht tyX tyY iX iY _ => ?_, fun t ht k hk ty i hty hpo => ?_,
    s3_iterFacts h4 hH hF hT hG hS1 hO hcR hs hd htco htl ht0 (fun t ht => ?_)⟩
  · obtain ⟨hef, hS6, -, hsin, -⟩ := h6 iv hH hX hF hP hG hT hS1 hS2 hO hA t ht
    obtain ⟨hm, h1, h2⟩ := s3_findC (s3_exF hd etav av amv ty i)
    obtain ⟨a1, a2, a3, a4, -, -⟩ := s3_cls h4 hhz hH hX hv hF hA hT hG hS1 hO hcR hs hd htco hvn htl ht0 hdf hav
      hamv hdeep ht (hpt t ht) (h0u t ht) hS6 hef hsin (hw1 t ht) hm ty i h1.symm h2.symm
    exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨hef, hS6, hthB, hsin, -⟩ := h6 iv hH hX hF hP hG hT hS1 hS2 hO hA t ht
    obtain ⟨hmX, hX1, hX2⟩ := s3_findC (s3_exF hd etav av amv tyX iX)
    obtain ⟨hmY, hY1, hY2⟩ := s3_findC (s3_exF hd etav av amv tyY iY)
    obtain ⟨-, -, -, -, ⟨uX, hfX, hnX, hdX⟩, -⟩ := s3_cls h4 hhz hH hX hv hF hA hT hG hS1 hO hcR hs hd htco hvn htl
      ht0 hdf hav hamv hdeep ht (hpt t ht) (h0u t ht) hS6 hef hsin (hw1 t ht) hmX tyX iX hX1.symm hX2.symm
    obtain ⟨-, -, -, -, ⟨uY, hfY, hnY, hdY⟩, -⟩ := s3_cls h4 hhz hH hX hv hF hA hT hG hS1 hO hcR hs hd htco hvn htl
      ht0 hdf hav hamv hdeep ht (hpt t ht) (h0u t ht) hS6 hef hsin (hw1 t ht) hmY tyY iY hY1.symm hY2.symm
    have h := hbp iv hH hA t ht (hl4 t ht) hef hthB _ _ uX uY _ _ _ _ _ _ hfX hfY hnX hnY hdX hdY
    have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
    have e : ∀ (ty : EType) (i l : ℕ), ⟪phi 3 (J0S3 iv + t) l, uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1)
        (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i)⟫_ℝ = sigF iv 0 t * ahat 3 (J0S3 iv + t) ty i l := fun ty i l => by
      rw [s3_uT_sig hσ, real_inner_smul_right]; rfl
    simp only [e] at h
    refine le_trans h (le_of_eq ?_)
    linear_combination (ahat 3 (J0S3 iv + t) tyX iX 2 * ahat 3 (J0S3 iv + t) tyY iY 2 +
      ahat 3 (J0S3 iv + t) tyX iX 4 * ahat 3 (J0S3 iv + t) tyY iY 4 +
      ahat 3 (J0S3 iv + t) tyX iX 3 * ahat 3 (J0S3 iv + t) tyY iY 3) * hσ
  · obtain ⟨hef, hS6, -, hsin, -⟩ := h6 iv hH hX hF hP hG hT hS1 hS2 hO hA t ht
    have hm : (dataFF iv s data0 etav av amv)[k]! ∈ dataFF iv s data0 etav av amv := by
      rw [getElem!_pos _ k hk]; exact Array.getElem_mem _
    obtain ⟨-, -, -, -, -, μ, φ1, φE, hμ, hE1, hEE, hd1, hd2⟩ := s3_cls h4 hhz hH hX hv hF hA hT hG hS1 hO hcR hs hd
      htco hvn htl ht0 hdf hav hamv hdeep ht (hpt t ht) (h0u t ht) hS6 hef hsin (hw1 t ht) hm ty i hty hpo
    refine ⟨μ, φ1, φE, hμ, hE1, hEE, ?_, ?_⟩
    · rw [s3_devS_eq iv s data0 _ etav, s3_devOf_eq]; exact hd1
    · rw [s3_devS_eq iv s data0 _ etav, s3_devOf_eq]; exact hd2
  · obtain ⟨a, b, c, d, -, -, -, -, -⟩ := hpt t ht
    exact ⟨a, b, c, d⟩

end G2Num.CertSJ3Y.S10
