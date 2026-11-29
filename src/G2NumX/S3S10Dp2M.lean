/-
G2Num.S3S10Dp2 (S10b, the deep vertical classes, part 2; core 5c, model 4): the deep fuzz and the deep deviation.
The class at position II + 1 stands for every i ≥ II. With Y_k = T^k b / ⟨ψ, T^k b⟩ (ψ = σ_0 φ_1): ‖Y_i - Y_II‖ ≤ edv (the decay of
eT(ψ, T^k b), S3S10Dp1) and ‖Y_II‖ ≤ yv; deepOf's a ≤ s λ_1, since the cut ratio at ψ of x_II is at least a + Sn dy (the
normalization at v̂_0 with ‖x_II‖ ≤ yv ⟨v̂_0, x_II⟩ by the contraction of the compression iterates) and at most
s λ_1 + bx_II/κ0 ≤ s λ_1 + Sn dy (bx_II ≤ llo0 trel). The five-term bound then gives η ≤ etav, and the normalized pair Sn fac.
-/
import G2NumX.S3S10Dp1M

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem s3_geo4 {E R dn : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R) (hd0 : 0 < dn) (hd1 : dn ≤ 1) :
    2 * R * E ≤ 2 * (1 + E) * R * E / dn := by
  rw [le_div_iff₀ hd0]
  nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg (mul_nonneg zero_le_two hR) hE), mul_nonneg (mul_nonneg hR hE) hE]

/-- the deep vector algebra (free vectors): Y_k = T^k b / ⟨ψ, T^k b⟩, A_k = s T Y_k, B_k = s Op Y_k -/
theorem s3_dcore {J : ℝ} (hJ : 0 < J) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)) (ψ : Lp ℝ 2 (mu3 4)) (n i : ℕ)
    {sR lam lhi a am edv yv eta av amv fac : ℝ}
    (hTopN : ∀ z ∈ Hinv 4, ‖Top 4 J z‖ ≤ lam * ‖z‖) (hOpN : ∀ z ∈ Hinv 4, ‖Op z‖ ≤ lam * ‖z‖)
    (hTψ : Top 4 J ψ = lam • ψ) (hψ1 : ‖ψ‖ = 1)
    (hpn : 0 < ⟪ψ, (Top 4 J ^ n) (bvec 4 J)⟫_ℝ) (hpi : 0 < ⟪ψ, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ)
    (hdev : ‖eT ψ ((Top 4 J ^ i) (bvec 4 J)) - eT ψ ((Top 4 J ^ n) (bvec 4 J))‖ ≤ edv)
    (hyv : ‖eT ψ ((Top 4 J ^ n) (bvec 4 J))‖ + 1 ≤ yv)
    (hs0 : 0 < sR) (hSn : sR * lam ≤ lhi) (hlam : 0 ≤ lam)
    (ha : a ≤ sR * lam) (hama : am ≤ a) (ham0 : 0 < am) (havl : av ≤ a) (hamvl : amv ≤ am) (hav0 : 0 < av)
    (hamv0 : 0 < amv)
    (heta : lhi * edv / am + lhi * yv * (lhi * edv) / a / am + lhi * edv * (lhi * yv + lhi * edv) / am / am +
      lhi * yv * (lhi * edv) / am / am + lhi * yv * (lhi * yv) * (lhi * edv) * (2 * a + lhi * edv) / a / a / am / am ≤ eta)
    (hfac : (1 + lhi * yv / av) / amv * edv ≤ fac) :
    ‖uT ψ ((Top 4 J ^ (i + 1)) (bvec 4 J)) (Op ((Top 4 J ^ i) (bvec 4 J))) -
        uT ψ ((Top 4 J ^ (n + 1)) (bvec 4 J)) (Op ((Top 4 J ^ n) (bvec 4 J)))‖ ≤ eta ∧
      ‖(⟪ψ, (Top 4 J ^ (i + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ (i + 1)) (bvec 4 J) -
        (⟪ψ, (Top 4 J ^ (n + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ (n + 1)) (bvec 4 J)‖ ≤ lhi * fac ∧
      ‖(⟪ψ, (Top 4 J ^ (i + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • Op ((Top 4 J ^ i) (bvec 4 J)) -
        (⟪ψ, (Top 4 J ^ (n + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • Op ((Top 4 J ^ n) (bvec 4 J))‖ ≤ lhi * fac := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hlhi : 0 ≤ lhi := le_trans (mul_nonneg hs0.le hlam) hSn
  have ha0 : 0 < a := lt_of_lt_of_le ham0 hama
  have hinψ : ∀ z : Lp ℝ 2 (mu3 4), |⟪ψ, z⟫_ℝ| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm ψ z; rwa [hψ1, one_mul] at this
  obtain ⟨Yn, hYn⟩ : ∃ Y : Lp ℝ 2 (mu3 4), Y = (⟪ψ, (Top 4 J ^ n) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ n) (bvec 4 J) := ⟨_, rfl⟩
  obtain ⟨Yi, hYi⟩ : ∃ Y : Lp ℝ 2 (mu3 4), Y = (⟪ψ, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ i) (bvec 4 J) := ⟨_, rfl⟩
  have hYnH : Yn ∈ Hinv 4 := by rw [hYn]; exact (Hinv 4).smul_mem _ (topPow_mem hJ n)
  have hYiH : Yi ∈ Hinv 4 := by rw [hYi]; exact (Hinv 4).smul_mem _ (topPow_mem hJ i)
  have hψYn : ⟪ψ, Yn⟫_ℝ = 1 := by rw [hYn, real_inner_smul_right, inv_mul_cancel₀ hpn.ne']
  have hψYi : ⟪ψ, Yi⟫_ℝ = 1 := by rw [hYi, real_inner_smul_right, inv_mul_cancel₀ hpi.ne']
  have hYY : ‖Yi - Yn‖ ≤ edv := by
    have e : eT ψ ((Top 4 J ^ i) (bvec 4 J)) - eT ψ ((Top 4 J ^ n) (bvec 4 J)) = Yi - Yn := by
      rw [eT_eq ψ _ hpi.ne', eT_eq ψ _ hpn.ne', hYi, hYn, sub_sub_sub_cancel_right]
    rw [← e]; exact hdev
  have hYnn : ‖Yn‖ ≤ yv := by
    have e : Yn = eT ψ ((Top 4 J ^ n) (bvec 4 J)) + ψ := by rw [eT_eq ψ _ hpn.ne', hYn]; abel
    rw [e]; linarith [norm_add_le (eT ψ ((Top 4 J ^ n) (bvec 4 J))) ψ]
  have hyv0 : 0 ≤ yv := le_trans (norm_nonneg _) hYnn
  have hedv0 : 0 ≤ edv := le_trans (norm_nonneg _) hYY
  obtain ⟨An, hAn⟩ : ∃ A : Lp ℝ 2 (mu3 4), A = sR • Top 4 J Yn := ⟨_, rfl⟩
  obtain ⟨Ai, hAi⟩ : ∃ A : Lp ℝ 2 (mu3 4), A = sR • Top 4 J Yi := ⟨_, rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ B : Lp ℝ 2 (mu3 4), B = sR • Op Yn := ⟨_, rfl⟩
  obtain ⟨Bi, hBi⟩ : ∃ B : Lp ℝ 2 (mu3 4), B = sR • Op Yi := ⟨_, rfl⟩
  have hUA : ∀ Y : Lp ℝ 2 (mu3 4), ⟪ψ, Y⟫_ℝ = 1 → ⟪ψ, sR • Top 4 J Y⟫_ℝ = sR * lam := fun Y hY => by
    rw [real_inner_smul_right, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left, hY, mul_one]
  have hUn : ⟪ψ, An⟫_ℝ = sR * lam := by rw [hAn]; exact hUA Yn hψYn
  have hUi : ⟪ψ, Ai⟫_ℝ = sR * lam := by rw [hAi]; exact hUA Yi hψYi
  have hsc : ∀ (Op' : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)), (∀ z ∈ Hinv 4, ‖Op' z‖ ≤ lam * ‖z‖) →
      ∀ z ∈ Hinv 4, ∀ c, ‖z‖ ≤ c → ‖sR • Op' z‖ ≤ lhi * c := fun Op' hO z hz c hc => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc sR * ‖Op' z‖ ≤ sR * (lam * ‖z‖) := mul_le_mul_of_nonneg_left (hO z hz) hs0.le
      _ = sR * lam * ‖z‖ := by ring
      _ ≤ lhi * c := mul_le_mul hSn hc (norm_nonneg _) hlhi
  have hD1 : ‖Ai - An‖ ≤ lhi * edv := by
    rw [hAi, hAn, ← smul_sub, ← map_sub]; exact hsc _ hTopN _ ((Hinv 4).sub_mem hYiH hYnH) _ hYY
  have hDE : ‖Bi - Bn‖ ≤ lhi * edv := by
    rw [hBi, hBn, ← smul_sub, ← map_sub]; exact hsc _ hOpN _ ((Hinv 4).sub_mem hYiH hYnH) _ hYY
  have hL1 : ‖An‖ ≤ lhi * yv := by rw [hAn]; exact hsc _ hTopN _ hYnH _ hYnn
  have hLE : ‖Bn‖ ≤ lhi * yv := by rw [hBn]; exact hsc _ hOpN _ hYnH _ hYnn
  have heab : |⟪ψ, Bn⟫_ℝ| ≤ lhi * yv := le_trans (hinψ _) hLE
  have hu : a ≤ ⟪ψ, An⟫_ℝ := by rw [hUn]; exact ha
  have hU : am ≤ ⟪ψ, Ai⟫_ℝ := by rw [hUi]; linarith
  have hfive := s3_five ψ Ai Bi An Bn hψ1 ha0 ham0 hu hU hD1 hDE hL1 hLE heab
  have hscal : ∀ k : ℕ, 0 < ⟪ψ, (Top 4 J ^ k) (bvec 4 J)⟫_ℝ →
      sR • Top 4 J ((⟪ψ, (Top 4 J ^ k) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ k) (bvec 4 J)) =
        (sR * (⟪ψ, (Top 4 J ^ k) (bvec 4 J)⟫_ℝ)⁻¹) • (Top 4 J ^ (k + 1)) (bvec 4 J) := fun k _ => by
    rw [map_smul, smul_smul, pow_apply_succ]
  have hscalO : ∀ k : ℕ, sR • Op ((⟪ψ, (Top 4 J ^ k) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ k) (bvec 4 J)) =
      (sR * (⟪ψ, (Top 4 J ^ k) (bvec 4 J)⟫_ℝ)⁻¹) • Op ((Top 4 J ^ k) (bvec 4 J)) := fun k => by
    rw [map_smul, smul_smul]
  have hcn : sR * (⟪ψ, (Top 4 J ^ n) (bvec 4 J)⟫_ℝ)⁻¹ ≠ 0 := (mul_pos hs0 (inv_pos.mpr hpn)).ne'
  have hci : sR * (⟪ψ, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ)⁻¹ ≠ 0 := (mul_pos hs0 (inv_pos.mpr hpi)).ne'
  have hAn' : An = (sR * (⟪ψ, (Top 4 J ^ n) (bvec 4 J)⟫_ℝ)⁻¹) • (Top 4 J ^ (n + 1)) (bvec 4 J) := by
    rw [hAn, hYn]; exact hscal n hpn
  have hAi' : Ai = (sR * (⟪ψ, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ)⁻¹) • (Top 4 J ^ (i + 1)) (bvec 4 J) := by
    rw [hAi, hYi]; exact hscal i hpi
  have hBn' : Bn = (sR * (⟪ψ, (Top 4 J ^ n) (bvec 4 J)⟫_ℝ)⁻¹) • Op ((Top 4 J ^ n) (bvec 4 J)) := by
    rw [hBn, hYn]; exact hscalO n
  have hBi' : Bi = (sR * (⟪ψ, (Top 4 J ^ i) (bvec 4 J)⟫_ℝ)⁻¹) • Op ((Top 4 J ^ i) (bvec 4 J)) := by
    rw [hBi, hYi]; exact hscalO i
  have hnrm : ∀ (c : ℝ) (z w : Lp ℝ 2 (mu3 4)), c ≠ 0 → (⟪ψ, c • z⟫_ℝ)⁻¹ • (c • w) = (⟪ψ, z⟫_ℝ)⁻¹ • w := by
    intro c z w hc
    rw [real_inner_smul_right, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  obtain ⟨hdv1, hdv2⟩ := s3_dvv ψ Ai Bi An Bn hψ1 hav0 hamv0 (le_trans havl hu) (by rw [hUi]; linarith) hD1 hDE hL1 hLE
  have hfac' : (lhi * edv + lhi * yv * (lhi * edv) / av) / amv ≤ lhi * fac := by
    have e : (lhi * edv + lhi * yv * (lhi * edv) / av) / amv = lhi * ((1 + lhi * yv / av) / amv * edv) := by
      ring
    rw [e]; exact mul_le_mul_of_nonneg_left hfac hlhi
  have eUi : uT ψ Ai Bi = uT ψ ((Top 4 J ^ (i + 1)) (bvec 4 J)) (Op ((Top 4 J ^ i) (bvec 4 J))) := by
    rw [hAi', hBi']; exact s3_uT_smul _ _ _ hci
  have eUn : uT ψ An Bn = uT ψ ((Top 4 J ^ (n + 1)) (bvec 4 J)) (Op ((Top 4 J ^ n) (bvec 4 J))) := by
    rw [hAn', hBn']; exact s3_uT_smul _ _ _ hcn
  have eAi : (⟪ψ, Ai⟫_ℝ)⁻¹ • Ai = (⟪ψ, (Top 4 J ^ (i + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ (i + 1)) (bvec 4 J) := by
    rw [hAi']; exact hnrm _ _ _ hci
  have eAn : (⟪ψ, An⟫_ℝ)⁻¹ • An = (⟪ψ, (Top 4 J ^ (n + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • (Top 4 J ^ (n + 1)) (bvec 4 J) := by
    rw [hAn']; exact hnrm _ _ _ hcn
  have eBi : (⟪ψ, Ai⟫_ℝ)⁻¹ • Bi = (⟪ψ, (Top 4 J ^ (i + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • Op ((Top 4 J ^ i) (bvec 4 J)) := by
    rw [hAi', hBi']; exact hnrm _ _ _ hci
  have eBn : (⟪ψ, An⟫_ℝ)⁻¹ • Bn = (⟪ψ, (Top 4 J ^ (n + 1)) (bvec 4 J)⟫_ℝ)⁻¹ • Op ((Top 4 J ^ n) (bvec 4 J)) := by
    rw [hAn', hBn']; exact hnrm _ _ _ hcn
  have k1 := le_trans hfive heta
  rw [eUi, eUn] at k1
  have k2 := le_trans hdv1 hfac'
  rw [eAi, eAn] at k2
  have k3 := le_trans hdv2 hfac'
  rw [eBi, eBn] at k3
  exact ⟨k1, k2, k3⟩

set_option maxHeartbeats 1000000 in
theorem s3_vert_deep (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOk iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    (k : Kind) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hk : (k = Kind.TX ∧ Op = TX 4 (J0F iv + t)) ∨ (k = Kind.TY ∧ Op = TY 4 (J0F iv + t)))
    {a am' η etav av amv : Int} (hdo : deepOf iv s data0 (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) = some (a, am', η))
    (hη : η ≤ etav) (hav : av ≤ a) (hamv : amv ≤ am') (hav0 : 0 < av) (hamv0 : 0 < amv) {i : ℕ} (hi : II ≤ i) :
    ‖uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)))
        (Op ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))) -
      uT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ (II + 1)) (bvec 4 (J0F iv + t)))
        (Op ((Top 4 (J0F iv + t) ^ II) (bvec 4 (J0F iv + t))))‖ ≤ (etav : ℝ) / 2 ^ Q ∧
    ‖(⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t))⟫_ℝ)⁻¹ •
        (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t)) -
      (⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (II + 1)) (bvec 4 (J0F iv + t))⟫_ℝ)⁻¹ •
        (Top 4 (J0F iv + t) ^ (II + 1)) (bvec 4 (J0F iv + t))‖ ≤
      (lhiOf iv 0 : ℝ) / 2 ^ Q * ((((SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv *
        SI.pt (edvOf iv s data0)).hi : ℝ) / 2 ^ Q) ∧
    ‖(⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (i + 1)) (bvec 4 (J0F iv + t))⟫_ℝ)⁻¹ •
        Op ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) -
      (⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, (Top 4 (J0F iv + t) ^ (II + 1)) (bvec 4 (J0F iv + t))⟫_ℝ)⁻¹ •
        Op ((Top 4 (J0F iv + t) ^ II) (bvec 4 (J0F iv + t)))‖ ≤
      (lhiOf iv 0 : ℝ) / 2 ^ Q * ((((SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv *
        SI.pt (edvOf iv s data0)).hi : ℝ) / 2 ^ Q) := by
  have hpt0 := hpt
  obtain ⟨h5c, h5t, h5l, hdk, htr, hS6, hl1, hl2, hlh0, hTX, hTY⟩ := hpt0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨hu0b, hkt, hk0, hve, hdene, hthl⟩ := s3_tco htco
  have hSQ := s3_SQ_pos
  have hllo : 0 < lloOf iv 0 := by omega
  have hlo0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  obtain ⟨hit, hρ0, hρ1, hrk⟩ := s3_vsetup h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0
  obtain ⟨hux, -, -, hex⟩ := hit II (by omega)
  obtain ⟨q1, hq1, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have e1 : q0 = q1 := by rw [hq0] at hq1; exact Option.some.inj hq1
  rw [← e1] at hx0
  have hφi := phiIt_encl h0 hC2 hq0 hx0 hok
  have h2i := itOf_spec2 hs II (by omega)
  -- the kind
  have hOp : (∀ y ∈ Hinv 4, Op y ∈ Hinv 4) ∧ (∀ f g, ⟪Op f, g⟫_ℝ = ⟪f, Op g⟫_ℝ) ∧
      (∀ f g, f ∈ Hinv 4 → g ∈ Hinv 4 → |⟪f, Op g⟫_ℝ| ≤ lam 4 (J0F iv + t) 1 * (‖f‖ * ‖g‖)) ∧
      (∀ i' j', MOp4 G2Num.Link.sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA k (J0F iv + t)) (wB k (J0F iv + t)) (stE iv) i' j' =
        ⟪eS 4 (stE iv i'), Op (eS 4 (stE iv j'))⟫_ℝ) ∧
      sR iv t * ‖QL 4 iv.L ∘L (Op ∘L PH 4) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      ∃ q < 2, (#[Kind.TX, Kind.TY])[q]! = k := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s3_TX_mem hJ, s3_TX_sa hJ, fun f g hf hg => (stmt_M1H_holds 4 hN _ hJ f g hf hg).2.1, s3_ent_TX hC hJ, hTX,
        0, by norm_num, rfl⟩
    · exact ⟨s3_TY_mem hJ, s3_TY_sa hJ, fun f g hf hg => (stmt_M1H_holds 4 hN _ hJ f g hf hg).2.2.1, s3_ent_TY hC hJ,
        hTY, 1, by norm_num, rfl⟩
  obtain ⟨hOpH, -, hOpM, -, -, -⟩ := hOp
  -- scalars
  have htr0 : 0 ≤ (thTrOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) htr)
  have hdk0 : 0 ≤ (thDKOf iv 0 : ℝ) := by exact_mod_cast s3_int_nonneg_of_div (le_trans (norm_nonneg _) hdk)
  have hth0 : 0 ≤ (thetaOf iv 0 : ℝ) := by unfold thetaOf; push_cast; linarith
  have hθ0 : 0 ≤ thetaOf iv 0 := by exact_mod_cast hth0
  have hθ' : (0 : ℝ) ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := div_nonneg hth0 hQ0.le
  have htrel := s3_trel_nonneg hC2 htc s htl ht0 hu0b
  have hTr0 : (0 : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast htrel) hQ0.le
  have hkt' : trelOf iv s < kap0Of iv data0 := by omega
  have hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div, lt_div_iff₀ hQ0]
    have h := (show ((SQ : ℤ) : ℝ) < ((2 * (kap0Of iv data0 - trelOf iv s) : ℤ) : ℝ) by exact_mod_cast hkt)
    rw [SQ_cast] at h; push_cast at h; linarith
  have hK1 := s3_kap0_le iv data0
  have hYv := s3_yv0_ge (iv := iv) (data := data0) hk0
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hEp : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hdy0 := s3_dy_nonneg htrel hkt hk0
  have hdy0' : (0 : ℝ) ≤ (dyOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdy0) hQ0.le
  have hK0 : (0 : ℝ) < (kap0Of iv data0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk0) hQ0
  have hYv0 : (0 : ℝ) ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (by linarith) hK0.le) hYv
  have hsR0 : 0 ≤ sR iv t := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have hsl : 0 < sR iv t * lam 4 (J0F iv + t) 1 := lt_of_lt_of_le hlo0 hl1
  have hs0 : 0 < sR iv t := by
    rcases lt_or_eq_of_le hsR0 with h | h
    · exact h
    · rw [← h, zero_mul] at hsl; exact absurd hsl (lt_irrefl 0)
  have hla1 : 0 < lam 4 (J0F iv + t) 1 := lam1_pos hN hJ
  have hlhi0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q := le_trans hsl.le hlh0
  have hlh0i : 0 ≤ lhiOf iv 0 := s3_int_nonneg_of_div hlhi0
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := le_trans (mul_nonneg hsR0 (norm_nonneg _)) h5c
  -- the unit vectors and the angles
  have hv1 := vhatL_unit h0 hC2 hF (k := 0) (by norm_num) ht
  have hsl0 : 0 < sR iv t * lamS iv t := lt_of_lt_of_le hlo0 h5l
  have hμS : 0 < lamS iv t := pos_of_mul_pos_right hsl0 hsR0
  have hS1 : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hμS
  have hnear := phiS_near hv1 hS1 hdk htr0
  have hφS1 : ‖phiS iv t‖ = 1 := phiS_unit iv hJ hμS
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hp1 : ‖phi 4 (J0F iv + t) 1‖ = 1 := dPhi_unit_of_pos _ (S0op_good hN hJ) 0 hla1
  have hψ1 : ‖sigF iv 0 t • phi 4 (J0F iv + t) 1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hp1, one_mul]
  -- ve, dene: θ_0 < 1/2 and the condition of s3_nratio
  have hef : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOf iv s data := rfl
  have hef' : eps0fOf iv s data0 = eps0Of data0 + dyOf iv s data0 := congrFun (congrFun (congrFun hef iv) s) data0
  have hvf : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl
  have hvf' : veOf iv s data0 = SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data0) :=
    congrFun (congrFun (congrFun hvf iv) s) data0
  have hde : deneOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOf iv s data * veOf iv s data).lo := rfl
  have hde' : deneOf iv s data0 = (veOf iv s data0 * veOf iv s data0).lo := congrFun (congrFun (congrFun hde iv) s) data0
  have hE0 : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) := by
    rw [hef']; push_cast; exact add_nonneg (by exact_mod_cast s3_eps0_nonneg data0) (by exact_mod_cast hdy0)
  have hm : (veOf iv s data0).Mem (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := by
    rw [hvf']; exact SI.mem_sub (SI.mem_sub mem_one' (SI.mem_pt _)) (SI.mem_pt _)
  have hdene' : 0 < deneOf iv s data0 := pos_of_mul_pos_right (lt_trans hSQ hdene) (by norm_num)
  have hdene2 := hdene
  rw [hde'] at hdene2
  obtain ⟨hθh, hDe0, hDe1⟩ := s3_theta_gen hm hve hdene2 hth0 hE0
  rw [← hde'] at hDe0 hDe1
  have hw : 0 < 1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hve) hQ0) (s3_lo_le_of_mem hm)
  have hsq : 1 / 2 < (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) ^ 2 := by
    have h' : ((veOf iv s data0 * veOf iv s data0).lo : ℝ) / 2 ^ Q ≤
        (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) *
          (1 - (thetaOf iv 0 : ℝ) / 2 ^ Q - (eps0fOf iv s data0 : ℝ) / 2 ^ Q) := s3_lo_le_of_mem (SI.mem_mul hm hm)
    rw [← hde'] at h'
    rw [sq]; linarith
  have hEf : (eps0fOf iv s data0 : ℝ) / 2 ^ Q = (eps0Of data0 : ℝ) / 2 ^ Q + (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [hef']; push_cast; rw [add_div]
  have hcond := s3_cond hθ' hEp (show (eps0Of data0 : ℝ) / 2 ^ Q ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q by
    rw [hEf]; linarith) hw hsq
  -- the orientation of φS and its sine against ψ
  have horient : 0 ≤ ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ := s3_orient hψ1 hφS1 hθh hθ' hS6 hnear
  have hsga : |sgnS iv t| = 1 := by unfold sgnS; split_ifs <;> norm_num
  have hsθ : ‖phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1)‖ ≤
      (thTrOf iv 0 : ℝ) / 2 ^ Q := by
    have hc : sigF iv 0 t * (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * sigF iv 0 t =
        sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ := by
      linear_combination (sgnS iv t * ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ) * hσ
    have e : phiS iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, phiS iv t⟫_ℝ • (sigF iv 0 t • phi 4 (J0F iv + t) 1) =
        sgnS iv t • (phiS0 iv t - ⟪phi 4 (J0F iv + t) 1, phiS0 iv t⟫_ℝ • phi 4 (J0F iv + t) 1) := by
      show sgnS iv t • phiS0 iv t - ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, sgnS iv t • phiS0 iv t⟫_ℝ •
        (sigF iv 0 t • phi 4 (J0F iv + t) 1) = _
      rw [real_inner_smul_left, real_inner_smul_right, smul_smul, hc, smul_sub, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, hsga, one_mul]
    exact htr
  -- the operators
  have hTopN : ∀ z ∈ Hinv 4, ‖Top 4 (J0F iv + t) z‖ ≤ lam 4 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le _ z hz (Top_mem hN hJ z hz) (fun f g hf hg => (stmt_M1H_holds 4 hN _ hJ f g hf hg).1)
  have hOpN : ∀ z ∈ Hinv 4, ‖Op z‖ ≤ lam 4 (J0F iv + t) 1 * ‖z‖ := fun z hz =>
    s3_norm_le_lam hla1.le Op z hz (hOpH z hz) hOpM
  have hTψ : Top 4 (J0F iv + t) (sigF iv 0 t • phi 4 (J0F iv + t) 1) =
      lam 4 (J0F iv + t) 1 • (sigF iv 0 t • phi 4 (J0F iv + t) 1) := by
    rw [map_smul, show phi 4 (J0F iv + t) 1 = dPhi (S0op 4 (J0F iv + t)) 0 from rfl, Top_dPhi hN hJ 0, smul_comm]; rfl
  -- iterate 0: ⟨ψ, b⟩ > 0 and ‖eT(ψ, b)‖ ≤ eps0 + dy
  obtain ⟨hux0, hM0, hX0, hex0⟩ := hit 0 (by omega)
  have hexE0 : ‖eT (phiS iv t) (xIt iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := by
    have := hex0; rwa [pow_zero, one_mul] at this
  obtain ⟨hk01, hk02⟩ := s3_kappa hψ1 hφS1 horient hsθ hux0 hexE0
  have hKu0 : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux0.le) hk01
  have hψx0 : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux0) hKu0
  have hYx0 : ‖xIt iv s q0 t 0‖ ≤
      (yv0Of iv data0 : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ := by
    calc ‖xIt iv s q0 t 0‖ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ := hk02
      _ = (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hK0.ne']
      _ ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t 0⟫_ℝ :=
          mul_le_mul_of_nonneg_left hKu0 (div_nonneg (by linarith) hK0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hYv hψx0.le
  have hT0 : (Top 4 (J0F iv + t) ^ 0) (bvec 4 (J0F iv + t)) = bvec 4 (J0F iv + t) := by rw [pow_zero]; rfl
  rw [hT0] at hX0
  obtain ⟨hpos0, hdev0⟩ := s3_norm_dev hψ1 hux0 hTr0 (by linarith) hKu0 hX0 hYx0
  obtain ⟨-, heT0⟩ := s3_eps0_class0 h0 hC2 hF hd (hφi 0 (by omega)) ht _ hS6
  have hβ : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, bvec 4 (J0F iv + t)⟫_ℝ := by
    have h1 : 0 < ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) * ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ :=
      mul_pos (by linarith) hux0
    have h2 := lt_of_lt_of_le h1 hpos0
    rw [real_inner_smul_right] at h2
    exact pos_of_mul_pos_right h2 hM0.le
  have heb : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (bvec 4 (J0F iv + t))‖ ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [← s3_eT_smul _ _ hM0.ne', hEf]
    have h1 := norm_sub_norm_le (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (MIt iv s q0 t 0 • bvec 4 (J0F iv + t)))
      (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t 0))
    have heT0' : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (xIt iv s q0 t 0)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := heT0
    linarith [le_trans hdev0 hD]
  -- the model: decay at rate λ_2/λ_1 ≤ r21
  have hla2 : 0 ≤ lam 4 (J0F iv + t) 2 := dLam_nonneg _ (S0op_good hN hJ) 1
  have hla21 : lam 4 (J0F iv + t) 2 ≤ lam 4 (J0F iv + t) 1 := dLam_succ_le _ (S0op_good hN hJ) 0
  have hlhi1 : 0 ≤ lhiOf iv 1 := s3_int_nonneg_of_div (le_trans (mul_nonneg hsR0 hla2) hl2)
  have hr21' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast s3_r21_nonneg hllo hlhi1
  have hr0 : 0 ≤ lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 := div_nonneg hla2 hla1.le
  have hr1 : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 ≤ 1 := (div_le_one hla1).mpr hla21
  have hr_le : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 ≤ (r21Of iv : ℝ) / 2 ^ Q := by
    have e : lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1 =
        (sR iv t * lam 4 (J0F iv + t) 2) / (sR iv t * lam 4 (J0F iv + t) 1) := (mul_div_mul_left _ _ hs0.ne').symm
    rw [e]
    calc (sR iv t * lam 4 (J0F iv + t) 2) / (sR iv t * lam 4 (J0F iv + t) 1) ≤
          ((lhiOf iv 1 : ℝ) / 2 ^ Q) / (sR iv t * lam 4 (J0F iv + t) 1) := div_le_div_of_nonneg_right hl2 hsl.le
      _ ≤ ((lhiOf iv 1 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
          div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hlhi1) hQ0.le) hlo0 hl1
      _ ≤ _ := s3_r21_ge hllo
  have hrr : ∀ k : ℕ, (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ k ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => by
    have h1 := pow_le_pow_left₀ hr0 hr_le k
    have h2 := s3_r21P_ge iv hr21' k
    rw [le_div_iff₀ hQ0]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hQ0.le) h2
  have hR : ∀ k : ℕ, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k => le_trans (pow_nonneg hr0 k) (hrr k)
  have hme := s3_model_eT hJ hσ hβ
  have hE' : (0 : ℝ) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q := div_nonneg hE0 hQ0.le
  have hdene0 : (0 : ℝ) < (deneOf iv s data0 : ℝ) / 2 ^ Q := by linarith
  have hedv := s3_edv_ge (iv := iv) (s := s) (data := data0) hdene'
  have hRR : (((r21POf iv II + r21POf iv (II + 1) : ℤ) : ℝ) / 2 ^ Q) =
      (r21POf iv II : ℝ) / 2 ^ Q + (r21POf iv (II + 1) : ℝ) / 2 ^ Q := by push_cast; rw [add_div]
  rw [hRR] at hedv
  have hedvR : ((r21POf iv II : ℝ) / 2 ^ Q + (r21POf iv (II + 1) : ℝ) / 2 ^ Q) * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) ≤
      (edvOf iv s data0 : ℝ) / 2 ^ Q := by
    have h := s3_geo4 hE' (add_nonneg (hR II) (hR (II + 1))) hdene0 hDe1
    linarith [mul_nonneg (add_nonneg (hR II) (hR (II + 1))) hE']
  have hedv0 : (0 : ℝ) ≤ (edvOf iv s data0 : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg (add_nonneg (hR II) (hR (II + 1))) hE') hedvR
  have hdevm : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t))) -
      eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ II) (bvec 4 (J0F iv + t)))‖ ≤
      (edvOf iv s data0 : ℝ) / 2 ^ Q := by
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [← h, sub_self, norm_zero]; exact hedv0
    · have h1 := (hme i).2
      have h2 := (hme II).2
      have h3 : (lam 4 (J0F iv + t) 2 / lam 4 (J0F iv + t) 1) ^ i ≤ (r21POf iv (II + 1) : ℝ) / 2 ^ Q :=
        le_trans (pow_le_pow_of_le_one hr0 hr1 (show II + 1 ≤ i by omega)) (hrr _)
      have h4 := hrr II
      have hn0 := norm_nonneg (eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) (bvec 4 (J0F iv + t)))
      calc _ ≤ ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ i) (bvec 4 (J0F iv + t)))‖ +
            ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ II) (bvec 4 (J0F iv + t)))‖ := norm_sub_le _ _
        _ ≤ (r21POf iv (II + 1) : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) +
            (r21POf iv II : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) :=
          add_le_add (le_trans h1 (mul_le_mul h3 heb hn0 (hR _))) (le_trans h2 (mul_le_mul h4 heb hn0 (hR _)))
        _ ≤ _ := by linarith
  have hgeo := s3_geo_ge hdene' II
  have hthtr := s3_thtr0_nonneg (iv := iv) (by exact_mod_cast htr0) hthl
  have hyveq := s3_yv_eq iv s data0
  have hsq2u : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' hθ') (s3_umul_ge _ _)
  have hgeo2 := s3_geo4 hE' (hR II) hdene0 hDe1
  have hth0' : (0 : ℝ) ≤ (thtr0Of iv : ℝ) / 2 ^ Q := div_nonneg hthtr hQ0.le
  have hyvm : ‖eT (sigF iv 0 t • phi 4 (J0F iv + t) 1) ((Top 4 (J0F iv + t) ^ II) (bvec 4 (J0F iv + t)))‖ + 1 ≤
      (yvOf iv s data0 : ℝ) / 2 ^ Q := by
    have h1 := le_trans (hme II).2 (mul_le_mul (hrr II) heb (norm_nonneg _) (hR _))
    have h2 := mul_nonneg (hR II) hE'
    have h3 := mul_nonneg (Real.sqrt_nonneg 2) hθ'
    linarith
  -- deepOf's a ≤ s λ_1 (the cut ratio at ψ of x_II)
  obtain ⟨hdAa, haE, hamE, ham'0, ha0, hηE⟩ := s3_deepOf_spec hdo
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ℓ = ((SI.pt (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) -
      SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOf iv s data0))) /
      (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data0)))).lo := ⟨_, rfl⟩
  have hlg := s3_alo_gen (TM.lower (ctxOf iv) s.2.2.1[II + 1]!)
    (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOf iv s data0))
    (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data0)) hdAa
  rw [← hℓ] at hlg haE
  have hyv0i : 0 ≤ yvOf iv s data0 := by
    have h := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hyvm
    exact s3_int_nonneg_of_div (le_trans zero_le_one h)
  have h2u := s3_sq2u (thetaOf iv 0) (yvOf iv s data0) hθ0 hyv0i
  have h3u := s3_sq2u3 (thetaOf iv 0) (lhiOf iv 0) (yvOf iv s data0) hθ0 hlh0i hyv0i
  have hum := s3_umul_ge (lhiOf iv 0) (dyOf iv s data0)
  have hum0 : (0 : ℝ) ≤ (umul (lhiOf iv 0) (dyOf iv s data0) : ℝ) / 2 ^ Q := le_trans (mul_nonneg hlhi0 hdy0') hum
  have haℓ : (a : ℝ) / 2 ^ Q = (ℓ : ℝ) / 2 ^ Q - (umul (lhiOf iv 0) (dyOf iv s data0) : ℝ) / 2 ^ Q := by
    rw [haE]; push_cast; rw [sub_div]
  have ha0' : (0 : ℝ) < (a : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast ha0) hQ0
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) / 2 ^ Q := by linarith
  have hAiN : (ℓ : ℝ) / 2 ^ Q * (1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data0 : ℝ) / 2 ^ Q)) ≤
      ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q -
        Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ((lhiOf iv 0 : ℝ) / 2 ^ Q) * ((yvOf iv s data0 : ℝ) / 2 ^ Q) := by
    have h4 := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) *
      ((yvOf iv s data0 : ℝ) / 2 ^ Q) ≤ 1 + (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data0) : ℝ) / 2 ^ Q by
        linarith) hℓ0
    linarith
  -- x_II: κ0, the normalization at v̂_0 with yv
  have hexE : ‖eT (phiS iv t) (xIt iv s q0 t II)‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q :=
    le_trans hex (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1))
  obtain ⟨hk1, -⟩ := s3_kappa hψ1 hφS1 horient hsθ hux hexE
  have hKu : (kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ ≤
      ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ := le_trans (mul_le_mul_of_nonneg_right hK1 hux.le) hk1
  have hψx : 0 < ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ := lt_of_lt_of_le (mul_pos hK0 hux) hKu
  have hεN0 : 0 ≤ (dLam (compS iv t) 1 / lamS iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q) :=
    mul_nonneg (pow_nonneg hρ0 _) hEp
  have hεNE : (dLam (compS iv t) 1 / lamS iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤ (eps0fOf iv s data0 : ℝ) / 2 ^ Q :=
    le_trans (mul_le_of_le_one_left hEp (pow_le_one₀ hρ0 hρ1)) (by rw [hEf]; linarith)
  obtain ⟨hvxN, hNN⟩ := s3_nratio hφS1 hv1 hnear hux hex (s3_cond hθ' hεN0 hεNE hw hsq)
  have hyvN : 1 + 2 * ((dLam (compS iv t) 1 / lamS iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q)) +
      Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) ≤ (yvOf iv s data0 : ℝ) / 2 ^ Q := by
    have h1 : (dLam (compS iv t) 1 / lamS iv t) ^ II * ((eps0Of data0 : ℝ) / 2 ^ Q) ≤
        (r21POf iv II : ℝ) / 2 ^ Q * ((eps0fOf iv s data0 : ℝ) / 2 ^ Q) :=
      mul_le_mul (hrk II) (by rw [hEf]; linarith) hEp (hR II)
    linarith
  have hNbN : ‖xIt iv s q0 t II‖ ≤ (yvOf iv s data0 : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t II⟫_ℝ :=
    le_trans hNN (mul_le_mul_of_nonneg_right hyvN hvxN.le)
  have hy : embS 4 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k' * phiIt iv s q0 II t k'.val else 0) t) =
      sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II)) :=
    s3_embS_kfun hC .S (S0op 4 (J0F iv + t)) (fun z _ => Top_mem hN hJ _ (PH_mem z))
      (fun i' j' => M4_eq_inner G2Num.Link.sixjSqR (hC.2.2.1 iv.L) hJ hst i' j') _
  have hnst := s3_nst_le h0 hC2 hF h2i (hφi II (by omega)) ht
  rw [hy] at hnst
  have hab : ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t II⟫_ℝ ≤
      ⟪vhatL iv 0 t, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ := by
    have h2 : ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q ≤
        ⟪vhatL iv 0 t, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ /
          ⟪vhatL iv 0 t, xIt iv s q0 t II⟫_ℝ := by rw [div_le_iff₀ hQ0]; exact hnst
    calc ((TM.lower (ctxOf iv) s.2.2.1[II + 1]! : ℤ) : ℝ) / 2 ^ Q * ⟪vhatL iv 0 t, xIt iv s q0 t II⟫_ℝ ≤
        ⟪vhatL iv 0 t, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ /
          ⟪vhatL iv 0 t, xIt iv s q0 t II⟫_ℝ * ⟪vhatL iv 0 t, xIt iv s q0 t II⟫_ℝ :=
        mul_le_mul_of_nonneg_right h2 hvxN.le
      _ = _ := div_mul_cancel₀ _ hvxN.ne'
  have hxH : xIt iv s q0 t II ∈ Hinv 4 := embS_mem_Hinv _ _
  have hS0x : S0op 4 (J0F iv + t) (xIt iv s q0 t II) = Top 4 (J0F iv + t) (xIt iv s q0 t II) := by
    show Top 4 (J0F iv + t) (PH 4 (xIt iv s q0 t II)) = _; rw [PH_of_mem _ hxH]
  have hySN : ‖sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))‖ ≤
      sR iv t * lam 4 (J0F iv + t) 1 * ‖xIt iv s q0 t II‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (s3_PL_norm_le _ _) (by rw [hS0x]; exact hTopN _ hxH)) hs0.le
  have hcutN := s3_alo (sigF iv 0 t • phi 4 (J0F iv + t) 1) (vhatL iv 0 t) (xIt iv s q0 t II)
    (sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))) (by rw [norm_sub_rev]; exact hS6) hvxN hySN hab hNbN
    hlh0 (mul_nonneg hsR0 hla1.le) hℓ0 hAiN
  -- the cut ratio at ψ is at most s λ_1 + bx_II/κ0
  obtain ⟨htb, hbx0⟩ := trunc_hb h0 hC2 hF htc hgrid (hφi II (by omega)) (hcxl II (by omega)) (hbeta II (by omega)) ht
    hnear hs0
  have hupper : ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ ≤
      sR iv t * lam 4 (J0F iv + t) 1 * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ +
        (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ := by
    have e1 : ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, S0op 4 (J0F iv + t) (xIt iv s q0 t II)⟫_ℝ =
        lam 4 (J0F iv + t) 1 * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ := by
      rw [hS0x, ← inner_map_sa _ (Top_isSelfAdjoint hN hJ), hTψ, real_inner_smul_left]
    have e2 : ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, sR iv t • PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ =
        sR iv t * (⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, S0op 4 (J0F iv + t) (xIt iv s q0 t II)⟫_ℝ -
          ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, S0op 4 (J0F iv + t) (xIt iv s q0 t II) -
            PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ) := by
      rw [real_inner_smul_right, inner_sub_right]; ring
    have h3 : -⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, S0op 4 (J0F iv + t) (xIt iv s q0 t II) -
        PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ ≤
        ‖S0op 4 (J0F iv + t) (xIt iv s q0 t II) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))‖ := by
      have := abs_real_inner_le_norm (sigF iv 0 t • phi 4 (J0F iv + t) 1)
        (S0op 4 (J0F iv + t) (xIt iv s q0 t II) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II)))
      rw [hψ1, one_mul] at this
      linarith [neg_abs_le ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, S0op 4 (J0F iv + t) (xIt iv s q0 t II) -
        PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))⟫_ℝ]
    have h4 : sR iv t * ‖S0op 4 (J0F iv + t) (xIt iv s q0 t II) - PL 4 iv.L (S0op 4 (J0F iv + t) (xIt iv s q0 t II))‖ ≤
        (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ := by
      have hb1 := mul_le_mul_of_nonneg_left htb hs0.le
      rwa [show sR iv t * ((bxOf iv s II : ℝ) / 2 ^ Q / sR iv t * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ) =
        (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ by
          rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hs0.ne']] at hb1
    rw [e2, e1]
    have h5 := mul_le_mul_of_nonneg_left h3 hs0.le
    linarith
  have hbt := s3_bx_trel hC2 htc s htl ht0 hu0b
  have hl0' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hbxT : (bxOf iv s II : ℝ) / 2 ^ Q ≤ (trelOf iv s : ℝ) / 2 ^ Q * ((lhiOf iv 0 : ℝ) / 2 ^ Q) := by
    have h1 : (bxOf iv s II : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q * (lloOf iv 0 : ℝ) := by
      rw [div_le_iff₀ hl0'] at hbt; exact hbt
    calc (bxOf iv s II : ℝ) / 2 ^ Q ≤ (trelOf iv s : ℝ) / 2 ^ Q * (lloOf iv 0 : ℝ) / 2 ^ Q :=
          div_le_div_of_nonneg_right h1 hQ0.le
      _ = (trelOf iv s : ℝ) / 2 ^ Q * ((lloOf iv 0 : ℝ) / 2 ^ Q) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans hl1 hlh0) hTr0
  have hTK : (trelOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data0 : ℝ) / 2 ^ Q) ≤ (dyOf iv s data0 : ℝ) / 2 ^ Q := by
    refine le_trans ?_ hD
    rw [div_le_div_iff₀ hK0 (by linarith)]
    have h1 : (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q ≤
        (1 + (yv0Of iv data0 : ℝ) / 2 ^ Q) * ((kap0Of iv data0 : ℝ) / 2 ^ Q) := by
      linarith [mul_nonneg hYv0 hK0.le, hTr0]
    calc (trelOf iv s : ℝ) / 2 ^ Q * ((kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) ≤
        (trelOf iv s : ℝ) / 2 ^ Q * ((1 + (yv0Of iv data0 : ℝ) / 2 ^ Q) * ((kap0Of iv data0 : ℝ) / 2 ^ Q)) :=
        mul_le_mul_of_nonneg_left h1 hTr0
      _ = _ := by ring
  have hlsl : (ℓ : ℝ) / 2 ^ Q * ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ ≤
      (sR iv t * lam 4 (J0F iv + t) 1 + (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data0 : ℝ) / 2 ^ Q)) *
        ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ := by
    have h1 : (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ ≤
        (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data0 : ℝ) / 2 ^ Q) *
          ⟪sigF iv 0 t • phi 4 (J0F iv + t) 1, xIt iv s q0 t II⟫_ℝ := by
      have hbK : (bxOf iv s II : ℝ) / 2 ^ Q ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data0 : ℝ) / 2 ^ Q) *
          ((kap0Of iv data0 : ℝ) / 2 ^ Q) := by
        have h2 := mul_le_mul_of_nonneg_left hTK hlhi0
        rw [mul_div_assoc', div_le_iff₀ hK0] at h2
        linarith
      have hbx' : (0 : ℝ) ≤ (bxOf iv s II : ℝ) / 2 ^ Q := div_nonneg hbx0 hQ0.le
      calc (bxOf iv s II : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ ≤
          (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data0 : ℝ) / 2 ^ Q) * ((kap0Of iv data0 : ℝ) / 2 ^ Q) *
            ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ := mul_le_mul_of_nonneg_right hbK hux.le
        _ = (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data0 : ℝ) / 2 ^ Q) *
            ((kap0Of iv data0 : ℝ) / 2 ^ Q * ⟪phiS iv t, xIt iv s q0 t II⟫_ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hKu (mul_nonneg hlhi0 hdy0')
    linarith
  have haS : (a : ℝ) / 2 ^ Q ≤ sR iv t * lam 4 (J0F iv + t) 1 := by
    have h1 := le_of_mul_le_mul_right hlsl hψx
    linarith
  -- the deep core
  have hamE' : (am' : ℝ) / 2 ^ Q = (a : ℝ) / 2 ^ Q - (umul (lhiOf iv 0) (edvOf iv s data0) : ℝ) / 2 ^ Q := by
    rw [hamE]; push_cast; rw [sub_div]
  have hume := s3_umul_ge (lhiOf iv 0) (edvOf iv s data0)
  have hedv0i : 0 ≤ edvOf iv s data0 := s3_int_nonneg_of_div hedv0
  have hume0 : 0 ≤ umul (lhiOf iv 0) (edvOf iv s data0) := s3_int_nonneg_of_div (le_trans (mul_nonneg hlhi0 hedv0) hume)
  have hama : am' ≤ a := by rw [hamE]; omega
  have heta := s3_eta_ge (lhiOf iv 0) (edvOf iv s data0) (yvOf iv s data0) a am' ha0 ham'0 hlh0i hedv0i hyv0i hama
  rw [← hηE] at heta
  have hfac := le_hi_of_mem (SI.mem_mul (SI.mem_div (SI.mem_add mem_one' (SI.mem_div (SI.mem_mul
    (SI.mem_pt (lhiOf iv 0)) (SI.mem_pt (yvOf iv s data0))) (SI.mem_pt av) (Or.inl (show (0 : ℤ) < (SI.pt av).lo from
      hav0)))) (SI.mem_pt amv) (Or.inl (show (0 : ℤ) < (SI.pt amv).lo from hamv0))) (SI.mem_pt (edvOf iv s data0)))
  have hcore := s3_dcore hJ Op (sigF iv 0 t • phi 4 (J0F iv + t) 1) II i hTopN hOpN hTψ hψ1 (hme II).1 (hme i).1
    hdevm hyvm hs0 hlh0 hla1.le haS (div_le_div_of_nonneg_right (by exact_mod_cast hama) hQ0.le)
    (div_pos (by exact_mod_cast ham'0) hQ0) (div_le_div_of_nonneg_right (by exact_mod_cast hav) hQ0.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast hamv) hQ0.le) (div_pos (by exact_mod_cast hav0) hQ0)
    (div_pos (by exact_mod_cast hamv0) hQ0) heta hfac
  refine ⟨le_trans hcore.1 (div_le_div_of_nonneg_right (by exact_mod_cast hη) hQ0.le), hcore.2.1, hcore.2.2⟩

end G2Num.Cert5c
