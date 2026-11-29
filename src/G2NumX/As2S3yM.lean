/- generated from G2SJ3.As2S e0eae675 -/
/- generated from S3S10As2.lean b7708004; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10As2 (S10b assembly part 2; core 5c, model 3): the eps bound of a class (min(neps, geo p) + dy, or
geo(iv.II + 1) + dy at the last position), the final data of one class from its model/cut package (al ∋ σ0 σ_{l+1} â_{l+2},
‖ũ‖, ‖Q5 ũ‖ and the block inputs; S9's class_ut and class_q5 at ψ = σ0 φ1), and the membership facts of clsOf, data0Of
and findCOf.
-/
import G2NumX.As1S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

theorem s3_sig_pm {σ : ℝ} (hσ : σ * σ = 1) : σ = 1 ∨ σ = -1 := by
  have : (σ - 1) * (σ + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

theorem s3_uT_sig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ * σ = 1) (φ a b : E) :
    uT (σ • φ) a b = σ • uT φ a b := by
  rcases s3_sig_pm hσ with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [neg_one_smul, neg_one_smul, s3_uT_neg]

/-- **the eps bound of a class**: ‖eT(φ_1, T^k b)‖ ≤ min(neps, geo p) + dy for k = p < iv.II + 1 (class from L1 = s.1[p]),
geo(iv.II + 1) + dy for every k ≥ iv.II + 1 at p = iv.II + 1 -/
theorem s3_neps (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t) {typ p : ℕ} {LE : VT} {d0 : CData}
    (hcd : classDataOf iv s (typ, p, s.1[p]!, LE) = some d0) {k : ℕ}
    (hk : (p < iv.II + 1 ∧ k = p) ∨ (p = iv.II + 1 ∧ iv.II + 1 ≤ k)) :
    ‖eT (phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ k) (bvec 3 (J0S3 iv + t)))‖ ≤
      (((if p = iv.II + 1 then geoOf iv s data0 (iv.II + 1) else min d0.neps (geoOf iv s data0 p)) + dyF iv s data0 : ℤ) : ℝ) /
        2 ^ Q := by
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  obtain ⟨hg, hdev⟩ := s3_epsPos h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt hq0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  obtain ⟨hu0b, hkt, hk0, -, -, -⟩ := s3_tco htco
  have he : 0 ≤ epsVsOf iv := IR.s3_epsVs_nonneg h4 hH htc hcR
  obtain ⟨hcq, hqb⟩ := IR.s3_tc_rows h4 hH htc
  have hcQ : 0 ≤ cQsOf iv :=
    IR.s3_cQs_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv) hcq (IR.s3_sc_nonneg hcR)
  have hllo : 0 < lloOf iv 0 := by omega
  have htrel := s3_trel_nonneg s data0 hllo hu0b (rho_ge_one htl ht0 he) (by exact_mod_cast hqb)
    (le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (IR.s3_inI_zero iv)))
    (add_nonneg (div_nonneg (by exact_mod_cast he) hQ0.le) (div_nonneg (by exact_mod_cast hcQ) hQ0.le))
  have hdy : (0 : ℝ) ≤ (dyF iv s data0 : ℝ) / 2 ^ Q :=
    div_nonneg (by exact_mod_cast s3_dy_nonneg htrel hkt hk0) hQ0.le
  rw [← s3_eT_sig hσ]
  rcases hk with ⟨hp, rfl⟩ | ⟨rfl, hk⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Int.cast_add, Int.cast_min, add_div, ← min_div_div_right hQ0.le]
    have hgk := hg k
    rw [min_eq_left (by omega)] at hgk
    have hφi := phiIt_encl hH hq0 hx0 hok k (by omega)
    obtain ⟨-, hE⟩ := class_eps hH hF hcd hφi ht _ hpt.2.1
    have h1 := norm_sub_norm_le (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ k) (bvec 3 (J0S3 iv + t))))
      (eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t k))
    have hE' : ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t k)‖ ≤ (d0.neps : ℝ) / 2 ^ Q := hE
    have h2 := hdev k (by omega)
    have := le_min (show ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ k) (bvec 3 (J0S3 iv + t)))‖ -
      (dyF iv s data0 : ℝ) / 2 ^ Q ≤ (d0.neps : ℝ) / 2 ^ Q by linarith)
      (show ‖eT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ k) (bvec 3 (J0S3 iv + t)))‖ -
      (dyF iv s data0 : ℝ) / 2 ^ Q ≤ (geoOf iv s data0 k : ℝ) / 2 ^ Q by linarith)
    linarith
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Int.cast_add, add_div]
    have hgk := hg k
    rw [min_eq_right hk] at hgk
    linarith

theorem s3_inH_uT {φ a b : Lp ℝ 2 (mu3 3)} (ha : a ∈ Hinv 3) (hb : b ∈ Hinv 3) : uT φ a b ∈ Hinv 3 :=
  (Hinv 3).smul_mem _ ((Hinv 3).sub_mem hb ((Hinv 3).smul_mem _ ha))

/-- **the final data of one class** from its model/cut package (x1, xE the embedded cut vectors, Δ the fuzz of uT at
ψ = σ0 φ1): al ∋ σ0 σ_{l+1} â_{l+2}, ‖ũ‖ ≤ nut + nf, ‖Q5 ũ‖ ≤ q5 + nf, and the block inputs u = uT(v̂0, x1, xE) -/
theorem s3_fin {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) (hA : angleOk iv = true)
    {s : ItSt} {typ p : ℕ} {L1v LEv : VT} {d0 : CData} (hcd : classDataOf iv s (typ, p, L1v, LEv) = some d0)
    {t : ℝ} (ht : InI iv t)
    (hS6 : ∀ l < 4, ‖vhatL iv l t - sigF iv l t • phi 3 (J0S3 iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL iv l t - ⟪phi 3 (J0S3 iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 3 (J0S3 iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q)
    (ty : EType) (i : ℕ) {nf tf : ℤ} {φ1 φE : ℝ → ℕ → ℝ}
    (hL1 : VTEncl ((s0Of iv).hq) L1v (nSt iv) φ1) (hLE : VTEncl ((s0Of iv).hq) LEv (nSt iv) φE)
    (hnf : ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) -
      uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
        (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤ (nf : ℝ) / 2 ^ Q)
    (htf : ∀ l < 3, |⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2),
      uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) -
        uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤ (tf : ℝ) / 2 ^ Q) :
    (∀ l < 3, TMMemAt (d0.al.map (fun a => TM.addball a tf))[l]! t
      (sigF iv 0 t * sigF iv (l + 1) t * ahat 3 (J0S3 iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0S3 iv + t) ty i‖ ≤ ((d0.nut + nf : ℤ) : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i)‖ ≤ ((d0.q5 + nf : ℤ) : ℝ) / 2 ^ Q ∧
    ∃ u : Lp ℝ 2 (mu3 3), (∀ l < 3, TMMemAt d0.alf[l]! t ⟪vhatL iv (l + 1) t, u⟫_ℝ) ∧ ‖u‖ ≤ (d0.nutf : ℝ) / 2 ^ Q ∧
      ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) - u‖ ≤
        ((d0.du + nf : ℤ) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := S0b.InI_pos3 iv hH ht
  have hσ : sigF iv 0 t * sigF iv 0 t = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  obtain ⟨-, hfal, -, -, -, -⟩ := classData_fields hcd
  obtain ⟨hnutf, hdu, hnut, half, hal⟩ := class_ut hH hF hcd hL1 hLE ht _ (hS6 0 (by norm_num))
  have hq5 := class_q5 hH hF hA hcd hL1 hLE ht _ (hS6 0 (by norm_num)) hef hsin
  obtain ⟨x1, hx1⟩ : ∃ x, x = embS3 (stE iv) (vecAt (nSt iv) φ1 t) := ⟨_, rfl⟩
  obtain ⟨xE, hxE⟩ : ∃ x, x = embS3 (stE iv) (vecAt (nSt iv) φE t) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) :=
    ⟨_, rfl⟩
  rw [← hx1, ← hxE] at hnutf hdu hnut half hal hq5 hnf htf
  rw [← hUd] at hnf htf ⊢
  have hU : U = sigF iv 0 t • uTil 3 (J0S3 iv + t) ty i := by rw [hUd]; exact s3_uT_sig hσ _ _ _
  have hnU : ‖uTil 3 (J0S3 iv + t) ty i‖ = ‖U‖ := by rw [hU, norm_smul, Real.norm_eq_abs, hσa, one_mul]
  have hΔH : U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE ∈ Hinv 3 := by
    have h1 : U ∈ Hinv 3 := by rw [hU]; exact (Hinv 3).smul_mem _ (uTil_mem hN hJ ty i)
    refine (Hinv 3).sub_mem h1 (s3_inH_uT ?_ ?_)
    · rw [hx1]; exact embS_mem_HinvN3 _ _
    · rw [hxE]; exact embS_mem_HinvN3 _ _
  refine ⟨fun l hl => ?_, ?_, ?_, uT (vhatL iv 0 t) x1 xE, half, hnutf, ?_⟩
  · have hm := hal l hl _ (hS6 (l + 1) (by omega))
    have hsz : l < d0.al.size := by rw [hfal]; simp; omega
    rw [getElem!_pos _ l (by simpa using hsz), Array.getElem_map, ← getElem!_pos d0.al l hsz]
    have hc : |⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2), U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE⟫_ℝ| *
        2 ^ Q ≤ (tf : ℝ) := by
      have := htf l hl; rwa [le_div_iff₀ hQ0] at this
    have e : ⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 1 + 1), uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE⟫_ℝ +
        ⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2), U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE⟫_ℝ =
        sigF iv 0 t * sigF iv (l + 1) t * ahat 3 (J0S3 iv + t) ty i (l + 2) := by
      rw [← inner_add_right, add_sub_cancel, hU, real_inner_smul_left, real_inner_smul_right]
      unfold ahat; ring
    exact e ▸ s3_memAt_addball_c hm hc
  · rw [hnU]
    have h1 := norm_le_insert' U (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE)
    push_cast; rw [add_div]; linarith
  · have e : Q5 3 (J0S3 iv + t) U = sigF iv 0 t • Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i) := by rw [hU, map_smul]
    have hn : ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i)‖ = ‖Q5 3 (J0S3 iv + t) U‖ := by
      rw [e, norm_smul, Real.norm_eq_abs, hσa, one_mul]
    have hd : Q5 3 (J0S3 iv + t) U = Q5 3 (J0S3 iv + t) (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE) +
        Q5 3 (J0S3 iv + t) (U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE) := by rw [← map_add, add_sub_cancel]
    have h2 := s3_Q5_norm_le hJ hΔH
    rw [hn, hd]; push_cast; rw [add_div]
    linarith [norm_add_le (Q5 3 (J0S3 iv + t) (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE))
      (Q5 3 (J0S3 iv + t) (U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE))]
  · have e : U - uT (vhatL iv 0 t) x1 xE = (U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE) +
        (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE - uT (vhatL iv 0 t) x1 xE) := by abel
    rw [e]; push_cast; rw [add_div]
    linarith [norm_add_le (U - uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE)
      (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) x1 xE - uT (vhatL iv 0 t) x1 xE)]

/-! ### membership -/

theorem s3_memCls {iv : IvData} {s : ItSt} {cl : Nat × Nat × VT × VT} (h : cl ∈ clsOf iv s) :
    (∃ τ < 3, ∃ p < iv.II + 2, cl = (τ, p, s.1[p]!, vdm (ctxOf iv) (rtOf iv)[τ]! s.1[p]!)) ∨
    ∃ q, (q = 3 ∨ q = 4) ∧ ∃ j, 1 ≤ j ∧ j ≤ iv.II + 1 ∧
      cl = (q, j, s.1[j]!, vsmul (ctxOf iv) s.2.1[j]! ((s.2.2.2[j - 1]!)[q - 2]!)) := by
  unfold clsOf clsS at h
  simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rw [show (s0Of iv).II = iv.II from rfl] at h
  rcases h with ⟨τ, ⟨-, hτ⟩, p, ⟨-, hp⟩, rfl⟩ | ⟨vk, hvk, j, ⟨hj1, hj2⟩, rfl⟩
  · exact Or.inl ⟨τ, by omega, p, by omega, rfl⟩
  · rcases hvk with rfl | rfl
    · exact Or.inr ⟨3, Or.inl rfl, j, hj1, by omega, rfl⟩
    · exact Or.inr ⟨4, Or.inr rfl, j, hj1, by omega, rfl⟩

theorem s3_memD0 {iv : IvData} {s : ItSt} {data0 : Array CData} (hd : data0Of iv s = some data0) :
    (∀ d0 ∈ data0, ∃ cl ∈ clsOf iv s, classDataOf iv s cl = some d0) ∧
    ∀ cl ∈ clsOf iv s, ∃ d0 ∈ data0, classDataOf iv s cl = some d0 := by
  obtain ⟨hsz, hk⟩ := array_mapM_some (classDataOf iv s) (clsOf iv s) data0 hd
  constructor
  · intro d0 hd0
    obtain ⟨k, hk', rfl⟩ := Array.mem_iff_getElem.mp hd0
    refine ⟨(clsOf iv s)[k]!, ?_, ?_⟩
    · rw [getElem!_pos _ k (by omega)]; exact Array.getElem_mem _
    · rw [← getElem!_pos data0 k hk']; exact hk k (by omega)
  · intro cl hcl
    obtain ⟨k, hk', rfl⟩ := Array.mem_iff_getElem.mp hcl
    refine ⟨data0[k]!, ?_, ?_⟩
    · rw [getElem!_pos _ k (by omega)]; exact Array.getElem_mem _
    · rw [← getElem!_pos (clsOf iv s) k hk']; exact hk k hk'

theorem s3_findC {data : Array CData} {typ pos : ℕ} (h : ∃ d ∈ data, d.typ = typ ∧ d.pos = pos) :
    findCOf data typ pos ∈ data ∧ (findCOf data typ pos).typ = typ ∧ (findCOf data typ pos).pos = pos := by
  unfold findCOf
  cases hf : data.find? (fun d => d.typ == typ && d.pos == pos) with
  | none =>
    obtain ⟨d, hd, h1, h2⟩ := h
    have := Array.find?_eq_none.mp hf d hd
    simp [h1, h2] at this
  | some d =>
    have h1 := Array.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨Array.mem_of_find?_eq_some hf, h1.1, h1.2⟩

theorem s3_rel_umul {y x : ℝ} {A V : ℤ} (hA : 0 ≤ (A : ℝ)) (hxV : x ≤ (V : ℝ) / 2 ^ Q)
    (hy : y ≤ (A : ℝ) / 2 ^ Q * x) : y ≤ (umul A V : ℝ) / 2 ^ Q :=
  le_trans hy (le_trans (mul_le_mul_of_nonneg_left hxV (div_nonneg hA (by positivity))) (s3_umul_ge2 A V))

end G2Num.CertSJ3Y.S10
