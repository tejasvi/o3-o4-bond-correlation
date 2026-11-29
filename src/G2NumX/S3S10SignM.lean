/-
G2Num.S3S10Sign (S10 stage 10, part 1; core 5c, model 4): the signs of the stage-10 radii, and stmt_iter_rad.
The Combes-Thomas constants con_i = (e^{-2(L+1)d} √κ Λ²).hi are ≥ 0 at every grid point (a product whose factors have upper
ends ≥ 0, the last a square), so β ≥ 0 and bx_j ≥ 0 with no condition on the grid; with the verdict, trel ≥ 0, yv0 ≥ 0 and
dy ≥ 0. Once lhi_1 ≥ 0, r21 ≥ 0, r21^k ≥ 0 and ed ≥ 0. lhi_1 ≥ llo_1 > 0 holds because lamT_1 = addball(frRho_1, r) with r ≥ 0
and frRho_1 encloses the Rayleigh quotient ρ_1 (stmt_S1_frame2, from stmt_S0_vtmv2 by S1_frame2_of_vtmv2). stmt_iter_rad
(CertS13 e689c775 l.23-26, copied in G2NumX.CertStmtsIR) follows from stmt_S0_vtmv2.
-/
import G2NumX.S3S8BoundM
import G2NumX.CertS13

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### integer and interval signs -/

theorem s3_SQ_pos : (0 : ℤ) < SQ := by unfold SQ; positivity

theorem s3_BIG_pos : (0 : ℤ) < SI.BIG := by unfold SI.BIG SQ; positivity

theorem s3_cdiv_nonneg {x d : ℤ} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ cdiv x d := by
  have h := Int.ediv_le_ediv hd (show -x ≤ 0 by omega)
  rw [Int.zero_ediv] at h
  show 0 ≤ -((-x) / d)
  omega

theorem s3_cdQ_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ cdQ x := s3_cdiv_nonneg hx s3_SQ_pos

theorem s3_umul_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ umul a b := s3_cdQ_nonneg (mul_nonneg ha hb)

theorem s3_int_nonneg_of_div {x : ℤ} (h : (0 : ℝ) ≤ (x : ℝ) / 2 ^ Q) : 0 ≤ x := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 := mul_nonneg h hQ0.le
  rw [div_mul_cancel₀ _ hQ0.ne'] at h2
  exact_mod_cast h2

theorem s3_mul_hi_nonneg {a b : SI} (ha : 0 ≤ a.hi) (hb : 0 ≤ b.hi) : 0 ≤ (a * b).hi := by
  show 0 ≤ (SI.mul a b).hi
  unfold SI.mul
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    show 0 ≤ cdQ (a.lo * b.lo)
    rw [h.1, h.2]
    exact s3_cdQ_nonneg (mul_nonneg ha hb)
  · show 0 ≤ cdQ (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
    exact s3_cdQ_nonneg (le_trans (mul_nonneg ha hb) (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem s3_sq_hi_nonneg (a : SI) : 0 ≤ (a * a).hi := by
  show 0 ≤ (SI.mul a a).hi
  unfold SI.mul
  split
  · show 0 ≤ cdQ (a.lo * a.lo)
    exact s3_cdQ_nonneg (mul_self_nonneg _)
  · show 0 ≤ cdQ (max (max (a.lo * a.lo) (a.lo * a.hi)) (max (a.hi * a.lo) (a.hi * a.hi)))
    exact s3_cdQ_nonneg (le_trans (mul_self_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem s3_sqrt_hi_nonneg (a : SI) : 0 ≤ (SI.sqrt a).hi := by
  unfold SI.sqrt
  dsimp only
  omega

theorem s3_expI_hi_pos (n d : ℤ) : 0 < (expI (SI.smulN n (SI.pt d))).hi := by
  have h := (mem_expI (SI.mem_smulN n (SI.mem_pt d))).2
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 : (0 : ℝ) < ((expI (SI.smulN n (SI.pt d))).hi : ℝ) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hQ0) h
  exact_mod_cast h2

/-! ### β ≥ 0 and bx ≥ 0 -/

/-- the Combes-Thomas constant of a grid point of a model-4 interval is ≥ 0 -/
theorem s3_ctCon4_nonneg (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (d : ℤ) : 0 ≤ ctCon 4 cf ks kapt Ja d := by
  unfold ctCon
  rw [ite_eq_right (show ¬ (((4 : ℕ) == 3) = true) by decide)]
  split
  · exact s3_mul_hi_nonneg (s3_mul_hi_nonneg (s3_expI_hi_pos _ _).le (s3_sqrt_hi_nonneg _)) (s3_sq_hi_nonneg _)
  · exact le_rfl

theorem s3_beta_nonneg {iv : IvData} (hm : iv.model = 4) (x : Array Int) : 0 ≤ beta (ctOf iv) x := by
  rw [beta_eq]
  rcases foldl_min_cases (fun i => (ctOf iv).valid[i]!) (betaTerm (ctOf iv) x) (List.range' 0 (ctOf iv).con.size) SI.BIG
    with h | ⟨i, hi, -, he⟩
  · rw [h]; exact s3_BIG_pos.le
  · rw [he]
    have hsz : (ctOf iv).con.size = (unpackI iv.grid).size :=
      mkCT_con_size iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv)
    have hi' : i < (unpackI iv.grid).size := by
      rw [List.mem_range'_1] at hi
      omega
    have hc : 0 ≤ (ctOf iv).con[i]! := by
      show 0 ≤ (mkCT iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv)).con[i]!
      rw [mkCT_con_get _ _ _ _ _ _ _ hi', hm]
      exact s3_ctCon4_nonneg _ _ _ _ _
    unfold betaTerm
    exact s3_cdiv_nonneg (mul_nonneg hc (by positivity)) (by unfold SQ SP; positivity)

theorem s3_inI_zero (iv : IvData) : InI iv 0 := by
  unfold InI G2Num.L5.hQ
  rw [abs_zero, zero_mul]
  positivity

theorem s3_sc_nonneg {iv : IvData} (hC2 : HypC2 iv) : 0 ≤ scOf iv := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := sR_le_sc hC2 (s3_inI_zero iv)
  have hs : 0 ≤ sR iv 0 := by
    unfold sR
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have h2 : (0 : ℝ) ≤ (scOf iv : ℝ) := le_trans (mul_nonneg hs hQ0.le) h
  exact_mod_cast h2

/-- bx_j ≥ 0 for every j, with no condition on cxl, β or the grid -/
theorem s3_bx_nonneg {iv : IvData} (hC2 : HypC2 iv) (s : ItSt) (j : ℕ) : 0 ≤ bxOf iv s j := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  by_cases h : 0 < cxlOf iv s j
  · have hU0 : 0 ≤ umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv) :=
      s3_umul_nonneg (s3_beta_nonneg hC2.1.1 _) (s3_sc_nonneg hC2)
    have hbx : bxOf iv s j = (SI.pt (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv)) /
        SI.pt (cxlOf iv s j)).hi := by
      unfold bxOf
      dsimp only
      rw [ite_eq_left (show TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[j]!) -
        umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[j]!) > 0 from h)]
      rfl
    rw [hbx]
    have hm := (SI.mem_div (SI.mem_pt (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv)))
      (SI.mem_pt (cxlOf iv s j)) (Or.inl (show (0 : ℤ) < (SI.pt (cxlOf iv s j)).lo from h))).2
    have h1 : (0 : ℝ) ≤ ((umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv) : ℤ) : ℝ) / 2 ^ Q /
        ((cxlOf iv s j : ℝ) / 2 ^ Q) * 2 ^ Q :=
      mul_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hU0) hQ0.le) (div_nonneg (by exact_mod_cast h.le) hQ0.le))
        hQ0.le
    exact_mod_cast le_trans h1 hm
  · have hbx : bxOf iv s j = SI.BIG := by
      unfold bxOf
      dsimp only
      rw [ite_eq_right (show ¬ (TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[j]!) -
        umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[j]!) > 0) from h)]
    rw [hbx]; exact s3_BIG_pos.le

/-! ### the verdict's stage checks -/

theorem s3_all4 {f : ℕ → Bool} (h : (List.range' 0 4).all f = true) {k : ℕ} (hk : k < 4) : f k = true :=
  List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨Nat.zero_le k, by omega⟩)

theorem s3_verdict_parts {iv : IvData} (hv : verdictOf iv = true) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) :
    frameOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧
      truncClassOk iv s data0 = true := by
  unfold verdictOf at hv
  simp only [hs, hd, Bool.and_eq_true, and_assoc] at hv
  obtain ⟨-, h2, h3, h4, h5, h6, -, h8, -⟩ := hv
  exact ⟨h2, h3, h4, h5, h6, h8⟩

theorem s3_tco {iv : IvData} {s : ItSt} {data : Array CData} (h : truncClassOk iv s data = true) :
    0 < u0bOf iv ∧ SQ < 2 * (kap0Of iv data - trelOf iv s) ∧ 0 < kap0Of iv data ∧ 0 < (veOf iv s data).lo ∧
      SQ < 2 * deneOf iv s data ∧ 0 < (SI.one - SI.pt (thTrOf iv 0)).lo := by
  unfold truncClassOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

theorem s3_schur1 {iv : IvData} (h : schurOk1 iv = true) : 0 ≤ tausOf iv ∧ ∀ k < 4, tausOf iv < rloOf iv k := by
  unfold schurOk1 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.2, fun k hk => of_decide_eq_true (s3_all4 h.1.1 hk)⟩

theorem s3_schur2 {iv : IvData} (h : schurOk2 iv = true) : ∀ k < 4, tausOf iv < lloOf iv k := by
  unfold schurOk2 at h
  exact fun k hk => of_decide_eq_true (s3_all4 h hk)

theorem s3_gaps {iv : IvData} (h : gapsOk iv = true) : (∀ k < 4, 0 < denloOf iv k) ∧ ∀ k < 4, 0 < gapOf iv k := by
  unfold gapsOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fun k hk => of_decide_eq_true (s3_all4 h.1.1 hk), fun k hk => of_decide_eq_true (s3_all4 h.1.2 hk)⟩

theorem s3_truncOk_tc {iv : IvData} (h : truncOk iv = true) : (tcC iv).ok = true := by
  unfold truncOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-! ### trel, eps(0), kap0, yv0, dy -/

theorem s3_trel_nonneg {iv : IvData} (hC2 : HypC2 iv) (htc : (tcC iv).ok = true) (s : ItSt)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (hu0b : 0 < u0bOf iv) : 0 ≤ trelOf iv s := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hρ1 := rho_ge_one htl ht0
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q by linarith) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hQb := Qb_nonneg hC2.1 htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (s3_inI_zero iv))
  have hbx : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonneg hC2 s j
  have h := trel_ge iv s hllo hu0b hr0 hQb hebs (fun j _ => hbx j)
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hE := truncE_nonneg (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (E0 := ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
    (c := fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (div_nonneg hr0 hQ0.le)
    (div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le) (fun j => div_nonneg (hbx j) hl'.le) (II + 2)
  exact s3_int_nonneg_of_div (le_trans hE h)

theorem s3_eps0_fold : ∀ (l : List CData) (a : ℤ),
    a ≤ l.foldl (fun a d => if d.pos == 0 then max a d.neps else a) a ∧
      ∀ d ∈ l, d.pos = 0 → d.neps ≤ l.foldl (fun a d => if d.pos == 0 then max a d.neps else a) a
  | [], a => ⟨le_rfl, fun d hd => absurd hd List.not_mem_nil⟩
  | d :: l, a => by
    obtain ⟨h1, h2⟩ := s3_eps0_fold l (if d.pos == 0 then max a d.neps else a)
    simp only [List.foldl_cons]
    refine ⟨le_trans ?_ h1, fun d' hd' hp => ?_⟩
    · split
      · exact le_max_left _ _
      · exact le_rfl
    · rcases List.mem_cons.mp hd' with e | hm
      · subst e
        refine le_trans ?_ h1
        rw [ite_eq_left (by simp [hp])]
        exact le_max_right _ _
      · exact h2 d' hm hp

theorem s3_eps0_nonneg (data : Array CData) : 0 ≤ eps0Of data := by
  unfold eps0Of
  rw [← Array.foldl_toList]
  exact (s3_eps0_fold data.toList 0).1

theorem s3_eps0_ge {data : Array CData} {k : ℕ} (hk : k < data.size) (hp : data[k]!.pos = 0) :
    data[k]!.neps ≤ eps0Of data := by
  unfold eps0Of
  rw [← Array.foldl_toList]
  refine (s3_eps0_fold data.toList 0).2 data[k]! ?_ hp
  rw [getElem!_pos data k hk]
  exact Array.mem_def.mp (Array.getElem_mem hk)

theorem s3_kap0_le (iv : IvData) (data : Array CData) :
    (kap0Of iv data : ℝ) / 2 ^ Q ≤ 1 - (thTrOf iv 0 : ℝ) / 2 ^ Q * (1 + (eps0Of data : ℝ) / 2 ^ Q) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_sub mem_one' (SI.mem_mul (SI.mem_pt (thTrOf iv 0)) (SI.mem_add mem_one' (SI.mem_pt (eps0Of data))))).1
  unfold kap0Of
  rw [div_le_iff₀ hQ0]
  exact h

theorem s3_yv0_ge {iv : IvData} {data : Array CData} (hk : 0 < kap0Of iv data) :
    (1 + (eps0Of data : ℝ) / 2 ^ Q) / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_add mem_one' (SI.mem_pt (eps0Of data))) (SI.mem_pt (kap0Of iv data))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data)).lo from hk))).2
  unfold yv0Of
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_ge {iv : IvData} {s : ItSt} {data : Array CData} (hkt : trelOf iv s < kap0Of iv data) :
    (trelOf iv s : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) ≤ (dyOf iv s data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_mul (SI.mem_pt (trelOf iv s)) (SI.mem_add mem_one' (SI.mem_pt (yv0Of iv data))))
    (SI.mem_sub (SI.mem_pt (kap0Of iv data)) (SI.mem_pt (trelOf iv s)))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s)).lo by
      show (0 : ℤ) < kap0Of iv data - trelOf iv s; omega))).2
  unfold dyOf
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_nonneg {iv : IvData} {s : ItSt} {data : Array CData} (htr : 0 ≤ trelOf iv s)
    (hkt : SQ < 2 * (kap0Of iv data - trelOf iv s)) (hk : 0 < kap0Of iv data) : 0 ≤ dyOf iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hSQ := s3_SQ_pos
  have hkt' : trelOf iv s < kap0Of iv data := by omega
  have h := s3_dy_ge hkt'
  have hy := s3_yv0_ge (iv := iv) (data := data) hk
  have he : (0 : ℝ) ≤ 1 + (eps0Of data : ℝ) / 2 ^ Q :=
    add_nonneg zero_le_one (div_nonneg (by exact_mod_cast s3_eps0_nonneg data) hQ0.le)
  have hk' : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk) hQ0
  have hyv : (0 : ℝ) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := le_trans (div_nonneg he hk'.le) hy
  have hd : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < kap0Of iv data - trelOf iv s by omega)) hQ0
  have h0 : (0 : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast htr) hQ0.le) (add_nonneg zero_le_one hyv)) hd.le
  exact s3_int_nonneg_of_div (le_trans h0 h)

/-! ### r21 and ed -/

theorem s3_r21_ge {iv : IvData} (hl0 : 0 < lloOf iv 0) :
    (lhiOf iv 1 : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) ≤ (r21Of iv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_pt (lhiOf iv 1)) (SI.mem_pt (lloOf iv 0))
    (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hl0))).2
  unfold r21Of
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_r21_nonneg {iv : IvData} (hl0 : 0 < lloOf iv 0) (hh : 0 ≤ lhiOf iv 1) : 0 ≤ r21Of iv := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h0 : (0 : ℝ) ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (by exact_mod_cast hh) hQ0.le) (div_nonneg (by exact_mod_cast hl0.le) hQ0.le)
  exact s3_int_nonneg_of_div (le_trans h0 (s3_r21_ge hl0))

theorem s3_r21P_succ (iv : IvData) (k : ℕ) : r21POf iv (k + 1) = umul (r21POf iv k) (r21Of iv) := by
  unfold r21POf; rw [arr_range_foldl, arr_range_foldl, List.range_succ, List.foldl_append]; rfl

theorem s3_r21P_ge (iv : IvData) (hr : 0 ≤ (r21Of iv : ℝ)) :
    ∀ k, ((r21Of iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q ≤ (r21POf iv k : ℝ)
  | 0 => by unfold r21POf; rw [arr_range_foldl]; simp [SQ_cast]
  | k + 1 => by
    rw [s3_r21P_succ]
    have ih := s3_r21P_ge iv hr k
    have h := s3eps_umul_ge (r21POf iv k) (r21Of iv)
    have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
    calc ((r21Of iv : ℝ) / 2 ^ Q) ^ (k + 1) * 2 ^ Q = (((r21Of iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q) * (r21Of iv : ℝ) / 2 ^ Q := by
          rw [pow_succ]; field_simp
      _ ≤ (r21POf iv k : ℝ) * (r21Of iv : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h

theorem s3_si_div (a b : SI) : a / b = SI.div a b := rfl

theorem s3_si_mul (a b : SI) : a * b = SI.mul a b := rfl

theorem s3_si_add (a b : SI) : a + b = SI.add a b := rfl

theorem s3_ed_gen (e R dn : ℤ) (hd : 0 < dn) :
    2 * (1 + (e : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((e : ℝ) / 2 ^ Q) / ((dn : ℝ) / 2 ^ Q) ≤
      ((SI.smulN 2 (SI.one + SI.pt e) * SI.pt R * SI.pt e / SI.pt dn).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_smulN 2 (SI.mem_add mem_one' (SI.mem_pt e)))
    (SI.mem_pt R)) (SI.mem_pt e)) (SI.mem_pt dn) (Or.inl (show (0 : ℤ) < (SI.pt dn).lo from hd))
  have h := le_hi_of_mem hm
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  exact h

theorem s3_ed_ge {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < deneOf iv s data) :
    2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) * (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) *
      ((eps0fOf iv s data : ℝ) / 2 ^ Q) / ((deneOf iv s data : ℝ) / 2 ^ Q) ≤ (edOf iv s data : ℝ) / 2 ^ Q := by
  -- the definition as a function (the kernel compares the bodies structurally; at one argument it would first
  -- reduce the projection .hi of the body and evaluate the core's numbers)
  have he : edOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) *
      SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data)).hi := rfl
  have he' : edOf iv s data = (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) *
      SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data)).hi :=
    congrFun (congrFun (congrFun he iv) s) data
  rw [he']
  exact s3_ed_gen _ _ _ hd

theorem s3_ed_nonneg {iv : IvData} {s : ItSt} {data : Array CData} (hdy : 0 ≤ dyOf iv s data)
    (hd : 0 < deneOf iv s data) (hr : 0 ≤ r21Of iv) : 0 ≤ edOf iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3_ed_ge (iv := iv) (s := s) (data := data) hd
  have he : (0 : ℝ) ≤ (eps0fOf iv s data : ℝ) / 2 ^ Q := by
    unfold eps0fOf; push_cast
    exact div_nonneg (add_nonneg (by exact_mod_cast s3_eps0_nonneg data) (by exact_mod_cast hdy)) hQ0.le
  have hr' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast hr
  have hR : ∀ k, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k =>
    div_nonneg (le_trans (mul_nonneg (pow_nonneg (div_nonneg hr' hQ0.le) _) hQ0.le) (s3_r21P_ge iv hr' k)) hQ0.le
  have hRr : (0 : ℝ) ≤ ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
    push_cast; rw [add_div]; exact add_nonneg (hR _) (hR _)
  have hd' : (0 : ℝ) < (deneOf iv s data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd) hQ0
  have h0 : (0 : ℝ) ≤ 2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) *
      (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) * ((eps0fOf iv s data : ℝ) / 2 ^ Q) /
        ((deneOf iv s data : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one he)) hRr) he) hd'.le
  exact s3_int_nonneg_of_div (le_trans h0 h)

/-! ### lhi_1 ≥ llo_1 from S1 -/

theorem s3_memAt_of_encl {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    TMMemAt f t (φ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  exact ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩

theorem s3_encl_of_memAt (h : ℤ) {f : TM} {t x : ℝ} (hf : TMMemAt f t x) : ∃ φ : ℝ → ℝ, f.Encl h φ ∧ φ t = x := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  exact ⟨fun t' => α0 + α1 * t' + α2 * t' ^ 2 + ρ * t' ^ 3, ⟨α0, α1, α2, h0, h1, h2, fun t' _ => ⟨ρ, hρ, rfl⟩⟩,
    e.symm⟩

theorem s3_lower_le_at {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    (TM.lower (ctxOf iv) f : ℝ) / 2 ^ Q ≤ x := by
  obtain ⟨φ, hφ, e⟩ := s3_encl_of_memAt (G2Num.L5.hQ iv) hf
  rw [← e, div_le_iff₀ (by positivity)]
  exact TM.lower_le hφ hI

theorem s3_le_upper_at {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    x ≤ (TM.upper (ctxOf iv) f : ℝ) / 2 ^ Q := by
  obtain ⟨φ, hφ, e⟩ := s3_encl_of_memAt (G2Num.L5.hQ iv) hf
  rw [← e, le_div_iff₀ (by positivity)]
  exact TM.le_upper hφ hI

theorem s3_memAt_addball {f : TM} {t x : ℝ} {r : ℤ} (hf : TMMemAt f t x) (hr : 0 ≤ r) :
    TMMemAt (TM.addball f r) t x := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  refine ⟨α0, α1, α2, ρ, ?_, h1, h2, hρ, e⟩
  obtain ⟨l, u⟩ := h0
  show ((f.a0.lo - r : ℤ) : ℝ) ≤ α0 * 2 ^ Q ∧ α0 * 2 ^ Q ≤ ((f.a0.hi + r : ℤ) : ℝ)
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  push_cast
  constructor <;> linarith

/-- the radius of lamT_k's ball is ≥ 0 -/
theorem s3_lamT_r_nonneg {iv : IvData} (hG : gapsOk iv = true) (hS1 : schurOk1 iv = true) {k : ℕ} (hk : k < 4) :
    0 ≤ (SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k) +
      cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))).hi := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hdl, hgp⟩ := s3_gaps hG
  obtain ⟨-, hrl⟩ := s3_schur1 hS1
  have hd1 := hdl k hk
  have hg1 := hgp k hk
  have hr1 := hrl k hk
  have hm := (SI.mem_add (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt (frRk iv k)) (SI.mem_pt (frRk iv k)))
      (SI.mem_pt (gapOf iv k)) (Or.inl (show (0 : ℤ) < (SI.pt (gapOf iv k)).lo from hg1)))
      (SI.mem_pt (denloOf iv k)) (Or.inl (show (0 : ℤ) < (SI.pt (denloOf iv k)).lo from hd1)))
    (SI.mem_div (SI.mem_mul (SI.mem_pt (cQsOf iv)) (SI.mem_pt (cQsOf iv)))
      (SI.mem_sub (SI.mem_pt (rloOf iv k)) (SI.mem_pt (tausOf iv)))
      (Or.inl (show (0 : ℤ) < (SI.pt (rloOf iv k) - SI.pt (tausOf iv)).lo by
        show (0 : ℤ) < rloOf iv k - tausOf iv; omega)))).2
  have hg' : (0 : ℝ) < (gapOf iv k : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hg1) hQ0
  have hd' : (0 : ℝ) < (denloOf iv k : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd1) hQ0
  have hr' : (0 : ℝ) < (rloOf iv k : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < rloOf iv k - tausOf iv by omega)) hQ0
  have h1 := div_nonneg (div_nonneg (mul_self_nonneg ((frRk iv k : ℝ) / 2 ^ Q)) hg'.le) hd'.le
  have h2 := div_nonneg (mul_self_nonneg ((cQsOf iv : ℝ) / 2 ^ Q)) hr'.le
  exact_mod_cast le_trans (mul_nonneg (add_nonneg h1 h2) hQ0.le) hm

/-- **lhi_k ≥ llo_k**: lamT_k holds the Rayleigh quotient ρ_k(0) -/
theorem s3_lhi_ge_llo (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true)
    (hG : gapsOk iv = true) (hS1 : schurOk1 iv = true) {k : ℕ} (hk : k < 4) : lloOf iv k ≤ lhiOf iv k := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨-, hrho, -⟩ := G2Num.S3L.S1_frame2_of_vtmv2 h0 iv hC2 hF k hk
  have hm := s3_memAt_of_encl hrho (s3_inI_zero iv)
  have hm2 : TMMemAt (lamTOf iv k) 0 (rhoR iv k 0) := by
    unfold lamTOf
    dsimp only
    exact s3_memAt_addball hm (s3_lamT_r_nonneg hG hS1 hk)
  have h3 : (lloOf iv k : ℝ) / 2 ^ Q ≤ (lhiOf iv k : ℝ) / 2 ^ Q :=
    le_trans (s3_lower_le_at hm2 (s3_inI_zero iv)) (s3_le_upper_at hm2 (s3_inI_zero iv))
  have h4 := mul_le_mul_of_nonneg_right h3 hQ0.le
  rw [div_mul_cancel₀ _ hQ0.ne', div_mul_cancel₀ _ hQ0.ne'] at h4
  exact_mod_cast h4

/-! ### stmt_iter_rad -/

/-- **stmt_iter_rad** (named hypothesis of S13, as frozen): dy ≥ 0 and ed ≥ 0 -/
theorem s3_iter_rad_of (h0 : stmt_S0_vtmv2) : stmt_iter_rad := by
  intro iv hC2 hv s hs data0 hd
  obtain ⟨hF, hG, hT, hS1, hS2, htco⟩ := s3_verdict_parts hv hs hd
  obtain ⟨hu0b, hkt, hk, -, hdene, -⟩ := s3_tco htco
  obtain ⟨ht0, -⟩ := s3_schur1 hS1
  have hl := s3_schur2 hS2
  have htl : tausOf iv < lloOf iv 0 := hl 0 (by norm_num)
  have hl1 : tausOf iv < lloOf iv 1 := hl 1 (by norm_num)
  have htr := s3_trel_nonneg hC2 (s3_truncOk_tc hT) s htl ht0 hu0b
  have hdy := s3_dy_nonneg htr hkt hk
  have hll1 := s3_lhi_ge_llo h0 hC2 hF hG hS1 (k := 1) (by norm_num)
  have hr : 0 ≤ r21Of iv := s3_r21_nonneg (by omega) (by omega)
  have hSQ := s3_SQ_pos
  exact ⟨hdy, s3_ed_nonneg hdy (by omega) hr⟩

end G2Num.Cert5c
