/-
G2NumX.CertXOKN3 (kernel-only; generated from G2NumX.CertXOK with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertXOK in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertXOKN3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertXOK.
-/
import G2NumX.CertXOK
import G2NumX.CertS13N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
section XA
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the conclusion of stmt_S11_pairs4 / stmt_S11_pairs5_3 at one interval and one J (as in G2NumX.CertStmts13, section A) -/
def pairsConclXN3 (iv : IvData) (s : ItSt) (data0 : Array CData) (etav av amv : Int) (J : ℝ) : Prop :=
  ∃ c : CertR,
        (∀ ty i, c.a2 ty i ≤ c.s2 * ahat 3 J ty i 2) ∧ (∀ ty i, c.a4 ty i ≤ c.s4 * ahat 3 J ty i 4) ∧
        (∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 3 J ty i 3)) ∧
        (∀ d : PairD, d.topBottom → c.pp d ≤ pl 3 J d 2 - pl 3 J d 4) ∧
        (∀ d : PairD, d.topBottom → c.f0 d ≤ pl 3 J d 2 + pl 3 J d 4 + pl 3 J d 3) ∧
        (∀ d : PairD, d.valid → c.base d ≤ bsum 3 J d) ∧
        (∀ d : PairD, d.valid → ‖Q5 3 J (uTil 3 J d.tyL d.iL)‖ * ‖Q5 3 J (uTil 3 J d.tyR d.iR)‖ ≤ c.q55 d) ∧
        (∀ d : PairD, d.valid → ‖uTil 3 J d.tyL d.iL‖ * ‖epsL 3 J d.tyL d.iL‖ * ‖uTil 3 J d.tyR d.iR‖ * ‖epsL 3 J d.tyR d.iR‖ ≤ c.aa d) ∧
        (∀ d : PairD, d.valid → ratA 3 J d ≤ c.ra d) ∧ (∀ d : PairD, d.valid → ratB 3 J d ≤ c.rb d) ∧
        (c.s2 = 1 ∨ c.s2 = -1) ∧ (c.s3 = 1 ∨ c.s3 = -1) ∧ (c.s4 = 1 ∨ c.s4 = -1) ∧
        (∀ ty i, 0 < c.a2 ty i) ∧ (∀ ty i, 0 < c.a4 ty i) ∧ (∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i) ∧
        (∀ d : PairD, d.topBottom → 0 < c.pp d) ∧ (∀ d : PairD, d.topBottom → 0 < c.f0 d) ∧
        (∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d) ∧
        (∀ d : PairD, d.valid → c.mth d ≤ 1) ∧
        (∀ d : PairD, c.mth d = mthC iv s (dataFOf iv s data0 etav av amv) d)

end XA
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
/-- S5's facts at t (the conclusion of G2NumX.CertS11c's s5_at3) -/
def S5atXN3 (iv : IvData) (t : ℝ) : Prop :=
  0 < cR iv ^ 5 * Real.exp (-(kapR iv * t)) ∧
    (∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1) ∧
       cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q) ∧
    cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q ∧
    (∀ k < 4, 0 < lloOf iv k) ∧ 0 ≤ lam5fullOf iv

/-- s5_at3 from the cascade form stmt_S5_schur5_3 at an interval with XOK -/
theorem s5_atXN3 (hS5 : stmt_S5_schur5_3) {iv : IvData} (hC2 : HypC2_3 iv) (hX : XOK iv) (hv : verdictOf iv = true) {t : ℝ}
    (hI : InI iv t) : S5atXN3 iv t := by
  unfold S5atXN3
  obtain ⟨hfr, hgp, htr, hs1, hs2, _, hord, -⟩ := verdict_parts hv
  obtain ⟨hlamT, hl5, -⟩ := hS5 iv hC2 hX hfr hgp htr hs1 hs2 hord
  have hQp := twoQ_pos
  have htaus : 0 ≤ tausOf iv := by
    unfold schurOk1 at hs1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
    exact hs1.2
  have hllo : ∀ k < 4, tausOf iv < lloOf iv k := by
    intro k hk
    unfold schurOk2 at hs2
    rw [List.all_eq_true] at hs2
    have h := hs2 k (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
    simp only [decide_eq_true_eq] at h
    exact h
  have hb : ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1) ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q :=
    fun k hk => ⟨lower_div_le_at (hlamT k hk t hI) hI, le_upper_div_at (hlamT k hk t hI) hI⟩
  have hl5n : 0 ≤ lam5fullOf iv := by
    unfold lam5fullOf; exact htaus.trans (le_max_right _ _)
  refine ⟨?_, hb, hl5 t hI, fun k hk => htaus.trans_lt (hllo k hk), hl5n⟩
  have hcw : 0 ≤ cR iv := by
    unfold cR; have := hC2.2.2; positivity
  rcases eq_or_lt_of_le hcw with h0 | h0
  · exfalso
    have h := (hb 0 (by norm_num)).1
    rw [← h0] at h
    have hz : (0 : ℝ) ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0F iv + t) (0 + 1) = 0 := by ring
    rw [hz] at h
    have hpos : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q :=
      div_pos (by exact_mod_cast htaus.trans_lt (hllo 0 (by norm_num))) hQp
    linarith
  · positivity

/-- the body of S13_c73_of at one interval, from S10's and S5's facts there -/
theorem c7_coreXN3 (hK : KindNormFacts3) (hrad : stmt_iter_rad_3) (hEnum : G2Num.Link.stmt_stRep_isEnum) (hS0 : stmt_S0_vtmv2_3)
    {iv : IvData} (hC2 : HypC2_3 iv) (hv : verdictOf iv = true)
    (hS10 : ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData, data0Of iv s = some data0 →
      ∀ etav av amv : Int, deepFoldOf iv s data0 = some (etav, av, amv) →
        ClassFacts2_3 iv (dataFOf iv s data0 etav av amv) ∧ BlockFacts3 iv (dataFOf iv s data0 etav av amv) ∧
          ClassVecFacts3 iv s data0 (dataFOf iv s data0 etav av amv) etav av amv ∧ IterFacts3 iv s data0)
    (h5 : ∀ t, InI iv t → S5atXN3 iv t) :
    ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∀ i i' : ℕ, 0 < c7det 3 J i i' := by
  intro J hJ i i'
  obtain ⟨s, data0, etav, av, amv, hs, h0, hd⟩ := verdict_some hv
  obtain ⟨-, -, -, hIt⟩ := hS10 s hs data0 h0 etav av amv hd
  obtain ⟨-, -, -, -, -, -, -, hneg, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hdy, hed⟩ := hrad iv hC2 hv s hs data0 h0
  have hI : InI iv (J - J0F iv) := inI_of_memN3 hC2.1 hJ
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  have hE : IsEnum iv.L (stE iv) := hEnum iv.L
  have hQp := twoQ_pos
  obtain ⟨hc5, hlam, -, hllo, -⟩ := h5 _ hI
  rw [hJt] at hlam
  have hlh0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q :=
    (div_pos (by exact_mod_cast hllo 0 (by norm_num)) hQp).le.trans ((hlam 0 (by norm_num)).1.trans (hlam 0 (by norm_num)).2)
  obtain ⟨μL, φL, hμL, hL, hdL⟩ := hIt (J - J0F iv) hI i
  obtain ⟨μR, φR, hμR, hR, hdR⟩ := hIt (J - J0F iv) hI i'
  rw [hJt] at hdL hdR
  have nL := norm_emb_leN3 hE hL hI
  have nR := norm_emb_leN3 hE hR hI
  have dev : ∀ (j : ℕ) {μ : ℝ} {φ : ℝ → ℕ → ℝ},
      ‖embS3 (stE iv) (vecAt (nSt iv) φ (J - J0F iv))‖ ≤ (vnorm (ctxOf iv) s.1[min j (II + 1)]! : ℝ) / 2 ^ Q →
      ‖μ • (Top 3 J ^ j) (bvec 3 J) - embS3 (stE iv) (vecAt (nSt iv) φ (J - J0F iv))‖ ≤
        ((dyOf iv s data0 + (if II + 1 ≤ j then edOf iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ (J - J0F iv)‖ →
      ‖μ • (Top 3 J ^ j) (bvec 3 J) - embS3 (stE iv) (vecAt (nSt iv) φ (J - J0F iv))‖ ≤
        (umul (dyOf iv s data0 + (if (min j (II + 1) == II + 1) = true then edOf iv s data0 else 0))
          (vnorm (ctxOf iv) s.1[min j (II + 1)]!) : ℝ) / 2 ^ Q := by
    intro j μ φ hv h
    rw [ite_min]
    rw [norm_embSN3 hE] at hv
    have hδ : (0 : ℝ) ≤ ((dyOf iv s data0 + (if II + 1 ≤ j then edOf iv s data0 else 0) : ℤ) : ℝ) := by
      exact_mod_cast (by split <;> omega : 0 ≤ dyOf iv s data0 + (if II + 1 ≤ j then edOf iv s data0 else 0))
    exact h.trans ((mul_le_mul_of_nonneg_left hv (div_nonneg hδ hQp.le)).trans (umul_ge _ _))
  have dL' := dev i nL hdL
  have dR' := dev i' nR hdR
  have hshift : ∀ k < 4, ‖kOpN3 kinds4[k]! J‖ ≤ lam 3 J 1 →
      TMMemAt (TM.addball (vdot (ctxOf iv) s.1[min i (II + 1)]! ((s.2.2.2[min i' (II + 1)]!)[k]!))
        (eC iv s data0 (min i (II + 1)) (min i' (II + 1)))) (J - J0F iv)
        (cR iv ^ 5 * Real.exp (-(kapR iv * (J - J0F iv))) *
          ⟪μL • (Top 3 J ^ i) (bvec 3 J), kOpN3 kinds4[k]! J (μR • (Top 3 J ^ i') (bvec 3 J))⟫_ℝ) := by
    intro k hk hKk
    have kv := kind_valN3 hC2.1 hE hS0 hC2.2.1 hC2.2.2 hL hR hI (by rw [hJt]; exact J_posN3 hC2.1 hJ) hk
    rw [← iter_MV hs (min_le_right i' (II + 1)), hJt] at kv
    have hr := kind_radN3 hc5.le dL' nL dR' nR ((mul_le_mul_of_nonneg_left hKk hc5.le).trans (hlam 0 (by norm_num)).2)
    have hm := memAt_addball kv (r := eC iv s data0 (min i (II + 1)) (min i' (II + 1))) (by
      rw [← le_div_iff₀ hQp]
      refine hr.trans ?_
      unfold eC
      simp only [nl_get iv s (show min i (II + 1) < II + 2 by omega), nl_get iv s (show min i' (II + 1) < II + 2 by omega)]
      refine (mul_le_mul_of_nonneg_left ?_ hlh0).trans (umul_ge _ _)
      have k1 := umul_ge (umul (dyOf iv s data0 + (if (min i (II + 1) == II + 1) = true then edOf iv s data0 else 0))
        (vnorm (ctxOf iv) s.1[min i (II + 1)]!)) (vnorm (ctxOf iv) s.1[min i' (II + 1)]! +
        umul (dyOf iv s data0 + (if (min i' (II + 1) == II + 1) = true then edOf iv s data0 else 0))
          (vnorm (ctxOf iv) s.1[min i' (II + 1)]!))
      have k2 := umul_ge (vnorm (ctxOf iv) s.1[min i (II + 1)]!)
        (umul (dyOf iv s data0 + (if (min i' (II + 1) == II + 1) = true then edOf iv s data0 else 0))
          (vnorm (ctxOf iv) s.1[min i' (II + 1)]!))
      push_cast at k1 k2 ⊢
      rw [add_div] at k1 ⊢
      linarith)
    have e : ∀ a b : ℝ, a + (b - a) = b := fun a b => by ring
    rw [e] at hm
    exact hm
  have m0 := hshift 0 (by norm_num) (hK J (J_posN3 hC2.1 hJ)).1
  have m1 := hshift 1 (by norm_num) (hK J (J_posN3 hC2.1 hJ)).2.1
  have m2 := hshift 2 (by norm_num) (hK J (J_posN3 hC2.1 hJ)).2.2.1
  have m3 := hshift 3 (by norm_num) (hK J (J_posN3 hC2.1 hJ)).2.2.2
  have hle := lower_div_le_at (f := cvC iv s data0 (min i (II + 1)) (min i' (II + 1)))
    (memAt_sub (memAt_mul m3 m0 hI) (memAt_mul m1 m2 hI) hI) hI
  have hneg' := negc_spec hneg (show min i (II + 1) < II + 2 by omega) (show min i' (II + 1) < II + 2 by omega)
  have hpos : (0 : ℝ) < (TM.lower (ctxOf iv) (cvC iv s data0 (min i (II + 1)) (min i' (II + 1))) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast hneg') hQp
  rw [show kOpN3 kinds4[0]! J = Top 3 J from rfl, show kOpN3 kinds4[1]! J = TX 3 J from rfl,
    show kOpN3 kinds4[2]! J = TY 3 J from rfl, show kOpN3 kinds4[3]! J = TXY 3 J from rfl] at hle
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
  have key : 0 < (cR iv ^ 5 * Real.exp (-(kapR iv * (J - J0F iv))) * μL * μR) ^ 2 * c7det 3 J i i' := by
    unfold c7det; exact lt_of_lt_of_le hpos (hle.trans (le_of_eq (by ring)))
  exact pos_of_mul_pos_right key (by positivity)

/-- **S13'' (XOK cascade)**: stmt_S13_c74_3 from the cascade forms of S5 and S10 -/
theorem S13_c74_3_of (hK : KindNormFacts3) (hrad : stmt_iter_rad_3) (hEnum : G2Num.Link.stmt_stRep_isEnum)
    (hS0 : stmt_S0_vtmv2_3) (hS5 : stmt_S5_schur5_3) (hS10 : stmt_S10_classes4_3) : stmt_S13_c74_3 := by
  intro iv hC2 hX hv
  exact c7_coreXN3 hK hrad hEnum hS0 hC2 hv (hS10 iv hC2 hX hv) (fun t hI => s5_atXN3 hS5 hC2 hX hv hI)

/-- the body of S11_pairs4_of at one interval, from S5's facts there -/
theorem pairs_coreXN3 {iv : IvData} (hC2 : HypC2_3 iv) (hv : verdictOf iv = true) (h5 : ∀ t, InI iv t → S5atXN3 iv t)
    {s : ItSt} (hs : itOf iv = some s) {data0 : Array CData} (h0 : data0Of iv s = some data0) {etav av amv : Int}
    (hd : deepFoldOf iv s data0 = some (etav, av, amv)) (hCF : ClassFacts2_3 iv (dataFOf iv s data0 etav av amv))
    (hBF : BlockFacts3 iv (dataFOf iv s data0 etav av amv)) {J : ℝ}
    (hJ : J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv)) : pairsConclXN3 iv s data0 etav av amv J := by
  unfold pairsConclXN3
  have hI : InI iv (J - J0F iv) := inI_of_memN3 hC2.1 hJ
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  obtain ⟨hok2, hok3, hok4, hwF0, hwpp, hwsame, hm0, -, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hc5, hlam, hl5, hllo, hl5n⟩ := h5 _ hI
  rw [hJt] at hlam hl5
  have hQp := twoQ_pos
  have hcov := cover h0 etav av amv
  have hmem : ∀ ty i, XCof (dataFOf iv s data0 etav av amv) ty i ∈ dataFOf iv s data0 etav av amv :=
    fun ty i => (hcov ty i).1
  have htyp : ∀ ty i, (XCof (dataFOf iv s data0 etav av amv) ty i).typ = typOf ty := fun ty i => (hcov ty i).2.1
  have hrec : ∀ d : PairD, recd (PRof iv s (dataFOf iv s data0 etav av amv) d)
      (pairLoopOf iv s (dataFOf iv s data0 etav av amv)) := by
    intro d
    obtain ⟨iX, hiX, hxX⟩ := idx_of_mem (hmem d.tyL d.iL)
    obtain ⟨iY, hiY, hxY⟩ := idx_of_mem (hmem d.tyR d.iR)
    have h := pairLoop_rec iv s (dataFOf iv s data0 etav av amv) hiX hiY
    rw [hxX, hxY] at h
    exact h
  have hopp : ∀ d : PairD, d.topBottom →
      sideOf (XCof (dataFOf iv s data0 etav av amv) d.tyL d.iL).typ *
        sideOf (XCof (dataFOf iv s data0 etav av amv) d.tyR d.iR).typ < 0 := by
    intro d htb; rw [htyp, htyp]; exact (tb_iff d).mp htb
  have hsame : ∀ d : PairD, ¬ d.topBottom →
      ¬ (sideOf (XCof (dataFOf iv s data0 etav av amv) d.tyL d.iL).typ *
        sideOf (XCof (dataFOf iv s data0 etav av amv) d.tyR d.iR).typ < 0) := by
    intro d htb; rw [htyp, htyp]; exact fun h => htb ((tb_iff d).mpr h)
  have hm1 : ∀ d : PairD, (PRof iv s (dataFOf iv s data0 etav av amv) d).m ≤ 1 := fun d => (hrec d).2.2.trans hm0
  refine ⟨
    { d12 := 0, d23 := 0, d34 := 0, d45 := 0, conv := 0, x22 := 0, par := 0,
      s2 := (s2Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF3 iv 0 (J - J0F iv) * sigF3 iv 1 (J - J0F iv)),
      s3 := (s3Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF3 iv 0 (J - J0F iv) * sigF3 iv 2 (J - J0F iv)),
      s4 := (s4Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF3 iv 0 (J - J0F iv) * sigF3 iv 3 (J - J0F iv)),
      a2 := fun ty i => (TM.lower (ctxOf iv) (TM.smulN (s2Of (dataFOf iv s data0 etav av amv))
        (XCof (dataFOf iv s data0 etav av amv) ty i).al[0]!) : ℝ) / 2 ^ Q,
      a4 := fun ty i => (TM.lower (ctxOf iv) (TM.smulN (s4Of (dataFOf iv s data0 etav av amv))
        (XCof (dataFOf iv s data0 etav av amv) ty i).al[2]!) : ℝ) / 2 ^ Q,
      a3 := fun ty i => if ty = EType.h then 0 else (TM.lower (ctxOf iv) (TM.smulN
        (s3Of (dataFOf iv s data0 etav av amv) * sideOf (typOf ty))
        (XCof (dataFOf iv s data0 etav av amv) ty i).al[1]!) : ℝ) / 2 ^ Q,
      pp := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q,
      f0 := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q,
      base := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q,
      q55 := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q,
      aa := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q,
      ra := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) / 2 ^ Q,
      rb := fun d => ((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) / 2 ^ Q,
      mth := fun d => (PRof iv s (dataFOf iv s data0 etav av amv) d).m,
      det := fun _ => 0, c7 := fun _ _ => 0 },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (C3) coefficient bounds
  · intro ty i
    refine (lower_div_le_at (memAt_smulN _ (cf_at2N3 hCF hI ty i).1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    refine (lower_div_le_at (memAt_smulN _ (cf_at2N3 hCF hI ty i).2.2.1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    by_cases hh : ty = EType.h
    · subst hh; simp [side]
    · show (if ty = EType.h then 0 else _) ≤ _
      rw [if_neg hh]
      refine (lower_div_le_at (memAt_smulN _ (cf_at2N3 hCF hI ty i).2.1) hI).trans (le_of_eq ?_)
      rw [hJt]; push_cast; rw [side_eq]; ring
  -- (C4) pair bounds
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, -, e4⟩ := pair_atN3 hCF hI d
    have h := lower_div_le_at (memAt_sub e2 e4 hI) hI
    rw [hJt] at h
    exact h
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, e3, e4⟩ := pair_atN3 hCF hI d
    have hA := lower_div_le_at (memAt_add (memAt_add e2 e4 hI) e3 hI) hI
    have hB := hBF (J - J0F iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
    rw [hJt] at hA hB
    show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
    unfold F0C
    rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
    exact ⟨hA, hB⟩
  · intro d _
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    obtain ⟨e2, e3, e4⟩ := pair_atN3 hCF hI d
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), bsum, if_pos htb]
      have hA := lower_div_le_at (memAt_add (memAt_add e2 e4 hI) e3 hI) hI
      have hB := hBF (J - J0F iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
      rw [hJt] at hA hB
      show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
      unfold F0C
      rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
      exact ⟨hA, hB⟩
    · rw [pairOf_same (hsame d htb), bsum, if_neg htb]
      have h := lower_div_le_at (memAt_add e2 e4 hI) hI
      rw [hJt] at h
      exact h
  -- (C5) tail factors and ratios
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).1]
    have h := q55_bound2N3 hCF hI d
    rw [hJt] at h
    exact h
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).2.1]
    have h := AA_bound2N3 hCF hI d
    rw [hJt] at h
    exact h
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) / 2 ^ Q
    unfold PRof ratA
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), if_pos htb]
      exact ratio_le hc5 (hllo 2 (by norm_num)) hl5n hl5 (hlam 2 (by norm_num)).1
    · rw [pairOf_same (hsame d htb), if_neg htb]
      exact ratio_le hc5 (hllo 3 (by norm_num)) hl5n hl5 (hlam 3 (by norm_num)).1
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) / 2 ^ Q
    unfold PRof ratB
    have h2lo : 0 < cR iv ^ 5 * Real.exp (-(kapR iv * (J - J0F iv))) * lam 3 J 2 :=
      (div_pos (by exact_mod_cast hllo 1 (by norm_num)) hQp).trans_le (hlam 1 (by norm_num)).1
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), if_pos htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 2 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 2 (by norm_num)).1
    · rw [pairOf_same (hsame d htb), if_neg htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 3 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 3 (by norm_num)).1
  -- signs (sigF3 iv 0 absorbed)
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pmN3 _ _ _) (sigF_pmN3 _ _ _))
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pmN3 _ _ _) (sigF_pmN3 _ _ _))
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pmN3 _ _ _) (sigF_pmN3 _ _ _))
  -- positivity
  · intro ty i
    have h := all_mem (by unfold ok2Of at hok2; exact hok2) (hmem ty i)
    simp only [decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h) hQp
  · intro ty i
    have h := all_mem (by unfold ok4Of at hok4; exact hok4) (hmem ty i)
    simp only [decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h) hQp
  · intro ty i hh
    show 0 < (if ty = EType.h then 0 else _)
    rw [if_neg hh]
    have h := all_mem (by unfold ok3Of at hok3; exact hok3) (hmem ty i)
    have hs0 : (sideOf (XCof (dataFOf iv s data0 etav av amv) ty i).typ == 0) = false := by
      rw [htyp]; cases ty <;> simp_all [sideOf, typOf]
    rw [hs0, Bool.false_or, decide_eq_true_eq, htyp] at h
    exact div_pos (by exact_mod_cast h) hQp
  · intro d htb
    show 0 < ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q
    have ho : (PRof iv s (dataFOf iv s data0 etav av amv) d).opp = true := by
      unfold PRof; rw [pairOf_opp (hopp d htb)]
    exact div_pos (by exact_mod_cast hwpp.trans_le ((hrec d).1 ho).2) hQp
  · intro d htb
    show 0 < ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q
    have ho : (PRof iv s (dataFOf iv s data0 etav av amv) d).opp = true := by
      unfold PRof; rw [pairOf_opp (hopp d htb)]
    exact div_pos (by exact_mod_cast hwF0.trans_le ((hrec d).1 ho).1) hQp
  -- dominance
  · intro d _
    have hq := q55_nonneg2N3 hCF hI d
    have hA := AA_nonneg2N3 hCF hI d
    have hfl := pairOf_fields iv s (dataFOf iv s data0 etav av amv) (XCof (dataFOf iv s data0 etav av amv) d.tyL d.iL)
      (XCof (dataFOf iv s data0 etav av amv) d.tyR d.iR)
    have hra : (0 : ℝ) ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) := by
      unfold PRof
      by_cases htb : d.topBottom
      · rw [pairOf_opp (hopp d htb)]
        have h := (div_nonneg (div_nonneg (by exact_mod_cast hl5n) hQp.le)
          (div_pos (by exact_mod_cast hllo 2 (by norm_num)) hQp).le).trans (SI_div_ge (hllo 2 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
      · rw [pairOf_same (hsame d htb)]
        have h := (div_nonneg (div_nonneg (by exact_mod_cast hl5n) hQp.le)
          (div_pos (by exact_mod_cast hllo 3 (by norm_num)) hQp).le).trans (SI_div_ge (hllo 3 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
    have hrb : (0 : ℝ) ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) := by
      unfold PRof
      have hp0 : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo 0 (by norm_num)) hQp
      by_cases htb : d.topBottom
      · rw [pairOf_opp (hopp d htb)]
        have hp2 : (0 : ℝ) < (lloOf iv 2 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo 2 (by norm_num)) hQp
        have h := (div_nonneg (div_nonneg (mul_self_nonneg ((lhiOf iv 1 : ℝ) / 2 ^ Q)) hp0.le) hp2.le).trans
          (SI_div2_ge (a := lhiOf iv 1) (hllo 0 (by norm_num)) (hllo 2 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
      · rw [pairOf_same (hsame d htb)]
        have hp3 : (0 : ℝ) < (lloOf iv 3 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo 3 (by norm_num)) hQp
        have h := (div_nonneg (div_nonneg (mul_self_nonneg ((lhiOf iv 1 : ℝ) / 2 ^ Q)) hp0.le) hp3.le).trans
          (SI_div2_ge (a := lhiOf iv 1) (hllo 0 (by norm_num)) (hllo 3 (by norm_num)))
        exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr hQp))
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q *
        (((PRof iv s (dataFOf iv s data0 etav av amv) d).ra : ℝ) / 2 ^ Q) ^ (PRof iv s (dataFOf iv s data0 etav av amv) d).m +
      ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q *
        (((PRof iv s (dataFOf iv s data0 etav av amv) d).rb : ℝ) / 2 ^ Q) ^ (PRof iv s (dataFOf iv s data0 etav av amv) d).m <
      ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q
    have hm1' := hm1 d
    unfold PRof at hra hrb hm1' ⊢
    obtain ⟨hq55e, hAAe, hme⟩ := hfl
    rw [hq55e, hAAe] at hme
    rw [hq55e, hAAe]
    exact dom_of_loop hme.symm (by omega) hq hA hra hrb
  · intro d _; exact hm1 d
  · intro d; rfl

/-- **S11'' (XOK cascade)**: stmt_S11_pairs5_3 from the cascade form of S5 -/
theorem S11_pairs5_3_of (hS5 : stmt_S5_schur5_3) : stmt_S11_pairs5_3 := by
  intro iv hC2 hX hv s hs data0 h0 etav av amv hd hCF hBF J hJ
  exact pairs_coreXN3 hC2 hv (fun t hI => s5_atXN3 hS5 hC2 hX hv hI) hs h0 hd hCF hBF hJ

/-- **S14 at N = 3** (hand block: the FlipFacts input is (∀ iv, iv.model = 3 → FlipFacts3 iv), flipFacts3_holds form;
otherwise the generated S14_parity3_of): stmt_S14_parity3_3 from S1, the cascade form of S6, FlipFacts3 and the enumeration -/
theorem S14_parity3_3_of (hS1 : stmt_S1_frame2_3) (hS6 : stmt_S6_angles5_3) (hFl : ∀ iv : IvData, iv.model = 3 → FlipFacts3 iv)
    (hEnum : G2Num.Link.stmt_stRep_isEnum) : stmt_S14_parity3_3 := by
  intro iv hC2 hX hv J hJ
  obtain ⟨hfr, hgp, htr, hs1, hs2, han, hord, hpar⟩ := verdict_parts hv
  have hI : InI iv (J - J0F iv) := inI_of_memN3 hC2.1 hJ
  have h6 := angle2_atN3 (hS6 iv hC2 hX hfr hgp htr hs1 hs2 han hord (J - J0F iv) hI).2.1
  exact ⟨parity_boundN3 iv hC2.1 hfr (hS1 iv hC2 hfr 2 (by norm_num)).1 (hFl iv hC2.1.1) (hEnum iv.L) hI h6,
    parity_margin hpar (theta2_nonneg h6 (norm_nonneg _))⟩

end G2Num.Cert5c
