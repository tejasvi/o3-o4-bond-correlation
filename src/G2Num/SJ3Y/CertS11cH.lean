/- patched from CertS11cH.lean d654a427 with (0 replacements) -/
/- generated from G2Num.SJ4.CertS11cH 50779842 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS11c.lean 24fcf9e5 -/
/- patched from CertS11c.lean 2690b637 with (5 replacements) -/
/- generated (mode s8b2sj4b) from CertS11c.lean 04cd1f65 -/
/-
G2NumX.CertS11c (kernel-only): stage 11 of cert_of_verdict for core 5c, model 4, on pointwise forms
(G2NumX.CertStmts10 7a8c6f8d: D2 TMMemAt for ClassFacts' al and S5's lamT, D3 the orientation factor sigF iv 0 t in al):
  S11_pairs4_of : stmt_S5_schur3 → stmt_S11_pairs4.
The proof is S11_pairs3_of's (G2NumX.CertS11b) read at one t: a TMMemAt witness is a TM.Encl of a cubic with the same value at t
(encl_of_memAt), so the Taylor-model steps (smulN, mul, add, sub, lower, upper) hold for values at t (memAt_*); the signs absorb
sigF iv 0 t: s_l = sgnC · sigF 0 · sigF l, and the pair products lose (sigF 0 · sigF l)² = 1.
-/
import G2Num.SJ3Y.CertS11bH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### Taylor-model membership at one t -/

theorem memAt_of_encl {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    TMMemAt f t (φ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  exact ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩

theorem encl_of_memAt (h : ℤ) {f : TM} {t x : ℝ} (hf : TMMemAt f t x) :
    ∃ φ : ℝ → ℝ, f.Encl h φ ∧ φ t = x := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  exact ⟨fun t' => α0 + α1 * t' + α2 * t' ^ 2 + ρ * t' ^ 3, ⟨α0, α1, α2, h0, h1, h2, fun t' _ => ⟨ρ, hρ, rfl⟩⟩,
    e.symm⟩

theorem lower_div_le_at {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    (TM.lower (ctxOf iv) f : ℝ) / 2 ^ Q ≤ x := by
  obtain ⟨φ, hφ, e⟩ := encl_of_memAt ((s0Of iv).hq) hf
  rw [← e]; exact lower_div_le hφ hI

theorem le_upper_div_at {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    x ≤ (TM.upper (ctxOf iv) f : ℝ) / 2 ^ Q := by
  obtain ⟨φ, hφ, e⟩ := encl_of_memAt ((s0Of iv).hq) hf
  rw [← e]; exact le_upper_div hφ hI

theorem memAt_smulN (n : ℤ) {f : TM} {t x : ℝ} (hf : TMMemAt f t x) : TMMemAt (TM.smulN n f) t (n * x) := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  exact ⟨n * α0, n * α1, n * α2, n * ρ, SI.mem_smulN n h0, SI.mem_smulN n h1, SI.mem_smulN n h2, SI.mem_smulN n hρ,
    by rw [e]; ring⟩

theorem memAt_add {iv : IvData} {f g : TM} {t x y : ℝ} (hf : TMMemAt f t x) (hg : TMMemAt g t y) (hI : InI iv t) :
    TMMemAt (TM.add f g) t (x + y) := by
  obtain ⟨φ, hφ, e1⟩ := encl_of_memAt ((s0Of iv).hq) hf
  obtain ⟨ψ, hψ, e2⟩ := encl_of_memAt ((s0Of iv).hq) hg
  have h : TMMemAt (TM.add f g) t (φ t + ψ t) := memAt_of_encl (TM.encl_add hφ hψ) hI
  rw [e1, e2] at h; exact h

theorem memAt_sub {iv : IvData} {f g : TM} {t x y : ℝ} (hf : TMMemAt f t x) (hg : TMMemAt g t y) (hI : InI iv t) :
    TMMemAt (TM.sub f g) t (x - y) := by
  obtain ⟨φ, hφ, e1⟩ := encl_of_memAt ((s0Of iv).hq) hf
  obtain ⟨ψ, hψ, e2⟩ := encl_of_memAt ((s0Of iv).hq) hg
  have h : TMMemAt (TM.sub f g) t (φ t - ψ t) := memAt_of_encl (TM.encl_sub hφ hψ) hI
  rw [e1, e2] at h; exact h

theorem memAt_mul {iv : IvData} {f g : TM} {t x y : ℝ} (hf : TMMemAt f t x) (hg : TMMemAt g t y) (hI : InI iv t) :
    TMMemAt (TM.mul (ctxOf iv) f g) t (x * y) := by
  obtain ⟨φ, hφ, e1⟩ := encl_of_memAt ((s0Of iv).hq) hf
  obtain ⟨ψ, hψ, e2⟩ := encl_of_memAt ((s0Of iv).hq) hg
  have h : TMMemAt (TM.mul (mkCtx ((s0Of iv).hq)) f g) t (φ t * ψ t) := memAt_of_encl (TM.encl_mul hφ hψ) hI
  rw [e1, e2] at h; exact h

/-! ### the stage-5 reals at t (pointwise lamT) -/

/-- the stage-5 accessors at the function level (an applied rfl lets the kernel evaluate stage 5 on a symbolic interval) -/
theorem tausOf_fn : tausOf = fun iv => (s5Of iv).taus := rfl
theorem lloOf_fn : lloOf = fun iv k => (s5Of iv).llo[k]! := rfl
theorem lhiOf_fn : lhiOf = fun iv k => (s5Of iv).lhi[k]! := rfl
theorem lamTOf_fn : lamTOf = fun iv k => (s5Of iv).lamT[k]! := rfl
theorem lam5fullOf_fn : lam5fullOf = fun iv => (s5Of iv).lam5full := rfl

/-- llo and lhi of stage 5 are the lower and upper ends of lamT; llo has 4 entries; lam5full is at least taus -/
theorem llo_eq (iv : IvData) {k : ℕ} (hk : k < 4) :
    (s5Of iv).llo[k]! = TM.lower (ctxOf iv) (s5Of iv).lamT[k]! ∧
      (s5Of iv).lhi[k]! = TM.upper (ctxOf iv) (s5Of iv).lamT[k]! := by
  unfold s5Of schurS
  dsimp only
  exact ⟨getElem!_amap _ _ (by simp; omega), getElem!_amap _ _ (by simp; omega)⟩

theorem llo_size (iv : IvData) : (s5Of iv).llo.size = 4 := by
  unfold s5Of schurS
  dsimp only
  simp only [Array.size_map, Array.size_range]

theorem lam5full_ge (iv : IvData) : (s5Of iv).taus ≤ (s5Of iv).lam5full := by
  unfold s5Of schurS
  dsimp only
  exact le_max_right _ _

/-- the stage-5 reals at t, from the op-form S5 (XOK_SJ passed through) -/
theorem s5_at3 (hS5 : stmt_S5_schur4) {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hv : verdictOfB iv = true) {t : ℝ}
    (hI : InI iv t) :
    0 < cP iv ^ 5 * Real.exp (-(kapR iv * t)) ∧
    (∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ∧
       cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q) ∧
    cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q ∧
    (∀ k < 4, 0 < lloOf iv k) ∧ 0 ≤ lam5fullOf iv := by
  obtain ⟨hfr, hpt, hgp, htr, hs1, hs2, _, hord, -⟩ := verdict_parts hv
  obtain ⟨hlamT, hl5, -⟩ := hS5 iv hH hX hfr hpt hgp htr hs1 hs2 hord
  have hQp := twoQ_pos
  have hte : tausOf iv = (s5Of iv).taus := congrFun tausOf_fn iv
  have hle : ∀ k, lloOf iv k = (s5Of iv).llo[k]! := fun k => congrFun (congrFun lloOf_fn iv) k
  have hhe : ∀ k, lhiOf iv k = (s5Of iv).lhi[k]! := fun k => congrFun (congrFun lhiOf_fn iv) k
  have hTe : ∀ k, lamTOf iv k = (s5Of iv).lamT[k]! := fun k => congrFun (congrFun lamTOf_fn iv) k
  have h5e : lam5fullOf iv = (s5Of iv).lam5full := congrFun lam5fullOf_fn iv
  have htaus : 0 ≤ tausOf iv := by
    rw [hte]
    unfold schurOk1 schurOk1R at hs1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
    exact hs1.2
  have hllo : ∀ k < 4, tausOf iv < lloOf iv k := by
    intro k hk
    rw [hte, hle]
    unfold schurOk2 schurOk2R at hs2
    rw [Array.all_eq_true] at hs2
    have hsz : k < (s5Of iv).llo.size := by rw [llo_size]; exact hk
    have h := hs2 k hsz
    rw [← getElem!_pos (s5Of iv).llo k hsz] at h
    exact of_decide_eq_true h
  have hb : ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q := by
    intro k hk
    have hm := hlamT k hk t hI
    rw [hTe] at hm
    rw [hle, hhe, (llo_eq iv hk).1, (llo_eq iv hk).2]
    exact ⟨lower_div_le_at hm hI, le_upper_div_at hm hI⟩
  have hl5n : 0 ≤ lam5fullOf iv := by
    rw [h5e]
    rw [hte] at htaus
    exact htaus.trans (lam5full_ge iv)
  refine ⟨?_, hb, hl5 t hI, fun k hk => htaus.trans_lt (hllo k hk), hl5n⟩
  have hcw : 0 ≤ cP iv := le_max_right _ _
  rcases eq_or_lt_of_le hcw with h0 | h0
  · exfalso
    have h := (hb 0 (by norm_num)).1
    rw [← h0] at h
    have hz : (0 : ℝ) ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (0 + 1) = 0 := by ring
    rw [hz] at h
    have hpos : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q :=
      div_pos (by exact_mod_cast htaus.trans_lt (hllo 0 (by norm_num))) hQp
    linarith
  · positivity

/-! ### the class data at t (ClassFacts2) -/

theorem cf_at2 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2 iv dataF) {t : ℝ} (hI : InI iv t) (ty : EType)
    (i : ℕ) :
    TMMemAt (XCof iv dataF ty i).al[0]! t (sigF iv 0 t * sigF iv 1 t * ahat 3 (J0S3 iv + t) ty i 2) ∧
      TMMemAt (XCof iv dataF ty i).al[1]! t (sigF iv 0 t * sigF iv 2 t * ahat 3 (J0S3 iv + t) ty i 3) ∧
      TMMemAt (XCof iv dataF ty i).al[2]! t (sigF iv 0 t * sigF iv 3 t * ahat 3 (J0S3 iv + t) ty i 4) ∧
      ‖uTil 3 (J0S3 iv + t) ty i‖ ≤ ((XCof iv dataF ty i).nut : ℝ) / 2 ^ Q ∧
      ‖epsL 3 (J0S3 iv + t) ty i‖ ≤ ((XCof iv dataF ty i).neps : ℝ) / 2 ^ Q ∧
      ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) ty i)‖ ≤ ((XCof iv dataF ty i).q5 : ℝ) / 2 ^ Q := by
  obtain ⟨hal, h1, h2, h3⟩ := hCF t hI ty i
  exact ⟨hal 0 (by norm_num), hal 1 (by norm_num), hal 2 (by norm_num), h1, h2, h3⟩

/-- the three pair products of the classes of d hold p_2, p_3, p_4 at t ((sigF 0 · sigF l)² = 1) -/
theorem pair_at {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2 iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    TMMemAt (pp2 iv (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR)) t (pl 3 (J0S3 iv + t) d 2) ∧
      TMMemAt (pp3 iv (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR)) t (pl 3 (J0S3 iv + t) d 3) ∧
      TMMemAt (pp4 iv (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR)) t (pl 3 (J0S3 iv + t) d 4) := by
  obtain ⟨a0L, a1L, a2L, -, -, -⟩ := cf_at2 hCF hI d.tyL d.iL
  obtain ⟨a0R, a1R, a2R, -, -, -⟩ := cf_at2 hCF hI d.tyR d.iR
  have sq : ∀ (l : ℕ) (x y : ℝ), sigF iv 0 t * sigF iv l t * x * (sigF iv 0 t * sigF iv l t * y) = x * y := by
    intro l x y
    calc sigF iv 0 t * sigF iv l t * x * (sigF iv 0 t * sigF iv l t * y) =
        (sigF iv 0 t * sigF iv 0 t) * (sigF iv l t * sigF iv l t) * (x * y) := by ring
      _ = x * y := by rw [sigF_sq, sigF_sq, one_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h := memAt_mul a0L a0R hI
    rw [sq] at h; exact h
  · have h := memAt_mul a1L a1R hI
    rw [sq] at h; exact h
  · have h := memAt_mul a2L a2R hI
    rw [sq] at h; exact h

theorem q55_bound2 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2 iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) d.tyL d.iL)‖ * ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) d.tyR d.iR)‖ ≤
      (q55C (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR) : ℝ) / 2 ^ Q := by
  obtain ⟨-, -, -, -, -, hL⟩ := cf_at2 hCF hI d.tyL d.iL
  obtain ⟨-, -, -, -, -, hR⟩ := cf_at2 hCF hI d.tyR d.iR
  exact (mul_le_mul hL hR (norm_nonneg _) ((norm_nonneg _).trans hL)).trans (umul_ge _ _)

theorem AA_bound2 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2 iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    ‖uTil 3 (J0S3 iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0S3 iv + t) d.tyL d.iL‖ * ‖uTil 3 (J0S3 iv + t) d.tyR d.iR‖ *
        ‖epsL 3 (J0S3 iv + t) d.tyR d.iR‖ ≤ (AAC (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR) : ℝ) / 2 ^ Q := by
  obtain ⟨-, -, -, huL, heL, -⟩ := cf_at2 hCF hI d.tyL d.iL
  obtain ⟨-, -, -, huR, heR, -⟩ := cf_at2 hCF hI d.tyR d.iR
  have k1 := (mul_le_mul huL heL (norm_nonneg _) ((norm_nonneg _).trans huL)).trans (umul_ge _ _)
  have p1 : 0 ≤ ‖uTil 3 (J0S3 iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0S3 iv + t) d.tyL d.iL‖ := by positivity
  have k2 := (mul_le_mul k1 huR (norm_nonneg _) (p1.trans k1)).trans (umul_ge _ _)
  have p2 : 0 ≤ ‖uTil 3 (J0S3 iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0S3 iv + t) d.tyL d.iL‖ *
      ‖uTil 3 (J0S3 iv + t) d.tyR d.iR‖ := by positivity
  exact (mul_le_mul k2 heR (norm_nonneg _) (p2.trans k2)).trans (umul_ge _ _)

theorem q55_nonneg2 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2 iv dataF) {t : ℝ} (hI : InI iv t)
    (d : PairD) : (0 : ℝ) ≤ (q55C (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR) : ℝ) := by
  have h := (by positivity : (0 : ℝ) ≤ ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) d.tyL d.iL)‖ *
    ‖Q5 3 (J0S3 iv + t) (uTil 3 (J0S3 iv + t) d.tyR d.iR)‖).trans (q55_bound2 hCF hI d)
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr twoQ_pos))

theorem AA_nonneg2 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2 iv dataF) {t : ℝ} (hI : InI iv t)
    (d : PairD) : (0 : ℝ) ≤ (AAC (XCof iv dataF d.tyL d.iL) (XCof iv dataF d.tyR d.iR) : ℝ) := by
  have h := (by positivity : (0 : ℝ) ≤ ‖uTil 3 (J0S3 iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0S3 iv + t) d.tyL d.iL‖ *
    ‖uTil 3 (J0S3 iv + t) d.tyR d.iR‖ * ‖epsL 3 (J0S3 iv + t) d.tyR d.iR‖).trans (AA_bound2 hCF hI d)
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr twoQ_pos))

/-! ### stage 11 on the pointwise forms -/

/-- **S11** (C3)-(C5) for the small-J core c on ClassFacts2 and BlockFacts, from the op-form Schur transfer S5 (XOK_SJ
passed through) -/
theorem S11_holds (hS5 : stmt_S5_schur4) : stmt_S11_pairs4 := by
  intro iv hH hX hv s hs data0 h0 etav av amv hd hCF hBF J hJ
  have hI : InI iv (J - J0S3 iv) := inI_of_mem hH hJ
  have hJt : J0S3 iv + (J - J0S3 iv) = J := by ring
  obtain ⟨hok2, hok3, hok4, hwF0, hwpp, hwsame, hm0, -, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hc5, hlam, hl5, hllo, hl5n⟩ := s5_at3 hS5 hH hX hv hI
  rw [hJt] at hlam hl5
  have hQp := twoQ_pos
  have hcov := cover h0 etav av amv
  have hmem : ∀ ty i, XCof iv (dataFOf iv s data0 etav av amv) ty i ∈ dataFOf iv s data0 etav av amv :=
    fun ty i => (hcov ty i).1
  have htyp : ∀ ty i, (XCof iv (dataFOf iv s data0 etav av amv) ty i).typ = typOf ty := fun ty i => (hcov ty i).2.1
  have hrec : ∀ d : PairD, recd (PRof iv s (dataFOf iv s data0 etav av amv) d)
      (pairLoopOf iv s (dataFOf iv s data0 etav av amv)) := by
    intro d
    obtain ⟨iX, hiX, hxX⟩ := idx_of_mem (hmem d.tyL d.iL)
    obtain ⟨iY, hiY, hxY⟩ := idx_of_mem (hmem d.tyR d.iR)
    have h := pairLoop_rec iv s (dataFOf iv s data0 etav av amv) hiX hiY
    rw [hxX, hxY] at h
    exact h
  have hopp : ∀ d : PairD, d.topBottom →
      sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyL d.iL).typ *
        sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyR d.iR).typ < 0 := by
    intro d htb; rw [htyp, htyp]; exact (tb_iff d).mp htb
  have hsame : ∀ d : PairD, ¬ d.topBottom →
      ¬ (sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyL d.iL).typ *
        sideOf (XCof iv (dataFOf iv s data0 etav av amv) d.tyR d.iR).typ < 0) := by
    intro d htb; rw [htyp, htyp]; exact fun h => htb ((tb_iff d).mpr h)
  have hm1 : ∀ d : PairD, (PRof iv s (dataFOf iv s data0 etav av amv) d).m ≤ 1 := fun d => (hrec d).2.2.trans hm0
  refine ⟨
    { d12 := 0, d23 := 0, d34 := 0, d45 := 0, conv := 0, x22 := 0, par := 0,
      s2 := (s2Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF iv 0 (J - J0S3 iv) * sigF iv 1 (J - J0S3 iv)),
      s3 := (s3sOf iv (dataFOf iv s data0 etav av amv) : ℝ) * (sigF iv 0 (J - J0S3 iv) * sigF iv 2 (J - J0S3 iv)),
      s4 := (s4Of (dataFOf iv s data0 etav av amv) : ℝ) * (sigF iv 0 (J - J0S3 iv) * sigF iv 3 (J - J0S3 iv)),
      a2 := fun ty i => (TM.lower (ctxOf iv) (TM.smulN (s2Of (dataFOf iv s data0 etav av amv))
        (XCof iv (dataFOf iv s data0 etav av amv) ty i).al[0]!) : ℝ) / 2 ^ Q,
      a4 := fun ty i => (TM.lower (ctxOf iv) (TM.smulN (s4Of (dataFOf iv s data0 etav av amv))
        (XCof iv (dataFOf iv s data0 etav av amv) ty i).al[2]!) : ℝ) / 2 ^ Q,
      a3 := fun ty i => if ty = EType.h then 0 else (TM.lower (ctxOf iv) (TM.smulN
        (s3sOf iv (dataFOf iv s data0 etav av amv) * sideOf (typOf ty))
        (XCof iv (dataFOf iv s data0 etav av amv) ty i).al[1]!) : ℝ) / 2 ^ Q,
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
    refine (lower_div_le_at (memAt_smulN _ (cf_at2 hCF hI ty i).1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    refine (lower_div_le_at (memAt_smulN _ (cf_at2 hCF hI ty i).2.2.1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    by_cases hh : ty = EType.h
    · subst hh; simp [side]
    · show (if ty = EType.h then 0 else _) ≤ _
      rw [if_neg hh]
      refine (lower_div_le_at (memAt_smulN _ (cf_at2 hCF hI ty i).2.1) hI).trans (le_of_eq ?_)
      rw [hJt]; push_cast; rw [side_eq]; ring
  -- (C4) pair bounds
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, -, e4⟩ := pair_at hCF hI d
    have h := lower_div_le_at (memAt_sub e2 e4 hI) hI
    rw [hJt] at h
    exact h
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, e3, e4⟩ := pair_at hCF hI d
    have hA := lower_div_le_at (memAt_add (memAt_add e2 e4 hI) e3 hI) hI
    have hB := hBF (J - J0S3 iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
    rw [hJt] at hA hB
    show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
    unfold F0C
    rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
    exact ⟨hA, hB⟩
  · intro d _
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    obtain ⟨e2, e3, e4⟩ := pair_at hCF hI d
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), bsum, if_pos htb]
      have hA := lower_div_le_at (memAt_add (memAt_add e2 e4 hI) e3 hI) hI
      have hB := hBF (J - J0S3 iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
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
    have h := q55_bound2 hCF hI d
    rw [hJt] at h
    exact h
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).2.1]
    have h := AA_bound2 hCF hI d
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
    have h2lo : 0 < cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * lam 3 J 2 :=
      (div_pos (by exact_mod_cast hllo 1 (by norm_num)) hQp).trans_le (hlam 1 (by norm_num)).1
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), if_pos htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 2 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 2 (by norm_num)).1
    · rw [pairOf_same (hsame d htb), if_neg htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 3 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 3 (by norm_num)).1
  -- signs (sigF iv 0 absorbed)
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pm _ _ _) (sigF_pm _ _ _))
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pm _ _ _) (sigF_pm _ _ _))
  · exact pm_mul (sgnC_pm _) (pm_mul (sigF_pm _ _ _) (sigF_pm _ _ _))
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
    have hs0 : (sideOf (XCof iv (dataFOf iv s data0 etav av amv) ty i).typ == 0) = false := by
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
    have hq := q55_nonneg2 hCF hI d
    have hA := AA_nonneg2 hCF hI d
    have hfl := pairOf_fields iv s (dataFOf iv s data0 etav av amv) (XCof iv (dataFOf iv s data0 etav av amv) d.tyL d.iL)
      (XCof iv (dataFOf iv s data0 etav av amv) d.tyR d.iR)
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

end G2Num.CertSJ3Y.P14

#check @G2Num.CertSJ3Y.P14.S11_holds
#print axioms G2Num.CertSJ3Y.P14.S11_holds
