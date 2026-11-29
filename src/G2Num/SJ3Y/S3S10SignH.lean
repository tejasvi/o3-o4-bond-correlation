/- patched from S3S10SignH.lean 004708b8 with (2 replacements) -/
/- generated from G2Num.SJ4.S3S10SignH f4b8391c (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from S3S10Sign.lean 862b592e -/
/- patched from S3S10Sign.lean f15ccacb with (35 replacements) -/
/- generated (mode s3ir) from S3S10Sign.lean 8bfa4bf8 -/
/-
G2Num.SJ4.S3S10Sign (S10 stage 10, part 1; core 5c, model 4): the signs of the stage-10 radii, and stmt_iter_rad.
The Combes-Thomas constants con_i = (e^{-2(L+1)d} √κ Λ²).hi are ≥ 0 at every grid point (a product whose factors have upper
ends ≥ 0, the last a square), so β ≥ 0 and bx_j ≥ 0 with no condition on the grid; with the verdict, trel ≥ 0, yv0 ≥ 0 and
dy ≥ 0. Once lhi_1 ≥ 0, r21 ≥ 0, r21^k ≥ 0 and ed ≥ 0. lhi_1 ≥ llo_1 > 0 holds because lamT_1 = addball(frRho_1, r) with r ≥ 0
and frRho_1 encloses the Rayleigh quotient ρ_1 (stmt_S1_frame2, from stmt_S0_vtmv2 by S1_frame2_of_vtmv2). stmt_iter_rad
(CertS13 e689c775 l.23-26, copied in G2NumX.CertStmtsIR) follows from stmt_S0_vtmv2.
Port to the small-J staged world (: mode s3ir, then),
target P14.stmt_iter_rad of the CertS13 port (HypSJ, verdictOfB, the radii dy and ed of the record s10Of = classTruncS).
Three differences from the core-5c route: (a) HypSJ carries no sign of cw (core 5c: HypC2 does), so c > 0 is concluded from
S1 and the stage-5 check rlo_0 > tau >= 0 (c+ = 0 would make X~ = 0, so the Rayleigh quotient that frRho_0 encloses would be
0); (b) in op mode the rate rho, trel and the radius of lamT carry the vertical constant epsVs, which is >= 0 by the S4 epsV
row (P14.tail_vtl), and cQ, Qb are >= 0 by the S4 rows cQ and Qb (stmt_S4_L5, already a hypothesis of S13); (c) the small-J
core has no Combes-Thomas constants, so trel = trelA + the Qb term (no beta, no bx). The stage-10 algebra is proved on the
records (classTruncS, schurS, anglesS) with symbolic arguments, so that no kernel check compares a stage projection with an
evaluated form; S1 enters through its closed form CL.S1_closed (from S0).
-/
import G2SJ.ClosedSJ3YH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.IR

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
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

/-! ### t = 0, the scale of stage 5 and the S4 rows (the small-J core has no Combes-Thomas constants: no β, no bx) -/

/-- the upper end of a point exponential is ≥ 0 -/
theorem s3_expPt_hi_nonneg (x : ℤ) : 0 ≤ (expPt x).hi := by
  have h := (mem_expPt x).2
  have h2 : (0 : ℝ) ≤ ((expPt x).hi : ℝ) := le_trans (mul_pos (Real.exp_pos _) (by positivity)).le h
  exact_mod_cast h2



theorem s3_inI_zero (iv : IvData) : InI iv 0 := by
  unfold InI
  rw [abs_zero, zero_mul]
  exact_mod_cast hQ_nonneg iv

theorem s3_sc_nonneg {iv : IvData} (hcR : 0 < cR iv) : 0 ≤ (s5Of iv).sc := by
  have h := sc_ge hcR (s3_inI_zero iv)
  have hs : 0 ≤ cP iv ^ 5 * Real.exp (-(kapR iv * 0)) := by
    have : 0 ≤ cP iv := le_max_right _ _
    positivity
  exact s3_int_nonneg_of_div (hs.trans h)

/-- t = 0 gives the point J0 of the interval of the S4 rows -/
theorem s3_ivl0 {iv : IvData} (hH : HypSJ iv) : J0S3 iv + 0 ∈ G2Num.L5S3.IvlS3 iv := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hE : iv.hExp ≤ Q := (S0b.setup_facts iv hH.2.2.1).2.1
  have h1 : |(0 : ℝ)| * 2 ^ Q ≤ G2Num.LinkS3c.hS3 iv * 2 ^ Q := by rw [← hQ_castS8 iv hE]; exact s3_inI_zero iv
  have h2 : |(0 : ℝ)| ≤ G2Num.LinkS3c.hS3 iv := le_of_mul_le_mul_right h1 hQ0
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  exact ⟨by linarith, by linarith⟩

/-- the S4 rows cQ and Qb bound nonnegative quantities, so cQ ≥ 0 and Qb ≥ 0 -/
theorem s3_tc_rows (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hT : truncOk iv = true) :
    0 ≤ (tcOf iv).cQ ∧ 0 ≤ (tcOf iv).Qb := by
  have hHS : G2Num.L5S3.HypS3 iv (s0Of iv).cf := M.hyp4_of_hypC iv (BS0.hypC_of iv hH)
  have htc : (G2Num.L5S3.tcOfS3 iv (s0Of iv).cf).ok = true := by rw [← tcOf_eq]; exact hT
  have hcq := h4.2.2.2.2.2.2.2.2.1 iv _ hHS htc _ (s3_ivl0 hH)
  have hqb := h4.2.2.2.2.2.2.2.2.2.1 iv _ hHS htc _ (s3_ivl0 hH)
  rw [← tcOf_eq] at hcq hqb
  exact ⟨s3_int_nonneg_of_div (le_trans (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hcq),
    s3_int_nonneg_of_div (le_trans (norm_nonneg _) hqb)⟩

/-- the vertical constant epsVs of stage 5 is ≥ 0: the S4 epsV row through P14.tail_vtl (c > 0) -/
theorem s3_epsVs_nonneg (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hT : truncOk iv = true) (hcR : 0 < cR iv) :
    0 ≤ (s5Of iv).epsVs := by
  have hJ0 : 0 < J0S3 iv + 0 := S0b.InI_pos iv hH (s3_inI_zero iv)
  have h := tail_vtl h4 hH hT hcR (s3_inI_zero iv) (k := 0) (by norm_num)
  have hc5 : 0 ≤ cP iv ^ 5 * Real.exp (-(kapR iv * 0)) := by
    have : 0 ≤ cP iv := le_max_right _ _
    positivity
  have htl : (0 : ℝ) ≤ tailK kinds4[0]! (J0S3 iv + 0) iv.L :=
    (norm_nonneg _).trans (norm_kOp_sub_le hJ0 iv.L kinds4[0]!)
  have h0 : 0 ≤ (vtlC iv)[0]! := s3_int_nonneg_of_div (le_trans (mul_nonneg hc5 htl) h)
  exact h0



/-! ### the verdict's stage checks -/

theorem s3_all4 {f : ℕ → Bool} (h : (List.range' 0 4).all f = true) {k : ℕ} (hk : k < 4) : f k = true :=
  List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨Nat.zero_le k, by omega⟩)

theorem s3_verdict_parts {iv : IvData} (hv : verdictOfB iv = true) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) :
    frameOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧
      truncClassOkR (s6Of iv) (s10Of iv s data0) = true := by
  obtain ⟨hfr, -, hgp, htr, hs1, hs2, -, -, -⟩ := verdict_parts hv
  refine ⟨hfr, hgp, htr, hs1, hs2, ?_⟩
  unfold verdictOfB at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := hv
  split at hm
  · exact absurd hm Bool.false_ne_true
  · rename_i s' hs'
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    split at hm
    · exact absurd hm Bool.false_ne_true
    · rename_i d0 h0'
      obtain rfl : d0 = data0 := Option.some.inj (h0'.symm.trans hd)
      simp only [Bool.and_eq_true] at hm
      exact hm.1.1

theorem s3_tco {a : R6} {t : R10} (h : truncClassOkR a t = true) :
    0 < t.u0b ∧ SQ < 2 * (t.kap0 - t.trel) ∧ 0 < t.kap0 ∧ 0 < t.ve.lo ∧ SQ < 2 * t.dene ∧
      0 < (SI.one - SI.pt a.thTr[0]!).lo := by
  unfold truncClassOkR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

theorem s3_rhos_size (iv : IvData) : (s1Of iv).rhos.size = 4 := by
  show (frameS (s0Of iv)).rhos.size = 4
  simp only [frameS, Array.size_map, Array.size_range]

theorem s3_rlo_size (iv : IvData) : (s5Of iv).rlo.size = 4 := by
  unfold s5Of schurS
  dsimp only
  simp only [Array.size_map, s3_rhos_size]

/-- rlo_k is the lower end of the Rayleigh quotient of frame k -/
theorem s3_rlo_get (iv : IvData) {k : ℕ} (hk : k < 4) : (s5Of iv).rlo[k]! = TM.lower (ctxOf iv) (frRho iv k) := by
  unfold s5Of schurS
  dsimp only
  exact getElem!_amap _ _ (by rw [s3_rhos_size]; exact hk)

/-- cQ2 is the square of the point cQs (record level) -/
theorem s3_cQ2_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).cQ2 = SI.pt (schurS r f lam5 g tc).cQs * SI.pt (schurS r f lam5 g tc).cQs := by
  unfold schurS
  rfl

theorem s3_cQ2 (iv : IvData) : (s5Of iv).cQ2 = SI.pt (s5Of iv).cQs * SI.pt (s5Of iv).cQs :=
  s3_cQ2_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)

/-- cQs = min (cQ sc) (an upper end of a square root) is ≥ 0 once cQ ≥ 0 and sc ≥ 0 (record level) -/
theorem s3_cQs_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) (hc : 0 ≤ tc.cQ)
    (hs : 0 ≤ (schurS r f lam5 g tc).sc) : 0 ≤ (schurS r f lam5 g tc).cQs := by
  obtain ⟨x, hx⟩ : ∃ x : SI, (schurS r f lam5 g tc).cQs = min (umul tc.cQ (schurS r f lam5 g tc).sc) (SI.sqrt x).hi := by
    unfold schurS
    exact ⟨_, rfl⟩
  rw [hx]
  exact le_min (s3_umul_nonneg hc hs) (s3_sqrt_hi_nonneg x)

/-- lamT_k is the ball around the Rayleigh quotient of frame k, radius kt_k + tr_k (op form: tr_k carries epsVs) -/
theorem s3_lamT_get (iv : IvData) {k : ℕ} (hk : k < 4) :
    (s5Of iv).lamT[k]! = TM.addball (frRho iv k)
      (SI.pt (s1Of iv).rkh[k]! * SI.pt (s1Of iv).rkh[k]! / SI.pt (s3Of iv).gaps[k]! / SI.pt (s3Of iv).denlo[k]! +
        (SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus))).hi := by
  unfold s5Of schurS
  dsimp only
  rw [M.get_range_map _ hk]
  rfl

theorem s3_schur1 {iv : IvData} (h : schurOk1 iv = true) :
    0 ≤ (s5Of iv).taus ∧ ∀ k < 4, (s5Of iv).taus < (s5Of iv).rlo[k]! := by
  unfold schurOk1 schurOk1R at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, fun k hk => ?_⟩
  have h1 := h.1.1
  rw [Array.all_eq_true] at h1
  have hsz : k < (s5Of iv).rlo.size := by rw [s3_rlo_size]; exact hk
  have h2 := h1 k hsz
  rw [← getElem!_pos (s5Of iv).rlo k hsz] at h2
  exact of_decide_eq_true h2

theorem s3_schur2 {iv : IvData} (h : schurOk2 iv = true) : ∀ k < 4, (s5Of iv).taus < (s5Of iv).llo[k]! := by
  intro k hk
  unfold schurOk2 schurOk2R at h
  rw [Array.all_eq_true] at h
  have hsz : k < (s5Of iv).llo.size := by rw [llo_size]; exact hk
  have h2 := h k hsz
  rw [← getElem!_pos (s5Of iv).llo k hsz] at h2
  exact of_decide_eq_true h2

theorem s3_gaps {iv : IvData} (h : gapsOk iv = true) :
    (∀ k : ℕ, k < 4 → (0 : ℤ) < (s3Of iv).denlo[k]!) ∧ ∀ k : ℕ, k < 4 → (0 : ℤ) < (s3Of iv).gaps[k]! := by
  unfold gapsOk gapsOkR at h
  simp only [Bool.and_eq_true] at h
  have hd := h.1.1
  have hg := h.1.2
  rw [Array.all_eq_true] at hd hg
  have hsd : (s3Of iv).denlo.size = 4 := by
    show (gapsS (s0Of iv) (s1Of iv) (lam5Of iv)).denlo.size = 4
    simp only [gapsS, Array.size_map]
    exact dens_size iv
  have hsg : (s3Of iv).gaps.size = 4 := by
    show (gapsS (s0Of iv) (s1Of iv) (lam5Of iv)).gaps.size = 4
    simp only [gapsS, Array.size_map, Array.size_range]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hsz : k < (s3Of iv).denlo.size := by rw [hsd]; exact hk
    have h2 := hd k hsz
    rw [← getElem!_pos (s3Of iv).denlo k hsz] at h2
    simpa using h2
  · have hsz : k < (s3Of iv).gaps.size := by rw [hsg]; exact hk
    have h2 := hg k hsz
    rw [← getElem!_pos (s3Of iv).gaps k hsz] at h2
    simpa using h2



/-! ### trel, eps(0), kap0, yv0, dy -/

/-- the rate rho of stage 10 and its powers (the lets rho and rhoPow of classTruncS) -/
def s3_rhoC (s5 : R5) : Int :=
  (SI.one + (SI.pt s5.epsVs + s5.cQ2 / (SI.pt s5.llo[0]! - SI.pt s5.taus)) / SI.pt s5.llo[0]!).hi

def s3_powC (x : Int) (k : Nat) : Int := (Array.range k).foldl (fun y _ => umul y x) SQ

theorem s3_powC_nonneg {x : ℤ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ s3_powC x k := by
  unfold s3_powC
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List ℕ) (y : ℤ), 0 ≤ y → 0 ≤ l.foldl (fun y _ => umul y x) y from h _ _ s3_SQ_pos.le
  intro l
  induction l with
  | nil => intro y hy; exact hy
  | cons d l ih => intro y hy; rw [List.foldl_cons]; exact ih _ (s3_umul_nonneg hy hx)

/-- rho ≥ 1 (op form: epsVs ≥ 0 enters) -/
theorem s3_rhoC_nonneg {s5 : R5} (he : 0 ≤ s5.epsVs) (hq2 : s5.cQ2 = SI.pt s5.cQs * SI.pt s5.cQs)
    (ht0 : 0 ≤ s5.taus) (htl : s5.taus < s5.llo[0]!) : 0 ≤ s3_rhoC s5 := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl0 : 0 < s5.llo[0]! := by omega
  have hm := (SI.mem_add mem_one' (SI.mem_div (SI.mem_add (SI.mem_pt s5.epsVs) (SI.mem_div
    (SI.mem_mul (SI.mem_pt s5.cQs) (SI.mem_pt s5.cQs)) (SI.mem_sub (SI.mem_pt s5.llo[0]!) (SI.mem_pt s5.taus))
    (Or.inl (show (0 : ℤ) < (SI.pt s5.llo[0]! - SI.pt s5.taus).lo by
      show (0 : ℤ) < s5.llo[0]! - s5.taus; omega))))
    (SI.mem_pt s5.llo[0]!) (Or.inl (show (0 : ℤ) < (SI.pt s5.llo[0]!).lo from hl0)))).2
  have hd1 : (0 : ℝ) < (s5.llo[0]! : ℝ) / 2 ^ Q - (s5.taus : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < s5.llo[0]! - s5.taus by omega)) hQ0
  have hd2 : (0 : ℝ) < (s5.llo[0]! : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hl0) hQ0
  have hv : (0 : ℝ) ≤ (1 : ℝ) + ((s5.epsVs : ℝ) / 2 ^ Q + (s5.cQs : ℝ) / 2 ^ Q * ((s5.cQs : ℝ) / 2 ^ Q) /
      ((s5.llo[0]! : ℝ) / 2 ^ Q - (s5.taus : ℝ) / 2 ^ Q)) / ((s5.llo[0]! : ℝ) / 2 ^ Q) :=
    add_nonneg zero_le_one (div_nonneg (add_nonneg (div_nonneg (by exact_mod_cast he) hQ0.le)
      (div_nonneg (mul_self_nonneg _) hd1.le)) hd2.le)
  unfold s3_rhoC
  rw [hq2]
  exact_mod_cast le_trans (mul_nonneg hv hQ0.le) hm

/-- trel ≥ 0 (op form, no Combes-Thomas term): trel = trelA + the Qb term of classTruncS -/
theorem s3_trel_nonneg {t : R10} {s5 : R5} {n : ℕ} {Qb E : ℤ}
    (htr : t.trel = (SI.smulN (n : Int) (SI.pt (s3_powC (s3_rhoC s5) (n - 1))) * (SI.pt s5.epsVs + SI.pt s5.cQs) /
        SI.pt s5.llo[0]! * (SI.one + SI.pt t.eps0)).hi +
      (SI.pt (umul (umul (s3_powC (s3_rhoC s5) n) Qb) E) / SI.pt t.u0b).hi)
    (he : 0 ≤ s5.epsVs) (hc : 0 ≤ s5.cQs) (hq2 : s5.cQ2 = SI.pt s5.cQs * SI.pt s5.cQs) (ht0 : 0 ≤ s5.taus)
    (htl : s5.taus < s5.llo[0]!) (hQb : 0 ≤ Qb) (hE : 0 ≤ E) (he0 : 0 ≤ t.eps0) (hu0b : 0 < t.u0b) :
    0 ≤ t.trel := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl0 : 0 < s5.llo[0]! := by omega
  have hl0' : (0 : ℝ) < (s5.llo[0]! : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hl0) hQ0
  have hP : ∀ k, 0 ≤ s3_powC (s3_rhoC s5) k := fun k => s3_powC_nonneg (s3_rhoC_nonneg he hq2 ht0 htl) k
  have hA : (0 : ℤ) ≤ (SI.smulN (n : Int) (SI.pt (s3_powC (s3_rhoC s5) (n - 1))) * (SI.pt s5.epsVs + SI.pt s5.cQs) /
      SI.pt s5.llo[0]! * (SI.one + SI.pt t.eps0)).hi := by
    have hm := (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_smulN (n : Int)
      (SI.mem_pt (s3_powC (s3_rhoC s5) (n - 1)))) (SI.mem_add (SI.mem_pt s5.epsVs) (SI.mem_pt s5.cQs)))
      (SI.mem_pt s5.llo[0]!) (Or.inl (show (0 : ℤ) < (SI.pt s5.llo[0]!).lo from hl0)))
      (SI.mem_add mem_one' (SI.mem_pt t.eps0))).2
    have h1 : (0 : ℝ) ≤ (((n : Int) : ℤ) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((s3_powC (s3_rhoC s5) (n - 1) : ℤ) : ℝ) / 2 ^ Q :=
      div_nonneg (by exact_mod_cast hP _) hQ0.le
    have h3 : (0 : ℝ) ≤ (s5.epsVs : ℝ) / 2 ^ Q + (s5.cQs : ℝ) / 2 ^ Q :=
      add_nonneg (div_nonneg (by exact_mod_cast he) hQ0.le) (div_nonneg (by exact_mod_cast hc) hQ0.le)
    have h4 : (0 : ℝ) ≤ 1 + (t.eps0 : ℝ) / 2 ^ Q := add_nonneg zero_le_one (div_nonneg (by exact_mod_cast he0) hQ0.le)
    have hv := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hl0'.le) h4
    exact_mod_cast le_trans (mul_nonneg hv hQ0.le) hm
  have hB : (0 : ℤ) ≤ (SI.pt (umul (umul (s3_powC (s3_rhoC s5) n) Qb) E) / SI.pt t.u0b).hi := by
    have hN := s3_umul_nonneg (s3_umul_nonneg (hP n) hQb) hE
    have hm := (SI.mem_div (SI.mem_pt (umul (umul (s3_powC (s3_rhoC s5) n) Qb) E)) (SI.mem_pt t.u0b)
      (Or.inl (show (0 : ℤ) < (SI.pt t.u0b).lo from hu0b))).2
    have hv : (0 : ℝ) ≤ ((umul (umul (s3_powC (s3_rhoC s5) n) Qb) E : ℤ) : ℝ) / 2 ^ Q / ((t.u0b : ℝ) / 2 ^ Q) :=
      div_nonneg (div_nonneg (by exact_mod_cast hN) hQ0.le) (div_nonneg (by exact_mod_cast hu0b.le) hQ0.le)
    exact_mod_cast le_trans (mul_nonneg hv hQ0.le) hm
  rw [htr]
  omega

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

theorem s3_eps0_nonneg (data : Array CData) :
    0 ≤ data.foldl (fun x d => if d.pos == 0 then max x d.neps else x) 0 := by
  rw [← Array.foldl_toList]
  exact (s3_eps0_fold data.toList 0).1

theorem s3_eps0_ge {data : Array CData} {k : ℕ} (hk : k < data.size) (hp : data[k]!.pos = 0) :
    data[k]!.neps ≤ data.foldl (fun x d => if d.pos == 0 then max x d.neps else x) 0 := by
  rw [← Array.foldl_toList]
  refine (s3_eps0_fold data.toList 0).2 data[k]! ?_ hp
  rw [getElem!_pos data k hk]
  exact Array.mem_def.mp (Array.getElem_mem hk)



theorem s3_yv0_ge {t : R10} (hy : t.yv0 = ((SI.one + SI.pt t.eps0) / SI.pt t.kap0).hi) (hk : 0 < t.kap0) :
    (1 + (t.eps0 : ℝ) / 2 ^ Q) / ((t.kap0 : ℝ) / 2 ^ Q) ≤ (t.yv0 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_add mem_one' (SI.mem_pt t.eps0)) (SI.mem_pt t.kap0)
    (Or.inl (show (0 : ℤ) < (SI.pt t.kap0).lo from hk))).2
  rw [hy, le_div_iff₀ hQ0]
  exact h

theorem s3_dy_ge {t : R10} (hd : t.dy = (SI.pt t.trel * (SI.one + SI.pt t.yv0) / (SI.pt t.kap0 - SI.pt t.trel)).hi)
    (hkt : t.trel < t.kap0) :
    (t.trel : ℝ) / 2 ^ Q * (1 + (t.yv0 : ℝ) / 2 ^ Q) / ((t.kap0 : ℝ) / 2 ^ Q - (t.trel : ℝ) / 2 ^ Q) ≤
      (t.dy : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_mul (SI.mem_pt t.trel) (SI.mem_add mem_one' (SI.mem_pt t.yv0)))
    (SI.mem_sub (SI.mem_pt t.kap0) (SI.mem_pt t.trel))
    (Or.inl (show (0 : ℤ) < (SI.pt t.kap0 - SI.pt t.trel).lo by
      show (0 : ℤ) < t.kap0 - t.trel; omega))).2
  rw [hd, le_div_iff₀ hQ0]
  exact h

theorem s3_dy_nonneg {t : R10} (hy : t.yv0 = ((SI.one + SI.pt t.eps0) / SI.pt t.kap0).hi)
    (hd : t.dy = (SI.pt t.trel * (SI.one + SI.pt t.yv0) / (SI.pt t.kap0 - SI.pt t.trel)).hi) (he0 : 0 ≤ t.eps0)
    (htr : 0 ≤ t.trel) (hkt : SQ < 2 * (t.kap0 - t.trel)) (hk : 0 < t.kap0) : 0 ≤ t.dy := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hSQ := s3_SQ_pos
  have hkt' : t.trel < t.kap0 := by omega
  have h := s3_dy_ge hd hkt'
  have hy' := s3_yv0_ge hy hk
  have he : (0 : ℝ) ≤ 1 + (t.eps0 : ℝ) / 2 ^ Q :=
    add_nonneg zero_le_one (div_nonneg (by exact_mod_cast he0) hQ0.le)
  have hk' : (0 : ℝ) < (t.kap0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk) hQ0
  have hyv : (0 : ℝ) ≤ (t.yv0 : ℝ) / 2 ^ Q := le_trans (div_nonneg he hk'.le) hy'
  have hd' : (0 : ℝ) < (t.kap0 : ℝ) / 2 ^ Q - (t.trel : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < t.kap0 - t.trel by omega)) hQ0
  have h0 : (0 : ℝ) ≤ (t.trel : ℝ) / 2 ^ Q * (1 + (t.yv0 : ℝ) / 2 ^ Q) /
      ((t.kap0 : ℝ) / 2 ^ Q - (t.trel : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast htr) hQ0.le) (add_nonneg zero_le_one hyv)) hd'.le
  exact s3_int_nonneg_of_div (le_trans h0 h)

/-! ### r21 and ed -/

theorem s3_r21_ge (r : R0) (f : R1) (g : R3) (s5 : R5) (hl0 : 0 < s5.llo[0]!) :
    (s5.lhi[1]! : ℝ) / 2 ^ Q / ((s5.llo[0]! : ℝ) / 2 ^ Q) ≤ ((anglesS r f g s5).r21 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have e : (anglesS r f g s5).r21 = (SI.pt s5.lhi[1]! / SI.pt s5.llo[0]!).hi := by
    unfold anglesS
    rfl
  have h := (SI.mem_div (SI.mem_pt s5.lhi[1]!) (SI.mem_pt s5.llo[0]!)
    (Or.inl (show (0 : ℤ) < (SI.pt s5.llo[0]!).lo from hl0))).2
  rw [e, le_div_iff₀ hQ0]
  exact h

theorem s3_r21_nonneg (r : R0) (f : R1) (g : R3) (s5 : R5) (hl0 : 0 < s5.llo[0]!) (hh : 0 ≤ s5.lhi[1]!) :
    0 ≤ (anglesS r f g s5).r21 := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h0 : (0 : ℝ) ≤ (s5.lhi[1]! : ℝ) / 2 ^ Q / ((s5.llo[0]! : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (by exact_mod_cast hh) hQ0.le) (div_nonneg (by exact_mod_cast hl0.le) hQ0.le)
  exact s3_int_nonneg_of_div (le_trans h0 (s3_r21_ge r f g s5 hl0))

theorem s3_r21P_eq (a : R6) (k : ℕ) : r21PS a k = s3_powC a.r21 k := rfl



theorem s3_si_div (a b : SI) : a / b = SI.div a b := rfl

theorem s3_si_mul (a b : SI) : a * b = SI.mul a b := rfl

theorem s3_si_add (a b : SI) : a + b = SI.add a b := rfl

theorem s3_ed_gen (e R dn : ℤ) (hd : 0 < dn) :
    2 * (1 + (e : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((e : ℝ) / 2 ^ Q) / ((dn : ℝ) / 2 ^ Q) ≤
      ((SI.smulN 2 (SI.one + SI.pt e) * SI.pt R * SI.pt e / SI.pt dn).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_smulN 2 (SI.mem_add mem_one' (SI.mem_pt e)))
    (SI.mem_pt R)) (SI.mem_pt e)) (SI.mem_pt dn) (Or.inl (show (0 : ℤ) < (SI.pt dn).lo from hd))
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ Q)).mpr hm.2
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  exact h

theorem s3_ed_ge {t : R10} {R : ℤ}
    (hed : t.ed = (SI.smulN 2 (SI.one + SI.pt t.eps0f) * SI.pt R * SI.pt t.eps0f / SI.pt t.dene).hi) (hd : 0 < t.dene) :
    2 * (1 + (t.eps0f : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((t.eps0f : ℝ) / 2 ^ Q) / ((t.dene : ℝ) / 2 ^ Q) ≤
      (t.ed : ℝ) / 2 ^ Q := by
  rw [hed]
  exact s3_ed_gen _ _ _ hd

theorem s3_ed_nonneg {t : R10} {R : ℤ}
    (hed : t.ed = (SI.smulN 2 (SI.one + SI.pt t.eps0f) * SI.pt R * SI.pt t.eps0f / SI.pt t.dene).hi)
    (hf : t.eps0f = t.eps0 + t.dy) (he0 : 0 ≤ t.eps0) (hdy : 0 ≤ t.dy) (hd : 0 < t.dene) (hR : 0 ≤ R) : 0 ≤ t.ed := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3_ed_ge hed hd
  have he : (0 : ℝ) ≤ (t.eps0f : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast (show 0 ≤ t.eps0f by omega)) hQ0.le
  have hRr : (0 : ℝ) ≤ (R : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hR) hQ0.le
  have hd' : (0 : ℝ) < (t.dene : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd) hQ0
  have h0 : (0 : ℝ) ≤ 2 * (1 + (t.eps0f : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((t.eps0f : ℝ) / 2 ^ Q) /
      ((t.dene : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one he)) hRr) he) hd'.le
  exact s3_int_nonneg_of_div (le_trans h0 h)

/-- the stage-10 record (classTruncS, symbolic arguments): eps(0), yv0, dy, eps(0)f, ed and trel (op form, no
Combes-Thomas term), as defined -/
theorem s3_ct_fields {r : R0} {tc : TC} {s5 : R5} {a : R6} {b : R7} {s : ItSt} {data0 : Array CData} {t : R10}
    (ht : t = classTruncS r tc s5 a b s data0) :
    t.eps0 = data0.foldl (fun x d => if d.pos == 0 then max x d.neps else x) 0 ∧
      t.yv0 = ((SI.one + SI.pt t.eps0) / SI.pt t.kap0).hi ∧
      t.dy = (SI.pt t.trel * (SI.one + SI.pt t.yv0) / (SI.pt t.kap0 - SI.pt t.trel)).hi ∧
      t.eps0f = t.eps0 + t.dy ∧
      t.ed = (SI.smulN 2 (SI.one + SI.pt t.eps0f) * SI.pt (r21PS a (r.II + 1) + r21PS a (r.II + 2)) * SI.pt t.eps0f /
        SI.pt t.dene).hi ∧
      t.trel = (SI.smulN ((r.II + 2 : ℕ) : Int) (SI.pt (s3_powC (s3_rhoC s5) (r.II + 2 - 1))) *
          (SI.pt s5.epsVs + SI.pt s5.cQs) / SI.pt s5.llo[0]! * (SI.one + SI.pt t.eps0)).hi +
        (SI.pt (umul (umul (s3_powC (s3_rhoC s5) (r.II + 2)) tc.Qb) (expPt (cdQ (SI.mag r.kb * r.hq))).hi) /
          SI.pt t.u0b).hi := by
  subst ht
  unfold classTruncS
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **dy ≥ 0 and ed ≥ 0** on the stage-10 record (symbolic arguments), from the check truncClassOkR and the signs of the
stage-5 constants -/
theorem s3_ct_rad {r : R0} {tc : TC} {s5 : R5} {a : R6} {b : R7} {s : ItSt} {data0 : Array CData}
    (htco : truncClassOkR a (classTruncS r tc s5 a b s data0) = true)
    (he : 0 ≤ s5.epsVs) (hc : 0 ≤ s5.cQs) (hq2 : s5.cQ2 = SI.pt s5.cQs * SI.pt s5.cQs) (ht0 : 0 ≤ s5.taus)
    (htl : s5.taus < s5.llo[0]!) (hQb : 0 ≤ tc.Qb) (hr21 : 0 ≤ a.r21) :
    0 ≤ (classTruncS r tc s5 a b s data0).dy ∧ 0 ≤ (classTruncS r tc s5 a b s data0).ed := by
  obtain ⟨f0, fy, fd, ff, fe, ft⟩ :=
    s3_ct_fields (r := r) (tc := tc) (s5 := s5) (a := a) (b := b) (s := s) (data0 := data0) rfl
  obtain ⟨hu0b, hkt, hk, -, hdene, -⟩ := s3_tco htco
  have hSQ := s3_SQ_pos
  have he0 : 0 ≤ (classTruncS r tc s5 a b s data0).eps0 := by rw [f0]; exact s3_eps0_nonneg data0
  have htr := s3_trel_nonneg ft he hc hq2 ht0 htl hQb (s3_expPt_hi_nonneg _) he0 hu0b
  have hdy := s3_dy_nonneg fy fd he0 htr hkt hk
  have hR : 0 ≤ r21PS a (r.II + 1) + r21PS a (r.II + 2) := by
    rw [s3_r21P_eq, s3_r21P_eq]
    have h1 := s3_powC_nonneg hr21 (r.II + 1)
    have h2 := s3_powC_nonneg hr21 (r.II + 2)
    omega
  exact ⟨hdy, s3_ed_nonneg fe ff he0 hdy (by omega) hR⟩

/-- the stage-10 record of an interval, as a function (the kernel compares the bodies; applied to iv, a projection of it
compared with an evaluated form would make the kernel evaluate the stages) -/
theorem s3_s10_fn : s10Of = fun (iv : IvData) (s : ItSt) (data0 : Array CData) =>
    classTruncS (s0Of iv) (tcOf iv) (s5Of iv) (s6Of iv) (s7Of iv) s data0 := rfl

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
    (TM.lower (ctxOf iv) f : ℝ) / 2 ^ Q ≤ x := lower_div_le_at hf hI

theorem s3_le_upper_at {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    x ≤ (TM.upper (ctxOf iv) f : ℝ) / 2 ^ Q := le_upper_div_at hf hI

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
theorem s3_lamT_r_nonneg {iv : IvData} (hG : gapsOk iv = true) (hO1 : schurOk1 iv = true)
    (he : 0 ≤ (s5Of iv).epsVs) {k : ℕ} (hk : k < 4) :
    0 ≤ (SI.pt (s1Of iv).rkh[k]! * SI.pt (s1Of iv).rkh[k]! / SI.pt (s3Of iv).gaps[k]! / SI.pt (s3Of iv).denlo[k]! +
        (SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus))).hi := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hdl, hgp⟩ := s3_gaps hG
  obtain ⟨-, hrl⟩ := s3_schur1 hO1
  have hd1 := hdl k hk
  have hg1 := hgp k hk
  have hr1 := hrl k hk
  rw [s3_cQ2 iv]
  have hm := (SI.mem_add (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt (s1Of iv).rkh[k]!) (SI.mem_pt (s1Of iv).rkh[k]!))
      (SI.mem_pt (s3Of iv).gaps[k]!) (Or.inl (show (0 : ℤ) < (SI.pt (s3Of iv).gaps[k]!).lo from hg1)))
      (SI.mem_pt (s3Of iv).denlo[k]!) (Or.inl (show (0 : ℤ) < (SI.pt (s3Of iv).denlo[k]!).lo from hd1)))
    (SI.mem_add (SI.mem_pt (s5Of iv).epsVs) (SI.mem_div (SI.mem_mul (SI.mem_pt (s5Of iv).cQs) (SI.mem_pt (s5Of iv).cQs))
      (SI.mem_sub (SI.mem_pt (s5Of iv).rlo[k]!) (SI.mem_pt (s5Of iv).taus))
      (Or.inl (show (0 : ℤ) < (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus).lo by
        show (0 : ℤ) < (s5Of iv).rlo[k]! - (s5Of iv).taus; omega))))).2
  have hg' : (0 : ℝ) < ((s3Of iv).gaps[k]! : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hg1) hQ0
  have hd' : (0 : ℝ) < ((s3Of iv).denlo[k]! : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd1) hQ0
  have hr' : (0 : ℝ) < ((s5Of iv).rlo[k]! : ℝ) / 2 ^ Q - ((s5Of iv).taus : ℝ) / 2 ^ Q := by
    rw [← sub_div]
    exact div_pos (by exact_mod_cast (show (0 : ℤ) < (s5Of iv).rlo[k]! - (s5Of iv).taus by omega)) hQ0
  have h1 := div_nonneg (div_nonneg (mul_self_nonneg (((s1Of iv).rkh[k]! : ℝ) / 2 ^ Q)) hg'.le) hd'.le
  have h2 := div_nonneg (mul_self_nonneg (((s5Of iv).cQs : ℝ) / 2 ^ Q)) hr'.le
  have h3 : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he) hQ0.le
  exact_mod_cast le_trans (mul_nonneg (add_nonneg h1 (add_nonneg h3 h2)) hQ0.le) hm

/-- **lhi_k ≥ llo_k**: lamT_k holds the Rayleigh quotient ρ_k(0) -/
theorem s3_lhi_ge_llo (hS1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (hG : gapsOk iv = true) (hO1 : schurOk1 iv = true) (he : 0 ≤ (s5Of iv).epsVs) {k : ℕ} (hk : k < 4) :
    (s5Of iv).llo[k]! ≤ (s5Of iv).lhi[k]! := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨-, hrho, -⟩ := hS1 iv hH hF k hk
  have hm := s3_memAt_of_encl hrho (s3_inI_zero iv)
  have hm2 : TMMemAt (s5Of iv).lamT[k]! 0 (rhoR iv k 0) := by
    rw [s3_lamT_get iv hk]
    exact s3_memAt_addball hm (s3_lamT_r_nonneg hG hO1 he hk)
  obtain ⟨h1, h2⟩ := llo_eq iv hk
  have h3 : ((s5Of iv).llo[k]! : ℝ) / 2 ^ Q ≤ ((s5Of iv).lhi[k]! : ℝ) / 2 ^ Q := by
    rw [h1, h2]
    exact le_trans (s3_lower_le_at hm2 (s3_inI_zero iv)) (s3_le_upper_at hm2 (s3_inI_zero iv))
  have h4 := mul_le_mul_of_nonneg_right h3 hQ0.le
  rw [div_mul_cancel₀ _ hQ0.ne', div_mul_cancel₀ _ hQ0.ne'] at h4
  exact_mod_cast h4

/-- c₊ = 0 makes the family X~ zero, so every Rayleigh quotient of a frame is 0 -/
theorem s3_rhoR_zero {iv : IvData} (h : cP iv = 0) (k : ℕ) (t : ℝ) : rhoR iv k t = 0 := by
  have hX : Xtil iv .S t = 0 := by
    unfold Xtil
    rw [h]
    simp
  unfold rhoR
  rw [hX, Matrix.zero_mulVec]
  simp [dotR]

/-- **c > 0** from S1 and the stage-5 check: rlo_0 = lower(frRho_0) > tau ≥ 0, while c ≤ 0 (c₊ = 0) would make the
Rayleigh quotient that frRho_0 encloses equal to 0 (HypSJ carries no sign condition on cw) -/
theorem s3_cR_pos (hS1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (hO1 : schurOk1 iv = true) : 0 < cR iv := by
  by_contra hn
  have hcP : cP iv = 0 := max_eq_right (not_lt.mp hn)
  obtain ⟨-, hrho, -⟩ := hS1 iv hH hF 0 (by norm_num)
  have hm := s3_memAt_of_encl hrho (s3_inI_zero iv)
  have hl := s3_lower_le_at hm (s3_inI_zero iv)
  rw [s3_rhoR_zero hcP] at hl
  obtain ⟨ht0, hrl⟩ := s3_schur1 hO1
  have h0 := hrl 0 (by norm_num)
  rw [s3_rlo_get iv (k := 0) (by norm_num)] at h0
  have hpos : (0 : ℝ) < (TM.lower (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast ht0.trans_lt h0) (by positivity)
  linarith

/-! ### stmt_iter_rad -/

/-- **stmt_iter_rad** (named hypothesis of S13, as frozen): dy ≥ 0 and ed ≥ 0 -/
theorem s3_iter_rad_of (hS1 : stmt_S1_frame) (h4 : stmt_S4_L5) : stmt_iter_rad := by
  intro iv hH hv s hs data0 hd
  obtain ⟨hF, hG, hT, hO1, hO2, htco⟩ := s3_verdict_parts hv hs hd
  have hcR := s3_cR_pos hS1 hH hF hO1
  obtain ⟨ht0, -⟩ := s3_schur1 hO1
  have hl := s3_schur2 hO2
  have he := s3_epsVs_nonneg h4 hH hT hcR
  obtain ⟨hcq, hqb⟩ := s3_tc_rows h4 hH hT
  have hc : 0 ≤ (s5Of iv).cQs :=
    s3_cQs_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv) hcq (s3_sc_nonneg hcR)
  have hl0 := hl 0 (by norm_num)
  have hl1 := hl 1 (by norm_num)
  have hll1 := s3_lhi_ge_llo hS1 hH hF hG hO1 he (k := 1) (by norm_num)
  have hr21 : 0 ≤ (s6Of iv).r21 := s3_r21_nonneg (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) (by omega) (by omega)
  have e : s10Of iv s data0 = classTruncS (s0Of iv) (tcOf iv) (s5Of iv) (s6Of iv) (s7Of iv) s data0 :=
    congrFun (congrFun (congrFun s3_s10_fn iv) s) data0
  rw [e] at htco ⊢
  exact s3_ct_rad htco he hc (s3_cQ2 iv) ht0 hl0 hqb hr21

/-- stmt_iter_rad from S1 and the S4 rows (N = 3: S1 is a named hypothesis, T3) -/
theorem iter_rad_closed (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) : stmt_iter_rad := s3_iter_rad_of h1 h4

/-- S13 (C7) without the named hypothesis stmt_iter_rad -/
theorem S13_of_rows (hE : stmt_stE_isEnum3) (h0a : stmt_S0_vtmv) (h1 : stmt_S1_frame) (h4 : stmt_S4_L5)
    (h5 : stmt_S5_schur4) (h10 : stmt_S10_classes3) : stmt_S13_c7 :=
  CL.S13_of hE h0a (iter_rad_closed h1 h4) h4 h5 h10

end G2Num.CertSJ3Y.IR

#check @G2Num.CertSJ3Y.IR.s3_iter_rad_of
#check @G2Num.CertSJ3Y.IR.iter_rad_closed
#check @G2Num.CertSJ3Y.IR.S13_of_rows
#print axioms G2Num.CertSJ3Y.IR.s3_iter_rad_of
#print axioms G2Num.CertSJ3Y.IR.iter_rad_closed
#print axioms G2Num.CertSJ3Y.IR.S13_of_rows
