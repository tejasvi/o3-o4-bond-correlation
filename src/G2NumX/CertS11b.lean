/-
G2NumX.CertS11b (kernel-only): stage 11 of cert_of_verdict for core 5c, model 4, (C3)-(C5), from the stage statement it
uses, taken as a hypothesis:
  S11_pairs3_of : stmt_S5_schur2 → stmt_S11_pairs3.
The certified reals: the signs s_l = sgn(TM.mid) · σ_l(t) (σ_l the orientation sign of φ_{l+1}; the class data enclose σ_l â_{l+1});
a2, a4, a3 the lower ends of the scaled class enclosures; per pair d with classes X, Y (findCOf, present by coverage) the reals of
pairOf: pp, F0 (with BlockFacts' FB), base, q55, AA, ra, rb and m (= mthC). The pair products X.al[l] Y.al[l] enclose
p_l = â_l b̂_l (σ_l² = 1); the ratios come from S5 (λ1..λ4 in lamT, λ5 below lam5full; c > 0 from 0 ≤ cwQ and schurOk2); the
positivity from ok2/ok3/ok4 and the pair-loop minima; the dominance from the m-loop's exit (m ≤ m0 ≤ 1 < 61).
-/
import G2NumX.CertS11a

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### real-number helpers -/

theorem twoQ_pos : (0 : ℝ) < 2 ^ Q := by positivity

theorem umul_ge (a b : ℤ) : ((a : ℝ) / 2 ^ Q) * ((b : ℝ) / 2 ^ Q) ≤ (umul a b : ℝ) / 2 ^ Q := by
  have h := le_cdQ (a * b)
  rw [Int.cast_mul] at h
  have e : ((a : ℝ) / 2 ^ Q) * ((b : ℝ) / 2 ^ Q) = ((a : ℝ) * b / 2 ^ Q) / 2 ^ Q := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h twoQ_pos.le

theorem SI_div_ge {a b : ℤ} (hb : 0 < b) :
    ((a : ℝ) / 2 ^ Q) / ((b : ℝ) / 2 ^ Q) ≤ ((SI.pt a / SI.pt b).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_pt a) (SI.mem_pt b) (Or.inl hb)
  rw [le_div_iff₀ twoQ_pos]
  exact hm.2

theorem SI_div2_ge {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    ((a : ℝ) / 2 ^ Q) * ((a : ℝ) / 2 ^ Q) / ((b : ℝ) / 2 ^ Q) / ((c : ℝ) / 2 ^ Q) ≤
      ((SI.pt a * SI.pt a / SI.pt b / SI.pt c).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt a) (SI.mem_pt a)) (SI.mem_pt b) (Or.inl hb)) (SI.mem_pt c)
    (Or.inl hc)
  rw [le_div_iff₀ twoQ_pos]
  exact hm.2

theorem lower_div_le {iv : IvData} {f : TM} {φ : ℝ → ℝ} (hf : TM.Encl (G2Num.L5.hQ iv) f φ) {t : ℝ} (hI : InI iv t) :
    (TM.lower (ctxOf iv) f : ℝ) / 2 ^ Q ≤ φ t := by
  rw [div_le_iff₀ twoQ_pos]; exact TM.lower_le hf hI

theorem le_upper_div {iv : IvData} {f : TM} {φ : ℝ → ℝ} (hf : TM.Encl (G2Num.L5.hQ iv) f φ) {t : ℝ} (hI : InI iv t) :
    φ t ≤ (TM.upper (ctxOf iv) f : ℝ) / 2 ^ Q := by
  rw [le_div_iff₀ twoQ_pos]; exact TM.le_upper hf hI

theorem sigF_pm (iv : IvData) (l : ℕ) (t : ℝ) : sigF iv l t = 1 ∨ sigF iv l t = -1 := by
  unfold sigF sgnR; split_ifs <;> simp

theorem sgnC_pm (x : ℤ) : ((sgnC x : ℤ) : ℝ) = 1 ∨ ((sgnC x : ℤ) : ℝ) = -1 := by
  unfold sgnC; split_ifs <;> simp

theorem pm_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem side_eq (ty : EType) : ((sideOf (typOf ty) : ℤ) : ℝ) = side ty := by
  cases ty <;> simp [sideOf, typOf, side]

theorem tb_iff (d : PairD) : d.topBottom ↔ sideOf (typOf d.tyL) * sideOf (typOf d.tyR) < 0 := by
  obtain ⟨tyL, iL, tyR, iR, m⟩ := d
  cases tyL <;> cases tyR <;> simp [PairD.topBottom, EType.isTop, EType.isBot, sideOf, typOf]

theorem side_tb {d : PairD} (h : d.topBottom) : side d.tyL * side d.tyR < 0 := by
  rw [← side_eq, ← side_eq]; exact_mod_cast (tb_iff d).mp h

theorem all_mem {p : CData → Bool} {data : Array CData} (h : data.all p = true) {x : CData} (hx : x ∈ data) :
    p x = true := by
  rw [Array.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
  exact h i hi

theorem idx_of_mem {data : Array CData} {x : CData} (hx : x ∈ data) : ∃ i, i < data.size ∧ data[i]! = x := by
  obtain ⟨i, hi, hx'⟩ := Array.getElem_of_mem hx
  exact ⟨i, hi, by rw [getElem!_pos data i hi]; exact hx'⟩

/-! ### the stage-5 reals at t -/

theorem s5_at (hS5 : stmt_S5_schur2) {iv : IvData} (hC2 : HypC2 iv) (hv : verdictOf iv = true) {t : ℝ}
    (hI : InI iv t) :
    0 < cR iv ^ 5 * Real.exp (-(kapR iv * t)) ∧
    (∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1) ∧
       cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q) ∧
    cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q ∧
    (∀ k < 4, 0 < lloOf iv k) ∧ 0 ≤ lam5fullOf iv := by
  obtain ⟨hfr, hgp, htr, hs1, hs2, _, hord, -⟩ := verdict_parts hv
  obtain ⟨hlamT, hl5⟩ := hS5 iv hC2 hfr hgp htr hs1 hs2 hord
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
  have hb : ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1) ∧
      cR iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (k + 1) ≤ (lhiOf iv k : ℝ) / 2 ^ Q :=
    fun k hk => ⟨lower_div_le (hlamT k hk) hI, le_upper_div (hlamT k hk) hI⟩
  have hl5n : 0 ≤ lam5fullOf iv := by
    unfold lam5fullOf; exact htaus.trans (le_max_right _ _)
  refine ⟨?_, hb, hl5 t hI, fun k hk => htaus.trans_lt (hllo k hk), hl5n⟩
  have hcw : 0 ≤ cR iv := by
    unfold cR; have := hC2.2.2; positivity
  rcases eq_or_lt_of_le hcw with h0 | h0
  · exfalso
    have h := (hb 0 (by norm_num)).1
    rw [← h0] at h
    have hz : (0 : ℝ) ^ 5 * Real.exp (-(kapR iv * t)) * lam 4 (J0F iv + t) (0 + 1) = 0 := by ring
    rw [hz] at h
    have hpos : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q :=
      div_pos (by exact_mod_cast htaus.trans_lt (hllo 0 (by norm_num))) hQp
    linarith
  · positivity

/-! ### the pairs -/

/-- the class of an edge type and distance in the final data -/
def XCof (data : Array CData) (ty : EType) (i : ℕ) : CData := findCOf data (typOf ty) (posOf ty i)

/-- the pair result of the classes of a pair's two edges -/
def PRof (iv : IvData) (s : ItSt) (data : Array CData) (d : PairD) : PairRes :=
  pairOf iv s data (XCof data d.tyL d.iL) (XCof data d.tyR d.iR)

def pp2 (iv : IvData) (dX dY : CData) : TM := TM.mul (ctxOf iv) dX.al[0]! dY.al[0]!
def pp3 (iv : IvData) (dX dY : CData) : TM := TM.mul (ctxOf iv) dX.al[1]! dY.al[1]!
def pp4 (iv : IvData) (dX dY : CData) : TM := TM.mul (ctxOf iv) dX.al[2]! dY.al[2]!
def q55C (dX dY : CData) : Int := umul dX.q5 dY.q5
def AAC (dX dY : CData) : Int := umul (umul (umul dX.nut dX.neps) dY.nut) dY.neps

/-- the block lower bound FB of an opposite pair, as pairOf and BlockFacts write it -/
def FBof (iv : IvData) (dX dY : CData) : Int :=
  TM.lower (ctxOf iv) (TM.mul (ctxOf iv) dX.alf[0]! dY.alf[0]! + TM.mul (ctxOf iv) dX.alf[1]! dY.alf[1]! +
      TM.mul (ctxOf iv) dX.alf[2]! dY.alf[2]!) -
    (umul (umul (efBOf iv + thBOf iv) dX.nutf) dY.nutf + umul dX.dB (dY.nutf + dY.dB) + umul dY.dB dX.nutf)

def F0C (iv : IvData) (dX dY : CData) : Int :=
  max (TM.lower (ctxOf iv) (pp2 iv dX dY + pp4 iv dX dY + pp3 iv dX dY)) (FBof iv dX dY)

theorem pairOf_opp {iv : IvData} {s : ItSt} {data : Array CData} {dX dY : CData}
    (h : sideOf dX.typ * sideOf dY.typ < 0) :
    pairOf iv s data dX dY = ⟨true, F0C iv dX dY, F0C iv dX dY, TM.lower (ctxOf iv) (pp2 iv dX dY - pp4 iv dX dY),
      q55C dX dY, AAC dX dY, r51_3Of iv, x22_3Of iv,
      mLoopC (F0C iv dX dY) (q55C dX dY) (AAC dX dY) (r51_3Of iv) (x22_3Of iv) 61 SQ SQ 0⟩ := by
  have hX : sideOf dX.typ ≠ 0 := fun e => by rw [e, zero_mul] at h; exact lt_irrefl _ h
  have hY : sideOf dY.typ ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
  have hX1 : dX.typ ≠ 1 := fun e => hX (by rw [e]; rfl)
  have hY1 : dY.typ ≠ 1 := fun e => hY (by rw [e]; rfl)
  have h1 : (dX.typ == 1 || dY.typ == 1) = false := by simp [hX1, hY1]
  unfold pairOf
  simp only [h1, Bool.false_eq_true, if_false, if_pos h]
  rfl

theorem pairOf_same {iv : IvData} {s : ItSt} {data : Array CData} {dX dY : CData}
    (h : ¬ (sideOf dX.typ * sideOf dY.typ < 0)) :
    pairOf iv s data dX dY = ⟨false, TM.lower (ctxOf iv) (pp2 iv dX dY + pp4 iv dX dY), 0, 0, q55C dX dY, AAC dX dY,
      r51_4Of iv, x22_4Of iv,
      mLoopC (TM.lower (ctxOf iv) (pp2 iv dX dY + pp4 iv dX dY)) (q55C dX dY) (AAC dX dY) (r51_4Of iv) (x22_4Of iv) 61
        SQ SQ 0⟩ := by
  unfold pairOf
  simp only [if_neg h]
  rfl

theorem pairOf_fields (iv : IvData) (s : ItSt) (data : Array CData) (dX dY : CData) :
    (pairOf iv s data dX dY).q55 = q55C dX dY ∧ (pairOf iv s data dX dY).AA = AAC dX dY ∧
      (pairOf iv s data dX dY).m = mLoopC (pairOf iv s data dX dY).base (pairOf iv s data dX dY).q55
        (pairOf iv s data dX dY).AA (pairOf iv s data dX dY).ra (pairOf iv s data dX dY).rb 61 SQ SQ 0 := by
  by_cases h : sideOf dX.typ * sideOf dY.typ < 0
  · rw [pairOf_opp h]; exact ⟨rfl, rfl, rfl⟩
  · rw [pairOf_same h]; exact ⟨rfl, rfl, rfl⟩

/-- ClassFacts read at one type and distance, at t -/
theorem cf_at {iv : IvData} {dataF : Array CData} (hCF : ClassFacts iv dataF) {t : ℝ} (hI : InI iv t) (ty : EType)
    (i : ℕ) :
    TM.Encl (G2Num.L5.hQ iv) (XCof dataF ty i).al[0]! (fun t => sigF iv 1 t * ahat 4 (J0F iv + t) ty i 2) ∧
      TM.Encl (G2Num.L5.hQ iv) (XCof dataF ty i).al[1]! (fun t => sigF iv 2 t * ahat 4 (J0F iv + t) ty i 3) ∧
      TM.Encl (G2Num.L5.hQ iv) (XCof dataF ty i).al[2]! (fun t => sigF iv 3 t * ahat 4 (J0F iv + t) ty i 4) ∧
      ‖uTil 4 (J0F iv + t) ty i‖ ≤ ((XCof dataF ty i).nut : ℝ) / 2 ^ Q ∧
      ‖epsL 4 (J0F iv + t) ty i‖ ≤ ((XCof dataF ty i).neps : ℝ) / 2 ^ Q ∧
      ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) ty i)‖ ≤ ((XCof dataF ty i).q5 : ℝ) / 2 ^ Q := by
  obtain ⟨hal, h1, h2, h3⟩ := hCF t hI ty i
  exact ⟨hal 0 (by norm_num), hal 1 (by norm_num), hal 2 (by norm_num), h1, h2, h3⟩

theorem prod_encl {iv : IvData} {X Y : CData} {l : ℕ} {fX fY σ : ℝ → ℝ} (hσ : ∀ t, σ t * σ t = 1)
    (hX : TM.Encl (G2Num.L5.hQ iv) X.al[l]! (fun t => σ t * fX t))
    (hY : TM.Encl (G2Num.L5.hQ iv) Y.al[l]! (fun t => σ t * fY t)) :
    TM.Encl (G2Num.L5.hQ iv) (TM.mul (ctxOf iv) X.al[l]! Y.al[l]!) (fun t => fX t * fY t) := by
  have h := TM.encl_mul hX hY
  have e : (fun t => σ t * fX t * (σ t * fY t)) = (fun t => fX t * fY t) := by
    funext t
    calc σ t * fX t * (σ t * fY t) = (σ t * σ t) * (fX t * fY t) := by ring
      _ = fX t * fY t := by rw [hσ t, one_mul]
  rw [e] at h
  exact h

/-- the three pair products of the classes of d enclose p_2, p_3, p_4 -/
theorem pair_encl {iv : IvData} {dataF : Array CData} (hCF : ClassFacts iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    TM.Encl (G2Num.L5.hQ iv) (pp2 iv (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR)) (fun t => pl 4 (J0F iv + t) d 2) ∧
      TM.Encl (G2Num.L5.hQ iv) (pp3 iv (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR)) (fun t => pl 4 (J0F iv + t) d 3) ∧
      TM.Encl (G2Num.L5.hQ iv) (pp4 iv (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR)) (fun t => pl 4 (J0F iv + t) d 4) := by
  obtain ⟨a0L, a1L, a2L, -, -, -⟩ := cf_at hCF hI d.tyL d.iL
  obtain ⟨a0R, a1R, a2R, -, -, -⟩ := cf_at hCF hI d.tyR d.iR
  exact ⟨prod_encl (sigF_sq iv 1) a0L a0R, prod_encl (sigF_sq iv 2) a1L a1R, prod_encl (sigF_sq iv 3) a2L a2R⟩

theorem q55_bound {iv : IvData} {dataF : Array CData} (hCF : ClassFacts iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) d.tyL d.iL)‖ * ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) d.tyR d.iR)‖ ≤
      (q55C (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) / 2 ^ Q := by
  obtain ⟨-, -, -, -, -, hL⟩ := cf_at hCF hI d.tyL d.iL
  obtain ⟨-, -, -, -, -, hR⟩ := cf_at hCF hI d.tyR d.iR
  exact (mul_le_mul hL hR (norm_nonneg _) ((norm_nonneg _).trans hL)).trans (umul_ge _ _)

theorem AA_bound {iv : IvData} {dataF : Array CData} (hCF : ClassFacts iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    ‖uTil 4 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 4 (J0F iv + t) d.tyL d.iL‖ * ‖uTil 4 (J0F iv + t) d.tyR d.iR‖ *
        ‖epsL 4 (J0F iv + t) d.tyR d.iR‖ ≤ (AAC (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) / 2 ^ Q := by
  obtain ⟨-, -, -, huL, heL, -⟩ := cf_at hCF hI d.tyL d.iL
  obtain ⟨-, -, -, huR, heR, -⟩ := cf_at hCF hI d.tyR d.iR
  have k1 := (mul_le_mul huL heL (norm_nonneg _) ((norm_nonneg _).trans huL)).trans (umul_ge _ _)
  have p1 : 0 ≤ ‖uTil 4 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 4 (J0F iv + t) d.tyL d.iL‖ := by positivity
  have k2 := (mul_le_mul k1 huR (norm_nonneg _) (p1.trans k1)).trans (umul_ge _ _)
  have p2 : 0 ≤ ‖uTil 4 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 4 (J0F iv + t) d.tyL d.iL‖ *
      ‖uTil 4 (J0F iv + t) d.tyR d.iR‖ := by positivity
  exact (mul_le_mul k2 heR (norm_nonneg _) (p2.trans k2)).trans (umul_ge _ _)

theorem q55_nonneg {iv : IvData} {dataF : Array CData} (hCF : ClassFacts iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    (0 : ℝ) ≤ (q55C (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) := by
  have h := (by positivity : (0 : ℝ) ≤ ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) d.tyL d.iL)‖ *
    ‖Q5 4 (J0F iv + t) (uTil 4 (J0F iv + t) d.tyR d.iR)‖).trans (q55_bound hCF hI d)
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr twoQ_pos))

theorem AA_nonneg {iv : IvData} {dataF : Array CData} (hCF : ClassFacts iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    (0 : ℝ) ≤ (AAC (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) := by
  have h := (by positivity : (0 : ℝ) ≤ ‖uTil 4 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 4 (J0F iv + t) d.tyL d.iL‖ *
    ‖uTil 4 (J0F iv + t) d.tyR d.iR‖ * ‖epsL 4 (J0F iv + t) d.tyR d.iR‖).trans (AA_bound hCF hI d)
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr twoQ_pos))

/-! ### the ratios -/

theorem ratio_le {c5 l5 lk : ℝ} {A B : ℤ} (hc5 : 0 < c5) (hB : 0 < B) (hA : 0 ≤ A)
    (h5 : c5 * l5 ≤ (A : ℝ) / 2 ^ Q) (hk : (B : ℝ) / 2 ^ Q ≤ c5 * lk) :
    l5 / lk ≤ ((SI.pt A / SI.pt B).hi : ℝ) / 2 ^ Q := by
  have hQp := twoQ_pos
  have hB' : (0 : ℝ) < (B : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hB) hQp
  have hlk : 0 < c5 * lk := hB'.trans_le hk
  have hA' : (0 : ℝ) ≤ (A : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hA) hQp.le
  calc l5 / lk = (c5 * l5) / (c5 * lk) := by rw [mul_div_mul_left _ _ hc5.ne']
    _ ≤ ((A : ℝ) / 2 ^ Q) / (c5 * lk) := div_le_div_of_nonneg_right h5 hlk.le
    _ ≤ ((A : ℝ) / 2 ^ Q) / ((B : ℝ) / 2 ^ Q) := div_le_div_of_nonneg_left hA' hB' hk
    _ ≤ _ := SI_div_ge hB

theorem ratioB_le {c5 l1 l2 lk : ℝ} {H B0 Bk : ℤ} (hc5 : 0 < c5) (hB0 : 0 < B0) (hBk : 0 < Bk)
    (h2lo : 0 < c5 * l2) (h2 : c5 * l2 ≤ (H : ℝ) / 2 ^ Q) (h1 : (B0 : ℝ) / 2 ^ Q ≤ c5 * l1)
    (hk : (Bk : ℝ) / 2 ^ Q ≤ c5 * lk) :
    l2 ^ 2 / (l1 * lk) ≤ ((SI.pt H * SI.pt H / SI.pt B0 / SI.pt Bk).hi : ℝ) / 2 ^ Q := by
  have hQp := twoQ_pos
  have hB0' : (0 : ℝ) < (B0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hB0) hQp
  have hBk' : (0 : ℝ) < (Bk : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hBk) hQp
  have hl1 : 0 < c5 * l1 := hB0'.trans_le h1
  have hlk : 0 < c5 * lk := hBk'.trans_le hk
  have hl1' : 0 < l1 := pos_of_mul_pos_right hl1 hc5.le
  have hlk' : 0 < lk := pos_of_mul_pos_right hlk hc5.le
  have hsq : (c5 * l2) ^ 2 ≤ ((H : ℝ) / 2 ^ Q) ^ 2 := pow_le_pow_left₀ h2lo.le h2 2
  have hden : ((B0 : ℝ) / 2 ^ Q) * ((Bk : ℝ) / 2 ^ Q) ≤ (c5 * l1) * (c5 * lk) :=
    mul_le_mul h1 hk hBk'.le hl1.le
  calc l2 ^ 2 / (l1 * lk) = (c5 * l2) ^ 2 / ((c5 * l1) * (c5 * lk)) := by
        field_simp
    _ ≤ ((H : ℝ) / 2 ^ Q) ^ 2 / ((c5 * l1) * (c5 * lk)) :=
        div_le_div_of_nonneg_right hsq (mul_pos hl1 hlk).le
    _ ≤ ((H : ℝ) / 2 ^ Q) ^ 2 / (((B0 : ℝ) / 2 ^ Q) * ((Bk : ℝ) / 2 ^ Q)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hB0' hBk') hden
    _ = ((H : ℝ) / 2 ^ Q) * ((H : ℝ) / 2 ^ Q) / ((B0 : ℝ) / 2 ^ Q) / ((Bk : ℝ) / 2 ^ Q) := by ring
    _ ≤ _ := SI_div2_ge hB0 hBk

/-! ### the dominance index -/

theorem upow_ge {r : ℤ} (hr : (0 : ℝ) ≤ (r : ℝ)) : ∀ k, ((r : ℝ) / 2 ^ Q) ^ k ≤ (upow SQ r k : ℝ) / 2 ^ Q
  | 0 => by
    rw [pow_zero]
    show (1 : ℝ) ≤ ((SQ : ℤ) : ℝ) / 2 ^ Q
    rw [SQ_cast, div_self twoQ_pos.ne']
  | k + 1 => by
    have ih := upow_ge hr k
    calc ((r : ℝ) / 2 ^ Q) ^ (k + 1) = ((r : ℝ) / 2 ^ Q) ^ k * ((r : ℝ) / 2 ^ Q) := pow_succ _ _
      _ ≤ (upow SQ r k : ℝ) / 2 ^ Q * ((r : ℝ) / 2 ^ Q) :=
          mul_le_mul_of_nonneg_right ih (div_nonneg hr twoQ_pos.le)
      _ ≤ (umul (upow SQ r k) r : ℝ) / 2 ^ Q := umul_ge _ _

theorem dom_of_loop {base q55 AA ra rb : ℤ} {m : ℕ} (hm : mLoopC base q55 AA ra rb 61 SQ SQ 0 = m) (hm1 : m < 61)
    (hq : (0 : ℝ) ≤ (q55 : ℝ)) (hA : (0 : ℝ) ≤ (AA : ℝ)) (hra : (0 : ℝ) ≤ (ra : ℝ)) (hrb : (0 : ℝ) ≤ (rb : ℝ)) :
    (q55 : ℝ) / 2 ^ Q * ((ra : ℝ) / 2 ^ Q) ^ m + (AA : ℝ) / 2 ^ Q * ((rb : ℝ) / 2 ^ Q) ^ m < (base : ℝ) / 2 ^ Q := by
  obtain ⟨k, hk, _, hlt⟩ := mLoop_exit base q55 AA ra rb 61 SQ SQ 0 (by rw [hm]; omega)
  have hkm : k = m := by omega
  subst hkm
  have e1 : (q55 : ℝ) / 2 ^ Q * ((ra : ℝ) / 2 ^ Q) ^ k ≤ (umul q55 (upow SQ ra k) : ℝ) / 2 ^ Q :=
    (mul_le_mul_of_nonneg_left (upow_ge hra k) (div_nonneg hq twoQ_pos.le)).trans (umul_ge _ _)
  have e2 : (AA : ℝ) / 2 ^ Q * ((rb : ℝ) / 2 ^ Q) ^ k ≤ (umul AA (upow SQ rb k) : ℝ) / 2 ^ Q :=
    (mul_le_mul_of_nonneg_left (upow_ge hrb k) (div_nonneg hA twoQ_pos.le)).trans (umul_ge _ _)
  have hlt' : (umul q55 (upow SQ ra k) : ℝ) + (umul AA (upow SQ rb k) : ℝ) < (base : ℝ) := by exact_mod_cast hlt
  have hlt'' : (umul q55 (upow SQ ra k) : ℝ) / 2 ^ Q + (umul AA (upow SQ rb k) : ℝ) / 2 ^ Q < (base : ℝ) / 2 ^ Q := by
    rw [← add_div]; exact div_lt_div_of_pos_right hlt' twoQ_pos
  linarith

/-! ### stage 11 -/

/-- **S11''** (C3)-(C5) under HypC2 from the Schur transfer S5 -/
theorem S11_pairs3_of (hS5 : stmt_S5_schur2) : stmt_S11_pairs3 := by
  intro iv hC2 hv s hs data0 h0 etav av amv hd hCF hBF J hJ
  have hI : InI iv (J - J0F iv) := inI_of_mem hC2.1 hJ
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  obtain ⟨hok2, hok3, hok4, hwF0, hwpp, hwsame, hm0, -, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hc5, hlam, hl5, hllo, hl5n⟩ := s5_at hS5 hC2 hv hI
  rw [hJt] at hlam hl5
  have hQp := twoQ_pos
  -- the classes are in the data
  have hcov := cover h0 etav av amv
  have hmem : ∀ ty i, XCof (dataFOf iv s data0 etav av amv) ty i ∈ dataFOf iv s data0 etav av amv :=
    fun ty i => (hcov ty i).1
  have htyp : ∀ ty i, (XCof (dataFOf iv s data0 etav av amv) ty i).typ = typOf ty := fun ty i => (hcov ty i).2.1
  -- every pair is recorded in the pair loop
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
      s2 := (s2Of (dataFOf iv s data0 etav av amv) : ℝ) * sigF iv 1 (J - J0F iv),
      s3 := (s3Of (dataFOf iv s data0 etav av amv) : ℝ) * sigF iv 2 (J - J0F iv),
      s4 := (s4Of (dataFOf iv s data0 etav av amv) : ℝ) * sigF iv 3 (J - J0F iv),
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
    refine (lower_div_le (TM.encl_smulN _ (cf_at hCF hI ty i).1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    refine (lower_div_le (TM.encl_smulN _ (cf_at hCF hI ty i).2.2.1) hI).trans (le_of_eq ?_)
    rw [hJt]; ring
  · intro ty i
    by_cases hh : ty = EType.h
    · subst hh; simp [side]
    · show (if ty = EType.h then 0 else _) ≤ _
      rw [if_neg hh]
      refine (lower_div_le (TM.encl_smulN _ (cf_at hCF hI ty i).2.1) hI).trans (le_of_eq ?_)
      rw [hJt]; push_cast; rw [side_eq]; ring
  -- (C4) pair bounds
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).pp : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, -, e4⟩ := pair_encl hCF hI d
    have h := lower_div_le (TM.encl_sub e2 e4) hI
    rw [hJt] at h
    exact h
  · intro d htb
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).F0 : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    rw [pairOf_opp (hopp d htb)]
    obtain ⟨e2, e3, e4⟩ := pair_encl hCF hI d
    have hA := lower_div_le (TM.encl_add (TM.encl_add e2 e4) e3) hI
    have hB := hBF (J - J0F iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
    rw [hJt] at hA hB
    show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
    unfold F0C
    rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
    exact ⟨hA, hB⟩
  · intro d _
    show ((PRof iv s (dataFOf iv s data0 etav av amv) d).base : ℝ) / 2 ^ Q ≤ _
    unfold PRof
    obtain ⟨e2, e3, e4⟩ := pair_encl hCF hI d
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), bsum, if_pos htb]
      have hA := lower_div_le (TM.encl_add (TM.encl_add e2 e4) e3) hI
      have hB := hBF (J - J0F iv) hI d.tyL d.tyR d.iL d.iR (side_tb htb)
      rw [hJt] at hA hB
      show ((F0C iv _ _ : ℤ) : ℝ) / 2 ^ Q ≤ _
      unfold F0C
      rw [Int.cast_max, ← max_div_div_right hQp.le, max_le_iff]
      exact ⟨hA, hB⟩
    · rw [pairOf_same (hsame d htb), bsum, if_neg htb]
      have h := lower_div_le (TM.encl_add e2 e4) hI
      rw [hJt] at h
      exact h
  -- (C5) tail factors and ratios
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).q55 : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).1]
    have h := q55_bound hCF hI d
    rw [hJt] at h
    exact h
  · intro d _
    show _ ≤ ((PRof iv s (dataFOf iv s data0 etav av amv) d).AA : ℝ) / 2 ^ Q
    unfold PRof
    rw [(pairOf_fields _ _ _ _ _).2.1]
    have h := AA_bound hCF hI d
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
    have h2lo : 0 < cR iv ^ 5 * Real.exp (-(kapR iv * (J - J0F iv))) * lam 4 J 2 :=
      (div_pos (by exact_mod_cast hllo 1 (by norm_num)) hQp).trans_le (hlam 1 (by norm_num)).1
    by_cases htb : d.topBottom
    · rw [pairOf_opp (hopp d htb), if_pos htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 2 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 2 (by norm_num)).1
    · rw [pairOf_same (hsame d htb), if_neg htb]
      exact ratioB_le hc5 (hllo 0 (by norm_num)) (hllo 3 (by norm_num)) h2lo (hlam 1 (by norm_num)).2
        (hlam 0 (by norm_num)).1 (hlam 3 (by norm_num)).1
  -- signs
  · exact pm_mul (sgnC_pm _) (sigF_pm _ _ _)
  · exact pm_mul (sgnC_pm _) (sigF_pm _ _ _)
  · exact pm_mul (sgnC_pm _) (sigF_pm _ _ _)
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
    have hq := q55_nonneg hCF hI d
    have hA := AA_nonneg hCF hI d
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

end G2Num.Cert5c

#check @G2Num.Cert5c.S11_pairs3_of
#print axioms G2Num.Cert5c.S11_pairs3_of
