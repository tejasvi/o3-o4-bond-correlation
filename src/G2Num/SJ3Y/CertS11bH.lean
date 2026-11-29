/- patched from CertS11bH.lean 3e9ac366 with (0 replacements) -/
/- generated from G2Num.SJ4.CertS11bH d3ca14ea (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS11b.lean 16489c3a -/
/- patched from CertS11b.lean 0c8fe55d with (16 replacements) -/
/- generated (mode s8b2sj4b) from CertS11b.lean 1cadc92a -/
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
import G2Num.SJ3Y.CertS11aH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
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

theorem lower_div_le {iv : IvData} {f : TM} {φ : ℝ → ℝ} (hf : TM.Encl ((s0Of iv).hq) f φ) {t : ℝ} (hI : InI iv t) :
    (TM.lower (ctxOf iv) f : ℝ) / 2 ^ Q ≤ φ t := by
  rw [div_le_iff₀ twoQ_pos]; exact TM.lower_le hf hI

theorem le_upper_div {iv : IvData} {f : TM} {φ : ℝ → ℝ} (hf : TM.Encl ((s0Of iv).hq) f φ) {t : ℝ} (hI : InI iv t) :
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

/-- efBOf and thBOf at the function level: an applied rfl between efBOf iv and (s6Of iv).efB makes the kernel unfold the
projection (abbrev hint) first and evaluate stage 6 on a symbolic interval (deep recursion); rewrite with congrFun of these -/
theorem efBOf_fn : efBOf = fun iv => (s6Of iv).efB := rfl
theorem thBOf_fn : thBOf = fun iv => (s6Of iv).thB := rfl

/-! ### the pairs -/

/-- the class of an edge type and distance in the final data -/
def XCof (iv : IvData) (data : Array CData) (ty : EType) (i : ℕ) : CData := findCOf data (typOf ty) (posOf iv ty i)

/-- the pair result of the classes of a pair's two edges -/
def PRof (iv : IvData) (s : ItSt) (data : Array CData) (d : PairD) : PairRes :=
  pairOf iv s data (XCof iv data d.tyL d.iL) (XCof iv data d.tyR d.iR)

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
  have heB : efBOf iv = (s6Of iv).efB := congrFun efBOf_fn iv
  have htB : thBOf iv = (s6Of iv).thB := congrFun thBOf_fn iv
  unfold pairOf pairS
  rw [F0C, FBof, heB, htB]
  simp only [h1, Bool.false_eq_true, ite_false, if_pos h]
  rfl

theorem pairOf_same {iv : IvData} {s : ItSt} {data : Array CData} {dX dY : CData}
    (h : ¬ (sideOf dX.typ * sideOf dY.typ < 0)) :
    pairOf iv s data dX dY = ⟨false, TM.lower (ctxOf iv) (pp2 iv dX dY + pp4 iv dX dY), 0, 0, q55C dX dY, AAC dX dY,
      r51_4Of iv, x22_4Of iv,
      mLoopC (TM.lower (ctxOf iv) (pp2 iv dX dY + pp4 iv dX dY)) (q55C dX dY) (AAC dX dY) (r51_4Of iv) (x22_4Of iv) 61
        SQ SQ 0⟩ := by
  unfold pairOf pairS
  simp only [if_neg h]
  rfl

theorem pairOf_fields (iv : IvData) (s : ItSt) (data : Array CData) (dX dY : CData) :
    (pairOf iv s data dX dY).q55 = q55C dX dY ∧ (pairOf iv s data dX dY).AA = AAC dX dY ∧
      (pairOf iv s data dX dY).m = mLoopC (pairOf iv s data dX dY).base (pairOf iv s data dX dY).q55
        (pairOf iv s data dX dY).AA (pairOf iv s data dX dY).ra (pairOf iv s data dX dY).rb 61 SQ SQ 0 := by
  by_cases h : sideOf dX.typ * sideOf dY.typ < 0
  · rw [pairOf_opp h]; exact ⟨rfl, rfl, rfl⟩
  · rw [pairOf_same h]; exact ⟨rfl, rfl, rfl⟩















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



end G2Num.CertSJ3Y.P14

#check @G2Num.CertSJ3Y.P14.pairOf_opp
#print axioms G2Num.CertSJ3Y.P14.pairOf_opp
#print axioms G2Num.CertSJ3Y.P14.dom_of_loop
