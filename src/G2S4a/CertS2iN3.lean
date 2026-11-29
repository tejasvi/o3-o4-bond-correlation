/- N = 3 port of G2S4a.CertS2i generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS2i (post-freeze; cert stage S2, part i;. The model-4 facts of an interval used by S2 (cfOf,
SOf, nSt, nHub3, the CSR shapes of PTOf, the sizes of VOf, L53At3 from L5.3), the Taylor coefficients of X~ at 0 as the Leibniz
columns of the point family (enclosed by l5Ts, symmetric), the Collatz bound of the third derivative from applyK on the box
[-u, u], and the combination of the term bounds.
-/
import G2S4a.L53Va
import G2S4a.CertS2hN3
import G2Num.S3StmtsS0
import G2S4a.L53i

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-! ### model 4 -/

theorem cfOf_eqN3 {iv : IvData} (h4 : iv.model = 3) :
    cfOf iv = ⟨iv.L, (G2Num.StripS3.buildStruct3 iv.L P).nS, (G2Num.StripS3.buildStruct3 iv.L P).nH⟩ := by
  unfold cfOf
  rw [h4]
  rfl

theorem SOf_eqN3 {iv : IvData} (h4 : iv.model = 3) : SOf iv = structOf3 (G2Num.StripS3.buildStruct3 iv.L P) := by
  unfold SOf
  rw [h4]
  rfl

theorem nSt_eqN3 {iv : IvData} (h4 : iv.model = 3) : nSt iv = (cfOf iv).nS := by
  rw [cfOf_eqN3 h4]
  show (G2Num.StripS.buildStruct iv.L 0).nS = (G2Num.StripS3.buildStruct3 iv.L P).nS
  rw [G2S4a.L53.buildStruct_nS, G2S4a.L53V.buildStruct3_nS]

theorem nHub_eqN3 {iv : IvData} (h4 : iv.model = 3) : nHub3 iv = (cfOf iv).nH := by
  rw [cfOf_eqN3 h4]
  rfl

theorem SOf_t1N3 {iv : IvData} (h4 : iv.model = 3) : (SOf iv).t1 = tupOf (G2Num.StripS3.buildStruct3 iv.L P).t1 := by
  rw [SOf_eqN3 h4]
  rfl

theorem SOf_t2N3 {iv : IvData} (h4 : iv.model = 3) : (SOf iv).t2 = tupOf (G2Num.StripS3.buildStruct3 iv.L P).t2 := by
  rw [SOf_eqN3 h4]
  rfl

theorem SOf_off1N3 {iv : IvData} (h4 : iv.model = 3) : (SOf iv).off1 = 0 := by
  rw [SOf_eqN3 h4]
  rfl

theorem SOf_off2N3 {iv : IvData} (h4 : iv.model = 3) : (SOf iv).off2 = (G2Num.StripS3.buildStruct3 iv.L P).n1 := by
  rw [SOf_eqN3 h4]
  rfl

/-- L5.3 at the interval: the CSR shapes, the class values κc and the composition identity of leibniz3 -/
theorem L53At_ofN3 (hL53 : G2Num.L5.stmt_L53_struct3) {iv : IvData} (h4 : iv.model = 3) (hL : iv.L ≤ 63) :
    ∃ κc : ℕ → ℝ, L53At3 iv κc ∧
      ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
        facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
          ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j := by
  obtain ⟨_, h1, h2, κ, c1, c2, hcomp⟩ := hL53 iv.L hL
  have hS : nSt iv = (G2Num.StripS3.buildStruct3 iv.L P).nS := by rw [nSt_eqN3 h4, cfOf_eqN3 h4]
  have hH : nHub3 iv = (G2Num.StripS3.buildStruct3 iv.L P).nH := rfl
  refine ⟨κ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [SOf_t1N3 h4, hS, hH]
    exact h1
  · rw [SOf_t2N3 h4, hS, hH]
    exact h2
  · rw [SOf_t1N3 h4, SOf_off1N3 h4, SOf_eqN3 h4]
    exact c1
  · rw [SOf_t2N3 h4, SOf_off2N3 h4, SOf_eqN3 h4]
    exact c2
  · intro wA wB y i hi
    rw [SOf_t1N3 h4, SOf_t2N3 h4, SOf_off1N3 h4, SOf_off2N3 h4, hS]
    rw [hS] at hi
    exact hcomp wB wA y i hi

theorem PT_shapeN3 (iv : IvData) (nS nH : ℕ) : PTShape (PTOf iv) (SOf iv).t1 (SOf iv).t2 nS nH := by
  unfold PTOf buildPT
  exact buildOp_shape _ _ _ _ _ _ _

theorem kf1_SN3 (F : OpFam) : kf1 F Kind.S = 0 := by
  unfold kf1
  split <;> rfl

theorem kf2_SN3 (F : OpFam) : kf2 F Kind.S = 0 := by
  unfold kf2
  split <;> rfl

theorem range_map_getN3 {α : Type} [Inhabited α] (f : ℕ → α) (n i : ℕ) (hi : i < n) :
    ((Array.range n).map f)[i]! = f i := by
  have h1 : i < (Array.range n).size := by rw [Array.size_range]; exact hi
  rw [getElem!_amap f _ h1, getElem!_pos (Array.range n) i h1, Array.getElem_range]

theorem VOf_sizeN3 (iv : IvData) : (VOf iv).size = 4 := by
  unfold VOf
  simp

theorem VOf_k_sizeN3 (iv : IvData) (k : ℕ) (hk : k < 4) : ((VOf iv)[k]!).size = 3 := by
  unfold VOf
  dsimp only
  rw [range_map_getN3 _ 4 k hk]
  simp

theorem VOf_00_sizeN3 {iv : IvData} (hC : HypC3 iv) : (((VOf iv)[0]!)[0]!).size = (cfOf iv).nS := by
  have hfr : (unpackI iv.frames).size = 12 * (cfOf iv).nS := by
    rw [hC.2.1.1.2.2.1, cfOf_eqN3 hC.1]
    unfold G2Num.Link5c.nSF
    rw [if_pos hC.1]
  unfold VOf
  dsimp only
  rw [range_map_getN3 _ 4 0 (by norm_num), range_map_getN3 _ 3 0 (by norm_num), Array.size_extract, hfr]
  omega

/-! ### the Taylor coefficients at 0 -/

/-- the Taylor coefficient of order k of X~ at 0, entry (r, s): the Leibniz column of the point family -/
def TnCN3 (iv : IvData) (κc : ℕ → ℝ) (k r s : ℕ) : ℝ :=
  TcR (SOf iv).t1 (SOf iv).t2 (dRe3 iv 0) (dRe3 iv 0) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0 0)
    (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0 0) k s r

theorem TnC_memN3 {iv : IvData} (hC : HypC3 iv) {κc : ℕ → ℝ} (hA : L53At3 iv κc)
    (hpt : OpEncl (PTOf iv) 2 (nSt iv) (nHub3 iv) (dRe3 iv 0) (dRe3 iv 0) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0)
      (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0))
    (k : ℕ) (hk : k ≤ 2) (s : ℕ) (hs : s < (cfOf iv).nS) :
    (l5Ts (cfOf iv) (PTOf iv) s)[k]!.Mem ((cfOf iv).nS - s) (fun i0 => TnCN3 iv κc k (s + i0) s) := by
  have hS := nSt_eqN3 hC.1
  have hH := nHub_eqN3 hC.1
  have hsh := PT_shapeN3 iv (cfOf iv).nS (cfOf iv).nH
  obtain ⟨hw1, hw2, _, _⟩ := hA
  rw [hS, hH] at hw1 hw2 hpt
  have hwf1 : (((PTOf iv).A1[0]!)[0]!).WF (cfOf iv).nS :=
    wf_of_tupwf hw1 (hsh.p1 0 (by norm_num)).1 (hsh.p1 0 (by norm_num)).2.1 (hsh.p1 0 (by norm_num)).2.2
  have hwf2 : (((PTOf iv).A2[0]!)[0]!).WF (cfOf iv).nH :=
    wf_of_tupwf hw2 (hsh.p2 0 (by norm_num)).1 (hsh.p2 0 (by norm_num)).2.1 (hsh.p2 0 (by norm_num)).2.2
  exact Ts_mem (cfOf iv) (PTOf iv) _ _ hsh hwf1 hwf2 hw1.1 hw2.1 _ _
    (fun k' hk' => ⟨(hpt.2 0 (by norm_num) k' hk').1, (hpt.2 0 (by norm_num) k' hk').2.1⟩)
    _ _ (fun l hl => hpt.1 l hl) s hs k hk

theorem TnC_derivN3 {iv : IvData} (hC : HypC3 iv) (hcw : 0 ≤ iv.cwQ) {κc : ℕ → ℝ} (hA : L53At3 iv κc)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j)
    (hlzp : stmt_S0_leibniz3pt_3) (h0 : InI iv 0) (k : ℕ) (hk : k ≤ 2) (r s : Fin (nSt iv)) :
    iteratedDeriv k (fun τ => Xtil3 iv Kind.S τ r s) 0 = (fact k : ℝ) * TnCN3 iv κc k r s := by
  have h := hlzp iv hC hcw κc hA hcomp Kind.S (es s.val) k hk 0 h0 r.val r.isLt
  have e : (fun t => ∑ j : Fin (nSt iv), Xtil3 iv Kind.S t ⟨r.val, r.isLt⟩ j * es s.val j.val) =
      (fun τ => Xtil3 iv Kind.S τ r s) := by
    funext τ
    rw [Finset.sum_eq_single s]
    · simp [es]
    · intro j _ hj
      have hjs : j.val ≠ s.val := fun h => hj (Fin.ext h)
      simp [es, hjs]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [e, kf1_SN3, kf2_SN3, leibniz_es (PTOf iv) _ _ _ _ (PT_shapeN3 iv (cfOf iv).nS (cfOf iv).nH) _ _ _ _ k hk] at h
  exact h

theorem TnC_symmN3 {iv : IvData} (hC : HypC3 iv) (hcw : 0 ≤ iv.cwQ) {κc : ℕ → ℝ} (hA : L53At3 iv κc)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j)
    (hlzp : stmt_S0_leibniz3pt_3) (h0 : InI iv 0) (k : ℕ) (hk : k ≤ 2) (r s : ℕ) (hr : r < (cfOf iv).nS)
    (hs : s < (cfOf iv).nS) : TnCN3 iv κc k r s = TnCN3 iv κc k s r := by
  have hm := nSt_eqN3 hC.1
  have hr' : r < nSt iv := by rw [hm]; exact hr
  have hs' : s < nSt iv := by rw [hm]; exact hs
  have e1 := TnC_derivN3 hC hcw hA hcomp hlzp h0 k hk ⟨r, hr'⟩ ⟨s, hs'⟩
  have e2 := TnC_derivN3 hC hcw hA hcomp hlzp h0 k hk ⟨s, hs'⟩ ⟨r, hr'⟩
  have e3 := iD_symmN3 hC 0 (pos_of_InIN3 hC h0) ⟨r, hr'⟩ ⟨s, hs'⟩ k
  rw [e1, e2] at e3
  have hf : (fact k : ℝ) ≠ 0 := by
    rw [G2Num.S3L.fact_eq_factorial]
    exact_mod_cast (Nat.factorial_pos k).ne'
  exact mul_left_cancel₀ hf e3

/-! ### the third derivative: Collatz from applyK on the box [-u, u] -/

theorem comb_boundN3 (A Qn : ℕ → ℝ) (D t N S : ℝ) (fro Fh : ℕ → ℝ) (R : ℝ) (hS : 0 < S) (hN : 0 ≤ N)
    (hA : ∀ k < 3, |A k - Qn k| ≤ fro k / S * N) (hQ : ∀ i < 4, |Qn (i + 3)| ≤ Fh (i + 3) / S * N)
    (hD : |D| ≤ 6 * R / S * N) :
    |∑ k ∈ Finset.range 3, t ^ k * (A k - Qn k) - ∑ i ∈ Finset.range 4, t ^ (i + 3) * Qn (i + 3) + D * t ^ 3 / 6| ≤
      (∑ k ∈ Finset.range 3, |t| ^ k * fro k + ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * Fh (i + 3) + |t| ^ 3 * R) / S * N := by
  have h1 : |∑ k ∈ Finset.range 3, t ^ k * (A k - Qn k)| ≤ ∑ k ∈ Finset.range 3, |t| ^ k * fro k / S * N := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_pow]
    calc |t| ^ k * |A k - Qn k| ≤ |t| ^ k * (fro k / S * N) :=
          mul_le_mul_of_nonneg_left (hA k (Finset.mem_range.mp hk)) (pow_nonneg (abs_nonneg t) k)
      _ = |t| ^ k * fro k / S * N := by ring
  have h2 : |∑ i ∈ Finset.range 4, t ^ (i + 3) * Qn (i + 3)| ≤ ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * Fh (i + 3) / S * N := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_pow]
    calc |t| ^ (i + 3) * |Qn (i + 3)| ≤ |t| ^ (i + 3) * (Fh (i + 3) / S * N) :=
          mul_le_mul_of_nonneg_left (hQ i (Finset.mem_range.mp hi)) (pow_nonneg (abs_nonneg t) _)
      _ = |t| ^ (i + 3) * Fh (i + 3) / S * N := by ring
  have h3 : |D * t ^ 3 / 6| ≤ |t| ^ 3 * R / S * N := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc |D| * |t| ^ 3 / 6 ≤ (6 * R / S * N) * |t| ^ 3 / 6 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hD (pow_nonneg (abs_nonneg t) 3)
      _ = |t| ^ 3 * R / S * N := by ring
  have htri : |∑ k ∈ Finset.range 3, t ^ k * (A k - Qn k) - ∑ i ∈ Finset.range 4, t ^ (i + 3) * Qn (i + 3) +
      D * t ^ 3 / 6| ≤ |∑ k ∈ Finset.range 3, t ^ k * (A k - Qn k)| + |∑ i ∈ Finset.range 4, t ^ (i + 3) * Qn (i + 3)| +
        |D * t ^ 3 / 6| := by
    have e : ∑ k ∈ Finset.range 3, t ^ k * (A k - Qn k) - ∑ i ∈ Finset.range 4, t ^ (i + 3) * Qn (i + 3) + D * t ^ 3 / 6 =
        ∑ k ∈ Finset.range 3, t ^ k * (A k - Qn k) + -∑ i ∈ Finset.range 4, t ^ (i + 3) * Qn (i + 3) + D * t ^ 3 / 6 := by
      ring
    rw [e]
    refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) ?_) le_rfl)
    rw [abs_neg]
  have e2 : (∑ k ∈ Finset.range 3, |t| ^ k * fro k + ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * Fh (i + 3) + |t| ^ 3 * R) / S * N =
      ∑ k ∈ Finset.range 3, |t| ^ k * fro k / S * N + ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * Fh (i + 3) / S * N +
        |t| ^ 3 * R / S * N := by
    rw [add_div, add_div, add_mul, add_mul, Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  rw [e2]
  linarith

end G2S4a.Cert
