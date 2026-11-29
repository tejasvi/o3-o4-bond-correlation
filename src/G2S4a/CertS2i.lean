/-
G2S4a.CertS2i (post-freeze; cert stage S2, part i;. The model-4 facts of an interval used by S2 (cfOf,
SOf, nSt, nHub, the CSR shapes of PTOf, the sizes of VOf, L53At from L5.3), the Taylor coefficients of X~ at 0 as the Leibniz
columns of the point family (enclosed by l5Ts, symmetric), the Collatz bound of the third derivative from applyK on the box
[-u, u], and the combination of the term bounds.
-/
import G2S4a.CertS2h
import G2Num.S3StmtsS0
import G2S4a.L53i

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-! ### model 4 -/

theorem cfOf_eq {iv : IvData} (h4 : iv.model = 4) :
    cfOf iv = ⟨iv.L, (G2Num.StripS.buildStruct iv.L P).nS, (G2Num.StripS.buildStruct iv.L P).nH⟩ := by
  unfold cfOf
  rw [h4]
  rfl

theorem SOf_eq {iv : IvData} (h4 : iv.model = 4) : SOf iv = structOf (G2Num.StripS.buildStruct iv.L P) := by
  unfold SOf
  rw [h4]
  rfl

theorem nSt_eq {iv : IvData} (h4 : iv.model = 4) : nSt iv = (cfOf iv).nS := by
  rw [cfOf_eq h4]
  show (G2Num.StripS.buildStruct iv.L 0).nS = (G2Num.StripS.buildStruct iv.L P).nS
  rw [G2S4a.L53.buildStruct_nS, G2S4a.L53.buildStruct_nS]

theorem nHub_eq {iv : IvData} (h4 : iv.model = 4) : nHub iv = (cfOf iv).nH := by
  rw [cfOf_eq h4]
  rfl

theorem SOf_t1 {iv : IvData} (h4 : iv.model = 4) : (SOf iv).t1 = tupOf (G2Num.StripS.buildStruct iv.L P).t1 := by
  rw [SOf_eq h4, G2S4a.L53.structOf_eq]

theorem SOf_t2 {iv : IvData} (h4 : iv.model = 4) : (SOf iv).t2 = tupOf (G2Num.StripS.buildStruct iv.L P).t2 := by
  rw [SOf_eq h4, G2S4a.L53.structOf_eq]

theorem SOf_off1 {iv : IvData} (h4 : iv.model = 4) : (SOf iv).off1 = 0 := by
  rw [SOf_eq h4, G2S4a.L53.structOf_eq]

theorem SOf_off2 {iv : IvData} (h4 : iv.model = 4) : (SOf iv).off2 = 0 := by
  rw [SOf_eq h4, G2S4a.L53.structOf_eq]

/-- L5.3 at the interval: the CSR shapes, the class values κc and the composition identity of leibniz3 -/
theorem L53At_of {iv : IvData} (h4 : iv.model = 4) (hL : iv.L ≤ 63) :
    ∃ κc : ℕ → ℝ, L53At iv κc ∧
      ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
        facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
          ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j := by
  obtain ⟨_, h1, h2, κ, c1, c2, hcomp⟩ := G2S4a.L53.stmt_L53_struct_holds iv.L hL
  have hS : nSt iv = (G2Num.StripS.buildStruct iv.L P).nS := by rw [nSt_eq h4, cfOf_eq h4]
  have hH : nHub iv = (G2Num.StripS.buildStruct iv.L P).nH := rfl
  refine ⟨κ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [SOf_t1 h4, hS, hH]
    exact h1
  · rw [SOf_t2 h4, hS, hH]
    exact h2
  · rw [SOf_t1 h4, SOf_off1 h4, SOf_eq h4]
    exact c1
  · rw [SOf_t2 h4, SOf_off2 h4, SOf_eq h4]
    exact c2
  · intro wA wB y i hi
    rw [SOf_t1 h4, SOf_t2 h4, SOf_off1 h4, SOf_off2 h4, hS]
    rw [hS] at hi
    exact hcomp wA wB y i hi

theorem PT_shape (iv : IvData) (nS nH : ℕ) : PTShape (PTOf iv) (SOf iv).t1 (SOf iv).t2 nS nH := by
  unfold PTOf buildPT
  exact buildOp_shape _ _ _ _ _ _ _

theorem kf1_S (F : OpFam) : kf1 F Kind.S = 0 := by
  unfold kf1
  split <;> rfl

theorem kf2_S (F : OpFam) : kf2 F Kind.S = 0 := by
  unfold kf2
  split <;> rfl

theorem range_map_get {α : Type} [Inhabited α] (f : ℕ → α) (n i : ℕ) (hi : i < n) :
    ((Array.range n).map f)[i]! = f i := by
  have h1 : i < (Array.range n).size := by rw [Array.size_range]; exact hi
  rw [getElem!_amap f _ h1, getElem!_pos (Array.range n) i h1, Array.getElem_range]

theorem VOf_size (iv : IvData) : (VOf iv).size = 4 := by
  unfold VOf
  simp

theorem VOf_k_size (iv : IvData) (k : ℕ) (hk : k < 4) : ((VOf iv)[k]!).size = 3 := by
  unfold VOf
  dsimp only
  rw [range_map_get _ 4 k hk]
  simp

theorem VOf_00_size {iv : IvData} (hC : HypC iv) : (((VOf iv)[0]!)[0]!).size = (cfOf iv).nS := by
  have hfr : (unpackI iv.frames).size = 12 * (cfOf iv).nS := by
    rw [hC.2.1.1.2.2.1, cfOf_eq hC.1]
    unfold G2Num.Link5c.nSF
    rw [if_neg (by rw [hC.1]; norm_num)]
  unfold VOf
  dsimp only
  rw [range_map_get _ 4 0 (by norm_num), range_map_get _ 3 0 (by norm_num), Array.size_extract, hfr]
  omega

/-! ### the Taylor coefficients at 0 -/

/-- the Taylor coefficient of order k of X~ at 0, entry (r, s): the Leibniz column of the point family -/
def TnC (iv : IvData) (κc : ℕ → ℝ) (k r s : ℕ) : ℝ :=
  TcR (SOf iv).t1 (SOf iv).t2 (dRe iv 0) (dRe iv 0) (aRe iv (SOf iv).t1 (SOf iv).off1 κc 0 0)
    (aRe iv (SOf iv).t2 (SOf iv).off2 κc 0 0) k s r

theorem TnC_mem {iv : IvData} (hC : HypC iv) {κc : ℕ → ℝ} (hA : L53At iv κc)
    (hpt : OpEncl (PTOf iv) 2 (nSt iv) (nHub iv) (dRe iv 0) (dRe iv 0) (aRe iv (SOf iv).t1 (SOf iv).off1 κc 0)
      (aRe iv (SOf iv).t2 (SOf iv).off2 κc 0))
    (k : ℕ) (hk : k ≤ 2) (s : ℕ) (hs : s < (cfOf iv).nS) :
    (l5Ts (cfOf iv) (PTOf iv) s)[k]!.Mem ((cfOf iv).nS - s) (fun i0 => TnC iv κc k (s + i0) s) := by
  have hS := nSt_eq hC.1
  have hH := nHub_eq hC.1
  have hsh := PT_shape iv (cfOf iv).nS (cfOf iv).nH
  obtain ⟨hw1, hw2, _, _⟩ := hA
  rw [hS, hH] at hw1 hw2 hpt
  have hwf1 : (((PTOf iv).A1[0]!)[0]!).WF (cfOf iv).nS :=
    wf_of_tupwf hw1 (hsh.p1 0 (by norm_num)).1 (hsh.p1 0 (by norm_num)).2.1 (hsh.p1 0 (by norm_num)).2.2
  have hwf2 : (((PTOf iv).A2[0]!)[0]!).WF (cfOf iv).nH :=
    wf_of_tupwf hw2 (hsh.p2 0 (by norm_num)).1 (hsh.p2 0 (by norm_num)).2.1 (hsh.p2 0 (by norm_num)).2.2
  exact Ts_mem (cfOf iv) (PTOf iv) _ _ hsh hwf1 hwf2 hw1.1 hw2.1 _ _
    (fun k' hk' => ⟨(hpt.2 0 (by norm_num) k' hk').1, (hpt.2 0 (by norm_num) k' hk').2.1⟩)
    _ _ (fun l hl => hpt.1 l hl) s hs k hk

theorem TnC_deriv {iv : IvData} (hC : HypC iv) (hcw : 0 ≤ iv.cwQ) {κc : ℕ → ℝ} (hA : L53At iv κc)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j)
    (hlzp : stmt_S0_leibniz3pt) (h0 : InI iv 0) (k : ℕ) (hk : k ≤ 2) (r s : Fin (nSt iv)) :
    iteratedDeriv k (fun τ => Xtil iv Kind.S τ r s) 0 = (fact k : ℝ) * TnC iv κc k r s := by
  have h := hlzp iv hC hcw κc hA hcomp Kind.S (es s.val) k hk 0 h0 r.val r.isLt
  have e : (fun t => ∑ j : Fin (nSt iv), Xtil iv Kind.S t ⟨r.val, r.isLt⟩ j * es s.val j.val) =
      (fun τ => Xtil iv Kind.S τ r s) := by
    funext τ
    rw [Finset.sum_eq_single s]
    · simp [es]
    · intro j _ hj
      have hjs : j.val ≠ s.val := fun h => hj (Fin.ext h)
      simp [es, hjs]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [e, kf1_S, kf2_S, leibniz_es (PTOf iv) _ _ _ _ (PT_shape iv (cfOf iv).nS (cfOf iv).nH) _ _ _ _ k hk] at h
  exact h

theorem TnC_symm {iv : IvData} (hC : HypC iv) (hcw : 0 ≤ iv.cwQ) {κc : ℕ → ℝ} (hA : L53At iv κc)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j)
    (hlzp : stmt_S0_leibniz3pt) (h0 : InI iv 0) (k : ℕ) (hk : k ≤ 2) (r s : ℕ) (hr : r < (cfOf iv).nS)
    (hs : s < (cfOf iv).nS) : TnC iv κc k r s = TnC iv κc k s r := by
  have hm := nSt_eq hC.1
  have hr' : r < nSt iv := by rw [hm]; exact hr
  have hs' : s < nSt iv := by rw [hm]; exact hs
  have e1 := TnC_deriv hC hcw hA hcomp hlzp h0 k hk ⟨r, hr'⟩ ⟨s, hs'⟩
  have e2 := TnC_deriv hC hcw hA hcomp hlzp h0 k hk ⟨s, hs'⟩ ⟨r, hr'⟩
  have e3 := iD_symm hC 0 (pos_of_InI hC h0) ⟨r, hr'⟩ ⟨s, hs'⟩ k
  rw [e1, e2] at e3
  have hf : (fact k : ℝ) ≠ 0 := by
    rw [G2Num.S3L.fact_eq_factorial]
    exact_mod_cast (Nat.factorial_pos k).ne'
  exact mul_left_cancel₀ hf e3

/-! ### the third derivative: Collatz from applyK on the box [-u, u] -/

theorem X3_collatz {iv : IvData} (hC : HypC iv) (hcw : 0 ≤ iv.cwQ) {κc : ℕ → ℝ} (hA : L53At iv κc)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j)
    (hbl : stmt_S0_blEncl2) (hlz : stmt_S0_leibniz3) (hak : stmt_L52_applyK) {y : ℝ} (hy : InI iv y)
    (x : EuclideanSpace ℝ (Fin (nSt iv))) :
    |∑ i, ∑ j, (x i * x j) * iteratedDeriv 3 (fun τ => Xtil iv Kind.S τ i j) y| ≤
      6 * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
  have hm := nSt_eq hC.1
  have hypos := pos_of_InI hC hy
  have hP : (0 : ℝ) < 2 ^ P := pow_pos (by norm_num) P
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hu1 : ∀ j < nSt iv, 1 ≤ (l5u (VOf iv))[j]! := fun j hj =>
    l5u_ge (VOf iv) j (by rw [VOf_00_size hC, ← hm]; exact hj)
  have husz : (l5u (VOf iv)).size = nSt iv := by rw [l5u_size, VOf_00_size hC, hm]
  let N : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ := fun i j => iteratedDeriv 3 (fun τ => Xtil iv Kind.S τ i j) y
  let U : Fin (nSt iv) → ℝ := fun j => ((l5u (VOf iv))[j.val]! : ℝ) / 2 ^ P
  have hU : ∀ j, 0 < U j := fun j => by
    have h1 : (1 : ℝ) ≤ ((l5u (VOf iv))[j.val]! : ℝ) := by exact_mod_cast hu1 j.val j.isLt
    exact div_pos (by linarith) hP
  have hNs : ∀ i j, N i j = N j i := fun i j => iD_symm hC y hypos i j 3
  have hrow : ∀ (i : Fin (nSt iv)) (ξ : Fin (nSt iv) → ℝ), (∀ j, |ξ j| ≤ U j) →
      |∑ j, N i j * ξ j| ≤ 6 * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q * U i := by
    intro i ξ hξ
    let ξN : ℕ → ℝ := fun j => if h : j < nSt iv then ξ ⟨j, h⟩ else 0
    have hξN : ∀ j : Fin (nSt iv), ξN j.val = ξ j := fun j => by simp [ξN, j.isLt]
    have e1 : ∑ j, N i j * ξ j = ∑ j : Fin (nSt iv), iteratedDeriv 3 (fun τ => Xtil iv Kind.S τ i j) y * ξN j.val :=
      Finset.sum_congr rfl fun j _ => by rw [hξN]
    rw [e1, ← row_deriv y hypos i ξN 3]
    have hl := hlz iv hC hcw κc hA hcomp Kind.S ξN 3 (by norm_num) y hy i.val i.isLt
    simp only [Fin.eta] at hl
    rw [hl]
    have hbox : (⟨(l5u (VOf iv)).map (fun x => -x), l5u (VOf iv)⟩ : IVec).Mem (nSt iv) ξN := by
      refine ⟨by rw [Array.size_map, husz], husz, fun j hj => ?_⟩
      have hj' : j < (l5u (VOf iv)).size := by rw [husz]; exact hj
      show (((l5u (VOf iv)).map (fun x => -x))[j]! : ℝ) ≤ ξN j * 2 ^ P ∧ ξN j * 2 ^ P ≤ ((l5u (VOf iv))[j]! : ℝ)
      rw [getElem!_amap _ _ hj']
      have hb := hξ ⟨j, hj⟩
      have e2 : ξN j = ξ ⟨j, hj⟩ := by simp [ξN, hj]
      rw [e2]
      have hb2 : |ξ ⟨j, hj⟩| * 2 ^ P ≤ ((l5u (VOf iv))[j]! : ℝ) := by
        have := mul_le_mul_of_nonneg_right hb hP.le
        rwa [div_mul_cancel₀ _ hP.ne'] at this
      have hb3 : |ξ ⟨j, hj⟩ * 2 ^ P| ≤ ((l5u (VOf iv))[j]! : ℝ) := by
        rw [abs_mul, abs_of_pos hP]
        exact hb2
      have hb4 := abs_le.mp hb3
      push_cast
      exact ⟨by linarith [hb4.1], hb4.2⟩
    have henc := hbl iv hC κc hA y hy
    have e3 : (#[3] : Array ℕ).foldl max 0 = 3 := rfl
    rw [← e3] at henc
    have hmem := hak (BLOf iv) _ #[Kind.S] #[3] (nSt iv) (nHub iv) ξN _ _ _ _ hbox henc 0 (by simp) 0 (by simp)
    have e4 : (#[Kind.S] : Array Kind)[0]! = Kind.S := rfl
    have e5 : (#[3] : Array ℕ)[0]! = 3 := rfl
    rw [e4, e5] at hmem
    have habs := IVec.mem_absMax hmem i.isLt
    have hra := Rn_ge (cfOf iv) (BLOf iv) (VOf iv) i.val (by rw [← hm]; exact i.isLt)
      (by have := hu1 i.val i.isLt; omega)
    have e6 : (IVec.absMax (((applyK (BLOf iv) ⟨(l5u (VOf iv)).map (fun x => -x), l5u (VOf iv)⟩ #[Kind.S] #[3]).1[0]!)[0]!)) =
        raOf (BLOf iv) (VOf iv) := rfl
    rw [e6] at habs
    have h7 := le_trans habs hra
    show _ ≤ 6 * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q * (((l5u (VOf iv))[i.val]! : ℝ) / 2 ^ P)
    rw [← mul_le_mul_iff_of_pos_right hP]
    calc _ = _ := rfl
      _ ≤ 6 * ((l5u (VOf iv))[i.val]! : ℝ) * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q := h7
      _ = _ := by field_simp
  have key := collatz_bound N hNs U hU _ hrow x
  have e : ∑ i, ∑ j, (x i * x j) * iteratedDeriv 3 (fun τ => Xtil iv Kind.S τ i j) y =
      ⟪x, Matrix.toEuclideanLin N x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  exact key

/-! ### the combination of the term bounds -/

theorem comb_bound (A Qn : ℕ → ℝ) (D t N S : ℝ) (fro Fh : ℕ → ℝ) (R : ℝ) (hS : 0 < S) (hN : 0 ≤ N)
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
