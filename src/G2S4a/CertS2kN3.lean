/- N = 3 port of G2S4a.CertS2k generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS2k (post-freeze; cert stage S2, part k;. S2 re-based on stmt_S0_blEncl3_3 (G2Num.CertStmtsS0c
38510562: blEncl2 with iv.L ≤ 59; blEncl2 is false for L ≥ 60) and the bridge to stmt_S2_lam5_2_3 (CertStmts5e l.42).
X3_collatz_eN3 is CertS2i's X3_collatzN3 with the enclosure of BLOf at the interval as a hypothesis; lam5_coreN3 is CertS2j's argument
at one interval with the Collatz bound of X~''' as a hypothesis. CertS2a-CertS2j are unchanged.
-/
import G2S4a.CertS2jN3
import G2Num.CertStmtsS0c
import G2Num.CertStmts5e

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-! ### the third derivative from the enclosure at the interval -/

theorem X3_collatz_eN3 {iv : IvData} (hC : HypC3 iv) (hcw : 0 ≤ iv.cwQ) {κc : ℕ → ℝ} (hA : L53At3 iv κc)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j)
    (hencY : ∀ y, InI iv y → OpEncl (BLOf iv) 3 (nSt iv) (nHub3 iv) (dRe3 iv y) (dRe3 iv y)
      (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc y) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc y))
    (hlz : stmt_S0_leibniz3_3) (hak : stmt_L52_applyK) {y : ℝ} (hy : InI iv y)
    (x : EuclideanSpace ℝ (Fin (nSt iv))) :
    |∑ i, ∑ j, (x i * x j) * iteratedDeriv 3 (fun τ => Xtil3 iv Kind.S τ i j) y| ≤
      6 * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
  have hm := nSt_eqN3 hC.1
  have hypos := pos_of_InIN3 hC hy
  have hP : (0 : ℝ) < 2 ^ P := pow_pos (by norm_num) P
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hu1 : ∀ j < nSt iv, 1 ≤ (l5u (VOf iv))[j]! := fun j hj =>
    l5u_ge (VOf iv) j (by rw [VOf_00_sizeN3 hC, ← hm]; exact hj)
  have husz : (l5u (VOf iv)).size = nSt iv := by rw [l5u_size, VOf_00_sizeN3 hC, hm]
  let N : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ := fun i j => iteratedDeriv 3 (fun τ => Xtil3 iv Kind.S τ i j) y
  let U : Fin (nSt iv) → ℝ := fun j => ((l5u (VOf iv))[j.val]! : ℝ) / 2 ^ P
  have hU : ∀ j, 0 < U j := fun j => by
    have h1 : (1 : ℝ) ≤ ((l5u (VOf iv))[j.val]! : ℝ) := by exact_mod_cast hu1 j.val j.isLt
    exact div_pos (by linarith) hP
  have hNs : ∀ i j, N i j = N j i := fun i j => iD_symmN3 hC y hypos i j 3
  have hrow : ∀ (i : Fin (nSt iv)) (ξ : Fin (nSt iv) → ℝ), (∀ j, |ξ j| ≤ U j) →
      |∑ j, N i j * ξ j| ≤ 6 * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q * U i := by
    intro i ξ hξ
    let ξN : ℕ → ℝ := fun j => if h : j < nSt iv then ξ ⟨j, h⟩ else 0
    have hξN : ∀ j : Fin (nSt iv), ξN j.val = ξ j := fun j => by simp [ξN, j.isLt]
    have e1 : ∑ j, N i j * ξ j = ∑ j : Fin (nSt iv), iteratedDeriv 3 (fun τ => Xtil3 iv Kind.S τ i j) y * ξN j.val :=
      Finset.sum_congr rfl fun j _ => by rw [hξN]
    rw [e1, ← row_derivN3 y hypos i ξN 3]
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
    have henc := hencY y hy
    have e3 : (#[3] : Array ℕ).foldl max 0 = 3 := rfl
    rw [← e3] at henc
    have hmem := hak (BLOf iv) _ #[Kind.S] #[3] (nSt iv) (nHub3 iv) ξN _ _ _ _ hbox henc 0 (by simp) 0 (by simp)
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
  have key := collatz_boundN3 N hNs U hU _ hrow x
  have e : ∑ i, ∑ j, (x i * x j) * iteratedDeriv 3 (fun τ => Xtil3 iv Kind.S τ i j) y =
      ⟪x, Matrix.toEuclideanLin N x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  exact key


/-! ### the argument at one interval -/

/-- the S2 argument at one interval, from the S0 facts and the Collatz bound of X~''' -/
theorem lam5_coreN3 (hL53 : G2Num.L5.stmt_L53_struct3) (hpt : stmt_S0_ptEncl2_3) (hlzp : stmt_S0_leibniz3pt_3) {iv : IvData} (hC : HypC3 iv) (hcw : 0 ≤ iv.cwQ)
    (hL : iv.L ≤ 59)
    (hX3 : ∀ {y : ℝ}, InI iv y → ∀ x : EuclideanSpace ℝ (Fin (nSt iv)),
      |∑ i, ∑ j, (x i * x j) * iteratedDeriv 3 (fun τ => Xtil3 iv Kind.S τ i j) y| ≤
        6 * (l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℝ) / 2 ^ Q * ‖x‖ ^ 2)
    (t : ℝ) (ht : InI iv t) : eigR (Xtil3 iv .S t) 4 ≤ (lam5Of iv : ℝ) / 2 ^ Q := by
  have hm := nSt_eqN3 hC.1
  obtain ⟨κc, hA, hcomp⟩ := L53At_ofN3 hL53 hC.1 (by omega)
  have h0 : InI iv 0 := InI_monoN3 ht (by simp)
  have hpt' := hpt iv hC κc hA
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hV := VOf_sizeN3 iv
  have hV3 := VOf_k_sizeN3 iv
  -- the bound of lam5Frob
  have hBle : ∑ n ∈ Finset.range 3, |t| ^ n * ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
        (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) +
      ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * (((l5Fh (VOf iv) (CfOf iv))[i + 3]! : ℤ) : ℝ) +
      |t| ^ 3 * ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ) ≤ (lam5Of iv : ℝ) := by
    have hb := bound_ge (cfOf iv) (ctxOf iv) (PTOf iv) (BLOf iv) (VOf iv) (CfOf iv) t ht hV hV3
    unfold lam5Of
    rw [lam5Frob_fst]
    exact hb
  have hB0 : (0 : ℝ) ≤ ∑ n ∈ Finset.range 3, |t| ^ n * ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
        (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) +
      ∑ i ∈ Finset.range 4, |t| ^ (i + 3) * (((l5Fh (VOf iv) (CfOf iv))[i + 3]! : ℤ) : ℝ) +
      |t| ^ 3 * ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ) := by
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun n hn => ?_) (Finset.sum_nonneg fun i hi => ?_))
      (mul_nonneg (pow_nonneg (abs_nonneg t) 3) (Rn_nonneg _ _ _))
    · exact mul_nonneg (pow_nonneg (abs_nonneg t) n)
        (fro_nonneg (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv) n (Finset.mem_range.mp hn))
    · exact mul_nonneg (pow_nonneg (abs_nonneg t) _)
        (Fh_nonneg (VOf iv) (CfOf iv) (i + 3) (by have := Finset.mem_range.mp hi; omega) hV hV3)
  -- the quadratic-form bound against the rank-4 model
  have hquad : ∀ x : EuclideanSpace ℝ (Fin (nSt iv)),
      |⟪x, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) x⟫_ℝ -
        ∑ a : Fin 4, cAfN3 (CfOf iv) t a * ⟪vAfN3 (VOf iv) (nSt iv) t a, x⟫_ℝ ^ 2| ≤ (lam5Of iv : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
    intro x
    have hN0 : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hfX : ⟪x, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) x⟫_ℝ = ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S t i j := by
      rw [inner_toEuclideanLin_eq_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsm : ∀ τ, |τ| ≤ |t| → ∀ n : ℕ,
        ContDiffAt ℝ n (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) τ := fun τ hτ n =>
      ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        contDiffAt_const.mul (contDiffAt_XsN3 iv τ (pos_of_InIN3 hC (InI_monoN3 ht hτ)) i j n)
    obtain ⟨y, hy, hT⟩ := taylor3N3 (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) t hsm
    beta_reduce at hT
    have hyI : InI iv y := InI_monoN3 ht hy
    have hd : ∀ k ≤ 2, iteratedDeriv k (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) 0 =
        (fact k : ℝ) * AqTN3 iv κc x k := by
      intro k hk
      unfold AqTN3
      rw [quad_derivN3 x 0 (pos_of_InIN3 hC h0) k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TnC_derivN3 hC hcw hA hcomp hlzp h0 k hk i j]
      ring
    have hf0 : ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S 0 i j = AqTN3 iv κc x 0 := by
      have h := hd 0 (by norm_num)
      rw [iteratedDeriv_zero, fact_valsN3.1, one_mul] at h
      exact h
    have key : ⟪x, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) x⟫_ℝ -
        ∑ a : Fin 4, cAfN3 (CfOf iv) t a * ⟪vAfN3 (VOf iv) (nSt iv) t a, x⟫_ℝ ^ 2 =
        ∑ k ∈ Finset.range 3, t ^ k * (AqTN3 iv κc x k - QmTN3 iv x k) -
          ∑ i ∈ Finset.range 4, t ^ (i + 3) * QmTN3 iv x (i + 3) +
          iteratedDeriv 3 (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) y * t ^ 3 / 6 := by
      rw [hfX, hT, model_vecN3, hd 1 (by norm_num), hd 2 (by norm_num), hf0, fact_valsN3.2.1, fact_valsN3.2.2]
      unfold QmTN3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
      ring
    rw [key]
    have hAk : ∀ k < 3, |AqTN3 iv κc x k - QmTN3 iv x k| ≤
        ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
          (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[k]! : ℤ) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
      intro k hk
      have e1 : AqTN3 iv κc x k - QmTN3 iv x k = ⟪x, Matrix.toEuclideanLin (DkMN3 iv κc k) x⟫_ℝ := by
        rw [inner_toEuclideanLin_eq_sum]
        unfold AqTN3 QmTN3 DkMN3
        rw [← quad_FnE (VOf iv) (CfOf iv) (nSt iv) (xNatN3 x) k, ← fin_quadN3 x (FnE (VOf iv) (CfOf iv) k),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e1]
      refine le_trans (abs_inner_toEuclideanLin_le_frob (DkMN3 iv κc k) x) (mul_le_mul_of_nonneg_right ?_ hN0)
      have hfb := fro_bound (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv) (TnCN3 iv κc k) k (by omega)
        (fun s hs => TnC_memN3 hC hA hpt' k (by omega) s hs)
        (fun r hr s hs => TnC_symmN3 hC hcw hA hcomp hlzp h0 k (by omega) r s hr hs)
      have e2 : ∑ i, ∑ j, DkMN3 iv κc k i j ^ 2 = ∑ r ∈ Finset.range (cfOf iv).nS, ∑ s ∈ Finset.range (cfOf iv).nS,
          (TnCN3 iv κc k r s - FnE (VOf iv) (CfOf iv) k r s) ^ 2 := by
        rw [← hm]
        unfold DkMN3
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑ j : Fin (nSt iv), (TnCN3 iv κc k r j - FnE (VOf iv) (CfOf iv) k r j) ^ 2)]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact Fin.sum_univ_eq_sum_range (fun s => (TnCN3 iv κc k r s - FnE (VOf iv) (CfOf iv) k r s) ^ 2) _
      rw [e2, le_div_iff₀ hQ]
      exact hfb
    have hQk : ∀ i < 4, |QmTN3 iv x (i + 3)| ≤ (((l5Fh (VOf iv) (CfOf iv))[i + 3]! : ℤ) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
      intro i hi
      unfold QmTN3
      rw [← norm_sq_xNatN3 x]
      exact Fh_bound (VOf iv) (CfOf iv) (nSt iv) (xNatN3 x) (i + 3) (by omega) hV hV3
    have hDk : |iteratedDeriv 3 (fun τ => ∑ i, ∑ j, (x i * x j) * Xtil3 iv Kind.S τ i j) y| ≤
        6 * ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ) / 2 ^ Q * ‖x‖ ^ 2 := by
      rw [quad_derivN3 x y (pos_of_InIN3 hC hyI) 3]
      exact hX3 hyI x
    refine le_trans (comb_boundN3 (AqTN3 iv κc x) (QmTN3 iv x) _ t (‖x‖ ^ 2) (2 ^ Q)
      (fun k => ((((l5acc (cfOf iv) (PTOf iv) (VOf iv) (CfOf iv)).map
        (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[k]! : ℤ) : ℝ))
      (fun k => (((l5Fh (VOf iv) (CfOf iv))[k]! : ℤ) : ℝ)) ((l5Rn (cfOf iv) (BLOf iv) (VOf iv) : ℤ) : ℝ)
      hQ hN0 hAk hQk hDk) ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBle hQ.le) hN0
  -- λ5 by GenLA
  unfold eigR
  split_ifs with h
  · exact eigenvalues_le_of_lowrank_quad finrank_euclideanSpace_fin h.1 (vAfN3 (VOf iv) (nSt iv) t) (cAfN3 (CfOf iv) t) _
      hquad ⟨4, h.2⟩ (le_refl 4)
  · exact div_nonneg (le_trans hB0 hBle) hQ.le

/-! ### S2 from blEncl3, and the bridge -/

/-- ★ S2 from blEncl3 -/
theorem stmt_S2_lam5c_holds3N3 (hL53 : G2Num.L5.stmt_L53_struct3) (hpt : stmt_S0_ptEncl2_3) (hbl : stmt_S0_blEncl3_3) (hlz : stmt_S0_leibniz3_3)
    (hlzp : stmt_S0_leibniz3pt_3) (hak : stmt_L52_applyK) : stmt_S2_lam5cN3 := by
  intro iv hC hcw hL _hfr t ht
  obtain ⟨κc, hA, hcomp⟩ := L53At_ofN3 hL53 hC.1 (by omega)
  exact lam5_coreN3 hL53 hpt hlzp hC hcw hL
    (fun hy x => X3_collatz_eN3 hC hcw hA hcomp (fun y' hy' => hbl iv hC hL κc hA y' hy') hlz hak hy x) t ht

/-- the bridge to target -/
theorem stmt_S2_lam5_2_ofN3 (h : stmt_S2_lam5cN3) : stmt_S2_lam5_2_3 :=
  fun iv hC2 hfr t ht => h iv hC2.1 hC2.2.2 hC2.2.1 hfr t ht

/-- ★ stmt_S2_lam5_2 (CertStmts5e l.42) -/
theorem stmt_S2_lam5_2_holdsN3 (hL53 : G2Num.L5.stmt_L53_struct3) (hpt : stmt_S0_ptEncl2_3) (hbl : stmt_S0_blEncl3_3) (hlz : stmt_S0_leibniz3_3)
    (hlzp : stmt_S0_leibniz3pt_3) (hak : stmt_L52_applyK) : stmt_S2_lam5_2_3 :=
  stmt_S2_lam5_2_ofN3 (stmt_S2_lam5c_holds3N3 hL53 hpt hbl hlz hlzp hak)

end G2S4a.Cert
