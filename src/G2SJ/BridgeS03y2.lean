/- generated from G2SJ.BridgeS0H 275341e8 -/
/- generated (mode x2h) from BridgeS0.lean b6256d24 -/
/-
G2SJ.BridgeS0 (kernel-only, the small-J core c, N = 3): stage S0a (stmt_S0_vtmv) and S0b (stmt_S0_applyK) of
G2SJ.Spec4d from the transported small-J S0 chain (G2Num.SJ4.*: S0.1 ptEncl2_of_enum, S0.2 blEncl3_of_enum, S0.3 leibniz3 and
leibniz3_pt for every sign of cwQ, vtmv2_of_parts, applyK_holds) and the own parts of G2SJ.S0bA, with enumeration
stmt_stRep_isEnum and the small-J L5.3 stmt_L53V as named hypotheses. Bridges: M.nSt = nSt (stLoop), M.Xtil3 = Xtil entrywise
(the states via stLoop; c₊, kapR, wA, wB have the same bodies), M.HypC3 from HypSJ (the mirror's setupOk is the same check with
&& associated differently), VT.Encl = VTEncl, the rows of X~ in Finset.range form, IVec.Mem reads only the entries i < n.
-/
import G2SJ.S0bA3y2
import G2Num.SJ3N.L5S0r3
import G2Num.SJ3N.S3Leib3b
import G2S4a.L53Va

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.BS0

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

theorem nSt_eqM (iv : IvData) : nSt iv = M.nSt iv := S0b.nSt_eq iv

theorem hypC_of3 (iv : IvData) (hH : HypSJ iv) : M.HypC3 iv := by
  obtain ⟨hD, hR, hS, _⟩ := hH
  unfold setupOk setupOkR at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hS
  obtain ⟨⟨⟨hm, hII⟩, ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hj⟩, hh⟩, hF⟩⟩, ⟨⟨⟨hX, hY⟩, hZ⟩, hW⟩⟩ := hS
  refine ⟨hm, hD, hR, ?_⟩
  unfold G2Num.CertS3c.setupOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hm, hII⟩, ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hj⟩, hh⟩, hF⟩, ⟨⟨hX, hY⟩, hZ⟩, hW⟩

theorem fin_sum_eq_range {n : ℕ} (g : Fin n → ℝ) :
    ∑ j, g j = ∑ m ∈ Finset.range n, (if hm : m < n then g ⟨m, hm⟩ else 0) := by
  rw [Finset.sum_range (fun m => if hm : m < n then g ⟨m, hm⟩ else 0)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dif_pos j.isLt]

theorem Xtil_eqM (iv : IvData) (kd : Kind) (t : ℝ) (i j : ℕ) (hi : i < nSt iv) (hj : j < nSt iv) :
    Xtil iv kd t ⟨i, hi⟩ ⟨j, hj⟩ = M.Xtil3 iv kd t ⟨i, nSt_eqM iv ▸ hi⟩ ⟨j, nSt_eqM iv ▸ hj⟩ := by
  simp only [Xtil, M.Xtil3, Matrix.smul_apply, smul_eq_mul, MOp3]
  rw [S0b.stE_eq iv ⟨i, hi⟩, S0b.stE_eq iv ⟨j, hj⟩]
  rfl

theorem row_eqM (iv : IvData) (kd : Kind) (t : ℝ) (y : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) :
    ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * y j.val =
      ∑ j : Fin (M.nSt iv), M.Xtil3 iv kd t ⟨i, nSt_eqM iv ▸ hi⟩ j * y j.val := by
  rw [fin_sum_eq_range (fun j : Fin (nSt iv) => Xtil iv kd t ⟨i, hi⟩ j * y j.val),
    fin_sum_eq_range (fun j : Fin (M.nSt iv) => M.Xtil3 iv kd t ⟨i, nSt_eqM iv ▸ hi⟩ j * y j.val),
    show Finset.range (nSt iv) = Finset.range (M.nSt iv) from congrArg Finset.range (nSt_eqM iv)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' : m < M.nSt iv := Finset.mem_range.mp hm
  have hm2 : m < nSt iv := (nSt_eqM iv).symm ▸ hm'
  rw [dif_pos hm2, dif_pos hm']
  exact congrArg (· * y m) (Xtil_eqM iv kd t i m hi hm2)

theorem mem_congr {v : IVec} {n : ℕ} {x x' : ℕ → ℝ} (h : ∀ i < n, x i = x' i) (hv : v.Mem n x) : v.Mem n x' := by
  obtain ⟨h1, h2, h3⟩ := hv
  exact ⟨h1, h2, fun i hi => by rw [← h i hi]; exact h3 i hi⟩

/-! ### S0a -/

/-- **S0a**: vtmv encloses the families of its kinds on every enclosed vector polynomial -/
theorem S0a_holds (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S0_vtmv := by
  intro iv hH kinds v φ hv q hq
  have hC := hypC_of3 iv hH
  have hn := nSt_eqM iv
  have hv' : VT.Encl (G2Num.L5S3.hQs3 iv) v (M.nSt iv) φ := by rw [← hn]; exact hv
  have h := M.vtmv2_3_of_enum hE hL53 G2S4a.L53V.stmt_states3V_eq_holds iv hC hH.2.2.2 kinds v φ hv' q hq
  have hfun : (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0) =
      (fun t i => if h : i < M.nSt iv then ∑ j : Fin (M.nSt iv), M.Xtil3 iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0) := by
    funext t i
    by_cases hi : i < nSt iv
    · rw [dif_pos hi, dif_pos (hn ▸ hi), row_eqM iv kinds[q]! t (φ t) i hi]
    · rw [dif_neg hi, dif_neg (fun h' => hi (hn.symm ▸ h'))]
  show VT.Encl (G2Num.L5S3.hQs3 iv)
    ((vtmv (G2Num.CertS3c.ctxOf iv) (G2Num.CertS3c.PTOf iv) (G2Num.CertS3c.BLOf iv) kinds v).1[q]!) (nSt iv)
    (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv kinds[q]! t ⟨i, h⟩ j * φ t j.val else 0)
  rw [hfun, hn]
  exact h

/-! ### S0b: applyK at the point and interval orders -/

/-- the order-n derivative of row i of X~ (kind S) applied to y, termwise (C³ entries) -/
theorem row_deriv (iv : IvData) (hH : HypSJ iv) (y : ℕ → ℝ) (n : ℕ) (hn : n ≤ 3) {t : ℝ} (ht : InI iv t) (i : ℕ)
    (hi : i < nSt iv) :
    iteratedDeriv n (fun s => ∑ j : Fin (nSt iv), Xtil iv .S s ⟨i, hi⟩ j * y j.val) t =
      ∑ j : Fin (nSt iv), XD iv n t ⟨i, hi⟩ j * y j.val := by
  have hy : 0 < J0S3 iv + t := S0b.InI_pos3 iv hH ht
  have hc : ∀ j : Fin (nSt iv), ContDiffAt ℝ n (fun s => Xtil iv .S s ⟨i, hi⟩ j) t := fun j =>
    (S0b.entry_contDiffAt iv .S ⟨i, hi⟩ j hy).of_le (by exact_mod_cast hn)
  have hf : (fun s => ∑ j : Fin (nSt iv), Xtil iv .S s ⟨i, hi⟩ j * y j.val) =
      (fun s => ∑ j : Fin (nSt iv), y j.val * Xtil iv .S s ⟨i, hi⟩ j) := by
    funext s
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [hf, S0b.iteratedDeriv_fsum Finset.univ (fun j s => y j.val * Xtil iv .S s ⟨i, hi⟩ j) n
    (fun j _ => contDiffAt_const.mul (hc j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [iteratedDeriv_const_mul_field, mul_comm]
  rfl

/-- iteratedDeriv of row i: the transported rows equal mine -/
theorem rowfun_eqM (iv : IvData) (kd : Kind) (y : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) :
    (fun s => ∑ j : Fin (M.nSt iv), M.Xtil3 iv kd s ⟨i, nSt_eqM iv ▸ hi⟩ j * y j.val) =
      (fun s => ∑ j : Fin (nSt iv), Xtil iv kd s ⟨i, hi⟩ j * y j.val) := by
  funext s
  exact (row_eqM iv kd s y i hi).symm

theorem InI_M (iv : IvData) {t : ℝ} (ht : InI iv t) : M.InI iv t := ht

/-- **S0b, second part**: applyK of the point family encloses the derivatives of orders ≤ 2 at t = 0 -/
theorem S0b_PT (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) (iv : IvData) (hH : HypSJ iv) (x : IVec) (y : ℕ → ℝ)
    (hx : x.Mem (nSt iv) y) (n : ℕ) (hn : n ≤ 2) :
    ((applyK (s0Of iv).PT x #[Kind.S] #[n]).1[0]!)[0]!.Mem (nSt iv)
      (fun i => if h : i < nSt iv then ∑ j : Fin (nSt iv), XD iv n 0 ⟨i, h⟩ j * y j.val else 0) := by
  have hC := hypC_of3 iv hH
  have hnS := nSt_eqM iv
  obtain ⟨κc, hL, hcomp⟩ := M.l53_at3 iv hC hH.2.2.2 hL53 G2S4a.L53V.stmt_states3V_eq_holds
  have hPT := M.ptEncl2_3_of_enum hE G2S4a.L53V.stmt_states3V_eq_holds iv hC κc hL
  have hx' : x.Mem (M.nSt iv) y := hnS ▸ hx
  have hmax : (#[n] : Array ℕ).foldl max 0 ≤ 2 := by simpa using hn
  have hA := G2Num.CertSJ3N.L5.applyK_holds (G2Num.CertS3c.PTOf iv) x #[Kind.S] #[n] (M.nSt iv) (M.nHub3 iv) y (M.dRe3 iv 0) (M.dRe3 iv 0)
    (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0)
    (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0) hx' (M.opEncl_mono hPT hmax) 0 (by simp) 0
    (by simp)
  rw [← hnS] at hA
  have h0 : InI iv 0 := by
    show |(0 : ℝ)| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ)
    rw [abs_zero, zero_mul]
    exact_mod_cast M.hF_nonneg iv
  refine mem_congr (fun i hi => ?_) hA
  rw [dif_pos hi]
  have hL3 := (G2Num.CertSJ3N.S3L.leibniz3pt_3_of_states G2S4a.L53V.stmt_states3V_eq_holds) iv hC κc hL hcomp Kind.S y n hn 0 (InI_M iv h0) i (hnS ▸ hi)
  rw [rowfun_eqM iv Kind.S y i hi, row_deriv iv hH y n (by omega) h0 i hi] at hL3
  exact hL3.symm

/-- **S0b, third part**: applyK of the interval family encloses the derivative of order 3 at every t of the interval -/
theorem S0b_BL (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) (iv : IvData) (hH : HypSJ iv) (x : IVec) (y : ℕ → ℝ)
    (hx : x.Mem (nSt iv) y) (τ : ℝ) (hτ : InI iv τ) :
    ((applyK (s0Of iv).BL x #[Kind.S] #[3]).1[0]!)[0]!.Mem (nSt iv)
      (fun i => if h : i < nSt iv then ∑ j : Fin (nSt iv), XD iv 3 τ ⟨i, h⟩ j * y j.val else 0) := by
  have hC := hypC_of3 iv hH
  have hnS := nSt_eqM iv
  obtain ⟨κc, hL, hcomp⟩ := M.l53_at3 iv hC hH.2.2.2 hL53 G2S4a.L53V.stmt_states3V_eq_holds
  have hBL := M.blEncl3_3_of_enum hE G2S4a.L53V.stmt_states3V_eq_holds iv hC hH.2.2.2 κc hL τ (InI_M iv hτ)
  have hx' : x.Mem (M.nSt iv) y := hnS ▸ hx
  have hmax : (#[3] : Array ℕ).foldl max 0 ≤ 3 := by simp
  have hA := G2Num.CertSJ3N.L5.applyK_holds (G2Num.CertS3c.BLOf iv) x #[Kind.S] #[3] (M.nSt iv) (M.nHub3 iv) y (M.dRe3 iv τ) (M.dRe3 iv τ)
    (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc τ)
    (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc τ) hx' (M.opEncl_mono hBL hmax) 0 (by simp) 0
    (by simp)
  rw [← hnS] at hA
  refine mem_congr (fun i hi => ?_) hA
  rw [dif_pos hi]
  have hL3 := (G2Num.CertSJ3N.S3L.leibniz3_3_of_states G2S4a.L53V.stmt_states3V_eq_holds) iv hC κc hL hcomp Kind.S y 3 le_rfl τ (InI_M iv hτ) i (hnS ▸ hi)
  rw [rowfun_eqM iv Kind.S y i hi, row_deriv iv hH y 3 le_rfl hτ i hi] at hL3
  exact hL3.symm

/-- **S0b**: symmetry, applyK at the point and interval orders, and the third-order Taylor form -/
theorem S0b_holds (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S0_applyK := by
  intro iv hH
  exact ⟨fun t i j => S0b.Xtil_symm hE iv hH .S t i j, fun x y hx n hn => S0b_PT hE hL53 iv hH x y hx n hn,
    fun x y hx τ hτ => S0b_BL hE hL53 iv hH x y hx τ hτ, S0b.taylor_form iv hH⟩

end G2Num.CertSJ3Y.BS0
