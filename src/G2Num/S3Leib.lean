/-
G2Num.S3Leib (package S0.3;: proofs of the corrected S0.3 statements of G2Num.S3StmtsS0.
Near every t of the interval, X~(t) ξ = D(t) · A2(t)(A1(t)(D(t) ξ)) (`local_identity`): the hypothesis of the statement (L5.3's
composition identity) turns the two tuple factors into replay sum, and replayM4 = √(W W W)(s') √(W W W)(s) · (that sum
with the weights (l + 1) c_l) gives c⁵ e^{-κt} = c³ e^{-(3κ/5) t} · c² e^{-(2κ/5) t} (`term_identity`; W_l r_l = (l + 1) k_l' for
the inserted weights, `wFun_f1`, `wFun_f2`). The derivatives are then the Leibniz sums of S3LeibCalc over the tuple shapes,
which are the shapes of BLOf (orders ≤ 3) and of PTOf (orders ≤ 2) (`leibniz_fam`).
-/
import G2Num.S3StmtsS0
import G2Num.S3LeibCalc
import G2Num.S3LeibStruct

set_option autoImplicit false

noncomputable section

namespace G2Num.S3L

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

/-- the diagonal entry of state s as a function of t (dRe's function) -/
def dFun (iv : IvData) (s : ℕ) : ℝ → ℝ :=
  dDiag (J0F iv) (cR iv) (kapR iv) ![(stOf iv).t[s]!, (stOf iv).h[s]!, (stOf iv).b[s]!]

/-- the label weight of flag f (plain f = 0, inserted otherwise) as a function of t (aRe's function) -/
def wFun (iv : IvData) (f l : ℕ) : ℝ → ℝ :=
  if f = 0 then wPl (J0F iv) (cR iv) (kapR iv) l else wIn (J0F iv) (cR iv) (kapR iv) l

/-- the CSR entry e of a tuple factor with flag f as a function of t -/
def eFun (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (f e : ℕ) (t : ℝ) : ℝ :=
  ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κc (tupC T off q) * wFun iv f T.lab[q]! t)).sum

theorem contDiffAt_wFun (iv : IvData) (f l m : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) : ContDiffAt ℝ m (wFun iv f l) t := by
  unfold wFun
  split_ifs
  · exact contDiffAt_wPl _ _ _ l m t
  · exact contDiffAt_wIn _ _ _ l m ht

theorem contDiffAt_eFun (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (f e m : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    ContDiffAt ℝ m (eFun iv T off κc f e) t :=
  contDiffAt_list_sum (g := fun q t => (tupG T q : ℝ) * κc (tupC T off q) * wFun iv f T.lab[q]! t)
    fun q _ => contDiffAt_const.mul (contDiffAt_wFun iv f T.lab[q]! m ht)

theorem iteratedDeriv_eFun (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (f e k : ℕ) {t : ℝ}
    (ht : 0 < J0F iv + t) : iteratedDeriv k (eFun iv T off κc f e) t = aRe iv T off κc t f k e :=
  iteratedDeriv_tupSum (tupEnts T e) (fun q => (tupG T q : ℝ) * κc (tupC T off q)) (wFun iv f) (fun q => T.lab[q]!) k
    fun q => contDiffAt_wFun iv f T.lab[q]! k ht

/-- the inserted and plain weights of the A1 side in the replay form (l + 1) c_l -/
theorem wFun_f1 (iv : IvData) (kd : Kind) (a : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    wFun iv kd.f1 a t = cR iv * Real.exp (-(kapR iv / 5 * t)) * (((a : ℝ) + 1) * wA kd (J0F iv + t) a) := by
  have hk : kConc 4 a (J0F iv + t) ≠ 0 := (kConc_pos (by norm_num) a ht).ne'
  have hpl : wPl (J0F iv) (cR iv) (kapR iv) a t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * (((a : ℝ) + 1) * kConc 4 a (J0F iv + t)) := by
    unfold wPl W4
    ring
  have hin : wIn (J0F iv) (cR iv) (kapR iv) a t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * (((a : ℝ) + 1) * deriv (kConc 4 a) (J0F iv + t)) := by
    unfold wIn W4 rate
    have h1 : kConc 4 a (J0F iv + t) * (kConc 4 a (J0F iv + t))⁻¹ = 1 := mul_inv_cancel₀ hk
    rw [div_eq_mul_inv]
    linear_combination (cR iv * ((a : ℝ) + 1) * deriv (kConc 4 a) (J0F iv + t) * Real.exp (-(kapR iv / 5 * t))) * h1
  cases kd
  · exact hpl
  · exact hin
  · exact hpl
  · exact hin

/-- the inserted and plain weights of the A2 side in the replay form (l + 1) c_l -/
theorem wFun_f2 (iv : IvData) (kd : Kind) (b : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    wFun iv kd.f2 b t = cR iv * Real.exp (-(kapR iv / 5 * t)) * (((b : ℝ) + 1) * wB kd (J0F iv + t) b) := by
  have hk : kConc 4 b (J0F iv + t) ≠ 0 := (kConc_pos (by norm_num) b ht).ne'
  have hpl : wPl (J0F iv) (cR iv) (kapR iv) b t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * (((b : ℝ) + 1) * kConc 4 b (J0F iv + t)) := by
    unfold wPl W4
    ring
  have hin : wIn (J0F iv) (cR iv) (kapR iv) b t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * (((b : ℝ) + 1) * deriv (kConc 4 b) (J0F iv + t)) := by
    unfold wIn W4 rate
    have h1 : kConc 4 b (J0F iv + t) * (kConc 4 b (J0F iv + t))⁻¹ = 1 := mul_inv_cancel₀ hk
    rw [div_eq_mul_inv]
    linear_combination (cR iv * ((b : ℝ) + 1) * deriv (kConc 4 b) (J0F iv + t) * Real.exp (-(kapR iv / 5 * t))) * h1
  cases kd
  · exact hpl
  · exact hpl
  · exact hin
  · exact hin

/-- the replay inner sum with weights K (l + 1) c_l is K² times the sum of replayM4 -/
theorem replayInner_eq (SL : G2Num.StripS.StructL) (w1 w2 cA cB : ℕ → ℝ) (K : ℝ)
    (h1 : ∀ a, w1 a = K * (((a : ℝ) + 1) * cA a)) (h2 : ∀ b, w2 b = K * (((b : ℝ) + 1) * cB b)) (i j : ℕ) :
    replayInner SL w1 w2 i j = K ^ 2 *
      ∑ g ∈ Finset.range (2 * SL.L + 1), ∑ a ∈ Finset.range (2 * SL.L + 1), ∑ b ∈ Finset.range (2 * SL.L + 1),
        (sixjSqR SL.ts[i]! SL.hs[i]! SL.bs[i]! b SL.bs[j]! g * (((b : ℝ) + 1) * cB b)) *
          (sixjSqR SL.bs[j]! g SL.ts[i]! a SL.ts[j]! SL.hs[j]! * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a)) := by
  unfold replayInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h1, h2]
  ring

/-- **one entry of X~(t) ξ**: c⁵ e^{-κt} replayM4(s_i, s_j) ξ_j = D_i(t) · replayInner_{ij} · D_j(t) ξ_j -/
theorem term_identity (iv : IvData) (hC : HypC iv) (hc : 0 ≤ cR iv) (kd : Kind) (ξ : ℕ → ℝ) (i j : ℕ) {t : ℝ}
    (ht : 0 < J0F iv + t) :
    (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
      replayM4 sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA kd (J0F iv + t)) (wB kd (J0F iv + t))
        ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
          (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
        ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
          (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j =
      dFun iv i t * (replayInner (G2Num.StripS.buildStruct iv.L P) (fun l => wFun iv kd.f1 l t)
        (fun l => wFun iv kd.f2 l t) i j * (dFun iv j t * ξ j)) := by
  have hm : iv.model = 4 := hC.1
  rw [replayInner_eq (G2Num.StripS.buildStruct iv.L P) _ _ (wA kd (J0F iv + t)) (wB kd (J0F iv + t))
    (cR iv * Real.exp (-(kapR iv / 5 * t))) (fun a => wFun_f1 iv kd a ht) (fun b => wFun_f2 iv kd b ht) i j]
  have hd := dDiag_mul (J0F iv) (cR iv) (kapR iv) t
    ![(stOf iv).t[i]!, (stOf iv).h[i]!, (stOf iv).b[i]!] ![(stOf iv).t[j]!, (stOf iv).h[j]!, (stOf iv).b[j]!] hc
  have he : Real.exp (-(kapR iv * t)) =
      Real.exp (-(3 * kapR iv / 10 * t)) ^ 2 * Real.exp (-(kapR iv / 5 * t)) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold dFun replayM4
  rw [stOf_model4 iv hm] at hd ⊢
  simp only [statesOf_t, statesOf_h, statesOf_b, buildStruct_ts, buildStruct_hs, buildStruct_bs, buildStruct_L,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd ⊢
  exact final_alg _ _ _ _ _ _ _ _ _ _ hd he

/-- **the local identity**: for J0 + t > 0, X~(t) ξ at row i is D_i(t) · A2(t)(A1(t)(D(t) ξ))_i -/
theorem local_identity (iv : IvData) (hC : HypC iv) (hc : 0 ≤ cR iv) (κc : ℕ → ℝ)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j)
    (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) {t : ℝ} (ht : 0 < J0F iv + t) :
    ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val =
      dFun iv i t * csrRow (SOf iv).t2.indptr (SOf iv).t2.indices (fun e => eFun iv (SOf iv).t2 (SOf iv).off2 κc kd.f2 e t)
        (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun iv (SOf iv).t1 (SOf iv).off1 κc kd.f1 e t)
          (fun s => dFun iv s t * ξ s)) i := by
  have h := hcomp (fun l => wFun iv kd.f1 l t) (fun l => wFun iv kd.f2 l t) (fun s => dFun iv s t * ξ s) i hi
  have h' : csrRow (SOf iv).t2.indptr (SOf iv).t2.indices (fun e => eFun iv (SOf iv).t2 (SOf iv).off2 κc kd.f2 e t)
      (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun iv (SOf iv).t1 (SOf iv).off1 κc kd.f1 e t)
        (fun s => dFun iv s t * ξ s)) i =
      ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) (fun l => wFun iv kd.f1 l t)
        (fun l => wFun iv kd.f2 l t) i j * (dFun iv j t * ξ j) := h
  rw [h', Finset.mul_sum]
  have hL : ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val =
      ∑ j ∈ Finset.range (nSt iv), (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
        replayM4 sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA kd (J0F iv + t)) (wB kd (J0F iv + t))
          ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
          ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j :=
    Fin.sum_univ_eq_sum_range (fun j => (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
        replayM4 sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA kd (J0F iv + t)) (wB kd (J0F iv + t))
          ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
          ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j) (nSt iv)
  rw [hL]
  exact Finset.sum_congr rfl fun j _ => term_identity iv hC hc kd ξ i j ht

/-- **S0.3 for a family F** whose factors have the tuple shapes up to order m and no swap: the t-derivatives of X~(t) ξ of
order n ≤ m are the Leibniz sums over F -/
theorem leibniz_fam (iv : IvData) (hC : HypC iv) (hc : 0 ≤ iv.cwQ) (κc : ℕ → ℝ)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner (G2Num.StripS.buildStruct iv.L P) wA wB i j * y j)
    (F : OpFam) (m : ℕ) (hF : F.swap = false)
    (hsh : ∀ f k : ℕ, f < 2 → k ≤ m →
      (F.A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ (F.A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
        (F.A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ (F.A2M[f]!)[k]!.indices = (SOf iv).t2.indices)
    (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ) (hn : n ≤ m) (t : ℝ) (ht : InI iv t) (i : ℕ) (hi : i < nSt iv) :
    iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val) t =
      leibnizR F (kf1 F kd) (kf2 F kd) n (dRe iv t) (dRe iv t)
        (aRe iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i := by
  have hJ : 0 < J0F iv + t := J0_pos iv hC ht
  have hc' : 0 ≤ cR iv := cR_nonneg iv hc
  have hopen : IsOpen {t' : ℝ | 0 < J0F iv + t'} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hev : (fun t => ∑ j : Fin (nSt iv), Xtil iv kd t ⟨i, hi⟩ j * ξ j.val) =ᶠ[nhds t]
      (fun t' => dFun iv i t' * csrRow (SOf iv).t2.indptr (SOf iv).t2.indices
        (fun e => eFun iv (SOf iv).t2 (SOf iv).off2 κc kd.f2 e t')
        (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun iv (SOf iv).t1 (SOf iv).off1 κc kd.f1 e t')
          (fun s => dFun iv s t' * ξ s)) i) := by
    filter_upwards [hopen.mem_nhds hJ] with t' ht'
    exact local_identity iv hC hc' κc hcomp kd ξ i hi ht'
  rw [(hev.iteratedDeriv n).eq_of_nhds]
  rw [iteratedDeriv_dcsr2 (SOf iv).t2.indptr (SOf iv).t2.indices (SOf iv).t1.indptr (SOf iv).t1.indices (dFun iv)
    (fun e => eFun iv (SOf iv).t2 (SOf iv).off2 κc kd.f2 e) (fun e => eFun iv (SOf iv).t1 (SOf iv).off1 κc kd.f1 e) ξ i n
    (fun s => contDiffAt_dDiag _ _ _ _ n hc' hJ) (fun e => contDiffAt_eFun iv _ _ κc _ e n hJ)
    (fun e => contDiffAt_eFun iv _ _ κc _ e n hJ)]
  have hk1 : kf1 F kd = kd.f1 := by simp [kf1, hF]
  have hk2 : kf2 F kd = kd.f2 := by simp [kf2, hF]
  have hf1 : kd.f1 < 2 := by cases kd <;> simp [Kind.f1]
  have hf2 : kd.f2 < 2 := by cases kd <;> simp [Kind.f2]
  unfold leibnizR
  rw [hk1, hk2]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc3 => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  have hc3' := Finset.mem_range.1 hc3
  obtain ⟨-, -, h2p, h2i⟩ := hsh kd.f2 b hf2 (by omega)
  obtain ⟨h1p, h1i, -, -⟩ := hsh kd.f1 c hf1 (by omega)
  rw [multinom_eq n a b c (by omega) (by omega) (by omega), h2p, h2i, h1p, h1i]
  have e2 : (fun e => iteratedDeriv b (eFun iv (SOf iv).t2 (SOf iv).off2 κc kd.f2 e) t) =
      aRe iv (SOf iv).t2 (SOf iv).off2 κc t kd.f2 b := funext fun e => iteratedDeriv_eFun iv _ _ κc _ e b hJ
  have e1 : (fun e => iteratedDeriv c (eFun iv (SOf iv).t1 (SOf iv).off1 κc kd.f1 e) t) =
      aRe iv (SOf iv).t1 (SOf iv).off1 κc t kd.f1 c := funext fun e => iteratedDeriv_eFun iv _ _ κc _ e c hJ
  rw [e2, e1]
  rfl

/-- **S0.3 (corrected)** -/
theorem leibniz3 : stmt_S0_leibniz3 := by
  intro iv hC hc κc _ hcomp kd ξ n hn t ht i hi
  have hF : (BLOf iv).swap = false := by rw [blof_swap, swpOf_model4 iv hC.1]
  exact leibniz_fam iv hC hc κc hcomp (BLOf iv) 3 hF (fun f k hf hk => blof_shapes iv f k hf hk) kd ξ n hn t ht i hi

/-- **S0.3 (corrected), point family** -/
theorem leibniz3_pt : stmt_S0_leibniz3pt := by
  intro iv hC hc κc _ hcomp kd ξ n hn t ht i hi
  have hF : (PTOf iv).swap = false := by rw [ptof_swap, swpOf_model4 iv hC.1]
  exact leibniz_fam iv hC hc κc hcomp (PTOf iv) 2 hF (fun f k hf hk => ptof_shapes iv f k hf hk) kd ξ n hn t ht i hi

end G2Num.S3L
