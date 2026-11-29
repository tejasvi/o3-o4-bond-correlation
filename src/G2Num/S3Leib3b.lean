/-
G2Num.S3Leib3b (kernel-only; S0_3.e part 2, rows in written before G2Num.S3Leib3): the term and
local identities at N = 3 and the corrected S0.3 at N = 3, leibniz3_3_of_states and leibniz3pt_3_of_states (from
stmt_states3_eq), the model-3 delta of term_identity, local_identity, leibniz_fam, leibniz3, leibniz3_pt.
-/
import G2Num.S3Leib3

set_option autoImplicit false

noncomputable section

namespace G2Num.S3L

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

/-- **one entry of Xtil3(t) ξ**: c⁵ e^{-κt} replayM3(s_i, s_j) ξ_j = D_i(t) · replayInner3_{ij} · D_j(t) ξ_j -/
theorem term_identity3 (iv : IvData) (hC : HypC3 iv) (hc : 0 ≤ cR iv) (hst : stmt_states3_eq) (kd : Kind) (ξ : ℕ → ℝ)
    (i j : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
      replayM3 sixjR three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 kd (J0F iv + t)) (wQ3 kd (J0F iv + t))
        ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
          (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
        ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
          (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j =
      dFun3 iv i t * (replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) (fun l => wFun3 iv kd.f1 l t)
        (fun l => wFun3 iv kd.f2 l t) i j * (dFun3 iv j t * ξ j)) := by
  have hm : iv.model = 3 := hC.1
  rw [replayInner3_eq (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) _ _ (wP3 kd (J0F iv + t)) (wQ3 kd (J0F iv + t))
    (cR iv * Real.exp (-(kapR iv / 5 * t))) (fun a => wFun3_f1 iv kd a ht) (fun b => wFun3_f2 iv kd b ht) i j]
  have hd := dDiag3_mul (J0F iv) (cR iv) (kapR iv) t
    ![(stOf iv).t[i]!, (stOf iv).h[i]!, (stOf iv).b[i]!] ![(stOf iv).t[j]!, (stOf iv).h[j]!, (stOf iv).b[j]!] hc
  have he : Real.exp (-(kapR iv * t)) =
      Real.exp (-(3 * kapR iv / 10 * t)) ^ 2 * Real.exp (-(kapR iv / 5 * t)) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨_, hts, hhs, hbs⟩ := hst iv.L P
  have hL3 : (G2Num.StripS3.buildStruct3 iv.L P).L = iv.L := rfl
  unfold dFun3 replayM3
  rw [stOf_model3 iv hm] at hd ⊢
  simp only [statesOf3_t, statesOf3_h, statesOf3_b, hts, hhs, hbs, hL3, g3R, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd ⊢
  exact final_alg _ _ _ _ _ _ _ _ _ _ hd he

/-- **the local identity at N = 3**: Xtil3(t) ξ at row i is D_i(t) · A2(t)(A1(t)(D(t) ξ))_i with A1 of flag kd.f2 and A2 of
flag kd.f1 -/
theorem local_identity3 (iv : IvData) (hC : HypC3 iv) (hc : 0 ≤ cR iv) (hst : stmt_states3_eq) (κc : ℕ → ℝ)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j)
    (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) {t : ℝ} (ht : 0 < J0F iv + t) :
    ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val =
      dFun3 iv i t * csrRow (SOf iv).t2.indptr (SOf iv).t2.indices (fun e => eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e t)
        (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e t)
          (fun s => dFun3 iv s t * ξ s)) i := by
  have h := hcomp (fun l => wFun3 iv kd.f2 l t) (fun l => wFun3 iv kd.f1 l t) (fun s => dFun3 iv s t * ξ s) i hi
  have h' : csrRow (SOf iv).t2.indptr (SOf iv).t2.indices (fun e => eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e t)
      (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e t)
        (fun s => dFun3 iv s t * ξ s)) i =
      ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L)
        (fun l => wFun3 iv kd.f1 l t) (fun l => wFun3 iv kd.f2 l t) i j * (dFun3 iv j t * ξ j) := h
  rw [h', Finset.mul_sum]
  have hL : ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val =
      ∑ j ∈ Finset.range (nSt iv), (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
        replayM3 sixjR three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 kd (J0F iv + t)) (wQ3 kd (J0F iv + t))
          ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
          ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j :=
    Fin.sum_univ_eq_sum_range (fun j => (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
        replayM3 sixjR three0R (J0F iv + t) iv.L (2 * iv.L) (wP3 kd (J0F iv + t)) (wQ3 kd (J0F iv + t))
          ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
          ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j) (nSt iv)
  rw [hL]
  exact Finset.sum_congr rfl fun j _ => term_identity3 iv hC hc hst kd ξ i j ht

/-- **S0.3 at N = 3 for a family F** whose factors have the tuple shapes up to order m and the swap flag -/
theorem leibniz_fam3 (iv : IvData) (hC : HypC3 iv) (hc : 0 ≤ iv.cwQ) (hst : stmt_states3_eq) (κc : ℕ → ℝ)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j)
    (F : OpFam) (m : ℕ) (hF : F.swap = true)
    (hsh : ∀ f k : ℕ, f < 2 → k ≤ m →
      (F.A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ (F.A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
        (F.A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ (F.A2M[f]!)[k]!.indices = (SOf iv).t2.indices)
    (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ) (hn : n ≤ m) (t : ℝ) (ht : InI iv t) (i : ℕ) (hi : i < nSt iv) :
    iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
      leibnizR F (kf1 F kd) (kf2 F kd) n (dRe3 iv t) (dRe3 iv t)
        (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i := by
  have hJ : 0 < J0F iv + t := J0_pos3 iv hC ht
  have hc' : 0 ≤ cR iv := cR_nonneg iv hc
  have hopen : IsOpen {t' : ℝ | 0 < J0F iv + t'} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hev : (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) =ᶠ[nhds t]
      (fun t' => dFun3 iv i t' * csrRow (SOf iv).t2.indptr (SOf iv).t2.indices
        (fun e => eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e t')
        (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e t')
          (fun s => dFun3 iv s t' * ξ s)) i) := by
    filter_upwards [hopen.mem_nhds hJ] with t' ht'
    exact local_identity3 iv hC hc' hst κc hcomp kd ξ i hi ht'
  rw [(hev.iteratedDeriv n).eq_of_nhds]
  rw [iteratedDeriv_dcsr2 (SOf iv).t2.indptr (SOf iv).t2.indices (SOf iv).t1.indptr (SOf iv).t1.indices (dFun3 iv)
    (fun e => eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e) (fun e => eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e) ξ i n
    (fun s => contDiffAt_dDiag3 _ _ _ _ n hc' hJ) (fun e => contDiffAt_eFun3 iv _ _ κc _ e n hJ)
    (fun e => contDiffAt_eFun3 iv _ _ κc _ e n hJ)]
  have hk1 : kf1 F kd = kd.f2 := by simp [kf1, hF]
  have hk2 : kf2 F kd = kd.f1 := by simp [kf2, hF]
  have hf1 : kd.f1 < 2 := by cases kd <;> simp [Kind.f1]
  have hf2 : kd.f2 < 2 := by cases kd <;> simp [Kind.f2]
  unfold leibnizR
  rw [hk1, hk2]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc3 => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  have hc3' := Finset.mem_range.1 hc3
  obtain ⟨-, -, h2p, h2i⟩ := hsh kd.f1 b hf1 (by omega)
  obtain ⟨h1p, h1i, -, -⟩ := hsh kd.f2 c hf2 (by omega)
  rw [multinom_eq n a b c (by omega) (by omega) (by omega), h2p, h2i, h1p, h1i]
  have e2 : (fun e => iteratedDeriv b (eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e) t) =
      aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t kd.f1 b := funext fun e => iteratedDeriv_eFun3 iv _ _ κc _ e b hJ
  have e1 : (fun e => iteratedDeriv c (eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e) t) =
      aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t kd.f2 c := funext fun e => iteratedDeriv_eFun3 iv _ _ κc _ e c hJ
  rw [e2, e1]
  rfl

/-- **S0.3 at N = 3** (interval family, orders ≤ 3), from the state equality -/
theorem leibniz3_3_of_states (hst : stmt_states3_eq) : stmt_S0_leibniz3_3 := by
  intro iv hC hc κc _ hcomp kd ξ n hn t ht i hi
  have hF : (BLOf iv).swap = true := by rw [blof_swap, swpOf_model3 iv hC.1]
  exact leibniz_fam3 iv hC hc hst κc hcomp (BLOf iv) 3 hF (fun f k hf hk => blof_shapes iv f k hf hk) kd ξ n hn t ht i hi

/-- **S0.3 at N = 3, point family** (orders ≤ 2), from the state equality -/
theorem leibniz3pt_3_of_states (hst : stmt_states3_eq) : stmt_S0_leibniz3pt_3 := by
  intro iv hC hc κc _ hcomp kd ξ n hn t ht i hi
  have hF : (PTOf iv).swap = true := by rw [ptof_swap, swpOf_model3 iv hC.1]
  exact leibniz_fam3 iv hC hc hst κc hcomp (PTOf iv) 2 hF (fun f k hf hk => ptof_shapes iv f k hf hk) kd ξ n hn t ht i hi

end G2Num.S3L

#print axioms G2Num.S3L.leibniz3_3_of_states
#print axioms G2Num.S3L.leibniz3pt_3_of_states
