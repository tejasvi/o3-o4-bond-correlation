/- G2Num.SJ3N.S3Leib3b (generated from G2Num.S3Leib3b; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.S3Leib3
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.S3L

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertSJ3N.M G2Num.CertS3c

theorem term_identity3 (iv : IvData) (hC : HypC3 iv) (hc : 0 ≤ cR iv) (hst : G2Num.L5SV3.stmt_states3V_eq) (kd : Kind) (ξ : ℕ → ℝ)
    (i j : ℕ) {t : ℝ} (ht : 0 < G2Num.LinkS3c.J0S3 iv + t) :
    (cR iv ^ 5 * Real.exp (-(kapR iv * t))) *
      replayM3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.LinkS3c.J0S3 iv + t) iv.L (iv.L) (wP3 kd (G2Num.LinkS3c.J0S3 iv + t)) (wQ3 kd (G2Num.LinkS3c.J0S3 iv + t))
        ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
          (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
        ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
          (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j =
      dFun3 iv i t * (G2Num.L5.replayInner3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L) (fun l => wFun3 iv kd.f1 l t)
        (fun l => wFun3 iv kd.f2 l t) i j * (dFun3 iv j t * ξ j)) := by
  have hm : iv.model = 3 := hC.1
  rw [replayInner3_eq (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L) _ _ (wP3 kd (G2Num.LinkS3c.J0S3 iv + t)) (wQ3 kd (G2Num.LinkS3c.J0S3 iv + t))
    (cR iv * Real.exp (-(kapR iv / 5 * t))) (fun a => wFun3_f1 iv kd a ht) (fun b => wFun3_f2 iv kd b ht) i j]
  have hd := dDiag3_mul (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) t
    ![(stOf iv).t[i]!, (stOf iv).h[i]!, (stOf iv).b[i]!] ![(stOf iv).t[j]!, (stOf iv).h[j]!, (stOf iv).b[j]!] hc
  have he : Real.exp (-(kapR iv * t)) =
      Real.exp (-(3 * kapR iv / 10 * t)) ^ 2 * Real.exp (-(kapR iv / 5 * t)) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨_, hts, hhs, hbs⟩ := hst iv.L P
  have hL3 : (G2Num.StripS3v.buildStruct3V iv.L iv.L P).L = iv.L := rfl
  unfold dFun3 replayM3
  rw [stOf_model3 iv hm] at hd ⊢
  simp only [statesOf3_t, statesOf3_h, statesOf3_b, hts, hhs, hbs, hL3, G2Num.L5.g3R, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd ⊢
  exact final_alg _ _ _ _ _ _ _ _ _ _ hd he

theorem local_identity3 (iv : IvData) (hC : HypC3 iv) (hc : 0 ≤ cR iv) (hst : G2Num.L5SV3.stmt_states3V_eq) (κc : ℕ → ℝ)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), G2Num.L5.replayInner3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L) wB wA i j * y j)
    (kd : Kind) (ξ : ℕ → ℝ) (i : ℕ) (hi : i < nSt iv) {t : ℝ} (ht : 0 < G2Num.LinkS3c.J0S3 iv + t) :
    ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val =
      dFun3 iv i t * csrRow (SOf iv).t2.indptr (SOf iv).t2.indices (fun e => eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e t)
        (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e t)
          (fun s => dFun3 iv s t * ξ s)) i := by
  have h := hcomp (fun l => wFun3 iv kd.f2 l t) (fun l => wFun3 iv kd.f1 l t) (fun s => dFun3 iv s t * ξ s) i hi
  have h' : csrRow (SOf iv).t2.indptr (SOf iv).t2.indices (fun e => eFun3 iv (SOf iv).t2 (SOf iv).off2 κc kd.f1 e t)
      (csrRow (SOf iv).t1.indptr (SOf iv).t1.indices (fun e => eFun3 iv (SOf iv).t1 (SOf iv).off1 κc kd.f2 e t)
        (fun s => dFun3 iv s t * ξ s)) i =
      ∑ j ∈ Finset.range (nSt iv), G2Num.L5.replayInner3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L)
        (fun l => wFun3 iv kd.f1 l t) (fun l => wFun3 iv kd.f2 l t) i j * (dFun3 iv j t * ξ j) := h
  rw [h', Finset.mul_sum]
  have hL : ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val =
      ∑ j ∈ Finset.range (nSt iv), (cP iv ^ 5 * Real.exp (-(kapR iv * t))) *
        replayM3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.LinkS3c.J0S3 iv + t) iv.L (iv.L) (wP3 kd (G2Num.LinkS3c.J0S3 iv + t)) (wQ3 kd (G2Num.LinkS3c.J0S3 iv + t))
          ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
          ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j :=
    Fin.sum_univ_eq_sum_range (fun j => (cP iv ^ 5 * Real.exp (-(kapR iv * t))) *
        replayM3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.LinkS3c.J0S3 iv + t) iv.L (iv.L) (wP3 kd (G2Num.LinkS3c.J0S3 iv + t)) (wQ3 kd (G2Num.LinkS3c.J0S3 iv + t))
          ![(G2Num.StripS.buildStruct iv.L 0).ts[i]!, (G2Num.StripS.buildStruct iv.L 0).hs[i]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[i]!]
          ![(G2Num.StripS.buildStruct iv.L 0).ts[j]!, (G2Num.StripS.buildStruct iv.L 0).hs[j]!,
            (G2Num.StripS.buildStruct iv.L 0).bs[j]!] * ξ j) (nSt iv)
  rw [hL, show cP iv = cR iv from max_eq_left hc]
  exact Finset.sum_congr rfl fun j _ => term_identity3 iv hC hc hst kd ξ i j ht

theorem leibniz_fam3 (iv : IvData) (hC : HypC3 iv) (hc : 0 ≤ iv.cwQ) (hst : G2Num.L5SV3.stmt_states3V_eq) (κc : ℕ → ℝ)
    (hcomp : ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
      facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
        ∑ j ∈ Finset.range (nSt iv), G2Num.L5.replayInner3 (G2Num.StripS3v.buildStruct3V iv.L iv.L P) (iv.L) wB wA i j * y j)
    (F : OpFam) (m : ℕ) (hF : F.swap = true)
    (hsh : ∀ f k : ℕ, f < 2 → k ≤ m →
      (F.A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ (F.A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
        (F.A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ (F.A2M[f]!)[k]!.indices = (SOf iv).t2.indices)
    (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ) (hn : n ≤ m) (t : ℝ) (ht : InI iv t) (i : ℕ) (hi : i < nSt iv) :
    iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
      leibnizR F (kf1 F kd) (kf2 F kd) n (dRe3 iv t) (dRe3 iv t)
        (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t) (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t) ξ i := by
  have hJ : 0 < G2Num.LinkS3c.J0S3 iv + t := J0_pos3 iv hC ht
  have hc' : 0 ≤ cR iv := cR_nonneg iv hc
  have hopen : IsOpen {t' : ℝ | 0 < G2Num.LinkS3c.J0S3 iv + t'} := isOpen_lt continuous_const (continuous_const.add continuous_id)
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

/-- **S0.3 at N = 3 for cwQ < 0** (small J): c₊ = 0, so X~ ≡ 0, and the diagonal √(c k c k c k) vanishes near t, so every
Leibniz sum vanishes -/
theorem leibniz_zero3 (iv : IvData) (hC : HypC3 iv) (hc : iv.cwQ < 0) (F : OpFam) (f1 f2 : ℕ) (a1 a2 : ℕ → ℕ → ℕ → ℝ)
    (kd : Kind) (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) (ht : InI iv t) (i : ℕ) (hi : i < nSt iv) :
    iteratedDeriv n (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) t =
      leibnizR F f1 f2 n (dRe3 iv t) (dRe3 iv t) a1 a2 ξ i := by
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  have hcR : cR iv < 0 := by
    unfold cR
    have : (iv.cwQ : ℝ) < 0 := by exact_mod_cast hc
    exact div_neg_of_neg_of_pos this h2
  have hcP : cP iv = 0 := max_eq_right hcR.le
  have hfun : (fun t => ∑ j : Fin (nSt iv), Xtil3 iv kd t ⟨i, hi⟩ j * ξ j.val) = fun _ => (0 : ℝ) := by
    funext s
    simp [Xtil3, hcP]
  have hJ : 0 < G2Num.LinkS3c.J0S3 iv + t := J0_pos3 iv hC ht
  have hd0 : ∀ m s, dRe3 iv t m s = 0 := by
    intro m s
    unfold dRe3
    have hz : dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) ![(stOf iv).t[s]!, (stOf iv).h[s]!, (stOf iv).b[s]!]
        =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hJ] with x hx
      exact dDiag3_zero_of_nonpos _ _ _ hcR.le _ hx
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hz, iteratedDeriv_const]
    split_ifs <;> rfl
  rw [hfun]
  unfold leibnizR
  simp [hd0]

/-- **S0.3 at N = 3** (interval family, orders ≤ 3), small J, every sign of cwQ -/
theorem leibniz3_3_of_states (hst : G2Num.L5SV3.stmt_states3V_eq) : stmt_S0_leibniz3_3 := by
  intro iv hC κc _ hcomp kd ξ n hn t ht i hi
  by_cases hc : 0 ≤ iv.cwQ
  · have hF : (BLOf iv).swap = true := by rw [blof_swap, swpOf_model3 iv hC.1]
    exact leibniz_fam3 iv hC hc hst κc hcomp (BLOf iv) 3 hF (fun f k hf hk => blof_shapes iv f k hf hk) kd ξ n hn t ht i hi
  · exact leibniz_zero3 iv hC (not_le.mp hc) _ _ _ _ _ kd ξ n t ht i hi

/-- **S0.3 at N = 3, point family** (orders ≤ 2), small J, every sign of cwQ -/
theorem leibniz3pt_3_of_states (hst : G2Num.L5SV3.stmt_states3V_eq) : stmt_S0_leibniz3pt_3 := by
  intro iv hC κc _ hcomp kd ξ n hn t ht i hi
  by_cases hc : 0 ≤ iv.cwQ
  · have hF : (PTOf iv).swap = true := by rw [ptof_swap, swpOf_model3 iv hC.1]
    exact leibniz_fam3 iv hC hc hst κc hcomp (PTOf iv) 2 hF (fun f k hf hk => ptof_shapes iv f k hf hk) kd ξ n hn t ht i hi
  · exact leibniz_zero3 iv hC (not_le.mp hc) _ _ _ _ _ kd ξ n t ht i hi

end G2Num.CertSJ3N.S3L
