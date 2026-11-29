/-
G2Num.S3Leib3 (kernel-only; S0_3.e of the N = 3 chain,): the
model-3 delta of S3Leib / S3LeibCalc / S3LeibStruct (byte copies 0c33c57d, 7ec09e64, d46cc4eb). At N = 3 the label
weight is W = k (kConc 3, no (l + 1) factor), so the inserted weight is k r = k'; the replay matrix is
MOp3 = √(k k k)(s') √(k k k)(s) · replayInner3 (replayM3); the families carry swap = true, so A1 (t1, the q-bond) has
the flag kd.f2 and the weight wQ3, A2 (t2, the p-bond) has kd.f1 and wP3; the states of the N = 3 structure are those of the
N = 4 strip (stmt_states3_eq, a hypothesis here). Model-free lemmas (iteratedDeriv_dcsr2, iteratedDeriv_tupSum, multinom_eq,
final_alg, blof_shapes, ptof_shapes, blof_swap, ptof_swap, cR_nonneg) are the authors', imported.
-/
import G2Num.S3Leib
import G2Num.L5S0h3

set_option autoImplicit false

noncomputable section

namespace G2Num.S3L

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

/-! ### calculus at N = 3 -/

theorem deriv_kConc3' (l : ℕ) : deriv (kConc 3 l) = kSer 3 l 1 := by
  rw [kConc_eq_kSer, deriv_kSer (by norm_num)]

theorem contDiff_k3shift (J0 : ℝ) (l m : ℕ) : ContDiff ℝ m (fun t => kConc 3 l (J0 + t)) :=
  (contDiff_kConc3 l m).comp (contDiff_const.add contDiff_id)

theorem contDiffAt_wPl3 (J0 c kap : ℝ) (l m : ℕ) (t : ℝ) : ContDiffAt ℝ m (wPl3 J0 c kap l) t := by
  have h : ContDiff ℝ m (wPl3 J0 c kap l) := by
    unfold wPl3
    exact (contDiff_const.mul (contDiff_k3shift J0 l m)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  exact h.contDiffAt

theorem contDiffAt_wIn3 (J0 c kap : ℝ) (l m : ℕ) {t : ℝ} (ht : 0 < J0 + t) : ContDiffAt ℝ m (wIn3 J0 c kap l) t := by
  have hk : kConc 3 l (J0 + t) ≠ 0 := (kConc_pos (by norm_num) l ht).ne'
  have hr : ContDiffAt ℝ m (fun t => rate 3 l (J0 + t)) t := by
    unfold rate
    rw [deriv_kConc3']
    have h1 : ContDiff ℝ m (fun t => kSer 3 l 1 (J0 + t)) :=
      (contDiff_kSer (by norm_num) l 1 m).comp (contDiff_const.add contDiff_id)
    exact h1.contDiffAt.div (contDiff_k3shift J0 l m).contDiffAt hk
  unfold wIn3
  exact ((contDiffAt_const.mul (contDiff_k3shift J0 l m).contDiffAt).mul hr).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).contDiffAt

theorem contDiffAt_dDiag3 (J0 c kap : ℝ) (s : Fin 3 → ℕ) (m : ℕ) {t : ℝ} (hc : 0 ≤ c) (ht : 0 < J0 + t) :
    ContDiffAt ℝ m (dDiag3 J0 c kap s) t := by
  have he : ContDiff ℝ m (fun t : ℝ => Real.exp (-(3 * kap / 10 * t))) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  rcases hc.eq_or_lt with h0 | hpos
  · have hz : dDiag3 J0 c kap s = fun _ => 0 := by
      funext t'
      simp [dDiag3, ← h0]
    rw [hz]
    exact contDiffAt_const
  · have hW : ∀ k, 0 < kConc 3 (s k) (J0 + t) := fun k => kConc_pos (by norm_num) _ ht
    have hA : ContDiffAt ℝ m
        (fun t => c * kConc 3 (s 0) (J0 + t) * (c * kConc 3 (s 1) (J0 + t)) * (c * kConc 3 (s 2) (J0 + t))) t :=
      (((contDiff_const.mul (contDiff_k3shift J0 (s 0) m)).mul (contDiff_const.mul (contDiff_k3shift J0 (s 1) m))).mul
        (contDiff_const.mul (contDiff_k3shift J0 (s 2) m))).contDiffAt
    have hne : c * kConc 3 (s 0) (J0 + t) * (c * kConc 3 (s 1) (J0 + t)) * (c * kConc 3 (s 2) (J0 + t)) ≠ 0 :=
      (mul_pos (mul_pos (mul_pos hpos (hW 0)) (mul_pos hpos (hW 1))) (mul_pos hpos (hW 2))).ne'
    unfold dDiag3
    exact (hA.sqrt hne).mul he.contDiffAt

/-- the product of two diagonal entries: c³ e^{-(3κ/5) t} √(k k k) √(k k k) (c ≥ 0) -/
theorem dDiag3_mul (J0 c kap t : ℝ) (s s' : Fin 3 → ℕ) (hc : 0 ≤ c) :
    dDiag3 J0 c kap s t * dDiag3 J0 c kap s' t = c ^ 3 * Real.exp (-(3 * kap / 10 * t)) ^ 2 *
      (Real.sqrt (kConc 3 (s 0) (J0 + t) * kConc 3 (s 1) (J0 + t) * kConc 3 (s 2) (J0 + t)) *
        Real.sqrt (kConc 3 (s' 0) (J0 + t) * kConc 3 (s' 1) (J0 + t) * kConc 3 (s' 2) (J0 + t))) := by
  unfold dDiag3
  have e1 : ∀ x y z : ℝ, c * x * (c * y) * (c * z) = c ^ 3 * (x * y * z) := fun x y z => by ring
  rw [e1, e1, Real.sqrt_mul (pow_nonneg hc 3), Real.sqrt_mul (pow_nonneg hc 3)]
  have h3 : Real.sqrt (c ^ 3) * Real.sqrt (c ^ 3) = c ^ 3 := Real.mul_self_sqrt (pow_nonneg hc 3)
  linear_combination (Real.sqrt (kConc 3 (s 0) (J0 + t) * kConc 3 (s 1) (J0 + t) * kConc 3 (s 2) (J0 + t)) *
    Real.sqrt (kConc 3 (s' 0) (J0 + t) * kConc 3 (s' 1) (J0 + t) * kConc 3 (s' 2) (J0 + t)) *
      Real.exp (-(3 * kap / 10 * t)) ^ 2) * h3

/-! ### structure facts at N = 3 -/

theorem stOf_model3 (iv : IvData) (h : iv.model = 3) : stOf iv = statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) := by
  simp [stOf, h]

theorem swpOf_model3 (iv : IvData) (h : iv.model = 3) : swpOf iv = true := by
  simp [swpOf, h]

theorem statesOf3_t (SL : G2Num.StripS3.StructL3) : (statesOf3 SL).t = SL.ts := rfl

theorem statesOf3_h (SL : G2Num.StripS3.StructL3) : (statesOf3 SL).h = SL.hs := rfl

theorem statesOf3_b (SL : G2Num.StripS3.StructL3) : (statesOf3 SL).b = SL.bs := rfl

/-- J0 + t > 0 on the interval of a model-3 interval -/
theorem J0_pos3 (iv : IvData) (hC : HypC3 iv) {t : ℝ} (ht : InI iv t) : 0 < J0F iv + t := by
  obtain ⟨_, hD, _, hS⟩ := hC
  have hexp : iv.j0Exp ≤ G2Num.PilotF5c.Q := hD.1.1
  have hset : G2Num.L5.hQ iv < G2Num.L5.J0Q iv := by
    simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq] at hS
    have h := hS.2.2
    omega
  have hJ : ((G2Num.L5.J0Q iv : ℤ) : ℝ) = J0F iv * 2 ^ G2Num.PilotF5c.Q := by
    unfold G2Num.L5.J0Q G2Num.Link5c.J0F
    push_cast
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hexp]
    ring
  have hI : |t| * 2 ^ G2Num.PilotF5c.Q ≤ ((G2Num.L5.hQ iv : ℤ) : ℝ) := ht
  have hset' : ((G2Num.L5.hQ iv : ℤ) : ℝ) < ((G2Num.L5.J0Q iv : ℤ) : ℝ) := by exact_mod_cast hset
  have h2 : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  have hneg : -|t| * 2 ^ G2Num.PilotF5c.Q ≤ t * 2 ^ G2Num.PilotF5c.Q :=
    mul_le_mul_of_nonneg_right (neg_abs_le t) h2.le
  have hprod : 0 < (J0F iv + t) * 2 ^ G2Num.PilotF5c.Q := by nlinarith
  exact (mul_pos_iff_of_pos_right h2).1 hprod

/-! ### the N = 3 diagonal, weights and tuple entries as functions of t -/

def dFun3 (iv : IvData) (s : ℕ) : ℝ → ℝ :=
  dDiag3 (J0F iv) (cR iv) (kapR iv) ![(stOf iv).t[s]!, (stOf iv).h[s]!, (stOf iv).b[s]!]

def wFun3 (iv : IvData) (f l : ℕ) : ℝ → ℝ :=
  if f = 0 then wPl3 (J0F iv) (cR iv) (kapR iv) l else wIn3 (J0F iv) (cR iv) (kapR iv) l

def eFun3 (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (f e : ℕ) (t : ℝ) : ℝ :=
  ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κc (tupC T off q) * wFun3 iv f T.lab[q]! t)).sum

theorem contDiffAt_wFun3 (iv : IvData) (f l m : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) : ContDiffAt ℝ m (wFun3 iv f l) t := by
  unfold wFun3
  split_ifs
  · exact contDiffAt_wPl3 _ _ _ l m t
  · exact contDiffAt_wIn3 _ _ _ l m ht

theorem contDiffAt_eFun3 (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (f e m : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    ContDiffAt ℝ m (eFun3 iv T off κc f e) t :=
  contDiffAt_list_sum (g := fun q t => (tupG T q : ℝ) * κc (tupC T off q) * wFun3 iv f T.lab[q]! t)
    fun q _ => contDiffAt_const.mul (contDiffAt_wFun3 iv f T.lab[q]! m ht)

theorem iteratedDeriv_eFun3 (iv : IvData) (T : Tup) (off : ℕ) (κc : ℕ → ℝ) (f e k : ℕ) {t : ℝ}
    (ht : 0 < J0F iv + t) : iteratedDeriv k (eFun3 iv T off κc f e) t = aRe3 iv T off κc t f k e :=
  iteratedDeriv_tupSum (tupEnts T e) (fun q => (tupG T q : ℝ) * κc (tupC T off q)) (wFun3 iv f) (fun q => T.lab[q]!) k
    fun q => contDiffAt_wFun3 iv f T.lab[q]! k ht

/-- the weights of the p-bond (A2, flag kd.f1) in the replay form K · wP3 -/
theorem wFun3_f1 (iv : IvData) (kd : Kind) (a : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    wFun3 iv kd.f1 a t = cR iv * Real.exp (-(kapR iv / 5 * t)) * wP3 kd (J0F iv + t) a := by
  have hk : kConc 3 a (J0F iv + t) ≠ 0 := (kConc_pos (by norm_num) a ht).ne'
  have hpl : wPl3 (J0F iv) (cR iv) (kapR iv) a t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * kConc 3 a (J0F iv + t) := by
    unfold wPl3
    ring
  have hin : wIn3 (J0F iv) (cR iv) (kapR iv) a t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * deriv (kConc 3 a) (J0F iv + t) := by
    unfold wIn3 rate
    have h1 : kConc 3 a (J0F iv + t) * (kConc 3 a (J0F iv + t))⁻¹ = 1 := mul_inv_cancel₀ hk
    rw [div_eq_mul_inv]
    linear_combination (cR iv * deriv (kConc 3 a) (J0F iv + t) * Real.exp (-(kapR iv / 5 * t))) * h1
  cases kd
  · exact hpl
  · exact hin
  · exact hpl
  · exact hin

/-- the weights of the q-bond (A1, flag kd.f2) in the replay form K · wQ3 -/
theorem wFun3_f2 (iv : IvData) (kd : Kind) (b : ℕ) {t : ℝ} (ht : 0 < J0F iv + t) :
    wFun3 iv kd.f2 b t = cR iv * Real.exp (-(kapR iv / 5 * t)) * wQ3 kd (J0F iv + t) b := by
  have hk : kConc 3 b (J0F iv + t) ≠ 0 := (kConc_pos (by norm_num) b ht).ne'
  have hpl : wPl3 (J0F iv) (cR iv) (kapR iv) b t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * kConc 3 b (J0F iv + t) := by
    unfold wPl3
    ring
  have hin : wIn3 (J0F iv) (cR iv) (kapR iv) b t =
      cR iv * Real.exp (-(kapR iv / 5 * t)) * deriv (kConc 3 b) (J0F iv + t) := by
    unfold wIn3 rate
    have h1 : kConc 3 b (J0F iv + t) * (kConc 3 b (J0F iv + t))⁻¹ = 1 := mul_inv_cancel₀ hk
    rw [div_eq_mul_inv]
    linear_combination (cR iv * deriv (kConc 3 b) (J0F iv + t) * Real.exp (-(kapR iv / 5 * t))) * h1
  cases kd
  · exact hpl
  · exact hpl
  · exact hin
  · exact hin

/-- the N = 3 replay inner sum with weights K cP, K cQ is K² times replayM3's sum -/
theorem replayInner3_eq (SL : G2Num.StripS3.StructL3) (Lv : ℕ) (w1 w2 cP cQ : ℕ → ℝ) (K : ℝ)
    (h1 : ∀ p, w1 p = K * cP p) (h2 : ∀ q, w2 q = K * cQ q) (i j : ℕ) :
    replayInner3 SL Lv w1 w2 i j = K ^ 2 *
      ∑ b2 ∈ Finset.range (2 * SL.L + 1), ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1),
        ((-1 : ℝ) ^ (SL.ts[j]! + SL.hs[i]!) * g3R SL.ts[i]! p SL.ts[j]! * g3R SL.hs[i]! p b2 *
            G2Num.Link.sixjR SL.ts[i]! SL.hs[i]! SL.bs[i]! b2 SL.ts[j]! p * cP p) *
          ((-1 : ℝ) ^ (SL.ts[j]! + SL.bs[j]! + SL.bs[i]!) * g3R b2 q SL.hs[j]! * g3R SL.bs[i]! q SL.bs[j]! *
            G2Num.Link.sixjR b2 SL.bs[i]! SL.ts[j]! SL.bs[j]! SL.hs[j]! q * cQ q) := by
  unfold replayInner3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h1, h2]
  ring

end G2Num.S3L

#print axioms G2Num.S3L.replayInner3_eq
#print axioms G2Num.S3L.wFun3_f2
#print axioms G2Num.S3L.J0_pos3
