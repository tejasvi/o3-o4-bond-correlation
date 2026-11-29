/-
G2NumX.CertS13 (kernel-only): stage 13 of cert_of_verdict for core 5c, model 4, (C7):
  S13_c73_of : KindNormFacts → stmt_iter_rad → stmt_stRep_isEnum → stmt_S0_vtmv2 → stmt_S5_schur3 → stmt_S10_classes3 →
    stmt_S13_c73.
For i, i' put iL = min i (II+1), iR = min i' (II+1). negcOf = 0 gives lower(cv) > 0 at (iL, iR); s.1 encloses μ T^i b up to the
relative radius dy (+ ed) (IterFacts); s.2.2.2[iR] is vtmv of the four kinds on s.1[iR] (iter_MV), and its dot product with s.1[iL]
holds c⁵e^{-κt} ⟨x̂, K ŷ⟩ (S0, hRecoupling4). With ‖K‖ ≤ λ1 (KindNormFacts), S5 and dy, ed ≥ 0 (stmt_iter_rad), the core's radius e
covers the move to c⁵e^{-κt} ⟨μ T^i b, K μ' T^i' b⟩, so lower(cv)/2^Q ≤ (c⁵e^{-κt} μ μ')² c7det.
-/
import G2NumX.CertS12b
import G2NumX.CertS11c
import G2Num.CertStmtsS0e

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-- the radii dy, ed of stage 10 are nonnegative (IterFacts bounds relatively, so it gives no sign when x̂ = 0) -/
def stmt_iter_rad : Prop :=
  ∀ iv : IvData, HypC2 iv → verdictOf iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData,
    data0Of iv s = some data0 → 0 ≤ dyOf iv s data0 ∧ 0 ≤ edOf iv s data0

theorem verdict_some {iv : IvData} (hv : verdictOf iv = true) : ∃ (s : ItSt) (data0 : Array CData) (etav av amv : Int),
    itOf iv = some s ∧ data0Of iv s = some data0 ∧ deepFoldOf iv s data0 = some (etav, av, amv) := by
  unfold verdictOf at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, hm⟩ := hv
  split at hm
  · exact absurd hm Bool.false_ne_true
  · rename_i s hs
    split at hm
    · exact absurd hm Bool.false_ne_true
    · rename_i d0 h0
      simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · rename_i e a am hd
        exact ⟨s, d0, e, a, am, hs, h0, hd⟩

/-! ### the products MV of the iteration -/

theorem iterStep_spec {iv : IvData} {st st' : ItSt} {i : ℕ} (h : iterStep iv st i = some st') :
    ∃ x, st'.1 = st.1.push x ∧ st'.2.2.2 = st.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 st.1[i]!).1 := by
  unfold iterStep at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl⟩

theorem push_get {α : Type} [Inhabited α] (xs : Array α) (x : α) {j : ℕ} (hj : j < xs.size) : (xs.push x)[j]! = xs[j]! := by
  rw [getElem!_pos (xs.push x) j (by simp; omega), getElem!_pos xs j hj, Array.getElem_push_lt]

theorem push_last {α : Type} [Inhabited α] (xs : Array α) (x : α) : (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]

theorem iter_inv (iv : IvData) (st0 : ItSt) (h1 : st0.1.size = 1) (h2 : st0.2.2.2.size = 0) :
    ∀ n (st : ItSt), (List.range' 0 n).foldlM (iterStep iv) st0 = some st →
      st.1.size = n + 1 ∧ st.2.2.2.size = n ∧
        ∀ j < n, st.2.2.2[j]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 st.1[j]!).1
  | 0, st, h => by
    simp only [List.range'_zero, List.foldlM_nil] at h
    cases h
    exact ⟨h1, h2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, st, h => by
    rw [List.range'_concat, List.foldlM_append] at h
    cases hst : (List.range' 0 n).foldlM (iterStep iv) st0 with
    | none => rw [hst] at h; exact absurd h (by simp)
    | some st' =>
      rw [hst] at h
      obtain ⟨s1, s2, s3⟩ := iter_inv iv st0 h1 h2 n st' hst
      change List.foldlM (iterStep iv) st' [0 + 1 * n] = some st at h
      simp only [List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul, bind_pure] at h
      obtain ⟨x, hx1, hx2⟩ := iterStep_spec h
      refine ⟨by rw [hx1, Array.size_push, s1], by rw [hx2, Array.size_push, s2], fun j hj => ?_⟩
      rw [hx1, hx2, push_get st'.1 x (by omega)]
      rcases Nat.lt_or_ge j n with hlt | hge
      · rw [push_get _ _ (by omega), s3 j hlt]
      · obtain rfl : j = n := by omega
        rw [← s2, push_last]

theorem iter_MV {iv : IvData} {s : ItSt} (hs : itOf iv = some s) {j : ℕ} (hj : j ≤ II + 1) :
    s.2.2.2[j]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[j]!).1 := by
  unfold itOf at hs
  split at hs
  · exact absurd hs (by simp)
  · split at hs
    · exact absurd hs (by simp)
    · rename_i st hst
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨_, s2, s3⟩ := iter_inv iv _ rfl rfl (II + 1) st hst
      rcases Nat.lt_or_ge j (II + 1) with hlt | hge
      · show (st.2.2.2.push _)[j]! = _
        rw [push_get _ _ (by omega), s3 j hlt]
      · obtain rfl : j = II + 1 := by omega
        show (st.2.2.2.push _)[II + 1]! = _
        rw [← s2, push_last]

/-! ### the (C7) count of the verdict -/

theorem foldl_zero {β : Type} (f : ℕ → β → ℕ) (hm : ∀ a x, a ≤ f a x) :
    ∀ (l : List β) (a : ℕ), l.foldl f a = 0 → a = 0 ∧ ∀ x ∈ l, f 0 x = 0
  | [], a, h => ⟨h, fun x hx => absurd hx List.not_mem_nil⟩
  | x :: l, a, h => by
    obtain ⟨h1, h2⟩ := foldl_zero f hm l (f a x) h
    have ha : a = 0 := by have := hm a x; omega
    subst ha
    exact ⟨rfl, fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h1) (h2 y)⟩

/-- the radius of the (C7) entries at (iL, iR) -/
def eC (iv : IvData) (s : ItSt) (data0 : Array CData) (iL iR : ℕ) : Int :=
  let nl := (Array.range (II + 2)).map (fun i => vnorm (ctxOf iv) s.1[i]!)
  let dL := umul (dyOf iv s data0 + (if iL == II + 1 then edOf iv s data0 else 0)) nl[iL]!
  let dR := umul (dyOf iv s data0 + (if iR == II + 1 then edOf iv s data0 else 0)) nl[iR]!
  umul (lhiOf iv 0) (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)

/-- the (C7) minor at (iL, iR) -/
def cvC (iv : IvData) (s : ItSt) (data0 : Array CData) (iL iR : ℕ) : TM :=
  let v (k : Nat) : TM := TM.addball (vdot (ctxOf iv) s.1[iL]! ((s.2.2.2[iR]!)[k]!)) (eC iv s data0 iL iR)
  TM.mul (ctxOf iv) (v 3) (v 0) - TM.mul (ctxOf iv) (v 1) (v 2)

theorem le_ite_succ (p : Prop) [Decidable p] (a : ℕ) : a ≤ if p then a + 1 else a := by split <;> omega

theorem not_of_ite_succ {p : Prop} [Decidable p] (h : (if p then 0 + 1 else 0) = 0) : ¬ p := fun hp => by
  rw [if_pos hp] at h; omega

theorem negc_spec {iv : IvData} {s : ItSt} {data0 : Array CData} (h : negcOf iv s data0 = 0) {iL iR : ℕ}
    (hL : iL < II + 2) (hR : iR < II + 2) : 0 < TM.lower (ctxOf iv) (cvC iv s data0 iL iR) := by
  unfold negcOf at h
  simp only at h
  obtain ⟨-, hout⟩ := foldl_zero _ (fun a iL => foldl_mono _ (· ≤ ·) le_refl (fun _ _ _ => le_trans)
    (fun a iR => le_ite_succ _ _) _ a) _ _ h
  obtain ⟨-, hin⟩ := foldl_zero _ (fun a iR => le_ite_succ _ _) _ _
    (hout iL (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  have hc := not_of_ite_succ (hin iR (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
  exact hc

/-! ### the four kinds on the cut states -/

/-- the model operator of a kind -/
def kOp (k : Kind) (J : ℝ) : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4) :=
  match k with
  | .S => Top 4 J
  | .TX => TX 4 J
  | .TY => TY 4 J
  | .TXY => TXY 4 J

theorem MOp4_kind {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hR : hRecoupling4 sixjSqR L) (hst : IsEnum L st) {J : ℝ}
    (hJ : 0 < J) (k : Kind) (i j : Fin m) :
    MOp4 sixjSqR J L (2 * L) (wA k J) (wB k J) st i j = ⟪eS 4 (st i), kOp k J (eS 4 (st j))⟫_ℝ := by
  rw [MOp4_eq_vertMat sixjSqR hR hJ hst]
  obtain ⟨h1, h2, h3, h4⟩ := hR.2.2 J hJ (st j) (mem_enum hst j) (st i) (mem_enum hst i)
  cases k
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm

theorem bil_embS {m : ℕ} (st : Fin m → Fin 3 → ℕ) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (M : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, M i j = ⟪eS 4 (st i), Op (eS 4 (st j))⟫_ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : ⟪embS 4 st x, Op (embS 4 st y)⟫_ℝ = ∑ i, x i * ∑ j, M i j * y j := by
  show ⟪embE (fun i => eS 4 (st i)) x, Op (embE (fun i => eS 4 (st i)) y)⟫_ℝ = _
  rw [inner_embE_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold embE
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, hent, mul_comm]

/-- the dot product of x with a kind applied to y holds c⁵e^{-κt} ⟨x̂, K ŷ⟩ at t -/
theorem kind_val {iv : IvData} (hC : HypC iv) (hE : IsEnum iv.L (stE iv)) (hS0 : stmt_S0_vtmv2) (hL59 : iv.L ≤ 59)
    (hcw : 0 ≤ iv.cwQ) {x y : VT} {φx φy : ℝ → ℕ → ℝ} (hx : VT.Encl (G2Num.L5.hQ iv) x (nSt iv) φx)
    (hy : VT.Encl (G2Num.L5.hQ iv) y (nSt iv) φy) {t : ℝ} (hI : InI iv t) (hJ : 0 < J0F iv + t) {q : ℕ} (hq : q < 4) :
    TMMemAt (vdot (ctxOf iv) x ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 y).1[q]!)) t
      (cR iv ^ 5 * Real.exp (-(kapR iv * t)) * ⟪embS 4 (stE iv) (vecAt (nSt iv) φx t),
        kOp kinds4[q]! (J0F iv + t) (embS 4 (stE iv) (vecAt (nSt iv) φy t))⟫_ℝ) := by
  have hw := hS0 iv hC hL59 hcw kinds4 y φy hy q (by rw [show kinds4.size = 4 from rfl]; exact hq)
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, hval⟩ := memAt_of_encl (encl_vdot hx hw) hI
  refine ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, ?_⟩
  rw [← hval, bil_embS _ _ _ (MOp4_kind (hC.2.2.1 iv.L) hE hJ _), Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
  simp only [Xtil, vecAt, PiLp.toLp_apply, Fin.eta, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem memAt_addball {f : TM} {t x c : ℝ} {r : ℤ} (hf : TMMemAt f t x) (hc : |c| * 2 ^ Q ≤ r) :
    TMMemAt (TM.addball f r) t (x + c) := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  refine ⟨α0 + c, α1, α2, ρ, ?_, h1, h2, hρ, by rw [e]; ring⟩
  obtain ⟨l, u⟩ := h0
  have hc' := abs_le.mp (show |c * 2 ^ Q| ≤ (r : ℝ) by rw [abs_mul, abs_of_pos twoQ_pos]; exact hc)
  show ((f.a0.lo - r : ℤ) : ℝ) ≤ (α0 + c) * 2 ^ Q ∧ (α0 + c) * 2 ^ Q ≤ ((f.a0.hi + r : ℤ) : ℝ)
  push_cast
  constructor <;> linarith [hc'.1, hc'.2]

theorem kind_rad {U V xh yh : Lp ℝ 2 (mu3 4)} {K : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)} {c5 dL dR nL nR lh : ℝ}
    (hc5 : 0 ≤ c5) (hU : ‖U - xh‖ ≤ dL) (hx : ‖xh‖ ≤ nL) (hV : ‖V - yh‖ ≤ dR) (hy : ‖yh‖ ≤ nR) (hK : c5 * ‖K‖ ≤ lh) :
    |c5 * ⟪U, K V⟫_ℝ - c5 * ⟪xh, K yh⟫_ℝ| ≤ lh * (dL * (nR + dR) + nL * dR) := by
  have hKV : ‖K V - K yh‖ ≤ ‖K‖ * dR := by
    rw [← map_sub]; exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
  have hKy : ‖K yh‖ ≤ ‖K‖ * nR := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hd := inner_dev hU hx hKV hKy
  have hB : 0 ≤ dL * (nR + dR) + nL * dR := by
    have := (norm_nonneg _).trans hU; have := (norm_nonneg _).trans hx
    have := (norm_nonneg _).trans hV; have := (norm_nonneg _).trans hy; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hc5]
  calc c5 * |⟪U, K V⟫_ℝ - ⟪xh, K yh⟫_ℝ| ≤ c5 * (dL * (‖K‖ * nR) + nL * (‖K‖ * dR) + dL * (‖K‖ * dR)) :=
        mul_le_mul_of_nonneg_left hd hc5
    _ = (c5 * ‖K‖) * (dL * (nR + dR) + nL * dR) := by ring
    _ ≤ lh * (dL * (nR + dR) + nL * dR) := mul_le_mul_of_nonneg_right hK hB

theorem J0Q_castS8 (iv : IvData) (h : iv.j0Exp ≤ Q) : ((G2Num.L5.J0Q iv : ℤ) : ℝ) = G2Num.Link5c.J0F iv * 2 ^ Q := by
  unfold G2Num.L5.J0Q G2Num.Link5c.J0F
  push_cast
  have e : (2 : ℝ) ^ Q = 2 ^ (Q - iv.j0Exp) * 2 ^ iv.j0Exp := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

theorem J_pos {iv : IvData} (hC : HypC iv) {J : ℝ} (hJ : J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv)) : 0 < J := by
  have hset := hC.2.2.2
  simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq] at hset
  have h1 : (0 : ℝ) < ((G2Num.L5.J0Q iv - G2Num.L5.hQ iv : ℤ) : ℝ) := by exact_mod_cast hset.2.2
  rw [Int.cast_sub, J0Q_castS8 iv hC.2.1.1.1, hQ_castS8 iv hC.2.1.1.2.1, ← sub_mul] at h1
  have := (mul_pos_iff_of_pos_right twoQ_pos).mp h1
  linarith [hJ.1]

theorem nl_get (iv : IvData) (s : ItSt) {k : ℕ} (hk : k < II + 2) :
    ((Array.range (II + 2)).map (fun i => vnorm (ctxOf iv) s.1[i]!))[k]! = vnorm (ctxOf iv) s.1[k]! := by
  simp [hk]

theorem ite_min (i : ℕ) (a : ℤ) :
    (if (min i (II + 1) == II + 1) = true then a else 0) = (if II + 1 ≤ i then a else 0) := by
  by_cases h : II + 1 ≤ i
  · rw [if_pos h, if_pos (by rw [min_eq_right h]; exact beq_self_eq_true _)]
  · rw [if_neg h, if_neg (by rw [min_eq_left (by omega), beq_iff_eq]; omega)]

/-! ### stage 13 -/

/-- **S13''** (C7) under HypC2 -/
theorem S13_c73_of (hK : KindNormFacts) (hrad : stmt_iter_rad) (hEnum : G2Num.Link.stmt_stRep_isEnum)
    (hS0 : stmt_S0_vtmv2) (hS5 : stmt_S5_schur3) (hS10 : stmt_S10_classes3) : stmt_S13_c73 := by
  intro iv hC2 hv J hJ i i'
  obtain ⟨s, data0, etav, av, amv, hs, h0, hd⟩ := verdict_some hv
  obtain ⟨-, -, -, hIt⟩ := hS10 iv hC2 hv s hs data0 h0 etav av amv hd
  obtain ⟨-, -, -, -, -, -, -, hneg, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hdy, hed⟩ := hrad iv hC2 hv s hs data0 h0
  have hI : InI iv (J - J0F iv) := inI_of_mem hC2.1 hJ
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  have hE : IsEnum iv.L (stE iv) := hEnum iv.L
  have hQp := twoQ_pos
  obtain ⟨hc5, hlam, -, hllo, -⟩ := s5_at3 hS5 hC2 hv hI
  rw [hJt] at hlam
  have hlh0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q :=
    (div_pos (by exact_mod_cast hllo 0 (by norm_num)) hQp).le.trans ((hlam 0 (by norm_num)).1.trans (hlam 0 (by norm_num)).2)
  obtain ⟨μL, φL, hμL, hL, hdL⟩ := hIt (J - J0F iv) hI i
  obtain ⟨μR, φR, hμR, hR, hdR⟩ := hIt (J - J0F iv) hI i'
  rw [hJt] at hdL hdR
  have nL := norm_emb_le hE hL hI
  have nR := norm_emb_le hE hR hI
  have dev : ∀ (j : ℕ) {μ : ℝ} {φ : ℝ → ℕ → ℝ},
      ‖embS 4 (stE iv) (vecAt (nSt iv) φ (J - J0F iv))‖ ≤ (vnorm (ctxOf iv) s.1[min j (II + 1)]! : ℝ) / 2 ^ Q →
      ‖μ • (Top 4 J ^ j) (bvec 4 J) - embS 4 (stE iv) (vecAt (nSt iv) φ (J - J0F iv))‖ ≤
        ((dyOf iv s data0 + (if II + 1 ≤ j then edOf iv s data0 else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ (J - J0F iv)‖ →
      ‖μ • (Top 4 J ^ j) (bvec 4 J) - embS 4 (stE iv) (vecAt (nSt iv) φ (J - J0F iv))‖ ≤
        (umul (dyOf iv s data0 + (if (min j (II + 1) == II + 1) = true then edOf iv s data0 else 0))
          (vnorm (ctxOf iv) s.1[min j (II + 1)]!) : ℝ) / 2 ^ Q := by
    intro j μ φ hv h
    rw [ite_min]
    rw [norm_embS hE] at hv
    have hδ : (0 : ℝ) ≤ ((dyOf iv s data0 + (if II + 1 ≤ j then edOf iv s data0 else 0) : ℤ) : ℝ) := by
      exact_mod_cast (by split <;> omega : 0 ≤ dyOf iv s data0 + (if II + 1 ≤ j then edOf iv s data0 else 0))
    exact h.trans ((mul_le_mul_of_nonneg_left hv (div_nonneg hδ hQp.le)).trans (umul_ge _ _))
  have dL' := dev i nL hdL
  have dR' := dev i' nR hdR
  have hshift : ∀ k < 4, ‖kOp kinds4[k]! J‖ ≤ lam 4 J 1 →
      TMMemAt (TM.addball (vdot (ctxOf iv) s.1[min i (II + 1)]! ((s.2.2.2[min i' (II + 1)]!)[k]!))
        (eC iv s data0 (min i (II + 1)) (min i' (II + 1)))) (J - J0F iv)
        (cR iv ^ 5 * Real.exp (-(kapR iv * (J - J0F iv))) *
          ⟪μL • (Top 4 J ^ i) (bvec 4 J), kOp kinds4[k]! J (μR • (Top 4 J ^ i') (bvec 4 J))⟫_ℝ) := by
    intro k hk hKk
    have kv := kind_val hC2.1 hE hS0 hC2.2.1 hC2.2.2 hL hR hI (by rw [hJt]; exact J_pos hC2.1 hJ) hk
    rw [← iter_MV hs (min_le_right i' (II + 1)), hJt] at kv
    have hr := kind_rad hc5.le dL' nL dR' nR ((mul_le_mul_of_nonneg_left hKk hc5.le).trans (hlam 0 (by norm_num)).2)
    have hm := memAt_addball kv (r := eC iv s data0 (min i (II + 1)) (min i' (II + 1))) (by
      rw [← le_div_iff₀ hQp]
      refine hr.trans ?_
      unfold eC
      simp only [nl_get iv s (show min i (II + 1) < II + 2 by omega), nl_get iv s (show min i' (II + 1) < II + 2 by omega)]
      refine (mul_le_mul_of_nonneg_left ?_ hlh0).trans (umul_ge _ _)
      have k1 := umul_ge (umul (dyOf iv s data0 + (if (min i (II + 1) == II + 1) = true then edOf iv s data0 else 0))
        (vnorm (ctxOf iv) s.1[min i (II + 1)]!)) (vnorm (ctxOf iv) s.1[min i' (II + 1)]! +
        umul (dyOf iv s data0 + (if (min i' (II + 1) == II + 1) = true then edOf iv s data0 else 0))
          (vnorm (ctxOf iv) s.1[min i' (II + 1)]!))
      have k2 := umul_ge (vnorm (ctxOf iv) s.1[min i (II + 1)]!)
        (umul (dyOf iv s data0 + (if (min i' (II + 1) == II + 1) = true then edOf iv s data0 else 0))
          (vnorm (ctxOf iv) s.1[min i' (II + 1)]!))
      push_cast at k1 k2 ⊢
      rw [add_div] at k1 ⊢
      linarith)
    have e : ∀ a b : ℝ, a + (b - a) = b := fun a b => by ring
    rw [e] at hm
    exact hm
  have m0 := hshift 0 (by norm_num) (hK J (J_pos hC2.1 hJ)).1
  have m1 := hshift 1 (by norm_num) (hK J (J_pos hC2.1 hJ)).2.1
  have m2 := hshift 2 (by norm_num) (hK J (J_pos hC2.1 hJ)).2.2.1
  have m3 := hshift 3 (by norm_num) (hK J (J_pos hC2.1 hJ)).2.2.2
  have hle := lower_div_le_at (f := cvC iv s data0 (min i (II + 1)) (min i' (II + 1)))
    (memAt_sub (memAt_mul m3 m0 hI) (memAt_mul m1 m2 hI) hI) hI
  have hneg' := negc_spec hneg (show min i (II + 1) < II + 2 by omega) (show min i' (II + 1) < II + 2 by omega)
  have hpos : (0 : ℝ) < (TM.lower (ctxOf iv) (cvC iv s data0 (min i (II + 1)) (min i' (II + 1))) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast hneg') hQp
  rw [show kOp kinds4[0]! J = Top 4 J from rfl, show kOp kinds4[1]! J = TX 4 J from rfl,
    show kOp kinds4[2]! J = TY 4 J from rfl, show kOp kinds4[3]! J = TXY 4 J from rfl] at hle
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
  have key : 0 < (cR iv ^ 5 * Real.exp (-(kapR iv * (J - J0F iv))) * μL * μR) ^ 2 * c7det 4 J i i' := by
    unfold c7det; exact lt_of_lt_of_le hpos (hle.trans (le_of_eq (by ring)))
  exact pos_of_mul_pos_right key (by positivity)

end G2Num.Cert5c

#check @G2Num.Cert5c.S13_c73_of
#print axioms G2Num.Cert5c.S13_c73_of
