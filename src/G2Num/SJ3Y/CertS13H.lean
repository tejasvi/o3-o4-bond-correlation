/- patched from CertS13H.lean 430be6bd with (2 replacements) -/
/- generated from G2Num.SJ4.CertS13H 2f2f66ec (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS13.lean 83d3e302 -/
/- patched from CertS13.lean 0fbd8aef with (17 replacements) -/
/- generated (mode s8b2sj4b) from CertS13.lean e689c775 -/
/-
G2NumX.CertS13 (kernel-only): stage 13 of cert_of_verdict for core 5c, model 4, (C7):
  S13_c73_of : KindNormFacts → stmt_iter_rad → stmt_stRep_isEnum → stmt_S0_vtmv2 → stmt_S5_schur3 → stmt_S10_classes3 →
    stmt_S13_c73.
For i, i' put iL = min i (II+1), iR = min i' (II+1). negcOf = 0 gives lower(cv) > 0 at (iL, iR); s.1 encloses μ T^i b up to the
relative radius dy (+ ed) (IterFacts); s.2.2.2[iR] is vtmv of the four kinds on s.1[iR] (iter_MV), and its dot product with s.1[iL]
holds c⁵e^{-κt} ⟨x̂, K ŷ⟩ (S0, hRecoupling4). With ‖K‖ ≤ λ1 (KindNormFacts), S5 and dy, ed ≥ 0 (stmt_iter_rad), the core's radius e
covers the move to c⁵e^{-κt} ⟨μ T^i b, K μ' T^i' b⟩, so lower(cv)/2^Q ≤ (c⁵e^{-κt} μ μ')² c7det.
-/
import G2Num.SJ3Y.CertS12bH
import G2Num.SJ3Y.CertS11cH
import G2S4a.KindNorm2

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-- the radii dy, ed of stage 10 are nonnegative (IterFacts bounds relatively, so it gives no sign when x̂ = 0) -/
def stmt_iter_rad : Prop :=
  ∀ iv : IvData, HypSJ iv → verdictOfB iv = true → ∀ s : ItSt, itOf iv = some s → ∀ data0 : Array CData,
    data0Of iv s = some data0 → 0 ≤ (s10Of iv s data0).dy ∧ 0 ≤ (s10Of iv s data0).ed

/-- the operator families of stage 0 and the iteration step of stage 8, under the core-5c mirror names -/
def PTOf (iv : IvData) : OpFam := (s0Of iv).PT
def BLOf (iv : IvData) : OpFam := (s0Of iv).BL
def iterStepOf (iv : IvData) (st : ItSt) (i : ℕ) : Option ItSt := iterStep (s0Of iv) (phi0S (s0Of iv) (s6Of iv)) st i

theorem verdict_some {iv : IvData} (hv : verdictOfB iv = true) : ∃ (s : ItSt) (data0 : Array CData) (etav av amv : Int),
    itOf iv = some s ∧ data0Of iv s = some data0 ∧ deepFoldOf iv s data0 = some (etav, av, amv) := by
  unfold verdictOfB at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := hv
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

theorem iterStep_spec {iv : IvData} {st st' : ItSt} {i : ℕ} (h : iterStepOf iv st i = some st') :
    ∃ x, st'.1 = st.1.push x ∧ st'.2.2.2 = st.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 st.1[i]!).1 := by
  unfold iterStepOf iterStep at h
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
    ∀ n (st : ItSt), (List.range' 0 n).foldlM (iterStepOf iv) st0 = some st →
      st.1.size = n + 1 ∧ st.2.2.2.size = n ∧
        ∀ j < n, st.2.2.2[j]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 st.1[j]!).1
  | 0, st, h => by
    simp only [List.range'_zero, List.foldlM_nil] at h
    cases h
    exact ⟨h1, h2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, st, h => by
    rw [List.range'_concat, List.foldlM_append] at h
    cases hst : (List.range' 0 n).foldlM (iterStepOf iv) st0 with
    | none => rw [hst] at h; exact absurd h (by simp)
    | some st' =>
      rw [hst] at h
      obtain ⟨s1, s2, s3⟩ := iter_inv iv st0 h1 h2 n st' hst
      change List.foldlM (iterStepOf iv) st' [0 + 1 * n] = some st at h
      simp only [List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul, bind_pure] at h
      obtain ⟨x, hx1, hx2⟩ := iterStep_spec h
      refine ⟨by rw [hx1, Array.size_push, s1], by rw [hx2, Array.size_push, s2], fun j hj => ?_⟩
      rw [hx1, hx2, push_get st'.1 x (by omega)]
      rcases Nat.lt_or_ge j n with hlt | hge
      · rw [push_get _ _ (by omega), s3 j hlt]
      · obtain rfl : j = n := by omega
        rw [← s2, push_last]

theorem iter_MV {iv : IvData} {s : ItSt} (hs : itOf iv = some s) {j : ℕ} (hj : j ≤ iv.II + 1) :
    s.2.2.2[j]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[j]!).1 := by
  have hII : (s0Of iv).II = iv.II := rfl
  unfold itOf iterS at hs
  rw [hII] at hs
  split at hs
  · exact absurd hs (by simp)
  · split at hs
    · exact absurd hs (by simp)
    · rename_i st hst
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨_, s2, s3⟩ := iter_inv iv _ rfl rfl (iv.II + 1) st hst
      rcases Nat.lt_or_ge j (iv.II + 1) with hlt | hge
      · show (st.2.2.2.push _)[j]! = _
        rw [push_get _ _ (by omega), s3 j hlt]
      · obtain rfl : j = iv.II + 1 := by omega
        show (st.2.2.2.push _)[iv.II + 1]! = _
        rw [← s2, push_last]
        rfl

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
def nlC (iv : IvData) (s : ItSt) : Array Int := (Array.range ((s0Of iv).II + 2)).map (fun i => vnorm (s0Of iv).c s.1[i]!)

def eC (iv : IvData) (s : ItSt) (data0 : Array CData) (iL iR : ℕ) : Int :=
  let dL := umul ((s10Of iv s data0).dy + (if iL == (s0Of iv).II + 1 then (s10Of iv s data0).ed else 0)) (nlC iv s)[iL]!
  let dR := umul ((s10Of iv s data0).dy + (if iR == (s0Of iv).II + 1 then (s10Of iv s data0).ed else 0)) (nlC iv s)[iR]!
  umul (s5Of iv).lhi[0]! (umul dL ((nlC iv s)[iR]! + dR) + umul (nlC iv s)[iL]! dR)

/-- the op-mode vertical tails of the four kinds (stage 5: epsVs for S, dTXs for TX and TY, dTXYs for TXY) -/
def vtlC (iv : IvData) : Array Int := #[(s5Of iv).epsVs, (s5Of iv).dTXs, (s5Of iv).dTXs, (s5Of iv).dTXYs]

/-- the (C7) minor at (iL, iR) -/
def cvC (iv : IvData) (s : ItSt) (data0 : Array CData) (iL iR : ℕ) : TM :=
  let v (k : Nat) : TM := TM.addball (vdot (s0Of iv).c s.1[iL]! ((s.2.2.2[iR]!)[k]!))
    (eC iv s data0 iL iR + umul (umul (vtlC iv)[k]! (nlC iv s)[iL]!) (nlC iv s)[iR]!)
  TM.mul (s0Of iv).c (v 3) (v 0) - TM.mul (s0Of iv).c (v 1) (v 2)

theorem le_ite_succ (p : Prop) [Decidable p] (a : ℕ) : a ≤ if p then a + 1 else a := by split <;> omega

theorem not_of_ite_succ {p : Prop} [Decidable p] (h : (if p then 0 + 1 else 0) = 0) : ¬ p := fun hp => by
  rw [if_pos hp] at h; omega

theorem negc_spec {iv : IvData} {s : ItSt} {data0 : Array CData} (h : negcOf iv s data0 = 0) {iL iR : ℕ}
    (hL : iL < (s0Of iv).II + 2) (hR : iR < (s0Of iv).II + 2) : 0 < TM.lower (s0Of iv).c (cvC iv s data0 iL iR) := by
  unfold negcOf negcS at h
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
def kOp (k : Kind) (J : ℝ) : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3) :=
  match k with
  | .S => Top 3 J
  | .TX => TX 3 J
  | .TY => TY 3 J
  | .TXY => TXY 3 J

/-- the kind with vertical labels at most A: K^{1/2} V^k_A K^{1/2} with the weights of the kind (G2S4a.Trunc7 vertC) -/
def kOpV (k : Kind) (J : ℝ) (A : ℕ) : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3) :=
  Khalf 3 J ∘L mop (mu3 3) (vertC 3 A (wA k J) (wB k J)) ∘L Khalf 3 J

/-- op mode (Lv = L): the replay matrix of a kind is the matrix of its vertically truncated operator -/
theorem MOp4_kind {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hR : hRecoupling3 sixjR three0R L) (hst : IsEnum L st) {J : ℝ}
    (hJ : 0 < J) (k : Kind) (i j : Fin m) :
    MOp3 sixjR three0R J L L (wA k J) (wB k J) st i j = ⟪eS3 (st i), kOpV k J L (eS3 (st j))⟫_ℝ := by
  rw [MOp3_eq_sandwich sixjR three0R hR hJ hst]
  rfl

/-- the vertical tail of a kind: the left sides of the S4 rows epsV (S), dTX (TX, TY) and dTXY (TXY) -/
def tailK (k : Kind) (J : ℝ) (A : ℕ) : ℝ :=
  match k with
  | .S => kConc 3 0 J ^ 3 * (ktail 3 J A * (2 * Real.exp J + ktail 3 J A))
  | .TX => kConc 3 0 J ^ 3 * (dktail 3 J A * (Real.exp J + ktail 3 J A) + Real.exp J * ktail 3 J A)
  | .TY => kConc 3 0 J ^ 3 * (dktail 3 J A * (Real.exp J + ktail 3 J A) + Real.exp J * ktail 3 J A)
  | .TXY => kConc 3 0 J ^ 3 * (dktail 3 J A * (2 * Real.exp J + dktail 3 J A))

/-- the full kind against its vertical truncation (G2S4a.Trunc7) -/
theorem norm_kOp_sub_le {J : ℝ} (hJ : 0 < J) (A : ℕ) (k : Kind) : ‖kOp k J - kOpV k J A‖ ≤ tailK k J A := by
  cases k
  · exact norm_Top_sub_vert_le (by norm_num) hJ A
  · exact norm_TX_sub_vert_le (by norm_num) hJ A
  · exact norm_TY_sub_vert_le (by norm_num) hJ A
  · exact norm_TXY_sub_vert_le (by norm_num) hJ A

/-- the deviation of a value from its vertically truncated value -/
theorem tail_dev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K KV : E →L[ℝ] E} {x y : E}
    {c5 tl a b vt : ℝ} (hc5 : 0 ≤ c5) (hKV : ‖K - KV‖ ≤ tl) (htv : c5 * tl ≤ vt) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |c5 * ⟪x, K y⟫_ℝ - c5 * ⟪x, KV y⟫_ℝ| ≤ vt * a * b := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hx
  have hb : 0 ≤ b := (norm_nonneg _).trans hy
  have e1 : c5 * ⟪x, K y⟫_ℝ - c5 * ⟪x, KV y⟫_ℝ = c5 * ⟪x, (K - KV) y⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right]; ring
  rw [e1, abs_mul, abs_of_nonneg hc5]
  have hcs : |⟪x, (K - KV) y⟫_ℝ| ≤ ‖x‖ * ‖(K - KV) y‖ := abs_real_inner_le_norm _ _
  have hop : ‖(K - KV) y‖ ≤ tl * b :=
    ((K - KV).le_opNorm y).trans (mul_le_mul hKV hy (norm_nonneg _) ((norm_nonneg _).trans hKV))
  calc c5 * |⟪x, (K - KV) y⟫_ℝ| ≤ c5 * (‖x‖ * ‖(K - KV) y‖) := mul_le_mul_of_nonneg_left hcs hc5
    _ ≤ c5 * (a * (tl * b)) := mul_le_mul_of_nonneg_left (mul_le_mul hx hop (norm_nonneg _) ha) hc5
    _ = (c5 * tl) * a * b := by ring
    _ ≤ vt * a * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htv ha) hb

theorem bil_embS {m : ℕ} (st : Fin m → Fin 3 → ℕ) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3))
    (M : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, M i j = ⟪eS3 (st i), Op (eS3 (st j))⟫_ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : ⟪embS3 st x, Op (embS3 st y)⟫_ℝ = ∑ i, x i * ∑ j, M i j * y j := by
  show ⟪embE (fun i => eS3 (st i)) x, Op (embE (fun i => eS3 (st i)) y)⟫_ℝ = _
  rw [inner_embE_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold embE
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, hent, mul_comm]

/-- the dot product of x with a kind applied to y holds c₊⁵e^{-κt} ⟨x̂, K^V ŷ⟩ at t (op mode: K^V = kOpV, Lv = L) -/
theorem kind_val {iv : IvData} (hH : HypSJ iv) (hE : IsEnum iv.L (stE iv)) (hS0 : stmt_S0_vtmv)
    {x y : VT} {φx φy : ℝ → ℕ → ℝ} (hx : VT.Encl ((s0Of iv).hq) x (nSt iv) φx)
    (hy : VT.Encl ((s0Of iv).hq) y (nSt iv) φy) {t : ℝ} (hI : InI iv t) (hJ : 0 < J0S3 iv + t) {q : ℕ} (hq : q < 4) :
    TMMemAt (vdot (ctxOf iv) x ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 y).1[q]!)) t
      (cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ⟪embS3 (stE iv) (vecAt (nSt iv) φx t),
        kOpV kinds4[q]! (J0S3 iv + t) iv.L (embS3 (stE iv) (vecAt (nSt iv) φy t))⟫_ℝ) := by
  have hw := hS0 iv hH kinds4 y φy hy q (by rw [show kinds4.size = 4 from rfl]; exact hq)
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, hval⟩ := memAt_of_encl (encl_vdot hx hw) hI
  refine ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, ?_⟩
  rw [← hval, bil_embS _ _ _ (MOp4_kind (hH.2.1 iv.L) hE hJ _), Finset.mul_sum, Finset.sum_range]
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

theorem kind_rad {U V xh yh : Lp ℝ 2 (mu3 3)} {K : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)} {c5 dL dR nL nR lh : ℝ}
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

/-- the scale and the op-mode tail constants of stage 5 (record level) -/
theorem schur_fields (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).sc = (r.cw * r.cw * r.cw * r.cw * r.cw * SI.pt (expPt (cdQ (SI.mag r.kap * r.hq))).hi).hi ∧
      (schurS r f lam5 g tc).epsVs = umul tc.epsV (schurS r f lam5 g tc).sc ∧
      (schurS r f lam5 g tc).dTXs = umul tc.dTX (schurS r f lam5 g tc).sc ∧
      (schurS r f lam5 g tc).dTXYs = umul tc.dTXY (schurS r f lam5 g tc).sc := by
  unfold schurS
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- the scale of stage 5 bounds c₊⁵ e^{-κ t} on the interval (c > 0) -/
theorem sc_ge {iv : IvData} (hcR : 0 < cR iv) {t : ℝ} (hI : InI iv t) :
    cP iv ^ 5 * Real.exp (-(kapR iv * t)) ≤ ((s5Of iv).sc : ℝ) / 2 ^ Q := by
  have hQp := twoQ_pos
  unfold s5Of
  rw [(schur_fields (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)).1]
  have hcw : (s0Of iv).cw.Mem (cR iv) := SI.mem_pt iv.cwQ
  have hp := SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul hcw hcw) hcw) hcw) hcw)
    (SI.mem_pt (expPt (cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq))).hi)
  have hhi := hp.2
  have hx := (mem_expPt (cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq))).2
  have hcd := le_cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq)
  have hmag : ((SI.mag (s0Of iv).kap : ℤ) : ℝ) = |(iv.kapQ : ℝ)| := by
    show ((((max iv.kapQ.natAbs iv.kapQ.natAbs : ℕ) : ℤ)) : ℝ) = _
    rw [max_self, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hI' : |t| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ) := hI
  have hcP : cP iv = cR iv := max_eq_left hcR.le
  rw [hcP]
  have hk1 : -(kapR iv * t) ≤ ((cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq) : ℤ) : ℝ) / 2 ^ Q := by
    have e1 : -(kapR iv * t) ≤ |kapR iv| * |t| := by
      rw [← abs_mul]; exact neg_le_abs _
    have e2 : |kapR iv| * |t| ≤ |kapR iv| * (((s0Of iv).hq : ℝ) / 2 ^ Q) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hQp).mpr hI') (abs_nonneg _)
    have e3 : |kapR iv| * (((s0Of iv).hq : ℝ) / 2 ^ Q) =
        (((SI.mag (s0Of iv).kap * (s0Of iv).hq : ℤ) : ℝ) / 2 ^ Q) / 2 ^ Q := by
      rw [Int.cast_mul, hmag]
      unfold kapR
      rw [abs_div, abs_of_pos hQp]
      ring
    have e4 : (((SI.mag (s0Of iv).kap * (s0Of iv).hq : ℤ) : ℝ) / 2 ^ Q) / 2 ^ Q ≤
        ((cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq) : ℤ) : ℝ) / 2 ^ Q := div_le_div_of_nonneg_right hcd hQp.le
    linarith
  have hexp : Real.exp (-(kapR iv * t)) ≤
      (((expPt (cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq))).hi : ℤ) : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQp]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk1) hQp.le).trans hx
  have h5 : 0 ≤ cR iv ^ 5 := pow_nonneg hcR.le 5
  rw [le_div_iff₀ hQp]
  calc cR iv ^ 5 * Real.exp (-(kapR iv * t)) * 2 ^ Q
      ≤ cR iv ^ 5 * ((((expPt (cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq))).hi : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp h5) hQp.le
    _ = cR iv * cR iv * cR iv * cR iv * cR iv *
          ((((expPt (cdQ (SI.mag (s0Of iv).kap * (s0Of iv).hq))).hi : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q := by ring
    _ ≤ _ := hhi

/-- the truncation constants of the stage are those of the S4 rows -/
theorem tcOf_eq (iv : IvData) : tcOf iv = G2Num.L5S3.tcOfS3 iv (s0Of iv).cf := rfl

/-- the vertical tail of each kind, scaled by c₊⁵ e^{-κ t}, is at most the tail constant of the stage (vtlC) -/
theorem tail_vtl (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) (hcR : 0 < cR iv) {t : ℝ}
    (hI : InI iv t) {k : ℕ} (hk : k < 4) :
    cP iv ^ 5 * Real.exp (-(kapR iv * t)) * tailK kinds4[k]! (J0S3 iv + t) iv.L ≤ ((vtlC iv)[k]! : ℝ) / 2 ^ Q := by
  have hQp := twoQ_pos
  have hHS : G2Num.L5S3.HypS3 iv (s0Of iv).cf := M.hyp4_of_hypC iv (BS0.hypC_of iv hH)
  have htc : (G2Num.L5S3.tcOfS3 iv (s0Of iv).cf).ok = true := by rw [← tcOf_eq]; exact htr
  have hJI : J0S3 iv + t ∈ G2Num.L5S3.IvlS3 iv := by
    have hE : iv.hExp ≤ Q := (S0b.setup_facts iv hH.2.2.1).2.1
    have h1 : |t| * 2 ^ Q ≤ G2Num.LinkS3c.hS3 iv * 2 ^ Q := by rw [← hQ_castS8 iv hE]; exact hI
    have h2 : |t| ≤ G2Num.LinkS3c.hS3 iv := le_of_mul_le_mul_right h1 hQp
    obtain ⟨h3, h4⟩ := abs_le.mp h2
    exact ⟨by linarith, by linarith⟩
  have hJ0 : 0 < J0S3 iv + t := S0b.InI_pos iv hH hI
  have hsc := sc_ge hcR hI
  have hc5 : 0 ≤ cP iv ^ 5 * Real.exp (-(kapR iv * t)) := by
    have : 0 ≤ cP iv := le_max_right _ _
    positivity
  have hk0 : 0 ≤ kConc 3 0 (J0S3 iv + t) ^ 3 := pow_nonneg (kConc_nonneg' (by norm_num) 0 hJ0.le) 3
  have hta := ktail_nonneg (N := 3) (by norm_num) (J0S3 iv + t) iv.L
  have htd := dktail_nonneg (N := 3) (by norm_num) (J0S3 iv + t) iv.L
  have hex := (Real.exp_pos (J0S3 iv + t)).le
  obtain ⟨-, he, hx, hxy⟩ := schur_fields (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)
  rw [tcOf_eq] at he hx hxy
  have key : ∀ T : ℤ, 0 ≤ tailK kinds4[k]! (J0S3 iv + t) iv.L → tailK kinds4[k]! (J0S3 iv + t) iv.L ≤ (T : ℝ) / 2 ^ Q →
      (vtlC iv)[k]! = umul T (s5Of iv).sc →
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * tailK kinds4[k]! (J0S3 iv + t) iv.L ≤ ((vtlC iv)[k]! : ℝ) / 2 ^ Q := by
    intro T h0 hT hv
    rw [hv]
    calc cP iv ^ 5 * Real.exp (-(kapR iv * t)) * tailK kinds4[k]! (J0S3 iv + t) iv.L
        ≤ cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ((T : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_left hT hc5
      _ ≤ ((s5Of iv).sc : ℝ) / 2 ^ Q * ((T : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_right hsc (h0.trans hT)
      _ = ((T : ℝ) / 2 ^ Q) * (((s5Of iv).sc : ℝ) / 2 ^ Q) := by ring
      _ ≤ (umul T (s5Of iv).sc : ℝ) / 2 ^ Q := umul_ge _ _
  interval_cases k
  · exact key _ (mul_nonneg hk0 (mul_nonneg hta (add_nonneg (by positivity) hta))) (h4.2.2.2.2.1 iv _ hHS htc _ hJI) he
  · exact key _ (mul_nonneg hk0 (add_nonneg (mul_nonneg htd (add_nonneg hex hta)) (mul_nonneg hex hta)))
      (h4.2.2.2.2.2.1 iv _ hHS htc _ hJI) hx
  · exact key _ (mul_nonneg hk0 (add_nonneg (mul_nonneg htd (add_nonneg hex hta)) (mul_nonneg hex hta)))
      (h4.2.2.2.2.2.1 iv _ hHS htc _ hJI) hx
  · exact key _ (mul_nonneg hk0 (mul_nonneg htd (add_nonneg (by positivity) htd))) (h4.2.2.2.2.2.2.1 iv _ hHS htc _ hJI) hxy

/-- an addball shifted value through an intermediate value -/
theorem memAt_shift2 {f : TM} {t v w m : ℝ} {r1 r2 : ℤ} (hf : TMMemAt f t v) (h1 : |w - m| ≤ (r1 : ℝ) / 2 ^ Q)
    (h2 : |m - v| ≤ (r2 : ℝ) / 2 ^ Q) : TMMemAt (TM.addball f (r1 + r2)) t w := by
  have hc : |w - v| * 2 ^ Q ≤ ((r1 + r2 : ℤ) : ℝ) := by
    rw [← le_div_iff₀ twoQ_pos, Int.cast_add, add_div]
    calc |w - v| = |(w - m) + (m - v)| := by ring_nf
      _ ≤ |w - m| + |m - v| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  have h := memAt_addball hf hc
  rwa [show v + (w - v) = w by ring] at h

theorem J_pos {iv : IvData} (hH : HypSJ iv) {J : ℝ} (hJ : J ∈ Set.Icc (J0S3 iv - hS3 iv) (J0S3 iv + hS3 iv)) : 0 < J := by
  have h := S0b.InI_pos iv hH (inI_of_mem hH hJ)
  rwa [show J0S3 iv + (J - J0S3 iv) = J by ring] at h

theorem nl_get (iv : IvData) (s : ItSt) {k : ℕ} (hk : k < (s0Of iv).II + 2) :
    (nlC iv s)[k]! = vnorm (s0Of iv).c s.1[k]! := by
  unfold nlC
  simp [hk]

theorem ite_min (iv : IvData) (i : ℕ) (a : ℤ) :
    (if (min i (iv.II + 1) == (s0Of iv).II + 1) = true then a else 0) = (if iv.II + 1 ≤ i then a else 0) := by
  have hII : (s0Of iv).II = iv.II := rfl
  rw [hII]
  by_cases h : iv.II + 1 ≤ i
  · rw [if_pos h, if_pos (by rw [min_eq_right h]; exact beq_self_eq_true _)]
  · rw [if_neg h, if_neg (by rw [min_eq_left (by omega), beq_iff_eq]; omega)]

/-! ### stage 13 -/

/-- **S13** (C7) for the small-J core c, op mode: the route of S13_c73_of (the products MV of the iteration,
IterFacts, KindNormFacts, S5) plus the vertical tails of the four kinds, which the staged negc radius carries (G2S4a.Trunc7
bounds them; the S4 rows epsV, dTX, dTXY and the scale of stage 5 turn the bounds into vtlC); XOK_SJ is passed to S5 and S10 -/
theorem S13_holds (hK : KindNormFacts3) (hrad : stmt_iter_rad) (hEnum : stmt_stE_isEnum3)
    (hS0 : stmt_S0_vtmv) (hS4 : stmt_S4_L5) (hS5 : stmt_S5_schur4) (hS10 : stmt_S10_classes3) : stmt_S13_c7 := by
  intro iv hH hX hv J hJ i i'
  obtain ⟨s, data0, etav, av, amv, hs, h0, hd⟩ := verdict_some hv
  obtain ⟨-, -, -, hIt⟩ := hS10 iv hH hX hv s hs data0 h0 etav av amv hd
  obtain ⟨-, -, -, -, -, -, -, hneg, -⟩ := verdict_inner hv hs h0 hd
  obtain ⟨hdy, hed⟩ := hrad iv hH hv s hs data0 h0
  obtain ⟨-, -, -, htr, -, -, -, -, -⟩ := verdict_parts hv
  have hI : InI iv (J - J0S3 iv) := inI_of_mem hH hJ
  have hJt : J0S3 iv + (J - J0S3 iv) = J := by ring
  have hJp : 0 < J := J_pos hH hJ
  have hE : IsEnum iv.L (stE iv) := stE_isEnum hEnum iv
  have hQp := twoQ_pos
  have hII : (s0Of iv).II = iv.II := rfl
  obtain ⟨hc5, hlam, -, hllo, -⟩ := s5_at3 hS5 hH hX hv hI
  rw [hJt] at hlam
  have hcR : 0 < cR iv := by
    by_contra hn
    push_neg at hn
    have h0' : cP iv = 0 := max_eq_right hn
    rw [h0'] at hc5
    simp at hc5
  have hlhe : lhiOf iv 0 = (s5Of iv).lhi[0]! := congrFun (congrFun lhiOf_fn iv) 0
  have hlh0 : (0 : ℝ) ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q :=
    (div_pos (by exact_mod_cast hllo 0 (by norm_num)) hQp).le.trans ((hlam 0 (by norm_num)).1.trans (hlam 0 (by norm_num)).2)
  obtain ⟨μL, φL, hμL, hL, hdL⟩ := hIt (J - J0S3 iv) hI i
  obtain ⟨μR, φR, hμR, hR, hdR⟩ := hIt (J - J0S3 iv) hI i'
  rw [hJt] at hdL hdR
  have nL : ‖embS3 (stE iv) (vecAt (nSt iv) φL (J - J0S3 iv))‖ ≤
      (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]! : ℝ) / 2 ^ Q := norm_emb_le (hH.2.1 iv.L) hE hL hI
  have nR : ‖embS3 (stE iv) (vecAt (nSt iv) φR (J - J0S3 iv))‖ ≤
      (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]! : ℝ) / 2 ^ Q := norm_emb_le (hH.2.1 iv.L) hE hR hI
  have dev : ∀ (j : ℕ) {μ : ℝ} {φ : ℝ → ℕ → ℝ},
      ‖embS3 (stE iv) (vecAt (nSt iv) φ (J - J0S3 iv))‖ ≤ (vnorm (s0Of iv).c s.1[min j (iv.II + 1)]! : ℝ) / 2 ^ Q →
      ‖μ • (Top 3 J ^ j) (bvec 3 J) - embS3 (stE iv) (vecAt (nSt iv) φ (J - J0S3 iv))‖ ≤
        (((s10Of iv s data0).dy + (if iv.II + 1 ≤ j then (s10Of iv s data0).ed else 0) : ℤ) : ℝ) / 2 ^ Q *
          ‖vecAt (nSt iv) φ (J - J0S3 iv)‖ →
      ‖μ • (Top 3 J ^ j) (bvec 3 J) - embS3 (stE iv) (vecAt (nSt iv) φ (J - J0S3 iv))‖ ≤
        (umul ((s10Of iv s data0).dy +
            (if (min j (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
          (vnorm (s0Of iv).c s.1[min j (iv.II + 1)]!) : ℝ) / 2 ^ Q := by
    intro j μ φ hv h
    rw [ite_min iv]
    rw [norm_embS3 sixjR three0R (hH.2.1 iv.L) hE] at hv
    have hδ : (0 : ℝ) ≤ (((s10Of iv s data0).dy + (if iv.II + 1 ≤ j then (s10Of iv s data0).ed else 0) : ℤ) : ℝ) := by
      exact_mod_cast (by split <;> omega :
        0 ≤ (s10Of iv s data0).dy + (if iv.II + 1 ≤ j then (s10Of iv s data0).ed else 0))
    exact h.trans ((mul_le_mul_of_nonneg_left hv (div_nonneg hδ hQp.le)).trans (umul_ge _ _))
  have dL' := dev i nL hdL
  have dR' := dev i' nR hdR
  have hkL : min i (iv.II + 1) < (s0Of iv).II + 2 := by rw [hII]; omega
  have hkR : min i' (iv.II + 1) < (s0Of iv).II + 2 := by rw [hII]; omega
  have hnr0 : (0 : ℝ) ≤ (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]! : ℝ) / 2 ^ Q := (norm_nonneg _).trans nR
  have hshift : ∀ k < 4, ‖kOp kinds4[k]! J‖ ≤ lam 3 J 1 →
      TMMemAt (TM.addball (vdot (s0Of iv).c s.1[min i (iv.II + 1)]! ((s.2.2.2[min i' (iv.II + 1)]!)[k]!))
        (eC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1)) +
          umul (umul (vtlC iv)[k]! (nlC iv s)[min i (iv.II + 1)]!) (nlC iv s)[min i' (iv.II + 1)]!)) (J - J0S3 iv)
        (cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) *
          ⟪μL • (Top 3 J ^ i) (bvec 3 J), kOp kinds4[k]! J (μR • (Top 3 J ^ i') (bvec 3 J))⟫_ℝ) := by
    intro k hk hKk
    have kv := kind_val hH hE hS0 hL hR hI (by rw [hJt]; exact hJp) hk
    rw [← iter_MV hs (min_le_right i' (iv.II + 1)), hJt] at kv
    have hr := kind_rad hc5.le dL' nL dR' nR ((mul_le_mul_of_nonneg_left hKk hc5.le).trans (hlam 0 (by norm_num)).2)
    rw [hlhe] at hr
    have htv := tail_vtl hS4 hH htr hcR hI hk
    rw [hJt] at htv
    have htl := tail_dev hc5.le (norm_kOp_sub_le hJp iv.L kinds4[k]!) htv nL nR
    have hrad1 := le_trans hr (show _ ≤ (eC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1)) : ℝ) / 2 ^ Q from by
      unfold eC
      simp only [nl_get iv s hkL, nl_get iv s hkR]
      rw [hlhe] at hlh0
      refine (mul_le_mul_of_nonneg_left ?_ hlh0).trans (umul_ge _ _)
      have k1 := umul_ge (umul ((s10Of iv s data0).dy +
          (if (min i (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
        (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!)) (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]! +
        umul ((s10Of iv s data0).dy +
          (if (min i' (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
          (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]!))
      have k2 := umul_ge (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!)
        (umul ((s10Of iv s data0).dy +
          (if (min i' (iv.II + 1) == (s0Of iv).II + 1) = true then (s10Of iv s data0).ed else 0))
          (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]!))
      push_cast at k1 k2 ⊢
      rw [add_div] at k1 ⊢
      linarith)
    have htl' := le_trans htl (show _ ≤ (umul (umul (vtlC iv)[k]! (nlC iv s)[min i (iv.II + 1)]!)
        (nlC iv s)[min i' (iv.II + 1)]! : ℝ) / 2 ^ Q from by
      rw [nl_get iv s hkL, nl_get iv s hkR]
      have u1 := umul_ge (vtlC iv)[k]! (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!)
      have u2 := umul_ge (umul (vtlC iv)[k]! (vnorm (s0Of iv).c s.1[min i (iv.II + 1)]!))
        (vnorm (s0Of iv).c s.1[min i' (iv.II + 1)]!)
      exact (mul_le_mul_of_nonneg_right u1 hnr0).trans u2)
    exact memAt_shift2 kv hrad1 htl'
  have m0 := hshift 0 (by norm_num) (hK J hJp).1
  have m1 := hshift 1 (by norm_num) (hK J hJp).2.1
  have m2 := hshift 2 (by norm_num) (hK J hJp).2.2.1
  have m3 := hshift 3 (by norm_num) (hK J hJp).2.2.2
  have hle := lower_div_le_at (f := cvC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1)))
    (memAt_sub (memAt_mul m3 m0 hI) (memAt_mul m1 m2 hI) hI) hI
  have hneg' := negc_spec hneg hkL hkR
  have hpos : (0 : ℝ) < (TM.lower (ctxOf iv) (cvC iv s data0 (min i (iv.II + 1)) (min i' (iv.II + 1))) : ℝ) / 2 ^ Q :=
    div_pos (by exact_mod_cast hneg') hQp
  rw [show kOp kinds4[0]! J = Top 3 J from rfl, show kOp kinds4[1]! J = TX 3 J from rfl,
    show kOp kinds4[2]! J = TY 3 J from rfl, show kOp kinds4[3]! J = TXY 3 J from rfl] at hle
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
  have key : 0 < (cP iv ^ 5 * Real.exp (-(kapR iv * (J - J0S3 iv))) * μL * μR) ^ 2 * c7det 3 J i i' := by
    unfold c7det; exact lt_of_lt_of_le hpos (hle.trans (le_of_eq (by ring)))
  exact pos_of_mul_pos_right key (by positivity)

end G2Num.CertSJ3Y.P14

#check @G2Num.CertSJ3Y.P14.S13_holds
#print axioms G2Num.CertSJ3Y.P14.S13_holds
