/- generated from G2SJ3.S8TruncS c8525b33 -/
/-
G2SJ3.S8TruncS (small-J S10 port, stage S8 part 4): the truncation recursion for the op-mode cut step and the core's
trel (op form). The bound sequence truncE and its lemmas are my N = 3 G2Num.S3S8Trunc/S3S8Model text (5e6ed4c4-family, the frozen set);
trunc_recY is trunc_recN with the cut step given as a vector y_i (x_{i+1} = m_i y_i, ⟨φS, y_i⟩ = λS ⟨φS, x_i⟩,
‖S x_i - y_i‖ ≤ b_i ⟨φS, x_i⟩) in place of m_i P S x_i. trel of the small-J stage 10 (classTruncS, symbolic arguments through
IR.s3_ct_fields): trelA = (ii ρ^(ii-1) (epsVs + cQs)/llo_0 (1 + eps0)).hi with ii = II + 2 and trelB = (ρ^ii Qb ebs/u0b).hi,
and the closed form of truncE at II + 2 with the constant step c = (epsVs + cQs)(1 + eps0)/llo_0 lies below trel.
-/
import G2SJ.S8OpRS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

theorem s3_umul_ge (a b : ℤ) : (a : ℝ) * b / 2 ^ Q ≤ (umul a b : ℝ) := by
  have := le_cdQ (a * b); push_cast at this; exact this

/-! ### the bound sequence -/

/-- E_0 = E0, E_{i+1} = ρ E_i + c_i -/
def truncE (ρ E0 : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => E0
  | i + 1 => ρ * truncE ρ E0 c i + c i

theorem truncE_nonneg {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) :
    ∀ i, 0 ≤ truncE ρ E0 c i
  | 0 => hE
  | i + 1 => by
    show 0 ≤ ρ * truncE ρ E0 c i + c i
    have h1 := truncE_nonneg hρ hE hc i
    have h2 := hc i
    positivity

theorem truncE_succ_ge {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 1 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) (i : ℕ) :
    truncE ρ E0 c i ≤ truncE ρ E0 c (i + 1) := by
  show truncE ρ E0 c i ≤ ρ * truncE ρ E0 c i + c i
  have h0 := truncE_nonneg (ρ := ρ) (by linarith) hE hc i
  have h1 := hc i
  have h2 : truncE ρ E0 c i ≤ ρ * truncE ρ E0 c i := le_mul_of_one_le_left h0 hρ
  linarith

theorem truncE_mono {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 1 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) {i : ℕ} :
    ∀ k, i ≤ k → truncE ρ E0 c i ≤ truncE ρ E0 c k
  | 0, hik => by rw [show i = 0 by omega]
  | k + 1, hik => by
    rcases Nat.lt_or_eq_of_le hik with h | h
    · exact le_trans (truncE_mono hρ hE hc k (by omega)) (truncE_succ_ge hρ hE hc k)
    · rw [h]

theorem truncE_le {ρ ρ' E0 E0' : ℝ} {c c' : ℕ → ℝ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hE : 0 ≤ E0) (hEE : E0 ≤ E0')
    (hc : ∀ j, 0 ≤ c j) (hcc : ∀ j, c j ≤ c' j) : ∀ i, truncE ρ E0 c i ≤ truncE ρ' E0' c' i
  | 0 => hEE
  | i + 1 => by
    show ρ * truncE ρ E0 c i + c i ≤ ρ' * truncE ρ' E0' c' i + c' i
    have h1 := truncE_le hρ hρρ hE hEE hc hcc i
    have h2 := truncE_nonneg hρ hE hc i
    have h3 := hcc i
    have h4 : ρ * truncE ρ E0 c i ≤ ρ' * truncE ρ' E0' c' i := mul_le_mul hρρ h1 h2 (le_trans hρ hρρ)
    linarith

theorem truncE_closed (ρ E0 : ℝ) (c : ℕ → ℝ) :
    ∀ i, truncE ρ E0 c i = ρ ^ i * E0 + ∑ j ∈ Finset.range i, ρ ^ (i - 1 - j) * c j
  | 0 => by simp [truncE]
  | i + 1 => by
    rw [show truncE ρ E0 c (i + 1) = ρ * truncE ρ E0 c i + c i from rfl, truncE_closed ρ E0 c i, Finset.sum_range_succ,
      mul_add, Finset.mul_sum]
    have h : ∑ j ∈ Finset.range i, ρ * (ρ ^ (i - 1 - j) * c j) = ∑ j ∈ Finset.range i, ρ ^ (i + 1 - 1 - j) * c j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show i + 1 - 1 - j = (i - 1 - j) + 1 by omega, pow_succ]; ring
    rw [h, show i + 1 - 1 - i = 0 by omega, pow_zero, one_mul, pow_succ]; ring

theorem truncE_congr {ρ E0 : ℝ} {c c' : ℕ → ℝ} : ∀ i, (∀ j < i, c j = c' j) → truncE ρ E0 c i = truncE ρ E0 c' i
  | 0, _ => rfl
  | i + 1, h => by
    show ρ * truncE ρ E0 c i + c i = ρ * truncE ρ E0 c' i + c' i
    rw [truncE_congr i (fun j hj => h j (by omega)), h i (by omega)]


/-! ### the truncation recursion with the cut step as a vector -/

theorem trunc_recY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →L[ℝ] E) (φS : E) {lamT lamS ρ : ℝ} (m : ℕ → ℝ) (X x y : ℕ → E) (b : ℕ → ℝ) (N : ℕ)
    (hlamS : 0 < lamS) (hlamT : 0 ≤ lamT) (hρ : lamT ≤ ρ * lamS) (hT : ∀ v, ‖S v‖ ≤ lamT * ‖v‖)
    (hm : ∀ i < N, 0 < m i) (hX : ∀ i < N, X (i + 1) = m i • S (X i))
    (hx : ∀ i < N, x (i + 1) = m i • y i)
    (hu : ∀ i < N, ⟪φS, y i⟫_ℝ = lamS * ⟪φS, x i⟫_ℝ) (hu0 : 0 < ⟪φS, x 0⟫_ℝ)
    (hb : ∀ i < N, ‖S (x i) - y i‖ ≤ b i * ⟪φS, x i⟫_ℝ) :
    ∀ i ≤ N, 0 < ⟪φS, x i⟫_ℝ ∧
      ‖X i - x i‖ ≤ truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamS) i * ⟪φS, x i⟫_ℝ := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hu0, ?_⟩
    show ‖X 0 - x 0‖ ≤ ‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ * ⟪φS, x 0⟫_ℝ
    rw [div_mul_cancel₀ _ hu0.ne']
  | succ i ih =>
    intro hi
    obtain ⟨hui, hDi⟩ := ih (by omega)
    have hi' : i < N := by omega
    set u := ⟪φS, x i⟫_ℝ with hu'
    set Ei := truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamS) i with hEi
    have hmi := hm i hi'
    have hui1 : ⟪φS, x (i + 1)⟫_ℝ = m i * lamS * u := by rw [hx i hi', real_inner_smul_right, hu i hi']; ring
    have hpos : 0 < ⟪φS, x (i + 1)⟫_ℝ := by rw [hui1]; positivity
    refine ⟨hpos, ?_⟩
    have hD : X (i + 1) - x (i + 1) = m i • (S (X i - x i) + (S (x i) - y i)) := by
      rw [hX i hi', hx i hi', map_sub, smul_add, smul_sub, smul_sub]; abel
    have hEu : 0 ≤ Ei * u := le_trans (norm_nonneg _) hDi
    have h1 : ‖S (X i - x i) + (S (x i) - y i)‖ ≤ lamT * (Ei * u) + b i * u :=
      le_trans (norm_add_le _ _) (add_le_add (le_trans (hT _) (mul_le_mul_of_nonneg_left hDi hlamT)) (hb i hi'))
    have h2 : lamT * (Ei * u) ≤ ρ * lamS * (Ei * u) := mul_le_mul_of_nonneg_right hρ hEu
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hmi, hui1]
    show m i * ‖S (X i - x i) + (S (x i) - y i)‖ ≤ (ρ * Ei + b i / lamS) * (m i * lamS * u)
    have e : (ρ * Ei + b i / lamS) * (m i * lamS * u) = m i * (ρ * lamS * (Ei * u) + b i * u) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hmi.le

/-! ### the core's powers of ρ -/

theorem arr_range_foldl {β : Type} (f : β → ℕ → β) (b : β) (n : ℕ) :
    (Array.range n).foldl f b = (List.range n).foldl f b := by
  rw [← Array.foldl_toList, Array.toList_range]

/-- ρ^k of stage 10 (rhoPow of classTruncS) -/
def rhoPowOf (iv : IvData) (k : ℕ) : Int := IR.s3_powC (rhoOf iv) k

theorem rhoPow_succ (iv : IvData) (k : ℕ) : rhoPowOf iv (k + 1) = umul (rhoPowOf iv k) (rhoOf iv) := by
  unfold rhoPowOf IR.s3_powC; rw [arr_range_foldl, arr_range_foldl, List.range_succ, List.foldl_append]; rfl

theorem rhoPow_ge (iv : IvData) (hr : 0 ≤ (rhoOf iv : ℝ)) :
    ∀ k, ((rhoOf iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q ≤ (rhoPowOf iv k : ℝ)
  | 0 => by unfold rhoPowOf IR.s3_powC; rw [arr_range_foldl]; simp [SQ_cast]
  | k + 1 => by
    rw [rhoPow_succ]
    have ih := rhoPow_ge iv hr k
    have h := s3_umul_ge (rhoPowOf iv k) (rhoOf iv)
    have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
    calc ((rhoOf iv : ℝ) / 2 ^ Q) ^ (k + 1) * 2 ^ Q = (((rhoOf iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q) * (rhoOf iv : ℝ) / 2 ^ Q := by
          rw [pow_succ]; field_simp
      _ ≤ (rhoPowOf iv k : ℝ) * (rhoOf iv : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h

/-! ### trel of stage 10 (op form) -/

/-- eps(0), the e^{|kb| h} bound, u0(b), trelA, trelB and trel of the stage-10 record -/
def eps0Of (data : Array CData) : Int := data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0
def ebsOf (iv : IvData) : Int := (expPt (cdQ (SI.mag (s0Of iv).kb * (s0Of iv).hq))).hi
def u0bOf (iv : IvData) : Int :=
  TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOf iv))
def trelAOf (iv : IvData) (data : Array CData) : Int :=
  (SI.smulN ((iv.II + 2 : ℕ) : Int) (SI.pt (rhoPowOf iv (iv.II + 2 - 1))) * (SI.pt (epsVsOf iv) + SI.pt (cQsOf iv)) /
    SI.pt (lloOf iv 0) * (SI.one + SI.pt (eps0Of data))).hi
def trelBOf (iv : IvData) : Int :=
  (SI.pt (umul (umul (rhoPowOf iv (iv.II + 2)) (tcOf iv).Qb) (ebsOf iv)) / SI.pt (u0bOf iv)).hi
def trelOf (iv : IvData) (_s : ItSt) (data : Array CData) : Int := trelAOf iv data + trelBOf iv

theorem s3_ct_u0b {r : R0} {tc : TC} {s5 : R5} {a : R6} {b : R7} {s : ItSt} {data0 : Array CData} {t : R10}
    (ht : t = classTruncS r tc s5 a b s data0) :
    t.u0b = TM.lower r.c (vdot r.c (phi0S r a) b.bvt) - umul (umul sq2C a.theta[0]!) (vnorm r.c b.bvt) := by
  subst ht
  unfold classTruncS
  rfl

theorem trelOf_eq (iv : IvData) (s : ItSt) (data0 : Array CData) :
    trelOf iv s data0 = trelAOf iv data0 + trelBOf iv := rfl

/-- the record's trel is the formula (symbolic arguments through IR.s3_ct_fields) -/
theorem trel_eq (iv : IvData) (s : ItSt) (data0 : Array CData) : (s10Of iv s data0).trel = trelOf iv s data0 := by
  obtain ⟨f0, -, -, -, -, ft⟩ := IR.s3_ct_fields (r := s0Of iv) (tc := tcOf iv) (s5 := s5Of iv) (a := s6Of iv)
    (b := s7Of iv) (s := s) (data0 := data0) (t := s10Of iv s data0) rfl
  have fu := s3_ct_u0b (r := s0Of iv) (tc := tcOf iv) (s5 := s5Of iv) (a := s6Of iv) (b := s7Of iv) (s := s)
    (data0 := data0) (t := s10Of iv s data0) rfl
  rw [ft, f0, fu]
  rfl

theorem s3_eps0_eq (iv : IvData) (s : ItSt) (data0 : Array CData) : (s10Of iv s data0).eps0 = eps0Of data0 :=
  (IR.s3_ct_fields (r := s0Of iv) (tc := tcOf iv) (s5 := s5Of iv) (a := s6Of iv) (b := s7Of iv) (s := s)
    (data0 := data0) (t := s10Of iv s data0) rfl).1

theorem s3_u0b_eq (iv : IvData) (s : ItSt) (data0 : Array CData) : (s10Of iv s data0).u0b = u0bOf iv :=
  s3_ct_u0b (r := s0Of iv) (tc := tcOf iv) (s5 := s5Of iv) (a := s6Of iv) (b := s7Of iv) (s := s) (data0 := data0)
    (t := s10Of iv s data0) rfl

/-- **trel bounds the closed form of E at II + 2** (constant step c = (epsVs + cQs)(1 + eps0)/llo_0) -/
theorem trel_ge (iv : IvData) (s : ItSt) (data0 : Array CData) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOf iv)
    (hr1 : 1 ≤ (rhoOf iv : ℝ) / 2 ^ Q) (hQb : 0 ≤ ((tcOf iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ))
    (hec : 0 ≤ (epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) (he0 : 0 ≤ (eps0Of data0 : ℝ) / 2 ^ Q) :
    truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
      (fun _ => ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
        ((lloOf iv 0 : ℝ) / 2 ^ Q)) (iv.II + 2) ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hub : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  set ρ' := (rhoOf iv : ℝ) / 2 ^ Q with hρ'
  have hρ0 : 0 ≤ ρ' := by linarith
  have hr : 0 ≤ (rhoOf iv : ℝ) := by have := mul_nonneg hρ0 hQ0.le; rwa [hρ', div_mul_cancel₀ _ hQ0.ne'] at this
  set C := ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
    ((lloOf iv 0 : ℝ) / 2 ^ Q) with hC
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg hec (by linarith)) hl.le
  rw [truncE_closed, trelOf_eq, Int.cast_add, add_div]
  -- the sum: Σ_{j < ii} ρ^(ii-1-j) C ≤ ii ρ^(ii-1) C ≤ trelA/2^Q
  have hsum : ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1 - j) * C ≤ ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * C) := by
    calc ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1 - j) * C ≤ ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1) * C :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 (by omega)) hC0
      _ = ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * C) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hA : ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * C) ≤ (trelAOf iv data0 : ℝ) / 2 ^ Q := by
    have hm := (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_smulN ((iv.II + 2 : ℕ) : Int)
      (SI.mem_pt (rhoPowOf iv (iv.II + 2 - 1)))) (SI.mem_add (SI.mem_pt (epsVsOf iv)) (SI.mem_pt (cQsOf iv))))
      (SI.mem_pt (lloOf iv 0)) (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hllo)))
      (SI.mem_add mem_one' (SI.mem_pt (eps0Of data0)))).2
    have hP := rhoPow_ge iv hr (iv.II + 2 - 1)
    have hP' : ρ' ^ (iv.II + 2 - 1) ≤ (rhoPowOf iv (iv.II + 2 - 1) : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hP
    unfold trelAOf
    rw [le_div_iff₀ hQ0]
    refine le_trans ?_ hm
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    have hn0 : (0 : ℝ) ≤ (((iv.II + 2 : ℕ) : ℤ) : ℝ) := by positivity
    have e1 : (((iv.II + 2 : ℕ) : ℤ) : ℝ) = ((iv.II + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at hn0 ⊢
    rw [hC]
    have hq : 0 ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) := by linarith
    have hk : 0 ≤ ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
        ((lloOf iv 0 : ℝ) / 2 ^ Q) := hC0
    calc ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * (((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) *
          (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q)))
        ≤ ((iv.II + 2 : ℕ) : ℝ) * ((rhoPowOf iv (iv.II + 2 - 1) : ℝ) / 2 ^ Q * (((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) *
          (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q))) := by
          apply mul_le_mul_of_nonneg_left _ hn0
          exact mul_le_mul_of_nonneg_right hP' hk
      _ = _ := by ring
  -- trelB
  have hB : ρ' ^ (iv.II + 2) * (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) ≤ (trelBOf iv : ℝ) / 2 ^ Q := by
    set w : ℤ := umul (umul (rhoPowOf iv (iv.II + 2)) (tcOf iv).Qb) (ebsOf iv) with hw
    have h := (SI.mem_div (SI.mem_pt w) (SI.mem_pt (u0bOf iv)) (Or.inl (show (0 : ℤ) < (SI.pt (u0bOf iv)).lo from hu0b))).2
    have h1 := s3_umul_ge (rhoPowOf iv (iv.II + 2)) (tcOf iv).Qb
    have h2 := s3_umul_ge (umul (rhoPowOf iv (iv.II + 2)) (tcOf iv).Qb) (ebsOf iv)
    have h3 := rhoPow_ge iv hr (iv.II + 2)
    have hm1 : ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) ≤ (umul (rhoPowOf iv (iv.II + 2)) (tcOf iv).Qb : ℝ) := by
      calc ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) = (ρ' ^ (iv.II + 2) * 2 ^ Q) * ((tcOf iv).Qb : ℝ) / 2 ^ Q := by field_simp
        _ ≤ (rhoPowOf iv (iv.II + 2) : ℝ) * ((tcOf iv).Qb : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h1
    have hm2 : ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q ≤ (w : ℝ) := by
      calc ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q ≤
            (umul (rhoPowOf iv (iv.II + 2)) (tcOf iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h2
    have hwu : (w : ℝ) / (u0bOf iv : ℝ) ≤ (trelBOf iv : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQ0]
      have e : (w : ℝ) / 2 ^ Q / ((u0bOf iv : ℝ) / 2 ^ Q) = (w : ℝ) / (u0bOf iv : ℝ) := by field_simp
      unfold trelBOf
      rw [← hw, ← e]
      exact h
    calc ρ' ^ (iv.II + 2) * (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) =
          (ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q) / (u0bOf iv : ℝ) := by field_simp
      _ ≤ (w : ℝ) / (u0bOf iv : ℝ) := div_le_div_of_nonneg_right hm2 hub.le
      _ ≤ _ := hwu
  linarith [hsum, hA, hB]

end G2Num.CertSJ3Y.S10
