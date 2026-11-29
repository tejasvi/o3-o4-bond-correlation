/-
G2NumX.IterRad3 (kernel-only; generated with scripts/ and the hand blocks
scripts/n3irhand/*.lean; do not edit by hand): iter_rad_3_of : stmt_S1_frame2_3 -> stmt_iter_rad_3,
the N = 3 port of s3_iter_rad_of (G2Num.S3S10Sign 8bfa4bf8 l.445) with the blocks it uses from S3S7Bvec, S3S8Iter,
S3S9Eps, S3S8Trunc, S3S8Model and S3S8Bound, each renamed NAME -> NAMEIR3. Model 3 enters in three places (hand blocks): the CT
constant's sign uses ctValid's model-3 clause (s3_ctCon3_nonnegIR3), Qb >= 0 uses that Qb is the upper end of an interval square
root (Qb_nonnegIR3), and lhi_1 >= llo_1 uses stmt_S1_frame2_3 (s3_lhi_ge_lloIR3).
-/
import G2Num.CertStmtsSt3
import G2NumX.CertStmtsIR3
import G2Num.L5CTc
import G2Num.L5QbB
import G2Num.L5Trunc

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- kb = kbQ / 2^Q -/
def kbRIR3 (iv : IvData) : ℝ := (iv.kbQ : ℝ) / 2 ^ Q

/-- the scale of X~: s = c⁵ e^{-κ t} -/
def sRIR3 (iv : IvData) (t : ℝ) : ℝ := cR iv ^ 5 * Real.exp (-(kapR iv * t))

theorem umul_geIR3 (a b : ℤ) : (a : ℝ) * b / 2 ^ Q ≤ (umul a b : ℝ) := by
  have := le_cdQ (a * b); push_cast at this; exact this

/-- E_0 = E0, E_{i+1} = ρ E_i + c_i -/
def truncEIR3 (ρ E0 : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => E0
  | i + 1 => ρ * truncEIR3 ρ E0 c i + c i

theorem truncE_nonnegIR3 {ρ E0 : ℝ} {c : ℕ → ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E0) (hc : ∀ j, 0 ≤ c j) :
    ∀ i, 0 ≤ truncEIR3 ρ E0 c i
  | 0 => hE
  | i + 1 => by
    show 0 ≤ ρ * truncEIR3 ρ E0 c i + c i
    have h1 := truncE_nonnegIR3 hρ hE hc i
    have h2 := hc i
    positivity

theorem truncE_closedIR3 (ρ E0 : ℝ) (c : ℕ → ℝ) :
    ∀ i, truncEIR3 ρ E0 c i = ρ ^ i * E0 + ∑ j ∈ Finset.range i, ρ ^ (i - 1 - j) * c j
  | 0 => by simp [truncEIR3]
  | i + 1 => by
    rw [show truncEIR3 ρ E0 c (i + 1) = ρ * truncEIR3 ρ E0 c i + c i from rfl, truncE_closedIR3 ρ E0 c i, Finset.sum_range_succ,
      mul_add, Finset.mul_sum]
    have h : ∑ j ∈ Finset.range i, ρ * (ρ ^ (i - 1 - j) * c j) = ∑ j ∈ Finset.range i, ρ ^ (i + 1 - 1 - j) * c j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show i + 1 - 1 - j = (i - 1 - j) + 1 by omega, pow_succ]; ring
    rw [h, show i + 1 - 1 - i = 0 by omega, pow_zero, one_mul, pow_succ]; ring

theorem arr_range_foldlIR3 {β : Type} (f : β → ℕ → β) (b : β) (n : ℕ) :
    (Array.range n).foldl f b = (List.range n).foldl f b := by
  rw [← Array.foldl_toList, Array.toList_range]

theorem rhoPow_succIR3 (iv : IvData) (k : ℕ) : rhoPowOf iv (k + 1) = umul (rhoPowOf iv k) (rhoOf iv) := by
  unfold rhoPowOf; rw [arr_range_foldlIR3, arr_range_foldlIR3, List.range_succ, List.foldl_append]; rfl

theorem rhoPow_geIR3 (iv : IvData) (hr : 0 ≤ (rhoOf iv : ℝ)) :
    ∀ k, ((rhoOf iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q ≤ (rhoPowOf iv k : ℝ)
  | 0 => by unfold rhoPowOf; rw [arr_range_foldlIR3]; simp [SQ_cast]
  | k + 1 => by
    rw [rhoPow_succIR3]
    have ih := rhoPow_geIR3 iv hr k
    have h := umul_geIR3 (rhoPowOf iv k) (rhoOf iv)
    have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
    calc ((rhoOf iv : ℝ) / 2 ^ Q) ^ (k + 1) * 2 ^ Q = (((rhoOf iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q) * (rhoOf iv : ℝ) / 2 ^ Q := by
          rw [pow_succ]; field_simp
      _ ≤ (rhoPowOf iv k : ℝ) * (rhoOf iv : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h

theorem foldl_range_addIR3 (f : ℕ → ℤ) (a0 : ℤ) :
    ∀ n, (Array.range n).foldl (fun a j => a + f j) a0 = a0 + ∑ j ∈ Finset.range n, f j
  | 0 => by rw [arr_range_foldlIR3]; simp
  | n + 1 => by
    rw [arr_range_foldlIR3, List.range_succ, List.foldl_append, ← arr_range_foldlIR3, foldl_range_addIR3 f a0 n,
      Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]; ring

/-- **the core's trel bounds the closed form of E at II + 2** -/
theorem trel_geIR3 (iv : IvData) (s : ItSt) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOf iv) (hr : 0 ≤ (rhoOf iv : ℝ))
    (hQb : 0 ≤ ((tcC iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ)) (hbx : ∀ j < II + 2, 0 ≤ (bxOf iv s j : ℝ)) :
    truncEIR3 ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
      (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 2) ≤ (trelOf iv s : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hub : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  set ρ' := (rhoOf iv : ℝ) / 2 ^ Q with hρ'
  have hρ0 : 0 ≤ ρ' := div_nonneg hr hQ0.le
  rw [truncE_closedIR3]
  -- trelA
  set sumA : ℤ := (Array.range (II + 2)).foldl (fun a j => a + umul (rhoPowOf iv (II + 2 - 1 - j)) (bxOf iv s j)) 0 with hsA
  have hA : (sumA : ℝ) / (lloOf iv 0 : ℝ) ≤ (trelAOf iv s : ℝ) / 2 ^ Q := by
    have h := (SI.mem_div (SI.mem_pt sumA) (SI.mem_pt (lloOf iv 0)) (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hllo))).2
    unfold trelAOf
    rw [le_div_iff₀ hQ0]
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hsAge : ∑ j ∈ Finset.range (II + 2), ρ' ^ (II + 2 - 1 - j) * ((bxOf iv s j : ℝ) / lloOf iv 0) ≤
      (sumA : ℝ) / (lloOf iv 0 : ℝ) := by
    rw [hsA, foldl_range_addIR3, zero_add]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 := umul_geIR3 (rhoPowOf iv (II + 2 - 1 - j)) (bxOf iv s j)
    have h2 := rhoPow_geIR3 iv hr (II + 2 - 1 - j)
    have hb := hbx j (Finset.mem_range.mp hj)
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hl.le
    calc ρ' ^ (II + 2 - 1 - j) * (bxOf iv s j : ℝ) = (ρ' ^ (II + 2 - 1 - j) * 2 ^ Q) * (bxOf iv s j : ℝ) / 2 ^ Q := by
          field_simp
      _ ≤ (rhoPowOf iv (II + 2 - 1 - j) : ℝ) * (bxOf iv s j : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h1
  -- trelB
  have hB : ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) ≤ (trelBOf iv : ℝ) / 2 ^ Q := by
    set w : ℤ := umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv) with hw
    have h := (SI.mem_div (SI.mem_pt w) (SI.mem_pt (u0bOf iv)) (Or.inl (show (0 : ℤ) < (SI.pt (u0bOf iv)).lo from hu0b))).2
    have h1 := umul_geIR3 (rhoPowOf iv (II + 2)) (tcC iv).Qb
    have h2 := umul_geIR3 (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)
    have h3 := rhoPow_geIR3 iv hr (II + 2)
    have hm1 : ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) ≤ (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb : ℝ) := by
      calc ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) = (ρ' ^ (II + 2) * 2 ^ Q) * ((tcC iv).Qb : ℝ) / 2 ^ Q := by field_simp
        _ ≤ (rhoPowOf iv (II + 2) : ℝ) * ((tcC iv).Qb : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h1
    have hm2 : ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q ≤ (w : ℝ) := by
      calc ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q ≤
            (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h2
    have hwu : (w : ℝ) / (u0bOf iv : ℝ) ≤ (trelBOf iv : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQ0]
      have e : (w : ℝ) / 2 ^ Q / ((u0bOf iv : ℝ) / 2 ^ Q) = (w : ℝ) / (u0bOf iv : ℝ) := by field_simp
      unfold trelBOf
      rw [← hw, ← e]
      exact h
    calc ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv)) =
          (ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q) / (u0bOf iv : ℝ) := by field_simp
      _ ≤ (w : ℝ) / (u0bOf iv : ℝ) := div_le_div_of_nonneg_right hm2 hub.le
      _ ≤ _ := hwu
  unfold trelOf
  push_cast
  rw [add_div]
  rw [show II + 2 - 1 = II + 1 from rfl] at hsAge
  linarith [hA, hsAge, hB]

/-- the core's lower bound cxl of ⟨φ, x_j⟩ (inside bxOf) -/
def cxlOfIR3 (iv : IvData) (s : ItSt) (j : ℕ) : Int :=
  TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[j]!) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[j]!)

theorem sR_le_scIR3 {iv : IvData} (hC2 : HypC2_3 iv) {t : ℝ} (ht : InI iv t) : sRIR3 iv t * 2 ^ Q ≤ (scOf iv : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hc0 : (0 : ℝ) ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
  have hcw : (cwOf iv).Mem (cR iv) := SI.mem_pt iv.cwQ
  have hE := mem_expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))
  have hprod := (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul hcw hcw) hcw) hcw) hcw)
    (SI.mem_pt (eEupOf iv))).2
  have hEe : Real.exp (-(kapR iv * t)) ≤ (eEupOf iv : ℝ) / 2 ^ Q := by
    have h1 := hE.2
    have htq : |t| ≤ (G2Num.L5.hQ iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact ht
    have hk : |kapR iv| * 2 ^ Q ≤ (SI.mag (kapOf iv) : ℝ) := TM.mem_mag (SI.mem_pt iv.kapQ)
    have hc := le_cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv)
    push_cast at hc
    have hm : (0 : ℝ) ≤ (SI.mag (kapOf iv) : ℝ) := le_trans (by positivity) hk
    have harg : -(kapR iv * t) ≤ ((cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
      have h3 : -(kapR iv * t) ≤ |kapR iv| * |t| := by rw [← abs_mul]; exact neg_le_abs _
      have h4 : |kapR iv| * |t| ≤ (SI.mag (kapOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) := by
        apply mul_le_mul _ htq (abs_nonneg t) (div_nonneg hm hQ0.le)
        rw [le_div_iff₀ hQ0]; exact hk
      have h5 : (SI.mag (kapOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) ≤
          ((cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
        rw [show (SI.mag (kapOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) =
          ((SI.mag (kapOf iv) : ℝ) * (G2Num.L5.hQ iv : ℝ) / 2 ^ Q) / 2 ^ Q by ring]
        exact div_le_div_of_nonneg_right hc hQ0.le
      linarith
    calc Real.exp (-(kapR iv * t)) ≤ Real.exp (((cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q) :=
          Real.exp_le_exp.mpr harg
      _ ≤ _ := by rw [le_div_iff₀ hQ0]; exact h1
  unfold sRIR3
  refine le_trans ?_ hprod
  have hp : 0 ≤ cR iv ^ 5 := pow_nonneg hc0 5
  calc cR iv ^ 5 * Real.exp (-(kapR iv * t)) * 2 ^ Q ≤ cR iv ^ 5 * ((eEupOf iv : ℝ) / 2 ^ Q) * 2 ^ Q := by gcongr
    _ = cR iv * cR iv * cR iv * cR iv * cR iv * ((eEupOf iv : ℝ) / 2 ^ Q) * 2 ^ Q := by ring

theorem ekb_le_ebsIR3 (iv : IvData) {t : ℝ} (ht : InI iv t) : Real.exp (-(kbRIR3 iv * t)) * 2 ^ Q ≤ (ebsOf iv : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hE := (mem_expPt (cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv))).2
  have htq : |t| ≤ (G2Num.L5.hQ iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact ht
  have hk : |kbRIR3 iv| * 2 ^ Q ≤ (SI.mag (kbOf iv) : ℝ) := TM.mem_mag (SI.mem_pt iv.kbQ)
  have hc := le_cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv)
  push_cast at hc
  have hm : (0 : ℝ) ≤ (SI.mag (kbOf iv) : ℝ) := le_trans (by positivity) hk
  have harg : -(kbRIR3 iv * t) ≤ ((cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
    have h3 : -(kbRIR3 iv * t) ≤ |kbRIR3 iv| * |t| := by rw [← abs_mul]; exact neg_le_abs _
    have h4 : |kbRIR3 iv| * |t| ≤ (SI.mag (kbOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) := by
      apply mul_le_mul _ htq (abs_nonneg t) (div_nonneg hm hQ0.le)
      rw [le_div_iff₀ hQ0]; exact hk
    have h5 : (SI.mag (kbOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) ≤
        ((cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
      rw [show (SI.mag (kbOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) =
        ((SI.mag (kbOf iv) : ℝ) * (G2Num.L5.hQ iv : ℝ) / 2 ^ Q) / 2 ^ Q by ring]
      exact div_le_div_of_nonneg_right hc hQ0.le
    linarith
  calc Real.exp (-(kbRIR3 iv * t)) * 2 ^ Q ≤ Real.exp (((cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hQ0.le
    _ ≤ _ := hE

theorem rho_geIR3 {iv : IvData} (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    (1 + (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q)) * 2 ^ Q ≤ (rhoOf iv : ℝ) := by
  have hd1 : 0 < (SI.pt (lloOf iv 0) - SI.pt (tausOf iv)).lo := by
    show (0 : ℤ) < lloOf iv 0 - tausOf iv; omega
  have hd2 : 0 < (SI.pt (lloOf iv 0)).lo := show (0 : ℤ) < lloOf iv 0 by omega
  exact (SI.mem_add mem_one' (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt (cQsOf iv)) (SI.mem_pt (cQsOf iv)))
    (SI.mem_sub (SI.mem_pt (lloOf iv 0)) (SI.mem_pt (tausOf iv))) (Or.inl hd1)) (SI.mem_pt (lloOf iv 0)) (Or.inl hd2))).2

theorem rho_ge_oneIR3 {iv : IvData} (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    1 ≤ (rhoOf iv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := rho_geIR3 htl ht0
  have hlo : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 by omega)) hQ0
  have hd : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 - tausOf iv by omega)) hQ0
  have hnn : 0 ≤ (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q -
      (tausOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (mul_self_nonneg _) hd.le) hlo.le
  rw [le_div_iff₀ hQ0, one_mul]
  exact le_trans (le_mul_of_one_le_left hQ0.le (by linarith)) h

/-- hand block (N = 3): at model 3, truncConsts sets Qb := (SI.sqrt _).hi (definitional, as N3Qb.tc_Qb3) -/
theorem tc_Qb3IR3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 3 cf ks BI Ja Jl).Qb =
      (SI.sqrt (SI.pt (s01Of 3 cf ks Jl).1 + ks[0]! * (FxM 3 cf ks Ja).1.2 *
        (SI.smulN 2 (FxM 3 cf ks Ja).1.1 + (FxM 3 cf ks Ja).1.2) +
        ks[cf.ME + 1]! * (FxM 3 cf ks Ja).1.1 * (FxM 3 cf ks Ja).1.1)).hi := rfl

/-- hand block (N = 3, code fact (2)): Qb ≥ 0 at a model-3 interval, because Qb is the upper end of an interval square root
(tc_Qb3IR3) and SI.sqrt's upper end is ceilSqrt of a natural number. Replaces Qb_nonneg (S3S8Bound), which uses the
N = 4 truncation theorem Qb_holds; same signature (the ok hypothesis is not needed). -/
theorem Qb_nonnegIR3 {iv : IvData} (hC : HypC3 iv) (_htc : (tcC iv).ok = true) : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) := by
  have h : 0 ≤ (tcC iv).Qb := by
    unfold tcC G2Num.L5.tcOf
    rw [hC.1, tc_Qb3IR3]
    unfold SI.sqrt
    dsimp only
    omega
  exact_mod_cast h

theorem s3_SQ_posIR3 : (0 : ℤ) < SQ := by unfold SQ; positivity

theorem s3_BIG_posIR3 : (0 : ℤ) < SI.BIG := by unfold SI.BIG SQ; positivity

theorem s3_cdiv_nonnegIR3 {x d : ℤ} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ cdiv x d := by
  have h := Int.ediv_le_ediv hd (show -x ≤ 0 by omega)
  rw [Int.zero_ediv] at h
  show 0 ≤ -((-x) / d)
  omega

theorem s3_cdQ_nonnegIR3 {x : ℤ} (hx : 0 ≤ x) : 0 ≤ cdQ x := s3_cdiv_nonnegIR3 hx s3_SQ_posIR3

theorem s3_umul_nonnegIR3 {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ umul a b := s3_cdQ_nonnegIR3 (mul_nonneg ha hb)

theorem s3_int_nonneg_of_divIR3 {x : ℤ} (h : (0 : ℝ) ≤ (x : ℝ) / 2 ^ Q) : 0 ≤ x := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 := mul_nonneg h hQ0.le
  rw [div_mul_cancel₀ _ hQ0.ne'] at h2
  exact_mod_cast h2

theorem s3_mul_hi_nonnegIR3 {a b : SI} (ha : 0 ≤ a.hi) (hb : 0 ≤ b.hi) : 0 ≤ (a * b).hi := by
  show 0 ≤ (SI.mul a b).hi
  unfold SI.mul
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    show 0 ≤ cdQ (a.lo * b.lo)
    rw [h.1, h.2]
    exact s3_cdQ_nonnegIR3 (mul_nonneg ha hb)
  · show 0 ≤ cdQ (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
    exact s3_cdQ_nonnegIR3 (le_trans (mul_nonneg ha hb) (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem s3_sq_hi_nonnegIR3 (a : SI) : 0 ≤ (a * a).hi := by
  show 0 ≤ (SI.mul a a).hi
  unfold SI.mul
  split
  · show 0 ≤ cdQ (a.lo * a.lo)
    exact s3_cdQ_nonnegIR3 (mul_self_nonneg _)
  · show 0 ≤ cdQ (max (max (a.lo * a.lo) (a.lo * a.hi)) (max (a.hi * a.lo) (a.hi * a.hi)))
    exact s3_cdQ_nonnegIR3 (le_trans (mul_self_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem s3_sqrt_hi_nonnegIR3 (a : SI) : 0 ≤ (SI.sqrt a).hi := by
  unfold SI.sqrt
  dsimp only
  omega

theorem s3_expI_hi_posIR3 (n d : ℤ) : 0 < (expI (SI.smulN n (SI.pt d))).hi := by
  have h := (mem_expI (SI.mem_smulN n (SI.mem_pt d))).2
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 : (0 : ℝ) < ((expI (SI.smulN n (SI.pt d))).hi : ℝ) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hQ0) h
  exact_mod_cast h2

/-- hand block (N = 3): the upper end of e^a is > 0 for every interval a (expI's upper end is expPt's) -/
theorem s3_expI_hi_pos_anyIR3 (a : SI) : 0 < (expI a).hi := by
  have h := (mem_expPt a.hi).2
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 : (0 : ℝ) < ((expPt a.hi).hi : ℝ) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hQ0) h
  show 0 < (expPt a.hi).hi
  exact_mod_cast h2

/-- hand block (N = 3, code fact (1)): the Combes-Thomas constant of a grid point of a model-3 interval is ≥ 0. The first two
factors have upper ends ≥ 0 (e^x, a square root); the third is e^{2 Ja} at d = 0 (upper end > 0) and lamT² / (1 - e^{-2d}) at
d ≠ 0, whose denominator has lower end > 0 by ctValid's model-3 clause, so SI.div is divPos and its upper end is ≥ 0.
Replaces s3_ctCon4_nonneg (ctCon's non-model-3 branch). -/
theorem s3_ctCon3_nonnegIR3 (cf : Cfg) (ks : Array SI) (kapt Ja : SI) (d : ℤ) : 0 ≤ ctCon 3 cf ks kapt Ja d := by
  unfold ctCon
  rw [ite_eq_left (show (((3 : ℕ) == 3) = true) by decide)]
  split
  · rename_i hv
    refine s3_mul_hi_nonnegIR3 (s3_mul_hi_nonnegIR3 (s3_expI_hi_posIR3 _ _).le (s3_sqrt_hi_nonnegIR3 _)) ?_
    split
    · exact (s3_expI_hi_pos_anyIR3 _).le
    · rename_i hd
      have hlo : 0 < (SI.one - expI (SI.smulN (-2) (SI.pt d))).lo := by
        unfold ctValid at hv
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
        rcases hv.2 with (h3 | h0) | hl
        · exact absurd h3 (by decide)
        · exact absurd h0 hd
        · exact hl
      show 0 ≤ (SI.div (ctLamT 3 cf ks Ja d * ctLamT 3 cf ks Ja d) (SI.one - expI (SI.smulN (-2) (SI.pt d)))).hi
      unfold SI.div
      rw [ite_eq_left hlo]
      unfold SI.divPos
      dsimp only
      exact le_trans (s3_cdiv_nonnegIR3 (mul_nonneg (s3_sq_hi_nonnegIR3 _) s3_SQ_posIR3.le) hlo)
        (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_rfl

theorem s3_beta_nonnegIR3 {iv : IvData} (hm : iv.model = 3) (x : Array Int) : 0 ≤ beta (ctOf iv) x := by
  rw [beta_eq]
  rcases foldl_min_cases (fun i => (ctOf iv).valid[i]!) (betaTerm (ctOf iv) x) (List.range' 0 (ctOf iv).con.size) SI.BIG
    with h | ⟨i, hi, -, he⟩
  · rw [h]; exact s3_BIG_posIR3.le
  · rw [he]
    have hsz : (ctOf iv).con.size = (unpackI iv.grid).size :=
      mkCT_con_size iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv)
    have hi' : i < (unpackI iv.grid).size := by
      rw [List.mem_range'_1] at hi
      omega
    have hc : 0 ≤ (ctOf iv).con[i]! := by
      show 0 ≤ (mkCT iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv)).con[i]!
      rw [mkCT_con_get _ _ _ _ _ _ _ hi', hm]
      exact s3_ctCon3_nonnegIR3 _ _ _ _ _
    unfold betaTerm
    exact s3_cdiv_nonnegIR3 (mul_nonneg hc (by positivity)) (by unfold SQ SP; positivity)

theorem s3_inI_zeroIR3 (iv : IvData) : InI iv 0 := by
  unfold InI G2Num.L5.hQ
  rw [abs_zero, zero_mul]
  positivity

theorem s3_sc_nonnegIR3 {iv : IvData} (hC2 : HypC2_3 iv) : 0 ≤ scOf iv := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := sR_le_scIR3 hC2 (s3_inI_zeroIR3 iv)
  have hs : 0 ≤ sRIR3 iv 0 := by
    unfold sRIR3
    have : 0 ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
    exact mul_nonneg (pow_nonneg this 5) (Real.exp_pos _).le
  have h2 : (0 : ℝ) ≤ (scOf iv : ℝ) := le_trans (mul_nonneg hs hQ0.le) h
  exact_mod_cast h2

/-- bx_j ≥ 0 for every j, with no condition on cxl, β or the grid -/
theorem s3_bx_nonnegIR3 {iv : IvData} (hC2 : HypC2_3 iv) (s : ItSt) (j : ℕ) : 0 ≤ bxOf iv s j := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  by_cases h : 0 < cxlOfIR3 iv s j
  · have hU0 : 0 ≤ umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv) :=
      s3_umul_nonnegIR3 (s3_beta_nonnegIR3 hC2.1.1 _) (s3_sc_nonnegIR3 hC2)
    have hbx : bxOf iv s j = (SI.pt (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv)) /
        SI.pt (cxlOfIR3 iv s j)).hi := by
      unfold bxOf
      dsimp only
      rw [ite_eq_left (show TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[j]!) -
        umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[j]!) > 0 from h)]
      rfl
    rw [hbx]
    have hm := (SI.mem_div (SI.mem_pt (umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv)))
      (SI.mem_pt (cxlOfIR3 iv s j)) (Or.inl (show (0 : ℤ) < (SI.pt (cxlOfIR3 iv s j)).lo from h))).2
    have h1 : (0 : ℝ) ≤ ((umul (beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax) (scOf iv) : ℤ) : ℝ) / 2 ^ Q /
        ((cxlOfIR3 iv s j : ℝ) / 2 ^ Q) * 2 ^ Q :=
      mul_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hU0) hQ0.le) (div_nonneg (by exact_mod_cast h.le) hQ0.le))
        hQ0.le
    exact_mod_cast le_trans h1 hm
  · have hbx : bxOf iv s j = SI.BIG := by
      unfold bxOf
      dsimp only
      rw [ite_eq_right (show ¬ (TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[j]!) -
        umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[j]!) > 0) from h)]
    rw [hbx]; exact s3_BIG_posIR3.le

theorem s3_all4IR3 {f : ℕ → Bool} (h : (List.range' 0 4).all f = true) {k : ℕ} (hk : k < 4) : f k = true :=
  List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨Nat.zero_le k, by omega⟩)

theorem s3_verdict_partsIR3 {iv : IvData} (hv : verdictOf iv = true) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) :
    frameOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧
      truncClassOk iv s data0 = true := by
  unfold verdictOf at hv
  simp only [hs, hd, Bool.and_eq_true, and_assoc] at hv
  obtain ⟨-, h2, h3, h4, h5, h6, -, h8, -⟩ := hv
  exact ⟨h2, h3, h4, h5, h6, h8⟩

theorem s3_tcoIR3 {iv : IvData} {s : ItSt} {data : Array CData} (h : truncClassOk iv s data = true) :
    0 < u0bOf iv ∧ SQ < 2 * (kap0Of iv data - trelOf iv s) ∧ 0 < kap0Of iv data ∧ 0 < (veOf iv s data).lo ∧
      SQ < 2 * deneOf iv s data ∧ 0 < (SI.one - SI.pt (thTrOf iv 0)).lo := by
  unfold truncClassOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

theorem s3_schur1IR3 {iv : IvData} (h : schurOk1 iv = true) : 0 ≤ tausOf iv ∧ ∀ k < 4, tausOf iv < rloOf iv k := by
  unfold schurOk1 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.2, fun k hk => of_decide_eq_true (s3_all4IR3 h.1.1 hk)⟩

theorem s3_schur2IR3 {iv : IvData} (h : schurOk2 iv = true) : ∀ k < 4, tausOf iv < lloOf iv k := by
  unfold schurOk2 at h
  exact fun k hk => of_decide_eq_true (s3_all4IR3 h hk)

theorem s3_gapsIR3 {iv : IvData} (h : gapsOk iv = true) : (∀ k < 4, 0 < denloOf iv k) ∧ ∀ k < 4, 0 < gapOf iv k := by
  unfold gapsOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fun k hk => of_decide_eq_true (s3_all4IR3 h.1.1 hk), fun k hk => of_decide_eq_true (s3_all4IR3 h.1.2 hk)⟩

theorem s3_truncOk_tcIR3 {iv : IvData} (h : truncOk iv = true) : (tcC iv).ok = true := by
  unfold truncOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem s3_trel_nonnegIR3 {iv : IvData} (hC2 : HypC2_3 iv) (htc : (tcC iv).ok = true) (s : ItSt)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (hu0b : 0 < u0bOf iv) : 0 ≤ trelOf iv s := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hρ1 := rho_ge_oneIR3 htl ht0
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q by linarith) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hQb := Qb_nonnegIR3 hC2.1 htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebsIR3 iv (s3_inI_zeroIR3 iv))
  have hbx : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonnegIR3 hC2 s j
  have h := trel_geIR3 iv s hllo hu0b hr0 hQb hebs (fun j _ => hbx j)
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hE := truncE_nonnegIR3 (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (E0 := ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
    (c := fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (div_nonneg hr0 hQ0.le)
    (div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le) (fun j => div_nonneg (hbx j) hl'.le) (II + 2)
  exact s3_int_nonneg_of_divIR3 (le_trans hE h)

theorem s3_eps0_foldIR3 : ∀ (l : List CData) (a : ℤ),
    a ≤ l.foldl (fun a d => if d.pos == 0 then max a d.neps else a) a ∧
      ∀ d ∈ l, d.pos = 0 → d.neps ≤ l.foldl (fun a d => if d.pos == 0 then max a d.neps else a) a
  | [], a => ⟨le_rfl, fun d hd => absurd hd List.not_mem_nil⟩
  | d :: l, a => by
    obtain ⟨h1, h2⟩ := s3_eps0_foldIR3 l (if d.pos == 0 then max a d.neps else a)
    simp only [List.foldl_cons]
    refine ⟨le_trans ?_ h1, fun d' hd' hp => ?_⟩
    · split
      · exact le_max_left _ _
      · exact le_rfl
    · rcases List.mem_cons.mp hd' with e | hm
      · subst e
        refine le_trans ?_ h1
        rw [ite_eq_left (by simp [hp])]
        exact le_max_right _ _
      · exact h2 d' hm hp

theorem s3_eps0_nonnegIR3 (data : Array CData) : 0 ≤ eps0Of data := by
  unfold eps0Of
  rw [← Array.foldl_toList]
  exact (s3_eps0_foldIR3 data.toList 0).1

theorem s3_yv0_geIR3 {iv : IvData} {data : Array CData} (hk : 0 < kap0Of iv data) :
    (1 + (eps0Of data : ℝ) / 2 ^ Q) / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_add mem_one' (SI.mem_pt (eps0Of data))) (SI.mem_pt (kap0Of iv data))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data)).lo from hk))).2
  unfold yv0Of
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_geIR3 {iv : IvData} {s : ItSt} {data : Array CData} (hkt : trelOf iv s < kap0Of iv data) :
    (trelOf iv s : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) ≤ (dyOf iv s data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_mul (SI.mem_pt (trelOf iv s)) (SI.mem_add mem_one' (SI.mem_pt (yv0Of iv data))))
    (SI.mem_sub (SI.mem_pt (kap0Of iv data)) (SI.mem_pt (trelOf iv s)))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s)).lo by
      show (0 : ℤ) < kap0Of iv data - trelOf iv s; omega))).2
  unfold dyOf
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_nonnegIR3 {iv : IvData} {s : ItSt} {data : Array CData} (htr : 0 ≤ trelOf iv s)
    (hkt : SQ < 2 * (kap0Of iv data - trelOf iv s)) (hk : 0 < kap0Of iv data) : 0 ≤ dyOf iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hSQ := s3_SQ_posIR3
  have hkt' : trelOf iv s < kap0Of iv data := by omega
  have h := s3_dy_geIR3 hkt'
  have hy := s3_yv0_geIR3 (iv := iv) (data := data) hk
  have he : (0 : ℝ) ≤ 1 + (eps0Of data : ℝ) / 2 ^ Q :=
    add_nonneg zero_le_one (div_nonneg (by exact_mod_cast s3_eps0_nonnegIR3 data) hQ0.le)
  have hk' : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk) hQ0
  have hyv : (0 : ℝ) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := le_trans (div_nonneg he hk'.le) hy
  have hd : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < kap0Of iv data - trelOf iv s by omega)) hQ0
  have h0 : (0 : ℝ) ≤ (trelOf iv s : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast htr) hQ0.le) (add_nonneg zero_le_one hyv)) hd.le
  exact s3_int_nonneg_of_divIR3 (le_trans h0 h)

theorem s3_r21_geIR3 {iv : IvData} (hl0 : 0 < lloOf iv 0) :
    (lhiOf iv 1 : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) ≤ (r21Of iv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_pt (lhiOf iv 1)) (SI.mem_pt (lloOf iv 0))
    (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hl0))).2
  unfold r21Of
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_r21_nonnegIR3 {iv : IvData} (hl0 : 0 < lloOf iv 0) (hh : 0 ≤ lhiOf iv 1) : 0 ≤ r21Of iv := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h0 : (0 : ℝ) ≤ (lhiOf iv 1 : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (by exact_mod_cast hh) hQ0.le) (div_nonneg (by exact_mod_cast hl0.le) hQ0.le)
  exact s3_int_nonneg_of_divIR3 (le_trans h0 (s3_r21_geIR3 hl0))

theorem s3_r21P_succIR3 (iv : IvData) (k : ℕ) : r21POf iv (k + 1) = umul (r21POf iv k) (r21Of iv) := by
  unfold r21POf; rw [arr_range_foldlIR3, arr_range_foldlIR3, List.range_succ, List.foldl_append]; rfl

theorem s3_r21P_geIR3 (iv : IvData) (hr : 0 ≤ (r21Of iv : ℝ)) :
    ∀ k, ((r21Of iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q ≤ (r21POf iv k : ℝ)
  | 0 => by unfold r21POf; rw [arr_range_foldlIR3]; simp [SQ_cast]
  | k + 1 => by
    rw [s3_r21P_succIR3]
    have ih := s3_r21P_geIR3 iv hr k
    have h := umul_geIR3 (r21POf iv k) (r21Of iv)
    have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
    calc ((r21Of iv : ℝ) / 2 ^ Q) ^ (k + 1) * 2 ^ Q = (((r21Of iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q) * (r21Of iv : ℝ) / 2 ^ Q := by
          rw [pow_succ]; field_simp
      _ ≤ (r21POf iv k : ℝ) * (r21Of iv : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h

theorem s3_ed_genIR3 (e R dn : ℤ) (hd : 0 < dn) :
    2 * (1 + (e : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((e : ℝ) / 2 ^ Q) / ((dn : ℝ) / 2 ^ Q) ≤
      ((SI.smulN 2 (SI.one + SI.pt e) * SI.pt R * SI.pt e / SI.pt dn).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_smulN 2 (SI.mem_add mem_one' (SI.mem_pt e)))
    (SI.mem_pt R)) (SI.mem_pt e)) (SI.mem_pt dn) (Or.inl (show (0 : ℤ) < (SI.pt dn).lo from hd))
  have h := le_hi_of_mem hm
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  exact h

theorem s3_ed_geIR3 {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < deneOf iv s data) :
    2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) * (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) *
      ((eps0fOf iv s data : ℝ) / 2 ^ Q) / ((deneOf iv s data : ℝ) / 2 ^ Q) ≤ (edOf iv s data : ℝ) / 2 ^ Q := by
  -- the definition as a function (the kernel compares the bodies structurally; at one argument it would first
  -- reduce the projection .hi of the body and evaluate the core's numbers)
  have he : edOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) *
      SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data)).hi := rfl
  have he' : edOf iv s data = (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) *
      SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data)).hi :=
    congrFun (congrFun (congrFun he iv) s) data
  rw [he']
  exact s3_ed_genIR3 _ _ _ hd

theorem s3_ed_nonnegIR3 {iv : IvData} {s : ItSt} {data : Array CData} (hdy : 0 ≤ dyOf iv s data)
    (hd : 0 < deneOf iv s data) (hr : 0 ≤ r21Of iv) : 0 ≤ edOf iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3_ed_geIR3 (iv := iv) (s := s) (data := data) hd
  have he : (0 : ℝ) ≤ (eps0fOf iv s data : ℝ) / 2 ^ Q := by
    unfold eps0fOf; push_cast
    exact div_nonneg (add_nonneg (by exact_mod_cast s3_eps0_nonnegIR3 data) (by exact_mod_cast hdy)) hQ0.le
  have hr' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast hr
  have hR : ∀ k, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k =>
    div_nonneg (le_trans (mul_nonneg (pow_nonneg (div_nonneg hr' hQ0.le) _) hQ0.le) (s3_r21P_geIR3 iv hr' k)) hQ0.le
  have hRr : (0 : ℝ) ≤ ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
    push_cast; rw [add_div]; exact add_nonneg (hR _) (hR _)
  have hd' : (0 : ℝ) < (deneOf iv s data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd) hQ0
  have h0 : (0 : ℝ) ≤ 2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) *
      (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) * ((eps0fOf iv s data : ℝ) / 2 ^ Q) /
        ((deneOf iv s data : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one he)) hRr) he) hd'.le
  exact s3_int_nonneg_of_divIR3 (le_trans h0 h)

theorem s3_memAt_of_enclIR3 {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    TMMemAt f t (φ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  exact ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩

theorem s3_encl_of_memAtIR3 (h : ℤ) {f : TM} {t x : ℝ} (hf : TMMemAt f t x) : ∃ φ : ℝ → ℝ, f.Encl h φ ∧ φ t = x := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  exact ⟨fun t' => α0 + α1 * t' + α2 * t' ^ 2 + ρ * t' ^ 3, ⟨α0, α1, α2, h0, h1, h2, fun t' _ => ⟨ρ, hρ, rfl⟩⟩,
    e.symm⟩

theorem s3_lower_le_atIR3 {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    (TM.lower (ctxOf iv) f : ℝ) / 2 ^ Q ≤ x := by
  obtain ⟨φ, hφ, e⟩ := s3_encl_of_memAtIR3 (G2Num.L5.hQ iv) hf
  rw [← e, div_le_iff₀ (by positivity)]
  exact TM.lower_le hφ hI

theorem s3_le_upper_atIR3 {iv : IvData} {f : TM} {t x : ℝ} (hf : TMMemAt f t x) (hI : InI iv t) :
    x ≤ (TM.upper (ctxOf iv) f : ℝ) / 2 ^ Q := by
  obtain ⟨φ, hφ, e⟩ := s3_encl_of_memAtIR3 (G2Num.L5.hQ iv) hf
  rw [← e, le_div_iff₀ (by positivity)]
  exact TM.le_upper hφ hI

theorem s3_memAt_addballIR3 {f : TM} {t x : ℝ} {r : ℤ} (hf : TMMemAt f t x) (hr : 0 ≤ r) :
    TMMemAt (TM.addball f r) t x := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  refine ⟨α0, α1, α2, ρ, ?_, h1, h2, hρ, e⟩
  obtain ⟨l, u⟩ := h0
  show ((f.a0.lo - r : ℤ) : ℝ) ≤ α0 * 2 ^ Q ∧ α0 * 2 ^ Q ≤ ((f.a0.hi + r : ℤ) : ℝ)
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  push_cast
  constructor <;> linarith

/-- the radius of lamT_k's ball is ≥ 0 -/
theorem s3_lamT_r_nonnegIR3 {iv : IvData} (hG : gapsOk iv = true) (hS1 : schurOk1 iv = true) {k : ℕ} (hk : k < 4) :
    0 ≤ (SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k) +
      cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))).hi := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hdl, hgp⟩ := s3_gapsIR3 hG
  obtain ⟨-, hrl⟩ := s3_schur1IR3 hS1
  have hd1 := hdl k hk
  have hg1 := hgp k hk
  have hr1 := hrl k hk
  have hm := (SI.mem_add (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt (frRk iv k)) (SI.mem_pt (frRk iv k)))
      (SI.mem_pt (gapOf iv k)) (Or.inl (show (0 : ℤ) < (SI.pt (gapOf iv k)).lo from hg1)))
      (SI.mem_pt (denloOf iv k)) (Or.inl (show (0 : ℤ) < (SI.pt (denloOf iv k)).lo from hd1)))
    (SI.mem_div (SI.mem_mul (SI.mem_pt (cQsOf iv)) (SI.mem_pt (cQsOf iv)))
      (SI.mem_sub (SI.mem_pt (rloOf iv k)) (SI.mem_pt (tausOf iv)))
      (Or.inl (show (0 : ℤ) < (SI.pt (rloOf iv k) - SI.pt (tausOf iv)).lo by
        show (0 : ℤ) < rloOf iv k - tausOf iv; omega)))).2
  have hg' : (0 : ℝ) < (gapOf iv k : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hg1) hQ0
  have hd' : (0 : ℝ) < (denloOf iv k : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd1) hQ0
  have hr' : (0 : ℝ) < (rloOf iv k : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < rloOf iv k - tausOf iv by omega)) hQ0
  have h1 := div_nonneg (div_nonneg (mul_self_nonneg ((frRk iv k : ℝ) / 2 ^ Q)) hg'.le) hd'.le
  have h2 := div_nonneg (mul_self_nonneg ((cQsOf iv : ℝ) / 2 ^ Q)) hr'.le
  exact_mod_cast le_trans (mul_nonneg (add_nonneg h1 h2) hQ0.le) hm

/-- hand block (N = 3): lhi_k ≥ llo_k. lamT_k = addball(frRho_k, r) with r ≥ 0, and frRho_k encloses the Rayleigh quotient
(rhoR3, from stmt_S1_frame2_3 in place of S1_frame2_of_vtmv2 at N = 4); only the enclosure's value at t = 0 is used -/
theorem s3_lhi_ge_lloIR3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (hG : gapsOk iv = true) (hS1 : schurOk1 iv = true) {k : ℕ} (hk : k < 4) : lloOf iv k ≤ lhiOf iv k := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨-, hrho, -⟩ := h1 iv hC2 hF k hk
  have hm := s3_memAt_of_enclIR3 hrho (s3_inI_zeroIR3 iv)
  have hm2 : TMMemAt (lamTOf iv k) 0 (rhoR3 iv k 0) := by
    unfold lamTOf
    dsimp only
    exact s3_memAt_addballIR3 hm (s3_lamT_r_nonnegIR3 hG hS1 hk)
  have h3 : (lloOf iv k : ℝ) / 2 ^ Q ≤ (lhiOf iv k : ℝ) / 2 ^ Q :=
    le_trans (s3_lower_le_atIR3 hm2 (s3_inI_zeroIR3 iv)) (s3_le_upper_atIR3 hm2 (s3_inI_zeroIR3 iv))
  have h4 := mul_le_mul_of_nonneg_right h3 hQ0.le
  rw [div_mul_cancel₀ _ hQ0.ne', div_mul_cancel₀ _ hQ0.ne'] at h4
  exact_mod_cast h4

/-- **iter_rad_3_of** (N = 3;: stmt_iter_rad_3 from stmt_S1_frame2_3. s3_iter_rad_of
(S3S10Sign 8bfa4bf8 l.445) with HypC2_3, the model-3 sign lemmas and S1 at N = 3 (hand block: the S1 input) -/
theorem iter_rad_3_of (h1 : stmt_S1_frame2_3) : stmt_iter_rad_3 := by
  intro iv hC2 hv s hs data0 hd
  obtain ⟨hF, hG, hT, hS1, hS2, htco⟩ := s3_verdict_partsIR3 hv hs hd
  obtain ⟨hu0b, hkt, hk, -, hdene, -⟩ := s3_tcoIR3 htco
  obtain ⟨ht0, -⟩ := s3_schur1IR3 hS1
  have hl := s3_schur2IR3 hS2
  have htl : tausOf iv < lloOf iv 0 := hl 0 (by norm_num)
  have hl1 : tausOf iv < lloOf iv 1 := hl 1 (by norm_num)
  have htr := s3_trel_nonnegIR3 hC2 (s3_truncOk_tcIR3 hT) s htl ht0 hu0b
  have hdy := s3_dy_nonnegIR3 htr hkt hk
  have hll1 := s3_lhi_ge_lloIR3 h1 hC2 hF hG hS1 (k := 1) (by norm_num)
  have hr : 0 ≤ r21Of iv := s3_r21_nonnegIR3 (by omega) (by omega)
  have hSQ := s3_SQ_posIR3
  exact ⟨hdy, s3_ed_nonnegIR3 hdy (by omega) hr⟩

end G2Num.Cert5c
