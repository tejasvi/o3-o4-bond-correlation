/- G2Num.SJ3N.L5S0q3 (generated from G2Num.L5S0q3; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5S0p3
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

theorem wPl3_one (J0 c κ : ℝ) (l : ℕ) (t : ℝ) : wPl3 J0 c κ l t = c * wPl3 J0 1 κ l t := by
  unfold wPl3; ring

theorem wsBL_mem3 (iv : IvData) (hC : HypC3 iv) (hL59 : iv.L ≤ 59) {t : ℝ} (ht : InI iv t) (f : ℕ) (hf : f < 2) (k : ℕ)
    (hk : k ≤ 3) (l : ℕ) (hl : l ≤ (cfOf iv).LV) :
    ((wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k)[l]!).Mem
      (iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) t) := by
  have H := Hyp3_of_hypC3 iv hC
  have hmod : iv.model = 3 := hC.1
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hAE : (cfOf iv).AE = iv.L + 20 := by rw [cfOf_m3 iv hmod]; rfl
  have hlA : l ≤ (cfOf iv).AE := by omega
  have hta := inI_abs3 iv hC ht
  have hBr := fun (y : ℝ) (hy : |y| ≤ G2Num.LinkS3c.hS3 iv) => G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H l hlA (G2Num.LinkS3c.J0S3 iv + y) (ivl_of_abs iv hy)
  have hs : ((kapOf iv).divN 5).Mem (kapR iv / 5) := by
    have h := SI.mem_divN 5 (by norm_num) (SI.mem_pt iv.kapQ)
    rwa [show ((5 : ℤ) : ℝ) = 5 by norm_num] at h
  -- the mean-value factor of the weight
  obtain ⟨θ, hθ, hFt⟩ := mv_exp (F := wPl3 (G2Num.LinkS3c.J0S3 iv) 1 (kapR iv) l) (ρ := fun y => rate 3 l (G2Num.LinkS3c.J0S3 iv + y) - kapR iv / 5)
    (h := G2Num.LinkS3c.hS3 iv) (C := (SI.mag ((BIOf iv).r[l]! - (kapOf iv).divN 5) : ℝ) / 2 ^ Q)
    (fun y hy => hasDerivAt_wPl3 (G2Num.LinkS3c.J0S3 iv) 1 (kapR iv) l (pos_of_abs3 iv hC hy))
    (fun y hy => by
      unfold wPl3
      have := k3_pos (pos_of_abs3 iv hC hy) l
      positivity)
    (fun y hy => abs_le_mag_div (SI.mem_sub (hBr y hy).1 hs)) hta
  have hW0 : ((B0sOf iv).W[l]!).Mem (kConc 3 l (G2Num.LinkS3c.J0S3 iv) * cR iv) := by
    rw [B0sOf_W iv l hl]
    exact SI.mem_mul (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H l hl).2.1 (SI.mem_pt iv.cwQ)
  have hfac := mem_mvfac (G2Num.L5S3.hQs3 iv) ((BIOf iv).r[l]! - (kapOf iv).divN 5) (hF_nonneg iv) ht hθ
  have hWt : ((B0sOf iv).W[l]! * expI (SI.sym (cdQ ((ctxOf iv).h * SI.mag ((BIOf iv).r[l]! - (kapOf iv).divN 5))))).Mem
      (wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l t) := by
    have h1 := SI.mem_mul hW0 hfac
    have e : kConc 3 l (G2Num.LinkS3c.J0S3 iv) * cR iv * Real.exp θ = wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l t := by
      rw [wPl3_one, hFt]
      have h0 := wPl3_zero (G2Num.LinkS3c.J0S3 iv) 1 (kapR iv) l
      rw [h0]; ring
    rw [e] at h1
    exact h1
  have hBt := hBr t hta
  have hwf := wfam_holds _ _ _ _ _ _ _ _ _ _ _ _ hWt hBt.1 hBt.2.1 hBt.2.2.1 hBt.2.2.2 hs k hk
  have hd := deriv3_holds (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) t l k (pos_of_abs3 iv hC hta) hk
  have hsz : l < (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)).size := by unfold famsBL; simp; omega
  unfold wsOf
  rw [getElem!_amap _ _ hsz]
  unfold famsBL
  rw [get_range_map _ (by omega)]
  interval_cases f
  · simp only [beq_self_eq_true, if_true]
    rw [hd.1]
    exact hwf.1
  · simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, if_false, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    rw [hd.2]
    exact hwf.2

theorem dDiag3_zero_of_nonpos (J0 c κ : ℝ) (hc : c ≤ 0) (s : Fin 3 → ℕ) {y : ℝ} (hy : 0 < J0 + y) : dDiag3 J0 c κ s y = 0 := by
  unfold dDiag3
  have hA : 0 ≤ kConc 3 (s 0) (J0 + y) * kConc 3 (s 1) (J0 + y) * kConc 3 (s 2) (J0 + y) := by
    have := k3_pos hy (s 0); have := k3_pos hy (s 1); have := k3_pos hy (s 2); positivity
  have hneg : c * kConc 3 (s 0) (J0 + y) * (c * kConc 3 (s 1) (J0 + y)) * (c * kConc 3 (s 2) (J0 + y)) ≤ 0 := by
    have e : c * kConc 3 (s 0) (J0 + y) * (c * kConc 3 (s 1) (J0 + y)) * (c * kConc 3 (s 2) (J0 + y)) =
        (kConc 3 (s 0) (J0 + y) * kConc 3 (s 1) (J0 + y) * kConc 3 (s 2) (J0 + y)) * (c * c) * c := by ring
    rw [e]
    nlinarith [mul_nonneg hA (mul_self_nonneg c)]
  rw [Real.sqrt_eq_zero'.mpr hneg, zero_mul]

theorem dReT3_val (J0 c κ t : ℝ) (hJt : 0 < J0 + t) (s : Fin 3 → ℕ) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (dDiag3 J0 c κ s) t =
      dDiag3 J0 c κ s t * pkR i ((rate 3 (s 0) (J0 + t) + rate 3 (s 1) (J0 + t) + rate 3 (s 2) (J0 + t)) / 2 - 3 * κ / 10)
        ((deriv (rate 3 (s 0)) (J0 + t) + deriv (rate 3 (s 1)) (J0 + t) + deriv (rate 3 (s 2)) (J0 + t)) / 2)
        ((deriv (deriv (rate 3 (s 0))) (J0 + t) + deriv (deriv (rate 3 (s 1))) (J0 + t) +
          deriv (deriv (rate 3 (s 2))) (J0 + t)) / 2) := by
  rcases lt_or_ge 0 c with hc | hc
  · exact ddiag3_holds J0 c κ t s i hJt hc hi
  · have hz : dDiag3 J0 c κ s =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show -J0 < t by linarith) (show t < t + 1 by linarith)] with x hx
      exact dDiag3_zero_of_nonpos J0 c κ hc s (by linarith [hx.1])
    rw [Filter.EventuallyEq.iteratedDeriv_eq i hz, iteratedDeriv_const, dDiag3_zero_of_nonpos J0 c κ hc s hJt, zero_mul]
    split_ifs <;> rfl

theorem D0_mem3 (iv : IvData) (hC : HypC3 iv) {t : ℝ} (ht : InI iv t) (s : Fin 3 → ℕ) (P0 : SI)
    (hP0 : P0.Mem (Real.sqrt ((kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv) * cR iv))))
    (a : SI) (ha : ∀ y, |y| ≤ G2Num.LinkS3c.hS3 iv →
      a.Mem ((rate 3 (s 0) (G2Num.LinkS3c.J0S3 iv + y) + rate 3 (s 1) (G2Num.LinkS3c.J0S3 iv + y) + rate 3 (s 2) (G2Num.LinkS3c.J0S3 iv + y)) / 2 - 3 * kapR iv / 10)) :
    (P0 * expI (SI.sym (cdQ ((ctxOf iv).h * SI.mag a)))).Mem (dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) s t) := by
  have hta := inI_abs3 iv hC ht
  have hJt := pos_of_abs3 iv hC hta
  have hJ0 := J0F_pos3 iv hC
  have hm : (0 : ℝ) ≤ (SI.mag a : ℝ) := by unfold SI.mag; positivity
  rcases lt_or_ge 0 (cR iv) with hc | hc
  · obtain ⟨θ, hθ, hFt⟩ := mv_exp (F := dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) s)
      (ρ := fun y => (rate 3 (s 0) (G2Num.LinkS3c.J0S3 iv + y) + rate 3 (s 1) (G2Num.LinkS3c.J0S3 iv + y) + rate 3 (s 2) (G2Num.LinkS3c.J0S3 iv + y)) / 2 - 3 * kapR iv / 10)
      (h := G2Num.LinkS3c.hS3 iv) (C := (SI.mag a : ℝ) / 2 ^ Q)
      (fun y hy => hasDerivAt_dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) s (pos_of_abs3 iv hC hy) hc)
      (fun y hy => by
        have hy0 := pos_of_abs3 iv hC hy
        unfold dDiag3
        have := k3_pos hy0 (s 0); have := k3_pos hy0 (s 1); have := k3_pos hy0 (s 2)
        positivity)
      (fun y hy => abs_le_mag_div (ha y hy)) hta
    have hfac := mem_mvfac (G2Num.L5S3.hQs3 iv) a (hF_nonneg iv) ht hθ
    have h1 := SI.mem_mul hP0 hfac
    have e : Real.sqrt ((kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv) * cR iv)) *
        Real.exp θ = dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) s t := by
      rw [hFt]
      unfold dDiag3
      simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [show cR iv * kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * (cR iv * kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv)) * (cR iv * kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv)) =
        (kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv) * cR iv) by ring]
    rw [e] at h1
    exact h1
  · have hA : 0 ≤ kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv) := by
      have := k3_pos hJ0 (s 0); have := k3_pos hJ0 (s 1); have := k3_pos hJ0 (s 2); positivity
    have hneg : (kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv) * cR iv) ≤ 0 := by
      have e : (kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * cR iv) * (kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv) * cR iv) =
          (kConc 3 (s 0) (G2Num.LinkS3c.J0S3 iv) * kConc 3 (s 1) (G2Num.LinkS3c.J0S3 iv) * kConc 3 (s 2) (G2Num.LinkS3c.J0S3 iv)) * (cR iv * cR iv) * cR iv := by ring
      rw [e]
      nlinarith [mul_nonneg hA (mul_self_nonneg (cR iv))]
    rw [Real.sqrt_eq_zero'.mpr hneg] at hP0
    have hfac := mem_mvfac (G2Num.L5S3.hQs3 iv) a (θ := 0) (hF_nonneg iv) ht (by
      rw [abs_zero]; exact mul_nonneg (div_nonneg hm (by positivity)) (abs_nonneg t))
    have h1 := SI.mem_mul hP0 hfac
    rw [zero_mul] at h1
    rw [dDiag3_zero_of_nonpos (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) hc s hJt]
    exact h1

theorem dsBL_mem3 (iv : IvData) (hC : HypC3 iv) (hL59 : iv.L ≤ 59) {t : ℝ} (ht : InI iv t) (s : ℕ)
    (hl : (stOf iv).t[s]! ≤ iv.L ∧ (stOf iv).h[s]! ≤ iv.L ∧ (stOf iv).b[s]! ≤ iv.L) (i : ℕ) (hi : i ≤ 3) :
    ((dsBL (stOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv) s)[i]!).Mem (dRe3 iv t i s) := by
  have H := Hyp3_of_hypC3 iv hC
  have hmod : iv.model = 3 := hC.1
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hAE : (cfOf iv).AE = iv.L + 20 := by rw [cfOf_m3 iv hmod]; rfl
  have hta := inI_abs3 iv hC ht
  have hJt := pos_of_abs3 iv hC hta
  obtain ⟨hlt, hlh, hlb⟩ := hl
  have hW : ∀ l ≤ iv.L, ((B0sOf iv).W[l]!).Mem (kConc 3 l (G2Num.LinkS3c.J0S3 iv) * cR iv) := by
    intro l hl
    rw [B0sOf_W iv l (by omega)]
    exact SI.mem_mul (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H l (by omega)).2.1 (SI.mem_pt iv.cwQ)
  have hBr := fun (l : ℕ) (hl : l ≤ iv.L) (y : ℝ) (hy : |y| ≤ G2Num.LinkS3c.hS3 iv) =>
    G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H l (by omega) (G2Num.LinkS3c.J0S3 iv + y) (ivl_of_abs iv hy)
  have hs3 : ((SI.smulN 3 (kapOf iv)).divN 10).Mem (3 * kapR iv / 10) := by
    have h := SI.mem_divN 10 (by norm_num) (SI.mem_smulN 3 (SI.mem_pt iv.kapQ))
    have e : ((3 : ℤ) : ℝ) * ((iv.kapQ : ℝ) / 2 ^ Q) / ((10 : ℤ) : ℝ) = 3 * kapR iv / 10 := by
      unfold kapR; push_cast; ring
    rwa [e] at h
  set t0 := (stOf iv).t[s]! with ht0
  set h0 := (stOf iv).h[s]! with hh0
  set b0 := (stOf iv).b[s]! with hb0
  have hP0 := mem_sqrt' (SI.mem_mul (SI.mem_mul (hW t0 hlt) (hW h0 hlh)) (hW b0 hlb))
  have haY : ∀ y, |y| ≤ G2Num.LinkS3c.hS3 iv →
      (((BIOf iv).r[t0]! + (BIOf iv).r[h0]! + (BIOf iv).r[b0]!).divN 2 - (SI.smulN 3 (kapOf iv)).divN 10).Mem
        ((rate 3 t0 (G2Num.LinkS3c.J0S3 iv + y) + rate 3 h0 (G2Num.LinkS3c.J0S3 iv + y) + rate 3 b0 (G2Num.LinkS3c.J0S3 iv + y)) / 2 - 3 * kapR iv / 10) := fun y hy =>
    SI.mem_sub (mem_divN2 (SI.mem_add (SI.mem_add (hBr t0 hlt y hy).1 (hBr h0 hlh y hy).1) (hBr b0 hlb y hy).1)) hs3
  have hD0 := D0_mem3 iv hC ht ![t0, h0, b0] _ (by simpa only [vec3_0, vec3_1, vec3_2] using hP0) _
    (fun y hy => by simpa only [vec3_0, vec3_1, vec3_2] using haY y hy)
  have ha := haY t hta
  have ha1 := mem_divN2 (SI.mem_add (SI.mem_add (hBr t0 hlt t hta).2.1 (hBr h0 hlh t hta).2.1) (hBr b0 hlb t hta).2.1)
  have ha2 := mem_divN2 (SI.mem_add (SI.mem_add (hBr t0 hlt t hta).2.2.1 (hBr h0 hlh t hta).2.2.1) (hBr b0 hlb t hta).2.2.1)
  have hval : dRe3 iv t i s = iteratedDeriv i (dDiag3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) ![t0, h0, b0]) t := rfl
  rw [hval, dReT3_val (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) t hJt ![t0, h0, b0] i hi]
  simp only [vec3_0, vec3_1, vec3_2]
  unfold dsBL
  dsimp only
  interval_cases i
  · rw [get4_0, show ∀ x y z : ℝ, pkR 0 x y z = 1 from fun _ _ _ => rfl, mul_one]
    exact hD0
  · rw [get4_1, show ∀ x y z : ℝ, pkR 1 x y z = x from fun _ _ _ => rfl]
    exact SI.mem_mul hD0 ha
  · rw [get4_2, show ∀ x y z : ℝ, pkR 2 x y z = x * x + y from fun _ _ _ => rfl]
    exact SI.mem_mul hD0 (SI.mem_add (SI.mem_mul ha ha) ha1)
  · rw [get4_3, show ∀ x y z : ℝ, pkR 3 x y z = x * x * x + 3 * (x * y) + z from fun _ _ _ => rfl]
    have h3 := SI.mem_smulN 3 (SI.mem_mul ha ha1)
    rw [show ((3 : ℤ) : ℝ) = 3 by norm_num] at h3
    exact SI.mem_mul hD0 (SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul ha ha) ha) h3) ha2)

theorem blA_mem3 (iv : IvData) (hC : HypC3 iv) (hL59 : iv.L ≤ 59) (κc : ℕ → ℝ) (hL : L53At3 iv κc) {t : ℝ} (ht : InI iv t)
    (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 3) :
    (((BLOf iv).A1M[f]!)[k]!).MemM (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc t f k) ∧
      (((BLOf iv).A2M[f]!)[k]!).MemM (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc t f k) := by
  have hmod : iv.model = 3 := hC.1
  obtain ⟨hwf1, hwf2, hce1, hce2⟩ := hL
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hfs : (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsBL; simp
  have hw : ∀ l < (wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k).size,
      ((((wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k).map toPlo)[l]! : ℤ) : ℝ) ≤
        iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) t * 2 ^ P ∧
      iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) t * 2 ^ P ≤
        ((((wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k).map toPhi)[l]! : ℤ) : ℝ) := by
    intro l hl'
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsBL_mem3 iv hC hL59 ht f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  constructor
  · rw [BLOf_eq, buildBL_eq, opfam_A1M _ _ _ _ _ _ f k hf hk]
    apply mem_toFacM
    unfold aRe3
    refine mem_assembleF (w := fun l =>
      iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) t) hce1
      (fun l hl => hw l (by simpa using hl)) ?_
    intro e he q hq
    have := hwf1.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega
  · rw [BLOf_eq, buildBL_eq, opfam_A2M _ _ _ _ _ _ f k hf hk]
    apply mem_toFacM
    unfold aRe3
    refine mem_assembleF (w := fun l =>
      iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) t) hce2
      (fun l hl => hw l (by simpa using hl)) ?_
    intro e he q hq
    have := hwf2.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

theorem blD_mem3 (iv : IvData) (hC : HypC3 iv) (hL59 : iv.L ≤ 59) {t : ℝ} (ht : InI iv t) (hst : G2Num.L5SV3.stmt_states3V_eq) (hlab : StLabels iv.L) (i : ℕ)
    (hi : i ≤ 3) : ((BLOf iv).Dl[i]!).Mem (nSt iv) (dRe3 iv t i) ∧ ((BLOf iv).Dr[i]!).Mem (nSt iv) (dRe3 iv t i) := by
  have hmod : iv.model = 3 := hC.1
  have hsz := stOf_size3 iv hmod hst
  have hl : ∀ j < (stOf iv).t.size, (stOf iv).t[j]! ≤ iv.L ∧ (stOf iv).h[j]! ≤ iv.L ∧ (stOf iv).b[j]! ≤ iv.L := by
    intro j hj
    rw [hsz] at hj
    obtain ⟨a, b, c⟩ := hlab j hj
    rw [stOf_t3 iv hmod hst, stOf_h3 iv hmod hst, stOf_b3 iv hmod hst]
    exact ⟨a, b, c⟩
  rw [BLOf_eq, buildBL_Dr, buildBL_Dl, get_range_map _ (by omega : i < 4), get_range_map _ (by omega : i < 4),
    Array.map_map, Array.map_map, ← hsz]
  constructor
  · refine ivec_mem_of _ _ _ (fun j hj => ?_)
    have := SI.mem_mul (dsBL_mem3 iv hC hL59 ht j (hl j hj) i hi) mem_one'
    rw [mul_one] at this
    exact this
  · exact ivec_mem_of _ _ _ (fun j hj => dsBL_mem3 iv hC hL59 ht j (hl j hj) i hi)

theorem blEncl3_3_of_labels (hlab : ∀ L, StLabels L) (hst : G2Num.L5SV3.stmt_states3V_eq) : stmt_S0_blEncl3_3 := by
  intro iv hC hL59 κc hL t ht
  refine ⟨fun i hi => blD_mem3 iv hC hL59 ht hst (hlab iv.L) i hi, fun f hf k hk => ?_⟩
  obtain ⟨hn1, hp1, hi1, hn2, hp2, hi2⟩ := blA_shape iv f hf k hk
  obtain ⟨hm1, hm2⟩ := blA_mem3 iv hC hL59 κc hL ht f hf k hk
  refine ⟨hm1, hm2, ?_, ?_, ?_, ?_⟩
  · rw [hn1]; exact hL.1.1
  · rw [hn2]; exact hL.2.1.1
  · rw [hp1, hi1]; exact rows_of_wf _ _ _ _ hL.1
  · rw [hp2, hi2]; exact rows_of_wf _ _ _ _ hL.2.1

theorem blEncl3_3_of_enum (hE : stmt_stRep_isEnum) (hst : G2Num.L5SV3.stmt_states3V_eq) : stmt_S0_blEncl3_3 :=
  blEncl3_3_of_labels (labels_of_enum hE) hst

end G2Num.CertSJ3N.M
