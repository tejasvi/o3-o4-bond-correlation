/-
G2NumX.IterRad3 (kernel-only; generated with scripts/ and the hand blocks
scripts/n3irhand/*.lean; do not edit by hand): iter_rad_3_ofF : stmt_S1_frame2_3 -> stmt_iter_rad_3F,
the N = 3 port of s3_iter_rad_of (G2Num.S3S10Sign 8bfa4bf8 l.445) with the blocks it uses from S3S7Bvec, S3S8Iter,
S3S9Eps, S3S8Trunc, S3S8Model and S3S8Bound, each renamed NAME -> NAMEIR3. Model 3 enters in three places (hand blocks): the CT
constant's sign uses ctValid's model-3 clause (s3_ctCon3_nonnegIR3), Qb >= 0 uses that Qb is the upper end of an interval square
root (Qb_nonnegIR3), and lhi_1 >= llo_1 uses stmt_S1_frame2_3 (s3_lhi_ge_lloIR3).
-/
import G2Num.CertStmtsSt3
import G2NumX.CertStmtsIR3F
import G2Num.L5CTc
import G2Num.L5QbB
import G2Num.L5Trunc
import G2NumX.IterRad3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace











/-- **the core's trel bounds the closed form of E at II + 2** -/
theorem trel_geIR3F (iv : IvData) (s : ItSt) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOfF iv) (hr : 0 ≤ (rhoOf iv : ℝ))
    (hQb : 0 ≤ ((tcC iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ)) (hbx : ∀ j < II + 2, 0 ≤ (bxOf iv s j : ℝ)) :
    truncEIR3 ((rhoOf iv : ℝ) / 2 ^ Q) (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv))
      (fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (II + 2) ≤ (trelOfF iv s : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hub : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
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
  have hB : ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv)) ≤ (trelBOfF iv : ℝ) / 2 ^ Q := by
    set w : ℤ := umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv) with hw
    have h := (SI.mem_div (SI.mem_pt w) (SI.mem_pt (u0bOfF iv)) (Or.inl (show (0 : ℤ) < (SI.pt (u0bOfF iv)).lo from hu0b))).2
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
    have hwu : (w : ℝ) / (u0bOfF iv : ℝ) ≤ (trelBOfF iv : ℝ) / 2 ^ Q := by
      rw [le_div_iff₀ hQ0]
      have e : (w : ℝ) / 2 ^ Q / ((u0bOfF iv : ℝ) / 2 ^ Q) = (w : ℝ) / (u0bOfF iv : ℝ) := by field_simp
      unfold trelBOfF
      rw [← hw, ← e]
      exact h
    calc ρ' ^ (II + 2) * (((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv)) =
          (ρ' ^ (II + 2) * ((tcC iv).Qb : ℝ) * (ebsOf iv : ℝ) / 2 ^ Q) / (u0bOfF iv : ℝ) := by field_simp
      _ ≤ (w : ℝ) / (u0bOfF iv : ℝ) := div_le_div_of_nonneg_right hm2 hub.le
      _ ≤ _ := hwu
  unfold trelOfF
  push_cast
  rw [add_div]
  rw [show II + 2 - 1 = II + 1 from rfl] at hsAge
  linarith [hA, hsAge, hB]

























theorem s3_verdict_partsIR3F {iv : IvData} (hv : verdictOfF iv = true) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) :
    frameOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧
      truncClassOkF iv s data0 = true := by
  unfold verdictOfF at hv
  simp only [hs, hd, Bool.and_eq_true, and_assoc] at hv
  obtain ⟨-, h2, h3, h4, h5, h6, -, h8, -⟩ := hv
  exact ⟨h2, h3, h4, h5, h6, h8⟩

theorem s3_tcoIR3F {iv : IvData} {s : ItSt} {data : Array CData} (h : truncClassOkF iv s data = true) :
    0 < u0bOfF iv ∧ SQ < 2 * (kap0Of iv data - trelOfF iv s) ∧ 0 < kap0Of iv data ∧ 0 < (veOfF iv s data).lo ∧
      SQ < 2 * deneOfF iv s data ∧ 0 < (SI.one - SI.pt (thTrOf iv 0)).lo := by
  unfold truncClassOkF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h





theorem s3_trel_nonnegIR3F {iv : IvData} (hC2 : HypC2_3 iv) (htc : (tcC iv).ok = true) (s : ItSt)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) (hu0b : 0 < u0bOfF iv) : 0 ≤ trelOfF iv s := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hρ1 := rho_ge_oneIR3 htl ht0
  have hr0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) := by
    have h := mul_nonneg (show (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q by linarith) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h
  have hQb := Qb_nonnegIR3 hC2.1 htc
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebsIR3 iv (s3_inI_zeroIR3 iv))
  have hbx : ∀ j, (0 : ℝ) ≤ (bxOf iv s j : ℝ) := fun j => by exact_mod_cast s3_bx_nonnegIR3 hC2 s j
  have h := trel_geIR3F iv s hllo hu0b hr0 hQb hebs (fun j _ => hbx j)
  have hu0b' : (0 : ℝ) < (u0bOfF iv : ℝ) := by exact_mod_cast hu0b
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hE := truncE_nonnegIR3 (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (E0 := ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOfF iv))
    (c := fun j => (bxOf iv s j : ℝ) / lloOf iv 0) (div_nonneg hr0 hQ0.le)
    (div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le) (fun j => div_nonneg (hbx j) hl'.le) (II + 2)
  exact s3_int_nonneg_of_divIR3 (le_trans hE h)




theorem s3_dy_geIR3F {iv : IvData} {s : ItSt} {data : Array CData} (hkt : trelOfF iv s < kap0Of iv data) :
    (trelOfF iv s : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q) ≤ (dyOfF iv s data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_mul (SI.mem_pt (trelOfF iv s)) (SI.mem_add mem_one' (SI.mem_pt (yv0Of iv data))))
    (SI.mem_sub (SI.mem_pt (kap0Of iv data)) (SI.mem_pt (trelOfF iv s)))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data) - SI.pt (trelOfF iv s)).lo by
      show (0 : ℤ) < kap0Of iv data - trelOfF iv s; omega))).2
  unfold dyOfF
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_nonnegIR3F {iv : IvData} {s : ItSt} {data : Array CData} (htr : 0 ≤ trelOfF iv s)
    (hkt : SQ < 2 * (kap0Of iv data - trelOfF iv s)) (hk : 0 < kap0Of iv data) : 0 ≤ dyOfF iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hSQ := s3_SQ_posIR3
  have hkt' : trelOfF iv s < kap0Of iv data := by omega
  have h := s3_dy_geIR3F hkt'
  have hy := s3_yv0_geIR3 (iv := iv) (data := data) hk
  have he : (0 : ℝ) ≤ 1 + (eps0Of data : ℝ) / 2 ^ Q :=
    add_nonneg zero_le_one (div_nonneg (by exact_mod_cast s3_eps0_nonnegIR3 data) hQ0.le)
  have hk' : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk) hQ0
  have hyv : (0 : ℝ) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := le_trans (div_nonneg he hk'.le) hy
  have hd : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < kap0Of iv data - trelOfF iv s by omega)) hQ0
  have h0 : (0 : ℝ) ≤ (trelOfF iv s : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOfF iv s : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast htr) hQ0.le) (add_nonneg zero_le_one hyv)) hd.le
  exact s3_int_nonneg_of_divIR3 (le_trans h0 h)






theorem s3_ed_geIR3F {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < deneOfF iv s data) :
    2 * (1 + (eps0fOfF iv s data : ℝ) / 2 ^ Q) * (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) *
      ((eps0fOfF iv s data : ℝ) / 2 ^ Q) / ((deneOfF iv s data : ℝ) / 2 ^ Q) ≤ (edOfF iv s data : ℝ) / 2 ^ Q := by
  -- the definition as a function (the kernel compares the bodies structurally; at one argument it would first
  -- reduce the projection .hi of the body and evaluate the core's numbers)
  have he : edOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) *
      SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data)).hi := rfl
  have he' : edOfF iv s data = (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) *
      SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOfF iv s data) / SI.pt (deneOfF iv s data)).hi :=
    congrFun (congrFun (congrFun he iv) s) data
  rw [he']
  exact s3_ed_genIR3 _ _ _ hd

theorem s3_ed_nonnegIR3F {iv : IvData} {s : ItSt} {data : Array CData} (hdy : 0 ≤ dyOfF iv s data)
    (hd : 0 < deneOfF iv s data) (hr : 0 ≤ r21Of iv) : 0 ≤ edOfF iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3_ed_geIR3F (iv := iv) (s := s) (data := data) hd
  have he : (0 : ℝ) ≤ (eps0fOfF iv s data : ℝ) / 2 ^ Q := by
    unfold eps0fOfF; push_cast
    exact div_nonneg (add_nonneg (by exact_mod_cast s3_eps0_nonnegIR3 data) (by exact_mod_cast hdy)) hQ0.le
  have hr' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast hr
  have hR : ∀ k, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k =>
    div_nonneg (le_trans (mul_nonneg (pow_nonneg (div_nonneg hr' hQ0.le) _) hQ0.le) (s3_r21P_geIR3 iv hr' k)) hQ0.le
  have hRr : (0 : ℝ) ≤ ((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q := by
    push_cast; rw [add_div]; exact add_nonneg (hR _) (hR _)
  have hd' : (0 : ℝ) < (deneOfF iv s data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd) hQ0
  have h0 : (0 : ℝ) ≤ 2 * (1 + (eps0fOfF iv s data : ℝ) / 2 ^ Q) *
      (((r21POf iv (II + 1) + r21POf iv (II + 2) : ℤ) : ℝ) / 2 ^ Q) * ((eps0fOfF iv s data : ℝ) / 2 ^ Q) /
        ((deneOfF iv s data : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one he)) hRr) he) hd'.le
  exact s3_int_nonneg_of_divIR3 (le_trans h0 h)








/-- **iter_rad_3_ofF** (N = 3;: stmt_iter_rad_3F from stmt_S1_frame2_3. s3_iter_rad_of
(S3S10Sign 8bfa4bf8 l.445) with HypC2_3, the model-3 sign lemmas and S1 at N = 3 (hand block: the S1 input) -/
theorem iter_rad_3_ofF (h1 : stmt_S1_frame2_3) : stmt_iter_rad_3F := by
  intro iv hC2 hv s hs data0 hd
  obtain ⟨hF, hG, hT, hS1, hS2, htco⟩ := s3_verdict_partsIR3F hv hs hd
  obtain ⟨hu0b, hkt, hk, -, hdene, -⟩ := s3_tcoIR3F htco
  obtain ⟨ht0, -⟩ := s3_schur1IR3 hS1
  have hl := s3_schur2IR3 hS2
  have htl : tausOf iv < lloOf iv 0 := hl 0 (by norm_num)
  have hl1 : tausOf iv < lloOf iv 1 := hl 1 (by norm_num)
  have htr := s3_trel_nonnegIR3F hC2 (s3_truncOk_tcIR3 hT) s htl ht0 hu0b
  have hdy := s3_dy_nonnegIR3F htr hkt hk
  have hll1 := s3_lhi_ge_lloIR3 h1 hC2 hF hG hS1 (k := 1) (by norm_num)
  have hr : 0 ≤ r21Of iv := s3_r21_nonnegIR3 (by omega) (by omega)
  have hSQ := s3_SQ_posIR3
  exact ⟨hdy, s3_ed_nonnegIR3F hdy (by omega) hr⟩

end G2Num.Cert5c
