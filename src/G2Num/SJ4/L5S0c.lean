/- patched from L5S0c.lean 3652f0bc with (6 replacements) -/
/- generated (mode m2s4c) from L5S0c.lean 117f0e3d -/
/-
G2Num.SJ4.L5S0c (kernel-only; S0.2, core 5c, model 4): the interval family BLOf encloses the factor data at every t of the interval,
orders ≤ 3, for L ≤ 59 (stmt_S0_blEncl3, G2Num.CertStmtsS0c). The new ingredient against S0.1 is the mean-value factor: a positive
F with F' = F ρ and |ρ| ≤ C on [-h, h] has F t = F 0 e^θ with |θ| ≤ C |t| (mv_exp, by the mean value inequality for log F); with
F = W4(J0 + ·) e^{-κ·/5} (weights) and F = dDiag (diagonal, c > 0) this gives the core's factors expI (sym (cdQ (h · mag ρ))).
-/
import G2Num.SJ4.L5S0b
import G2Num.SJ4.CertStmtsS0c

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-! ### the mean-value factor -/

theorem mv_exp {F ρ : ℝ → ℝ} {h C : ℝ} (hF : ∀ y, |y| ≤ h → HasDerivAt F (F y * ρ y) y) (hpos : ∀ y, |y| ≤ h → 0 < F y)
    (hρ : ∀ y, |y| ≤ h → |ρ y| ≤ C) {t : ℝ} (ht : |t| ≤ h) : ∃ θ, |θ| ≤ C * |t| ∧ F t = F 0 * Real.exp θ := by
  have hh : 0 ≤ h := le_trans (abs_nonneg t) ht
  have hmem : ∀ y, y ∈ Set.Icc (-h) h ↔ |y| ≤ h := fun y => by rw [Set.mem_Icc, abs_le]
  have hd : ∀ y ∈ Set.Icc (-h) h, HasDerivWithinAt (fun y => Real.log (F y)) (ρ y) (Set.Icc (-h) h) y := by
    intro y hy
    have hy' := (hmem y).mp hy
    have h1 := (hF y hy').log (ne_of_gt (hpos y hy'))
    have e : F y * ρ y / F y = ρ y := by field_simp [ne_of_gt (hpos y hy')]
    rw [e] at h1
    exact h1.hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc (-h) h, ‖ρ y‖ ≤ C := fun y hy => by rw [Real.norm_eq_abs]; exact hρ y ((hmem y).mp hy)
  have h00 : |(0 : ℝ)| ≤ h := by simpa using hh
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _) ((hmem 0).mpr h00) ((hmem t).mpr ht)
  refine ⟨Real.log (F t) - Real.log (F 0), ?_, ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at key
    exact key
  · rw [Real.exp_sub, Real.exp_log (hpos t ht), Real.exp_log (hpos 0 h00)]
    field_simp [ne_of_gt (hpos 0 h00)]

/-- the core's factor expI (sym (cdQ (hq · mag x))) holds e^θ when |θ| ≤ (mag x / 2^Q) |t| and |t| ≤ hq / 2^Q -/
theorem mem_mvfac (hq : ℤ) (x : SI) {θ t : ℝ} (hq0 : 0 ≤ hq) (ht : |t| * 2 ^ Q ≤ (hq : ℝ))
    (hθ : |θ| ≤ (SI.mag x : ℝ) / 2 ^ Q * |t|) : (expI (SI.sym (cdQ (hq * SI.mag x)))).Mem (Real.exp θ) := by
  apply mem_expI
  apply SI.mem_sym
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  have hm : (0 : ℝ) ≤ (SI.mag x : ℝ) := by unfold SI.mag; positivity
  have hc := le_cdQ (hq * SI.mag x)
  push_cast at hc
  calc |θ| * 2 ^ Q ≤ (SI.mag x : ℝ) / 2 ^ Q * |t| * 2 ^ Q := by gcongr
    _ = (SI.mag x : ℝ) * (|t| * 2 ^ Q) / 2 ^ Q := by field_simp
    _ ≤ (SI.mag x : ℝ) * (hq : ℝ) / 2 ^ Q := by gcongr
    _ = (hq : ℝ) * (SI.mag x : ℝ) / 2 ^ Q := by ring
    _ ≤ _ := hc

theorem abs_le_mag_div {a : SI} {x : ℝ} (ha : a.Mem x) : |x| ≤ (SI.mag a : ℝ) / 2 ^ Q := by
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  rw [le_div_iff₀ h2]
  exact TM.mem_mag ha

/-! ### the interval -/

theorem hF_nonneg (iv : IvData) : 0 ≤ G2Num.L5S.hQs iv := by unfold G2Num.L5S.hQs; positivity

theorem inI_abs (iv : IvData) (hC : HypC iv) {t : ℝ} (ht : InI iv t) : |t| ≤ G2Num.Link5c.hS iv := by
  obtain ⟨_, _, _, _, _, _, hhe, _, _⟩ := hyp4_of_hypC iv hC
  have hc := G2Num.L5S.hQs_cast iv hhe
  have h2 : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  unfold InI at ht
  rw [G2Num.L5S.QS_eq, hc] at ht
  exact le_of_mul_le_mul_right ht h2

theorem J0hF_pos (iv : IvData) (hC : HypC iv) : 0 < G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv := by
  obtain ⟨_, _, _, _, _, he, hhe, hpos, _⟩ := hyp4_of_hypC iv hC
  exact (G2Num.L5S.endpointsS_pos he hhe hpos).1

theorem ivl_of_abs (iv : IvData) {y : ℝ} (hy : |y| ≤ G2Num.Link5c.hS iv) : G2Num.Link5c.J0S iv + y ∈ G2Num.L5S.IvlS iv := by
  unfold G2Num.L5S.IvlS
  rw [abs_le] at hy
  constructor <;> linarith [hy.1, hy.2]

theorem pos_of_abs (iv : IvData) (hC : HypC iv) {y : ℝ} (hy : |y| ≤ G2Num.Link5c.hS iv) : 0 < G2Num.Link5c.J0S iv + y := by
  have := J0hF_pos iv hC
  rw [abs_le] at hy
  linarith [hy.1]

/-! ### the interval family -/

/-- the weight families of buildBL (its inner lambda, verbatim) -/
def famsBL (cf : Cfg) (c : Ctx) (B0 BI : BTab) (kap : SI) : Array (Array SI × Array SI) :=
  (Array.range (cf.LV + 1)).map (fun l =>
    wfam (B0.W[l]! * expI (SI.sym (cdQ (c.h * SI.mag (BI.r[l]! - kap.divN 5))))) BI.r[l]! BI.r1[l]! BI.r2[l]! BI.r3[l]!
      (kap.divN 5))

/-- the per-state diagonal data of buildBL (its inner lambda, verbatim) -/
def dsBL (st : States) (c : Ctx) (B0 BI : BTab) (kap : SI) (s : ℕ) : Array SI :=
  let s3 := (SI.smulN 3 kap).divN 10
  let t := st.t[s]!
  let h := st.h[s]!
  let b := st.b[s]!
  let P0 := SI.sqrt (B0.W[t]! * B0.W[h]! * B0.W[b]!)
  let a := (BI.r[t]! + BI.r[h]! + BI.r[b]!).divN 2 - s3
  let D0 := P0 * expI (SI.sym (cdQ (c.h * SI.mag a)))
  let a1 := (BI.r1[t]! + BI.r1[h]! + BI.r1[b]!).divN 2
  let a2 := (BI.r2[t]! + BI.r2[h]! + BI.r2[b]!).divN 2
  #[D0, D0 * a, D0 * (a * a + a1), D0 * (a * a * a + SI.smulN 3 (a * a1) + a2)]

theorem buildBL_eq (cf : Cfg) (S : Struct) (st : States) (c : Ctx) (B0 BI : BTab) (kap linv : SI) (swap : Bool) :
    buildBL cf S st c B0 BI kap linv swap = buildOp S swap (famsBL cf c B0 BI kap) 3 (buildBL cf S st c B0 BI kap linv swap).Dr
      (buildBL cf S st c B0 BI kap linv swap).Dl := rfl

theorem buildBL_Dr (cf : Cfg) (S : Struct) (st : States) (c : Ctx) (B0 BI : BTab) (kap linv : SI) (swap : Bool) :
    (buildBL cf S st c B0 BI kap linv swap).Dr =
      (Array.range 4).map (fun i => ivecOfSI (((Array.range st.t.size).map (dsBL st c B0 BI kap)).map (fun d => d[i]!))) := rfl

theorem buildBL_Dl (cf : Cfg) (S : Struct) (st : States) (c : Ctx) (B0 BI : BTab) (kap linv : SI) (swap : Bool) :
    (buildBL cf S st c B0 BI kap linv swap).Dl =
      (Array.range 4).map (fun i => ivecOfSI (((Array.range st.t.size).map (dsBL st c B0 BI kap)).map
        (fun d => d[i]! * linv))) := rfl

theorem BLOf_eq (iv : IvData) :
    BLOf iv = buildBL (cfOf iv) (SOf iv) (stOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv) SI.one (swpOf iv) := rfl

/-! ### the weights over the interval -/

theorem wPl_one (J0 c κ : ℝ) (l : ℕ) (t : ℝ) : wPl J0 c κ l t = c * wPl J0 1 κ l t := by
  unfold wPl; ring

theorem wsBL_mem (iv : IvData) (hC : HypC iv) (hL59 : iv.L ≤ 59) {t : ℝ} (ht : InI iv t) (f : ℕ) (hf : f < 2) (k : ℕ)
    (hk : k ≤ 3) (l : ℕ) (hl : l ≤ (cfOf iv).LV) :
    ((wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k)[l]!).Mem
      (iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) t) := by
  have H := hyp4_of_hypC iv hC
  have hmod : iv.model = 4 := hC.1
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m4 iv hmod]; rfl
  have hAE : (cfOf iv).AE = iv.L + 20 := by rw [cfOf_m4 iv hmod]; rfl
  have hlA : l ≤ (cfOf iv).AE := by omega
  have hta := inI_abs iv hC ht
  have hBr := fun (y : ℝ) (hy : |y| ≤ G2Num.Link5c.hS iv) => G2Num.L5S.bessel_rS_holds iv (cfOf iv) H l hlA (G2Num.Link5c.J0S iv + y) (ivl_of_abs iv hy)
  have hs : ((kapOf iv).divN 5).Mem (kapR iv / 5) := by
    have h := SI.mem_divN 5 (by norm_num) (SI.mem_pt iv.kapQ)
    rwa [show ((5 : ℤ) : ℝ) = 5 by norm_num] at h
  -- the mean-value factor of the weight
  obtain ⟨θ, hθ, hFt⟩ := mv_exp (F := wPl (G2Num.Link5c.J0S iv) 1 (kapR iv) l) (ρ := fun y => rate 4 l (G2Num.Link5c.J0S iv + y) - kapR iv / 5)
    (h := G2Num.Link5c.hS iv) (C := (SI.mag ((BIOf iv).r[l]! - (kapOf iv).divN 5) : ℝ) / 2 ^ Q)
    (fun y hy => hasDerivAt_wPl (G2Num.Link5c.J0S iv) 1 (kapR iv) l (pos_of_abs iv hC hy))
    (fun y hy => by
      unfold wPl
      have := W4_pos (pos_of_abs iv hC hy) l
      positivity)
    (fun y hy => abs_le_mag_div (SI.mem_sub (hBr y hy).1 hs)) hta
  have hW0 : ((B0sOf iv).W[l]!).Mem (W4 (G2Num.Link5c.J0S iv) l * cR iv) := by
    rw [B0sOf_W iv l hl]
    exact SI.mem_mul (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H l hl).2.1 (SI.mem_pt iv.cwQ)
  have hfac := mem_mvfac (G2Num.L5S.hQs iv) ((BIOf iv).r[l]! - (kapOf iv).divN 5) (hF_nonneg iv) ht hθ
  have hWt : ((B0sOf iv).W[l]! * expI (SI.sym (cdQ ((ctxOf iv).h * SI.mag ((BIOf iv).r[l]! - (kapOf iv).divN 5))))).Mem
      (wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l t) := by
    have h1 := SI.mem_mul hW0 hfac
    have e : W4 (G2Num.Link5c.J0S iv) l * cR iv * Real.exp θ = wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l t := by
      rw [wPl_one, hFt]
      have h0 := wPl_zero (G2Num.Link5c.J0S iv) 1 (kapR iv) l
      rw [h0]; ring
    rw [e] at h1
    exact h1
  have hBt := hBr t hta
  have hwf := wfam_holds _ _ _ _ _ _ _ _ _ _ _ _ hWt hBt.1 hBt.2.1 hBt.2.2.1 hBt.2.2.2 hs k hk
  have hd := deriv_holds (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) t l k (pos_of_abs iv hC hta) hk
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

end G2Num.CertSJ4.M
