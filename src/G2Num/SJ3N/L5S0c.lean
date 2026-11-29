/- G2Num.SJ3N.L5S0c (generated from G2Num.L5S0c; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.CertStmtsS0c
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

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

theorem hF_nonneg (iv : IvData) : 0 ≤ G2Num.L5S3.hQs3 iv := by unfold G2Num.L5S3.hQs3; positivity

theorem ivl_of_abs (iv : IvData) {y : ℝ} (hy : |y| ≤ G2Num.LinkS3c.hS3 iv) : G2Num.LinkS3c.J0S3 iv + y ∈ G2Num.L5S3.IvlS3 iv := by
  unfold G2Num.L5S3.IvlS3
  rw [abs_le] at hy
  constructor <;> linarith [hy.1, hy.2]

def famsBL (cf : Cfg) (c : Ctx) (B0 BI : BTab) (kap : SI) : Array (Array SI × Array SI) :=
  (Array.range (cf.LV + 1)).map (fun l =>
    wfam (B0.W[l]! * expI (SI.sym (cdQ (c.h * SI.mag (BI.r[l]! - kap.divN 5))))) BI.r[l]! BI.r1[l]! BI.r2[l]! BI.r3[l]!
      (kap.divN 5))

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

end G2Num.CertSJ3N.M
