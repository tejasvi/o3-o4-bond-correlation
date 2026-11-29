/- generated from G2NumX.S3S7BvecN3F 5b258fc7 -/
/-
G2NumX.S3S7BvecN3F (kernel-only; hand-written; the plan / v2 98e2cafb: the model-3 S8 start over bvtOf):
the boundary vector at N = 3 over fixed mirror G2Num.CertMirror5cbF, sign-aware. Every cut state's values carry
g = gFac(t, h, bb) of either sign (S10N3Base.inner_eS3_bvec3): the core's b0 encloses g F(0), F = bF the positive function of the
N = 4 proof (gSOf encloses g by gFacP_spec); the fixed bIt = b0 * ⟨(expPt (-eh)).lo, (expPt eh).hi⟩ encloses g F(τ) = g F(0) e^θ
by one SI.mul. Adapted from the generated bvals_memN3 / bvt_enclN3 (S3S7Bvec bvals_mem / bvt_encl, the frozen set, at
N = 3): the fixed mirror's bvalsOf and bvtOf (minimal F version; swlOf, gSOf, rbmOf, swl_mem and mem_rbm
are the N = 4 / N = 3 ones), the factor g, and the fixed bIt. Revised (the earlier version 3ec47a1a is superseded).
-/
import G2SJ.BvecM3y
import G2Num.CertMirrorS3yb
import G2Num.SixJ2
import G2SJ.S3S1Frame3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertS3y MeasureTheory
open scoped InnerProductSpace

/-- the signed 3j factor of cut state j: g = gFac(t, h, bb) of its labels -/
def gStN3 (iv : IvData) (j : ℕ) : ℝ := G2Num.SixJ.gFac (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]!

/-- the core's gS at model 3 encloses g (gFacP_spec, factorial table 3 LL + 2) -/
theorem gSOf_mem3 (iv : IvData) (hm : iv.model = 3) {x y z : ℕ} (hxyz : x + y + z + 1 ≤ 3 * (cfOf iv).LL + 2) :
    (gSOf iv x y z).Mem (G2Num.SixJ.gFac x y z) := by
  unfold gSOf
  rw [if_pos (by simp [hm])]
  exact G2Num.SixJ.gFacP_spec (3 * (cfOf iv).LL + 2) Q x y z hxyz

/-- **the fixed bIt** encloses g F(τ) for g of either sign: g F(τ) = g F(0) e^θ with |θ| ≤ eh / 2^Q, and
⟨(expPt (-eh)).lo, (expPt eh).hi⟩ encloses e^θ -/
theorem mem_bItN3F (iv : IvData) (hC : HypC3 iv) (a b c : ℕ) (g : ℝ) (b0 rrI : SI)
    (hb0 : b0.Mem (g * bF (J0S3 iv) (kbR iv) a b c 0))
    (hrr : ∀ y, |y| ≤ G2Num.LinkS3c.hS3 iv → rrI.Mem (bR0 (J0S3 iv) (kbR iv) a b c y)) {τ : ℝ} (hτ : InI iv τ) :
    (b0 * (⟨(expPt (-(cdQ (G2Num.L5S3.hQs3 iv * SI.mag rrI)))).lo, (expPt (cdQ (G2Num.L5S3.hQs3 iv * SI.mag rrI))).hi⟩ : SI)).Mem
      (g * bF (J0S3 iv) (kbR iv) a b c τ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have htF := inI_abs3 iv hC hτ
  obtain ⟨θ, hθ, eF⟩ := mv_exp (F := bF (J0S3 iv) (kbR iv) a b c) (ρ := bR0 (J0S3 iv) (kbR iv) a b c)
    (h := G2Num.LinkS3c.hS3 iv) (C := (SI.mag rrI : ℝ) / 2 ^ Q)
    (fun y hy => hasDerivAt_bF _ _ a b c (pos_of_abs3 iv hC hy))
    (fun y hy => bF_pos _ _ a b c (pos_of_abs3 iv hC hy))
    (fun y hy => abs_le_mag_div (hrr y hy)) htF
  set eh : ℤ := cdQ (G2Num.L5S3.hQs3 iv * SI.mag rrI) with heh
  have hθe : |θ| ≤ (eh : ℝ) / 2 ^ Q := by
    have hm : (0 : ℝ) ≤ (SI.mag rrI : ℝ) := by unfold SI.mag; positivity
    have hc := le_cdQ (G2Num.L5S3.hQs3 iv * SI.mag rrI)
    push_cast at hc
    have hτq : |τ| ≤ (G2Num.L5S3.hQs3 iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hτ
    calc |θ| ≤ (SI.mag rrI : ℝ) / 2 ^ Q * |τ| := hθ
      _ ≤ (SI.mag rrI : ℝ) / 2 ^ Q * ((G2Num.L5S3.hQs3 iv : ℝ) / 2 ^ Q) := by gcongr
      _ = ((G2Num.L5S3.hQs3 iv : ℝ) * (SI.mag rrI : ℝ) / 2 ^ Q) / 2 ^ Q := by ring
      _ ≤ (eh : ℝ) / 2 ^ Q := by gcongr
  have hE : (⟨(expPt (-eh)).lo, (expPt eh).hi⟩ : SI).Mem (Real.exp θ) := by
    have ha := (mem_expPt (-eh)).1
    have hc := (mem_expPt eh).2
    constructor
    · show ((expPt (-eh)).lo : ℝ) ≤ Real.exp θ * 2 ^ Q
      refine le_trans ha (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ0.le)
      have h1 := neg_abs_le θ
      have h2 : (((-eh : ℤ)) : ℝ) / 2 ^ Q = -((eh : ℝ) / 2 ^ Q) := by push_cast; ring
      rw [h2]; linarith
    · show Real.exp θ * 2 ^ Q ≤ ((expPt eh).hi : ℝ)
      exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans (le_abs_self θ) hθe)) hQ0.le) hc
  rw [eF]
  exact mem_congr (SI.mem_mul hb0 hE) (by ring)

/-- **the boundary values of cut state j at N = 3** (sign-aware): the four entries of bvalsOf enclose g F(0), g F(0) ρ(0),
g F(0) (ρ(0)² + ρ'(0)) / 2 and, at every τ of the interval, g F(τ) (ρ³ + 3 ρ ρ' + ρ'')(τ) / 6, with g = gStN3 iv j -/
theorem bvals_memN3F (iv : IvData) (hC : HypC3 iv) {j : ℕ} (hj : j < nSt iv) :
    (((bvalsOf iv)[j]!)[0]!).Mem (gStN3 iv j * bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) ∧
    (((bvalsOf iv)[j]!)[1]!).Mem (gStN3 iv j * (bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0)) ∧
    (((bvalsOf iv)[j]!)[2]!).Mem (gStN3 iv j * (bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      (bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 ^ 2 +
        bR1 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) / 2)) ∧
    ∀ τ, InI iv τ → (((bvalsOf iv)[j]!)[3]!).Mem (gStN3 iv j *
      (bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
      (bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ ^ 3 +
        3 * bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
          bR1 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ +
        bR2 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ) / 6)) := by
  have hm := hC.1
  have H4 := Hyp3_of_hypC3 iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [show cfOf iv = _ from cfOf_m3 iv hm]
  have hnS : (cfOf iv).nS = nSt iv := G2Num.CertSJ3N.S3L.cfOf_nS iv hm
  have hJ0 : 0 < J0S3 iv := J0F_pos3 iv hC
  set a := (labA iv 0)[j]! with ha
  set b := (labA iv 1)[j]! with hb
  set c := (labA iv 2)[j]! with hc
  have hla : a ≤ iv.L := lab_le iv hC hj 0
  have hlb : b ≤ iv.L := lab_le iv hC hj 1
  have hlc : c ≤ iv.L := lab_le iv hC hj 2
  have hLV : ∀ τ : Fin 3, (labA iv τ)[j]! ≤ (cfOf iv).LV := fun τ => by
    have := lab_le iv hC hj τ; unfold Cfg.LV; omega
  have hAE : ∀ τ : Fin 3, (labA iv τ)[j]! ≤ (cfOf iv).AE := fun τ => by
    have := lab_le iv hC hj τ; unfold Cfg.AE; omega
  have hWa := G2Num.CertSJ3Y.S0b.W4_pos hJ0 a
  have hWb := G2Num.CertSJ3Y.S0b.W4_pos hJ0 b
  have hWc := G2Num.CertSJ3Y.S0b.W4_pos hJ0 c
  have hg : gStN3 iv j = G2Num.SixJ.gFac a b c := rfl
  -- the entries at J0
  have mgS : (gSOf iv a b c).Mem (G2Num.SixJ.gFac a b c) :=
    gSOf_mem3 iv hm (by unfold Cfg.LL; omega)
  have mb0 : ((swlOf iv)[a]! * (swlOf iv)[b]! * (swlOf iv)[c]! * (B0Of iv).k[a]! * (B0Of iv).k[c]! *
      gSOf iv a b c).Mem (gStN3 iv j * bF (J0S3 iv) (kbR iv) a b c 0) := by
    refine mem_congr (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (swl_mem iv hC hla) (swl_mem iv hC hlb))
      (swl_mem iv hC hlc)) (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 a (hLV 0)).1)
      (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 c (hLV 2)).1) mgS) ?_
    rw [hg]
    unfold bF
    rw [add_zero, mul_zero, neg_zero, Real.exp_zero, Real.sqrt_mul (by positivity), Real.sqrt_mul hWa.le]
    ring
  have mr0 : (rbmOf iv (B0Of iv).r j - kbOf iv).Mem (bR0 (J0S3 iv) (kbR iv) a b c 0) := by
    refine mem_congr (SI.mem_sub (mem_rbm iv (B0Of iv).r j (fun l => rate 3 l (J0S3 iv))
      (fun τ => (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 _ (hLV τ)).2.2.1)) (SI.mem_pt iv.kbQ)) ?_
    unfold bR0 kbR; rw [add_zero]
  have mr1 : (rbmOf iv (B0Of iv).r1 j).Mem (bR1 (J0S3 iv) a b c 0) := by
    refine mem_congr (mem_rbm iv (B0Of iv).r1 j (fun l => deriv (rate 3 l) (J0S3 iv))
      (fun τ => (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 _ (hLV τ)).2.2.2.1)) ?_
    unfold bR1; rw [add_zero]
  -- the entries on the interval
  have mrI : ∀ y, |y| ≤ G2Num.LinkS3c.hS3 iv → (rbmOf iv (BIOf iv).r j - kbOf iv).Mem (bR0 (J0S3 iv) (kbR iv) a b c y) :=
    fun y hy => mem_congr (SI.mem_sub (mem_rbm iv (BIOf iv).r j (fun l => rate 3 l (J0S3 iv + y))
      (fun τ => (G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H4 _ (hAE τ) _ (ivl_of_abs iv hy)).1)) (SI.mem_pt iv.kbQ)) (by unfold bR0 kbR; rfl)
  have mr1I : ∀ y, |y| ≤ G2Num.LinkS3c.hS3 iv → (rbmOf iv (BIOf iv).r1 j).Mem (bR1 (J0S3 iv) a b c y) :=
    fun y hy => mem_congr (mem_rbm iv (BIOf iv).r1 j (fun l => deriv (rate 3 l) (J0S3 iv + y))
      (fun τ => (G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H4 _ (hAE τ) _ (ivl_of_abs iv hy)).2.1)) (by unfold bR1; rfl)
  have mr2I : ∀ y, |y| ≤ G2Num.LinkS3c.hS3 iv → (rbmOf iv (BIOf iv).r2 j).Mem (bR2 (J0S3 iv) a b c y) :=
    fun y hy => mem_congr (mem_rbm iv (BIOf iv).r2 j (fun l => deriv (deriv (rate 3 l)) (J0S3 iv + y))
      (fun τ => (G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H4 _ (hAE τ) _ (ivl_of_abs iv hy)).2.2.1)) (by unfold bR2; rfl)
  -- the array of the cut state j
  have hget : (bvalsOf iv)[j]! = (fun s =>
      let st := stOf iv
      let B0 := B0Of iv
      let BI := BIOf iv
      let hq := G2Num.L5S3.hQs3 iv
      let kb := kbOf iv
      let t := st.t[s]!
      let b := st.b[s]!
      let b0 := (swlOf iv)[t]! * (swlOf iv)[st.h[s]!]! * (swlOf iv)[b]! * B0.k[t]! * B0.k[b]! * gSOf iv t st.h[s]! b
      let rr0 := rbmOf iv B0.r s - kb
      let rb1 := rbmOf iv B0.r1 s
      let rrI := rbmOf iv BI.r s - kb
      let rb1I := rbmOf iv BI.r1 s
      let rb2I := rbmOf iv BI.r2 s
      let eh := cdQ (hq * SI.mag rrI)
      let bIt : SI := b0 * ⟨(expPt (-eh)).lo, (expPt eh).hi⟩
      let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
      #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6]) j := by
    unfold bvalsOf; exact get_range_map _ (by rw [hnS]; exact hj)
  rw [hget]
  dsimp only
  rw [get4_0, get4_1, get4_2, get4_3]
  refine ⟨mb0, mem_congr (SI.mem_mul mb0 mr0) (by ring), mem_congr (SI.mem_divN 2 (by norm_num) (SI.mem_mul mb0
    (SI.mem_add (SI.mem_mul mr0 mr0) mr1))) (by push_cast; ring), fun τ hτ => ?_⟩
  have hτF := inI_abs3 iv hC hτ
  exact mem_congr (SI.mem_divN 6 (by norm_num) (SI.mem_mul (mem_bItN3F iv hC a b c (gStN3 iv j) _ _ mb0 mrI hτ)
    (SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul (mrI τ hτF) (mrI τ hτF)) (mrI τ hτF))
      (SI.mem_smulN 3 (SI.mem_mul (mrI τ hτF) (mr1I τ hτF)))) (mr2I τ hτF)))) (by push_cast; ring)

/-- **the shifted boundary vector at N = 3** (the S8 start over the fixed mirror): bvtOf encloses t ↦ e^{-kb t} ⟨e'_s, b(J0 + t)⟩
on the cut states -/
theorem bvt_enclN3F (iv : IvData) (hC : HypC3 iv) : VT.Encl (G2Num.L5S3.hQs3 iv) (bvtOf iv) (nSt iv) (bFn iv) := by
  have hm := hC.1
  have hnS : (cfOf iv).nS = nSt iv := G2Num.CertSJ3N.S3L.cfOf_nS iv hm
  have hsz : (bvalsOf iv).size = nSt iv := by unfold bvalsOf; simp [hnS]
  have mk : ∀ (k : ℕ) (x : ℕ → ℝ), (∀ j < nSt iv, (((bvalsOf iv)[j]!)[k]!).Mem (x j)) →
      (ivecOfSI ((bvalsOf iv).map (·[k]!))).Mem (nSt iv) x := fun k x hx => by
    have := mem_ivecOfSI (xs := (bvalsOf iv).map (·[k]!)) (x := x) (fun j hj => by
      rw [Array.size_map, hsz] at hj
      rw [getElem!_amap _ _ (by rw [hsz]; exact hj)]
      exact hx j hj)
    rwa [Array.size_map, hsz] at this
  refine ⟨fun j => gStN3 iv j * bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0,
    fun j => gStN3 iv j * (bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0),
    fun j => gStN3 iv j * (bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      (bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 ^ 2 +
        bR1 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) / 2),
    mk 0 _ (fun j hj => (bvals_memN3F iv hC hj).1), mk 1 _ (fun j hj => (bvals_memN3F iv hC hj).2.1),
    mk 2 _ (fun j hj => (bvals_memN3F iv hC hj).2.2.1), fun t ht => ?_⟩
  have htF := inI_abs3 iv hC ht
  have hsub : Set.uIcc 0 t ⊆ {y | 0 < J0S3 iv + y} := fun s hs => pos_of_abs3 iv hC (le_trans (abs_le_of_uIcc hs) htF)
  have hT : ∀ j : ℕ, ∃ τ ∈ Set.uIcc 0 t, bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! t =
      bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 +
      bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
        bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 * t +
      bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
        (bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 ^ 2 +
          bR1 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) / 2 * t ^ 2 +
      bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
        (bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ ^ 3 +
          3 * bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
            bR1 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ +
          bR2 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ) / 6 * t ^ 3 :=
    fun j => bF_taylor _ _ _ _ _ hsub
  choose τf hτf hτe using hT
  have hτI : ∀ j, InI iv (τf j) := fun j => by
    unfold InI
    exact le_trans (mul_le_mul_of_nonneg_right (abs_le_of_uIcc (hτf j)) (by positivity)) ht
  refine ⟨fun j => gStN3 iv j * (bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) *
      (bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) ^ 3 +
        3 * bR0 (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) *
          bR1 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) +
        bR2 (J0S3 iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j)) / 6),
    mk 3 _ (fun j hj => (bvals_memN3F iv hC hj).2.2.2 (τf j) (hτI j)), fun j hj => ?_⟩
  have hTj := hτe j
  have hpos : 0 < J0S3 iv + t := pos_of_abs3 iv hC htF
  have hadm : stE iv ⟨j, hj⟩ ∈ admBox iv.L := (G2S4a.L53.stmt_stRep_isEnum_holds iv.L).2 _ |>.mpr ⟨⟨j, hj⟩, rfl⟩
  have ha := (Finset.mem_filter.mp hadm).2
  have e0 := labA_get iv hm 0 hj
  have e1 := labA_get iv hm 1 hj
  have e2 := labA_get iv hm 2 hj
  have hg : bFn iv t j = gStN3 iv j * bF (J0S3 iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! t := by
    unfold bFn bF gStN3
    rw [dite_eq_left hj, inner_eS_bvec4 hpos _ ha, e0, e1, e2]
    ring
  rw [hg, hTj]
  ring

end G2Num.CertSJ3N.M.S10

#print axioms G2Num.CertSJ3N.M.S10.bvals_memN3F
#print axioms G2Num.CertSJ3N.M.S10.bvt_enclN3F
