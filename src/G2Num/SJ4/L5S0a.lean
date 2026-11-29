/- patched from L5S0a.lean f4b90920 with (13 replacements) -/
/- generated (mode m2s4c) from L5S0a.lean c23965c1 -/
/-
G2Num.SJ4.L5S0a (kernel-only; S0.1 part 1, core 5c, model 4): the model-4 setup (cfOf, stOf, SOf, swpOf; the sizes of buildStruct and their
independence of P), hyp4_of_hypC, J0F_pos, the third rate derivative at J0 (bessel_J0_r3), the state labels from enumeration
(labels_of_enum: stmt_stRep_isEnum gives labels ≤ L), SI.sqrt for every real (mem_sqrt'), the real diagonal values at t = 0 for both signs
of c (dRe0_val), and the enclosure of the point family's diagonal data (dsPT_mem).
-/
import G2Num.SJ4.CertStmtsS0b
import G2Num.SJ4.S3LeibStruct
import G2NumX.S4cBessel
import G2Num.SJ4.L5Fam2
import G2Num.SJ4.L5Fam1b
import G2Num.SparseSoundS4cf

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-! ### arrays and vectors -/

theorem get_range_map {α : Type} [Inhabited α] (F : ℕ → α) {n i : ℕ} (hi : i < n) :
    ((Array.range n).map F)[i]! = F i := by
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range n) i (by simp; omega)]
  simp only [Array.getElem_range]

theorem get3_0 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c] : Array α)[0]! = a := rfl
theorem get3_1 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c] : Array α)[1]! = b := rfl
theorem get3_2 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c] : Array α)[2]! = c := rfl

theorem vec3_0 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
theorem vec3_1 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
theorem vec3_2 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl

/-! ### the structure at model 4 -/

theorem bs_nS_ts (L P' : ℕ) : (G2Num.StripS.buildStruct L P').nS = (G2Num.StripS.buildStruct L P').ts.size := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure, Id.run_map]

theorem bs_ts_P (L P' : ℕ) : (G2Num.StripS.buildStruct L P').ts = (G2Num.StripS.buildStruct L 0).ts := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure, Id.run_map]

theorem bs_hs_P (L P' : ℕ) : (G2Num.StripS.buildStruct L P').hs = (G2Num.StripS.buildStruct L 0).hs := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure, Id.run_map]

theorem bs_bs_P (L P' : ℕ) : (G2Num.StripS.buildStruct L P').bs = (G2Num.StripS.buildStruct L 0).bs := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure, Id.run_map]

theorem bs_nH_P (L P' : ℕ) : (G2Num.StripS.buildStruct L P').nH = (G2Num.StripS.buildStruct L 0).nH := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure, Id.run_map]

theorem cfOf_m4 (iv : IvData) (h : iv.model = 4) :
    cfOf iv = ⟨iv.L, (G2Num.StripS4v.buildStructV iv.L iv.L P).nS, (G2Num.StripS4v.buildStructV iv.L iv.L P).nH⟩ := by
  rfl

theorem stOf_m4 (iv : IvData) (h : iv.model = 4) : stOf iv = statesOf (G2Num.StripS4v.buildStructV iv.L iv.L P) := by
  rfl

theorem SOf_m4 (iv : IvData) (h : iv.model = 4) : SOf iv = structOf (G2Num.StripS4v.buildStructV iv.L iv.L P) := by
  rfl

theorem swpOf_m4 (iv : IvData) (h : iv.model = 4) : swpOf iv = false := by
  unfold swpOf; rw [h]; rfl

theorem stOf_t (iv : IvData) (h : iv.model = 4) : (stOf iv).t = (G2Num.StripS.buildStruct iv.L 0).ts := by
  rw [stOf_m4 iv h]
  exact (G2Num.CertSJ4.S3L.buildStructV_ts iv.L iv.L P).trans (G2Num.CertSJ4.S3L.buildStruct_ts iv.L 0).symm

theorem stOf_h (iv : IvData) (h : iv.model = 4) : (stOf iv).h = (G2Num.StripS.buildStruct iv.L 0).hs := by
  rw [stOf_m4 iv h]
  exact (G2Num.CertSJ4.S3L.buildStructV_hs iv.L iv.L P).trans (G2Num.CertSJ4.S3L.buildStruct_hs iv.L 0).symm

theorem stOf_b (iv : IvData) (h : iv.model = 4) : (stOf iv).b = (G2Num.StripS.buildStruct iv.L 0).bs := by
  rw [stOf_m4 iv h]
  exact (G2Num.CertSJ4.S3L.buildStructV_bs iv.L iv.L P).trans (G2Num.CertSJ4.S3L.buildStruct_bs iv.L 0).symm

theorem stOf_size (iv : IvData) (h : iv.model = 4) : (stOf iv).t.size = nSt iv := by
  rw [stOf_t iv h]; unfold nSt nAdm; rw [bs_nS_ts]

/-! ### hypotheses -/

theorem hyp4_of_hypC (iv : IvData) (hC : HypC iv) : G2Num.L5S.HypS iv (cfOf iv) := by
  obtain ⟨hmod, hD, _, hset⟩ := hC
  unfold setupOk at hset
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hset
  exact ⟨hmod, hD, hset.2.1.1.1.1.1.1, hset.2.1.1.1.1.1.2, hset.2.1.1.1.1.2, hset.2.1.1.1.2, hset.2.1.1.2,
    hset.2.2.2, rfl⟩

theorem J0F_pos (iv : IvData) (hC : HypC iv) : 0 < G2Num.Link5c.J0S iv := by
  obtain ⟨_, _, _, _, _, he, _, hpos, _⟩ := hyp4_of_hypC iv hC
  have hcl := G2Num.L5S.J0Qs_cast iv he
  have hhQ : 0 ≤ G2Num.L5S.hQs iv := by unfold G2Num.L5S.hQs; positivity
  have hj0 : 0 < G2Num.L5S.J0Qs iv := by omega
  have hq : (0 : ℝ) < ((G2Num.L5S.J0Qs iv : ℤ) : ℝ) := by exact_mod_cast hj0
  rw [hcl] at hq
  have h2 : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  nlinarith

/-- the third derivative of the rate at J0 (the fourth component of bt_rate_mem, as in bessel_J0_holds) -/
theorem bessel_J0_r3 (iv : IvData) (cf : Cfg) (hH : G2Num.L5S.HypS iv cf) (l : ℕ) (hl : l ≤ cf.LV) :
    ((G2Num.L5S.B0ofS iv cf).r3[l]!).Mem (deriv (deriv (deriv (rate 4 l))) (G2Num.Link5c.J0S iv)) := by
  obtain ⟨hmod, ⟨_, _, hmid⟩, _, _, hszm, he, _, hpos, _⟩ := hH
  rw [G2Num.L5S.pairsSIs_size] at hszm
  have hl' : l < cf.LV + 1 := by omega
  unfold G2Num.L5S.B0ofS
  rw [G2Num.L5S.besselTabS_eq]
  dsimp only
  rw [getElem!_map_range' _ hl', G2Num.L5S.phi_mem, G2Num.L5S.phi_btR3, G2Num.L5S.pairsSIs_map, hmod]
  have hcl := G2Num.L5S.J0Qs_cast iv he
  have hhQ : 0 ≤ G2Num.L5S.hQs iv := by unfold G2Num.L5S.hQs; positivity
  have h2Q : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  have hj0 : 0 < G2Num.L5S.J0Qs iv := by omega
  have hJ0 : 0 < G2Num.Link5c.J0S iv := by
    have hq : (0 : ℝ) < ((G2Num.L5S.J0Qs iv : ℤ) : ℝ) := by exact_mod_cast hj0
    rw [hcl] at hq
    nlinarith
  rw [← G2Num.L5S.unpackI_psi] at hmid
  have hU := G2Num.L5.mem_u_of_pairs l hmid (by rw [G2Num.L5S.unpackI_psi]; omega) hJ0
  exact (G2Num.L5.bt_rate_mem l (jlo := G2Num.L5S.J0Qs iv) (jhi := G2Num.L5S.J0Qs iv) hcl hcl hJ0 hj0 hj0 le_rfl le_rfl
    hU hU).2.2.2

theorem B0of_size (iv : IvData) (cf : Cfg) :
    (G2Num.L5S.B0ofS iv cf).W.size = cf.LV + 1 ∧ (G2Num.L5S.B0ofS iv cf).r.size = cf.LV + 1 ∧ (G2Num.L5S.B0ofS iv cf).r1.size = cf.LV + 1 ∧
      (G2Num.L5S.B0ofS iv cf).r2.size = cf.LV + 1 ∧ (G2Num.L5S.B0ofS iv cf).r3.size = cf.LV + 1 := by
  unfold G2Num.L5S.B0ofS; rw [G2Num.L5S.besselTabS_eq]; simp

/-! ### the state labels (from enumeration) -/

/-- the labels of the cut states of level L are at most L -/
def StLabels (L : ℕ) : Prop :=
  ∀ i < nAdm L, (G2Num.StripS.buildStruct L 0).ts[i]! ≤ L ∧ (G2Num.StripS.buildStruct L 0).hs[i]! ≤ L ∧
    (G2Num.StripS.buildStruct L 0).bs[i]! ≤ L

theorem labels_of_enum (hE : stmt_stRep_isEnum) (L : ℕ) : StLabels L := by
  intro i hi
  have h := ((hE L).2 (stRep L ⟨i, hi⟩)).mpr ⟨⟨i, hi⟩, rfl⟩
  rw [admBox, Finset.mem_filter] at h
  have hb := h.1
  unfold box at hb
  rw [Fintype.mem_piFinset] at hb
  have h0 := Finset.mem_range.mp (hb 0)
  have h1 := Finset.mem_range.mp (hb 1)
  have h2 := Finset.mem_range.mp (hb 2)
  simp only [stRep, vec3_0, vec3_1, vec3_2] at h0 h1 h2
  exact ⟨by omega, by omega, by omega⟩

/-! ### SI.sqrt for every real -/

theorem mem_sqrt' {a : SI} {x : ℝ} (ha : a.Mem x) : (SI.sqrt a).Mem (Real.sqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · exact SI.mem_sqrt ha hx
  · rw [Real.sqrt_eq_zero'.mpr hx.le]
    obtain ⟨h1, _⟩ := ha
    have hQ : (0 : ℝ) < 2 ^ Q := by positivity
    have hlo : a.lo ≤ 0 := by
      have : (a.lo : ℝ) < 0 := lt_of_le_of_lt h1 (mul_neg_of_neg_of_pos hx hQ)
      exact_mod_cast this.le
    unfold SI.sqrt
    constructor
    · show (((isqrtN ((max a.lo 0).toNat * SQ.toNat) : ℕ) : ℤ) : ℝ) ≤ 0 * 2 ^ Q
      rw [max_eq_right hlo]
      simp [isqrtN]
    · show 0 * 2 ^ Q ≤ (((ceilSqrt ((max a.hi 0).toNat * SQ.toNat) : ℕ) : ℤ) : ℝ)
      rw [zero_mul]
      generalize ceilSqrt ((max a.hi 0).toNat * SQ.toNat) = m
      positivity

/-! ### the real diagonal values at t = 0 -/

theorem dRe0_val (J0 c κ : ℝ) (hJ0 : 0 < J0) (s : Fin 3 → ℕ) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (dDiag J0 c κ s) 0 =
      Real.sqrt ((W4 J0 (s 0) * c) * (W4 J0 (s 1) * c) * (W4 J0 (s 2) * c)) *
        pkR i ((rate 4 (s 0) J0 + rate 4 (s 1) J0 + rate 4 (s 2) J0) / 2 - 3 * κ / 10)
          ((deriv (rate 4 (s 0)) J0 + deriv (rate 4 (s 1)) J0 + deriv (rate 4 (s 2)) J0) / 2)
          ((deriv (deriv (rate 4 (s 0))) J0 + deriv (deriv (rate 4 (s 1))) J0 + deriv (deriv (rate 4 (s 2))) J0) / 2) := by
  rcases lt_or_ge 0 c with hc | hc
  · rw [ddiag_holds J0 c κ 0 s i (by simpa using hJ0) hc hi]
    simp only [add_zero]
    unfold dDiag
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, add_zero]
    rw [show c * W4 J0 (s 0) * (c * W4 J0 (s 1)) * (c * W4 J0 (s 2)) =
      (W4 J0 (s 0) * c) * (W4 J0 (s 1) * c) * (W4 J0 (s 2) * c) by ring]
  · have hz : dDiag J0 c κ s =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show -J0 < (0 : ℝ) by linarith) (show (0 : ℝ) < 1 by norm_num)] with x hx
      have hx0 : 0 < J0 + x := by linarith [hx.1]
      unfold dDiag
      have hA : 0 ≤ W4 (J0 + x) (s 0) * W4 (J0 + x) (s 1) * W4 (J0 + x) (s 2) := by
        have := W4_pos hx0 (s 0); have := W4_pos hx0 (s 1); have := W4_pos hx0 (s 2); positivity
      have hneg : c * W4 (J0 + x) (s 0) * (c * W4 (J0 + x) (s 1)) * (c * W4 (J0 + x) (s 2)) ≤ 0 := by
        have e : c * W4 (J0 + x) (s 0) * (c * W4 (J0 + x) (s 1)) * (c * W4 (J0 + x) (s 2)) =
            (W4 (J0 + x) (s 0) * W4 (J0 + x) (s 1) * W4 (J0 + x) (s 2)) * (c * c) * c := by ring
        rw [e]
        nlinarith [mul_nonneg hA (mul_self_nonneg c)]
      rw [Real.sqrt_eq_zero'.mpr hneg, zero_mul]
    rw [Filter.EventuallyEq.iteratedDeriv_eq i hz, iteratedDeriv_const]
    have hA : 0 ≤ W4 J0 (s 0) * W4 J0 (s 1) * W4 J0 (s 2) := by
      have := W4_pos hJ0 (s 0); have := W4_pos hJ0 (s 1); have := W4_pos hJ0 (s 2); positivity
    have hneg : (W4 J0 (s 0) * c) * (W4 J0 (s 1) * c) * (W4 J0 (s 2) * c) ≤ 0 := by
      have e : (W4 J0 (s 0) * c) * (W4 J0 (s 1) * c) * (W4 J0 (s 2) * c) =
          (W4 J0 (s 0) * W4 J0 (s 1) * W4 J0 (s 2)) * (c * c) * c := by ring
      rw [e]
      nlinarith [mul_nonneg hA (mul_self_nonneg c)]
    rw [Real.sqrt_eq_zero'.mpr hneg, zero_mul]
    split_ifs <;> rfl

/-! ### the point family's diagonal data -/

/-- the per-state diagonal data of buildPT (its inner lambda, verbatim) -/
def dsPT (st : States) (B0 : BTab) (kap : SI) (s : ℕ) : Array SI :=
  let s3 := (SI.smulN 3 kap).divN 10
  let t := st.t[s]!
  let h := st.h[s]!
  let b := st.b[s]!
  let D0 := SI.sqrt (B0.W[t]! * B0.W[h]! * B0.W[b]!)
  let a := (B0.r[t]! + B0.r[h]! + B0.r[b]!).divN 2 - s3
  let a1 := (B0.r1[t]! + B0.r1[h]! + B0.r1[b]!).divN 2
  #[D0, D0 * a, D0 * (a * a + a1)]

theorem buildPT_Dr (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) :
    (buildPT cf S st B0 kap linv swap).Dr =
      (Array.range 3).map (fun i => ivecOfSI (((Array.range st.t.size).map (dsPT st B0 kap)).map (fun d => d[i]!))) := rfl

theorem buildPT_Dl (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) :
    (buildPT cf S st B0 kap linv swap).Dl =
      (Array.range 3).map (fun i => ivecOfSI (((Array.range st.t.size).map (dsPT st B0 kap)).map (fun d => d[i]! * linv))) :=
  rfl

theorem mem_divN2 {a : SI} {x : ℝ} (ha : a.Mem x) : (a.divN 2).Mem (x / 2) := by
  have h := SI.mem_divN 2 (by norm_num) ha
  rwa [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h

theorem B0sOf_W (iv : IvData) (l : ℕ) (hl : l ≤ (cfOf iv).LV) :
    ((B0sOf iv).W[l]!) = (B0Of iv).W[l]! * cwOf iv := by
  have hsz : l < (B0Of iv).W.size := by
    have := (B0of_size iv (cfOf iv)).1
    unfold B0Of; omega
  show ((B0Of iv).W.map (fun x => x * cwOf iv))[l]! = _
  rw [getElem!_amap _ _ hsz]

/-- the diagonal data of state s enclose the derivatives of D at t = 0 -/
theorem dsPT_mem (iv : IvData) (hC : HypC iv) (s : ℕ)
    (hl : (stOf iv).t[s]! ≤ (cfOf iv).LV ∧ (stOf iv).h[s]! ≤ (cfOf iv).LV ∧ (stOf iv).b[s]! ≤ (cfOf iv).LV)
    (i : ℕ) (hi : i ≤ 2) : ((dsPT (stOf iv) (B0sOf iv) (kapOf iv) s)[i]!).Mem (dRe iv 0 i s) := by
  have H := hyp4_of_hypC iv hC
  have hJ0 := J0F_pos iv hC
  obtain ⟨hlt, hlh, hlb⟩ := hl
  have hB := fun (l : ℕ) (hl : l ≤ (cfOf iv).LV) => G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H l hl
  have hW : ∀ l ≤ (cfOf iv).LV, ((B0sOf iv).W[l]!).Mem (W4 (G2Num.Link5c.J0S iv) l * cR iv) := by
    intro l hl
    rw [B0sOf_W iv l hl]
    exact SI.mem_mul (hB l hl).2.1 (SI.mem_pt iv.cwQ)
  have hr : ∀ l ≤ (cfOf iv).LV, ((B0sOf iv).r[l]!).Mem (rate 4 l (G2Num.Link5c.J0S iv)) := fun l hl => (hB l hl).2.2.1
  have hr1 : ∀ l ≤ (cfOf iv).LV, ((B0sOf iv).r1[l]!).Mem (deriv (rate 4 l) (G2Num.Link5c.J0S iv)) := fun l hl => (hB l hl).2.2.2.1
  have hs3 : ((SI.smulN 3 (kapOf iv)).divN 10).Mem (3 * kapR iv / 10) := by
    have h := SI.mem_divN 10 (by norm_num) (SI.mem_smulN 3 (SI.mem_pt iv.kapQ))
    have e : ((3 : ℤ) : ℝ) * ((iv.kapQ : ℝ) / 2 ^ Q) / ((10 : ℤ) : ℝ) = 3 * kapR iv / 10 := by
      unfold kapR; push_cast; ring
    rwa [e] at h
  set t := (stOf iv).t[s]! with ht
  set h := (stOf iv).h[s]! with hh
  set b := (stOf iv).b[s]! with hb
  have hD0 := mem_sqrt' (SI.mem_mul (SI.mem_mul (hW t hlt) (hW h hlh)) (hW b hlb))
  have ha := SI.mem_sub (mem_divN2 (SI.mem_add (SI.mem_add (hr t hlt) (hr h hlh)) (hr b hlb))) hs3
  have ha1 := mem_divN2 (SI.mem_add (SI.mem_add (hr1 t hlt) (hr1 h hlh)) (hr1 b hlb))
  have hval : dRe iv 0 i s = iteratedDeriv i (dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) ![t, h, b]) 0 := rfl
  rw [hval, dRe0_val (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) hJ0 ![t, h, b] i (by omega)]
  simp only [vec3_0, vec3_1, vec3_2]
  unfold dsPT
  dsimp only
  interval_cases i
  · rw [get3_0, show ∀ x y z : ℝ, pkR 0 x y z = 1 from fun _ _ _ => rfl, mul_one]
    exact hD0
  · rw [get3_1, show ∀ x y z : ℝ, pkR 1 x y z = x from fun _ _ _ => rfl]
    exact SI.mem_mul hD0 ha
  · rw [get3_2, show ∀ x y z : ℝ, pkR 2 x y z = x * x + y from fun _ _ _ => rfl]
    exact SI.mem_mul hD0 (SI.mem_add (SI.mem_mul ha ha) ha1)

end G2Num.CertSJ4.M
