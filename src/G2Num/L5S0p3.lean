/-
G2Num.L5S0p3 (kernel-only; S0_3.d part 1, generated from L5S0a/L5S0b
): S0.1 at N = 3 (core 5c, model 3, swap = true). The model-4 proofs with W = kConc 3:
N3Bessel/N3Rate for the Bessel data (byte copies 8067db25, 2cc62f3c), L5Fam2_3 for the derivatives, the model-3 setup
(cfOf_m3, stOf_m3) and the state labels through stmt_states3_eq (the N = 3 strip has the N = 4 strip's cut states). The model-free
lemmas of L5S0a/b (buildOp factors, dsPT, famsPT, shapes, CSR facts, StLabels, labels_of_enum) are reused by import.
-/
import G2Num.L5S0j3
import G2Num.L5Fam2_3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5

/-! ### the structure at model 3 -/

theorem cfOf_m3 (iv : IvData) (h : iv.model = 3) :
    cfOf iv = ⟨iv.L, (G2Num.StripS3.buildStruct3 iv.L P).nS, (G2Num.StripS3.buildStruct3 iv.L P).nH⟩ := by
  unfold cfOf; rw [h]; rfl

theorem stOf_m3 (iv : IvData) (h : iv.model = 3) : stOf iv = statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) := by
  unfold stOf; rw [h]; rfl

theorem stOf_t3 (iv : IvData) (h : iv.model = 3) (hst : stmt_states3_eq) :
    (stOf iv).t = (G2Num.StripS.buildStruct iv.L 0).ts := by
  rw [stOf_m3 iv h, ← (hst iv.L P).2.1]; rfl

theorem stOf_h3 (iv : IvData) (h : iv.model = 3) (hst : stmt_states3_eq) :
    (stOf iv).h = (G2Num.StripS.buildStruct iv.L 0).hs := by
  rw [stOf_m3 iv h, ← (hst iv.L P).2.2.1]; rfl

theorem stOf_b3 (iv : IvData) (h : iv.model = 3) (hst : stmt_states3_eq) :
    (stOf iv).b = (G2Num.StripS.buildStruct iv.L 0).bs := by
  rw [stOf_m3 iv h, ← (hst iv.L P).2.2.2]; rfl

theorem stOf_size3 (iv : IvData) (h : iv.model = 3) (hst : stmt_states3_eq) : (stOf iv).t.size = nSt iv := by
  rw [stOf_t3 iv h hst]; unfold nSt nAdm; rw [bs_nS_ts]

/-! ### hypotheses, the Bessel data at J0, the diagonal at t = 0 -/

theorem Hyp3_of_hypC3 (iv : IvData) (hC : HypC3 iv) : Hyp3 iv (cfOf iv) := by
  obtain ⟨hmod, hD, _, hset⟩ := hC
  obtain ⟨⟨he, hhe, _, _⟩, _⟩ := id hD
  refine ⟨hmod, hD, he, hhe, ?_, ?_⟩
  · unfold setupOk at hset
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hset
    exact hset.2.2
  · rw [cfOf_m3 iv hmod]

theorem J0F_pos3 (iv : IvData) (hC : HypC3 iv) : 0 < J0F iv := by
  obtain ⟨_, _, he, _, hpos, _⟩ := Hyp3_of_hypC3 iv hC
  have hcl := J0Q_cast iv he
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have hj0 : 0 < J0Q iv := by omega
  have hq : (0 : ℝ) < ((J0Q iv : ℤ) : ℝ) := by exact_mod_cast hj0
  rw [hcl] at hq
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  nlinarith

theorem bessel_J0_r3_3 (iv : IvData) (cf : Cfg) (hH : Hyp3 iv cf) (l : ℕ) (hl : l ≤ cf.LV) :
    ((B0of iv cf).r3[l]!).Mem (deriv (deriv (deriv (rate 3 l))) (G2Num.Link5c.J0F iv)) := by
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, _, _, hmid⟩, _, _, hpos, hcf⟩ := hH
  have hLV : cf.LV = 2 * iv.L := by unfold Cfg.LV; omega
  rw [ite_eq_left hmod] at hsz
  obtain ⟨_, _, hszm⟩ := hsz
  rw [hmod] at hmid
  have hcl := J0Q_cast iv he
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have hj0 : 0 < J0Q iv := by omega
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ0 : 0 < G2Num.Link5c.J0F iv := by
    have hq : (0 : ℝ) < ((J0Q iv : ℤ) : ℝ) := by exact_mod_cast hj0
    rw [hcl] at hq
    nlinarith
  have hcols := besselTab_eq iv.model (J0Q iv) (J0Q iv) (pairsSI iv.iMid) (pairsSI iv.iMid) cf.LV
  have hl' : l < cf.LV + 1 := by omega
  unfold B0of
  rw [hcols]
  dsimp only
  rw [getElem!_map_range' _ hl', hmod]
  have hU := mem_u3_of_pairs l hmid (by omega) hJ0
  exact (bt_rate_mem3 l (jlo := J0Q iv) (jhi := J0Q iv) hcl hcl hJ0 hj0 hj0 le_rfl le_rfl hU hU).2.2.2

theorem dRe3_0_val (J0 c κ : ℝ) (hJ0 : 0 < J0) (s : Fin 3 → ℕ) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (dDiag3 J0 c κ s) 0 =
      Real.sqrt ((kConc 3 (s 0) J0 * c) * (kConc 3 (s 1) J0 * c) * (kConc 3 (s 2) J0 * c)) *
        pkR i ((rate 3 (s 0) J0 + rate 3 (s 1) J0 + rate 3 (s 2) J0) / 2 - 3 * κ / 10)
          ((deriv (rate 3 (s 0)) J0 + deriv (rate 3 (s 1)) J0 + deriv (rate 3 (s 2)) J0) / 2)
          ((deriv (deriv (rate 3 (s 0))) J0 + deriv (deriv (rate 3 (s 1))) J0 + deriv (deriv (rate 3 (s 2))) J0) / 2) := by
  rcases lt_or_ge 0 c with hc | hc
  · rw [ddiag3_holds J0 c κ 0 s i (by simpa using hJ0) hc hi]
    simp only [add_zero]
    unfold dDiag3
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, add_zero]
    rw [show c * kConc 3 (s 0) J0 * (c * kConc 3 (s 1) J0) * (c * kConc 3 (s 2) J0) =
      (kConc 3 (s 0) J0 * c) * (kConc 3 (s 1) J0 * c) * (kConc 3 (s 2) J0 * c) by ring]
  · have hz : dDiag3 J0 c κ s =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show -J0 < (0 : ℝ) by linarith) (show (0 : ℝ) < 1 by norm_num)] with x hx
      have hx0 : 0 < J0 + x := by linarith [hx.1]
      unfold dDiag3
      have hA : 0 ≤ kConc 3 (s 0) (J0 + x) * kConc 3 (s 1) (J0 + x) * kConc 3 (s 2) (J0 + x) := by
        have := k3_pos hx0 (s 0); have := k3_pos hx0 (s 1); have := k3_pos hx0 (s 2); positivity
      have hneg : c * kConc 3 (s 0) (J0 + x) * (c * kConc 3 (s 1) (J0 + x)) * (c * kConc 3 (s 2) (J0 + x)) ≤ 0 := by
        have e : c * kConc 3 (s 0) (J0 + x) * (c * kConc 3 (s 1) (J0 + x)) * (c * kConc 3 (s 2) (J0 + x)) =
            (kConc 3 (s 0) (J0 + x) * kConc 3 (s 1) (J0 + x) * kConc 3 (s 2) (J0 + x)) * (c * c) * c := by ring
        rw [e]
        nlinarith [mul_nonneg hA (mul_self_nonneg c)]
      rw [Real.sqrt_eq_zero'.mpr hneg, zero_mul]
    rw [Filter.EventuallyEq.iteratedDeriv_eq i hz, iteratedDeriv_const]
    have hA : 0 ≤ kConc 3 (s 0) J0 * kConc 3 (s 1) J0 * kConc 3 (s 2) J0 := by
      have := k3_pos hJ0 (s 0); have := k3_pos hJ0 (s 1); have := k3_pos hJ0 (s 2); positivity
    have hneg : (kConc 3 (s 0) J0 * c) * (kConc 3 (s 1) J0 * c) * (kConc 3 (s 2) J0 * c) ≤ 0 := by
      have e : (kConc 3 (s 0) J0 * c) * (kConc 3 (s 1) J0 * c) * (kConc 3 (s 2) J0 * c) =
          (kConc 3 (s 0) J0 * kConc 3 (s 1) J0 * kConc 3 (s 2) J0) * (c * c) * c := by ring
      rw [e]
      nlinarith [mul_nonneg hA (mul_self_nonneg c)]
    rw [Real.sqrt_eq_zero'.mpr hneg, zero_mul]
    split_ifs <;> rfl

theorem dsPT_mem3 (iv : IvData) (hC : HypC3 iv) (s : ℕ)
    (hl : (stOf iv).t[s]! ≤ (cfOf iv).LV ∧ (stOf iv).h[s]! ≤ (cfOf iv).LV ∧ (stOf iv).b[s]! ≤ (cfOf iv).LV)
    (i : ℕ) (hi : i ≤ 2) : ((dsPT (stOf iv) (B0sOf iv) (kapOf iv) s)[i]!).Mem (dRe3 iv 0 i s) := by
  have H := Hyp3_of_hypC3 iv hC
  have hJ0 := J0F_pos3 iv hC
  obtain ⟨hlt, hlh, hlb⟩ := hl
  have hB := fun (l : ℕ) (hl : l ≤ (cfOf iv).LV) => bessel_J0_3_holds iv (cfOf iv) H l hl
  have hW : ∀ l ≤ (cfOf iv).LV, ((B0sOf iv).W[l]!).Mem (kConc 3 l (J0F iv) * cR iv) := by
    intro l hl
    rw [B0sOf_W iv l hl]
    exact SI.mem_mul (hB l hl).2.1 (SI.mem_pt iv.cwQ)
  have hr : ∀ l ≤ (cfOf iv).LV, ((B0sOf iv).r[l]!).Mem (rate 3 l (J0F iv)) := fun l hl => (hB l hl).2.2.1
  have hr1 : ∀ l ≤ (cfOf iv).LV, ((B0sOf iv).r1[l]!).Mem (deriv (rate 3 l) (J0F iv)) := fun l hl => (hB l hl).2.2.2.1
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
  have hval : dRe3 iv 0 i s = iteratedDeriv i (dDiag3 (J0F iv) (cR iv) (kapR iv) ![t, h, b]) 0 := rfl
  rw [hval, dRe3_0_val (J0F iv) (cR iv) (kapR iv) hJ0 ![t, h, b] i (by omega)]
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

/-! ### the point family: weights, tuple factors, diagonal arrays; S0.1 at N = 3 -/

theorem wPl3_zero (J0 c κ : ℝ) (l : ℕ) : wPl3 J0 c κ l 0 = kConc 3 l J0 * c := by
  unfold wPl3; simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]; ring

theorem wsPT_mem3 (iv : IvData) (hC : HypC3 iv) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) (l : ℕ) (hl : l ≤ (cfOf iv).LV) :
    ((wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k)[l]!).Mem
      (iteratedDeriv k (if f = 0 then wPl3 (J0F iv) (cR iv) (kapR iv) l else wIn3 (J0F iv) (cR iv) (kapR iv) l) 0) := by
  have H := Hyp3_of_hypC3 iv hC
  have hJ0 := J0F_pos3 iv hC
  have hB := bessel_J0_3_holds iv (cfOf iv) H l hl
  have hW : ((B0sOf iv).W[l]!).Mem (kConc 3 l (J0F iv) * cR iv) := by
    rw [B0sOf_W iv l hl]
    exact SI.mem_mul hB.2.1 (SI.mem_pt iv.cwQ)
  have hr3 := bessel_J0_r3_3 iv (cfOf iv) H l hl
  have hs : ((kapOf iv).divN 5).Mem (kapR iv / 5) := by
    have h := SI.mem_divN 5 (by norm_num) (SI.mem_pt iv.kapQ)
    rwa [show ((5 : ℤ) : ℝ) = 5 by norm_num] at h
  have hwf := wfam_holds _ _ _ _ _ _ _ _ _ _ _ _ hW hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2 hr3 hs k (by omega)
  have hd := deriv3_holds (J0F iv) (cR iv) (kapR iv) 0 l k (by simpa using hJ0) (by omega)
  simp only [add_zero] at hd
  rw [wPl3_zero] at hd
  have hsz : l < (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size := by unfold famsPT; simp; omega
  unfold wsOf
  rw [getElem!_amap _ _ hsz]
  unfold famsPT
  rw [get_range_map _ (by omega)]
  interval_cases f
  · simp only [beq_self_eq_true, if_true, if_pos rfl]
    rw [hd.1]
    exact hwf.1
  · simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, if_false, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    rw [hd.2]
    exact hwf.2

theorem ptA1_mem3 (iv : IvData) (hC : HypC3 iv) (κc : ℕ → ℝ) (hL : L53At3 iv κc) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A1M[f]!)[k]!).MemM (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0 f k) := by
  have hmod : iv.model = 3 := hC.1
  obtain ⟨hwf1, _, hce1, _⟩ := hL
  rw [PTOf_eq, buildPT_eq, opfam_A1M _ _ _ _ _ _ f k hf hk]
  apply mem_toFacM
  have hLV : (cfOf iv).LV = 2 * iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hfs : (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsPT; simp
  unfold aRe3
  refine mem_assembleF (w := fun l =>
    iteratedDeriv k (if f = 0 then wPl3 (J0F iv) (cR iv) (kapR iv) l else wIn3 (J0F iv) (cR iv) (kapR iv) l) 0) hce1 ?_ ?_
  · intro l hl
    have hl' : l < (wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k).size := by simpa using hl
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsPT_mem3 iv hC f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  · intro e he q hq
    have := hwf1.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

theorem ptA2_mem3 (iv : IvData) (hC : HypC3 iv) (κc : ℕ → ℝ) (hL : L53At3 iv κc) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A2M[f]!)[k]!).MemM (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0 f k) := by
  have hmod : iv.model = 3 := hC.1
  obtain ⟨_, hwf2, _, hce2⟩ := hL
  rw [PTOf_eq, buildPT_eq, opfam_A2M _ _ _ _ _ _ f k hf hk]
  apply mem_toFacM
  have hLV : (cfOf iv).LV = 2 * iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hfs : (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsPT; simp
  unfold aRe3
  refine mem_assembleF (w := fun l =>
    iteratedDeriv k (if f = 0 then wPl3 (J0F iv) (cR iv) (kapR iv) l else wIn3 (J0F iv) (cR iv) (kapR iv) l) 0) hce2 ?_ ?_
  · intro l hl
    have hl' : l < (wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k).size := by simpa using hl
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsPT_mem3 iv hC f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  · intro e he q hq
    have := hwf2.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

theorem ptD_mem3 (iv : IvData) (hC : HypC3 iv) (hst : stmt_states3_eq) (hlab : StLabels iv.L) (i : ℕ) (hi : i ≤ 2) :
    ((PTOf iv).Dl[i]!).Mem (nSt iv) (dRe3 iv 0 i) ∧ ((PTOf iv).Dr[i]!).Mem (nSt iv) (dRe3 iv 0 i) := by
  have hmod : iv.model = 3 := hC.1
  have hsz := stOf_size3 iv hmod hst
  have hLV : (cfOf iv).LV = 2 * iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hl : ∀ j < (stOf iv).t.size, (stOf iv).t[j]! ≤ (cfOf iv).LV ∧ (stOf iv).h[j]! ≤ (cfOf iv).LV ∧
      (stOf iv).b[j]! ≤ (cfOf iv).LV := by
    intro j hj
    rw [hsz] at hj
    obtain ⟨a, b, c⟩ := hlab j hj
    rw [stOf_t3 iv hmod hst, stOf_h3 iv hmod hst, stOf_b3 iv hmod hst, hLV]
    exact ⟨by omega, by omega, by omega⟩
  rw [PTOf_eq, buildPT_Dr, buildPT_Dl, get_range_map _ (by omega : i < 3), get_range_map _ (by omega : i < 3),
    Array.map_map, Array.map_map, ← hsz]
  constructor
  · refine ivec_mem_of _ _ _ (fun j hj => ?_)
    have := SI.mem_mul (dsPT_mem3 iv hC j (hl j hj) i hi) mem_one'
    rw [mul_one] at this
    exact this
  · exact ivec_mem_of _ _ _ (fun j hj => dsPT_mem3 iv hC j (hl j hj) i hi)

theorem ptEncl2_3_of_labels (hlab : ∀ L, StLabels L) (hst : stmt_states3_eq) : stmt_S0_ptEncl2_3 := by
  intro iv hC κc hL
  refine ⟨fun i hi => ptD_mem3 iv hC hst (hlab iv.L) i hi, fun f hf k hk => ?_⟩
  obtain ⟨hn1, hp1, hi1⟩ := ptA1_shape iv f hf k (by omega)
  obtain ⟨hn2, hp2, hi2⟩ := ptA2_shape iv f hf k (by omega)
  refine ⟨ptA1_mem3 iv hC κc hL f hf k hk, ptA2_mem3 iv hC κc hL f hf k hk, ?_, ?_, ?_, ?_⟩
  · rw [hn1]; exact hL.1.1
  · rw [hn2]; exact hL.2.1.1
  · rw [hp1, hi1]; exact rows_of_wf _ _ _ _ hL.1
  · rw [hp2, hi2]; exact rows_of_wf _ _ _ _ hL.2.1

theorem ptEncl2_3_of_enum (hE : stmt_stRep_isEnum) (hst : stmt_states3_eq) : stmt_S0_ptEncl2_3 :=
  ptEncl2_3_of_labels (labels_of_enum hE) hst

end G2Num.Cert5c

#print axioms G2Num.Cert5c.ptEncl2_3_of_labels
#print axioms G2Num.Cert5c.ptEncl2_3_of_enum
