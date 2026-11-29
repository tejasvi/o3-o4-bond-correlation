/- patched from L5S0d.lean d55b1d64 with (4 replacements) -/
/- generated (mode m2s4c) from L5S0d.lean 70e2fa3e -/
/-
G2Num.SJ4.L5S0d (kernel-only; S0.2 part 2, core 5c, model 4): the diagonal over the interval (dReT_val for both signs of c, D0_mem with the
mean-value factor, dsBL_mem), the interval family's tuple factors (blA1_mem, blA2_mem), its diagonal arrays (blD_mem), and the assembly
blEncl3_of_labels : (∀ L, StLabels L) → stmt_S0_blEncl3, blEncl3_of_enum : stmt_stRep_isEnum → stmt_S0_blEncl3.
-/
import G2Num.SJ4.L5S0c

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-! ### the diagonal over the interval -/

theorem dDiag_zero_of_nonpos (J0 c κ : ℝ) (hc : c ≤ 0) (s : Fin 3 → ℕ) {y : ℝ} (hy : 0 < J0 + y) : dDiag J0 c κ s y = 0 := by
  unfold dDiag
  have hA : 0 ≤ W4 (J0 + y) (s 0) * W4 (J0 + y) (s 1) * W4 (J0 + y) (s 2) := by
    have := W4_pos hy (s 0); have := W4_pos hy (s 1); have := W4_pos hy (s 2); positivity
  have hneg : c * W4 (J0 + y) (s 0) * (c * W4 (J0 + y) (s 1)) * (c * W4 (J0 + y) (s 2)) ≤ 0 := by
    have e : c * W4 (J0 + y) (s 0) * (c * W4 (J0 + y) (s 1)) * (c * W4 (J0 + y) (s 2)) =
        (W4 (J0 + y) (s 0) * W4 (J0 + y) (s 1) * W4 (J0 + y) (s 2)) * (c * c) * c := by ring
    rw [e]
    nlinarith [mul_nonneg hA (mul_self_nonneg c)]
  rw [Real.sqrt_eq_zero'.mpr hneg, zero_mul]

theorem dReT_val (J0 c κ t : ℝ) (hJt : 0 < J0 + t) (s : Fin 3 → ℕ) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (dDiag J0 c κ s) t =
      dDiag J0 c κ s t * pkR i ((rate 4 (s 0) (J0 + t) + rate 4 (s 1) (J0 + t) + rate 4 (s 2) (J0 + t)) / 2 - 3 * κ / 10)
        ((deriv (rate 4 (s 0)) (J0 + t) + deriv (rate 4 (s 1)) (J0 + t) + deriv (rate 4 (s 2)) (J0 + t)) / 2)
        ((deriv (deriv (rate 4 (s 0))) (J0 + t) + deriv (deriv (rate 4 (s 1))) (J0 + t) +
          deriv (deriv (rate 4 (s 2))) (J0 + t)) / 2) := by
  rcases lt_or_ge 0 c with hc | hc
  · exact ddiag_holds J0 c κ t s i hJt hc hi
  · have hz : dDiag J0 c κ s =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show -J0 < t by linarith) (show t < t + 1 by linarith)] with x hx
      exact dDiag_zero_of_nonpos J0 c κ hc s (by linarith [hx.1])
    rw [Filter.EventuallyEq.iteratedDeriv_eq i hz, iteratedDeriv_const, dDiag_zero_of_nonpos J0 c κ hc s hJt, zero_mul]
    split_ifs <;> rfl

theorem D0_mem (iv : IvData) (hC : HypC iv) {t : ℝ} (ht : InI iv t) (s : Fin 3 → ℕ) (P0 : SI)
    (hP0 : P0.Mem (Real.sqrt ((W4 (G2Num.Link5c.J0S iv) (s 0) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 1) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 2) * cR iv))))
    (a : SI) (ha : ∀ y, |y| ≤ G2Num.Link5c.hS iv →
      a.Mem ((rate 4 (s 0) (G2Num.Link5c.J0S iv + y) + rate 4 (s 1) (G2Num.Link5c.J0S iv + y) + rate 4 (s 2) (G2Num.Link5c.J0S iv + y)) / 2 - 3 * kapR iv / 10)) :
    (P0 * expI (SI.sym (cdQ ((ctxOf iv).h * SI.mag a)))).Mem (dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) s t) := by
  have hta := inI_abs iv hC ht
  have hJt := pos_of_abs iv hC hta
  have hJ0 := J0F_pos iv hC
  have hm : (0 : ℝ) ≤ (SI.mag a : ℝ) := by unfold SI.mag; positivity
  rcases lt_or_ge 0 (cR iv) with hc | hc
  · obtain ⟨θ, hθ, hFt⟩ := mv_exp (F := dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) s)
      (ρ := fun y => (rate 4 (s 0) (G2Num.Link5c.J0S iv + y) + rate 4 (s 1) (G2Num.Link5c.J0S iv + y) + rate 4 (s 2) (G2Num.Link5c.J0S iv + y)) / 2 - 3 * kapR iv / 10)
      (h := G2Num.Link5c.hS iv) (C := (SI.mag a : ℝ) / 2 ^ Q)
      (fun y hy => hasDerivAt_dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) s (pos_of_abs iv hC hy) hc)
      (fun y hy => by
        have hy0 := pos_of_abs iv hC hy
        unfold dDiag
        have := W4_pos hy0 (s 0); have := W4_pos hy0 (s 1); have := W4_pos hy0 (s 2)
        positivity)
      (fun y hy => abs_le_mag_div (ha y hy)) hta
    have hfac := mem_mvfac (G2Num.L5S.hQs iv) a (hF_nonneg iv) ht hθ
    have h1 := SI.mem_mul hP0 hfac
    have e : Real.sqrt ((W4 (G2Num.Link5c.J0S iv) (s 0) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 1) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 2) * cR iv)) *
        Real.exp θ = dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) s t := by
      rw [hFt]
      unfold dDiag
      simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [show cR iv * W4 (G2Num.Link5c.J0S iv) (s 0) * (cR iv * W4 (G2Num.Link5c.J0S iv) (s 1)) * (cR iv * W4 (G2Num.Link5c.J0S iv) (s 2)) =
        (W4 (G2Num.Link5c.J0S iv) (s 0) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 1) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 2) * cR iv) by ring]
    rw [e] at h1
    exact h1
  · have hA : 0 ≤ W4 (G2Num.Link5c.J0S iv) (s 0) * W4 (G2Num.Link5c.J0S iv) (s 1) * W4 (G2Num.Link5c.J0S iv) (s 2) := by
      have := W4_pos hJ0 (s 0); have := W4_pos hJ0 (s 1); have := W4_pos hJ0 (s 2); positivity
    have hneg : (W4 (G2Num.Link5c.J0S iv) (s 0) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 1) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 2) * cR iv) ≤ 0 := by
      have e : (W4 (G2Num.Link5c.J0S iv) (s 0) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 1) * cR iv) * (W4 (G2Num.Link5c.J0S iv) (s 2) * cR iv) =
          (W4 (G2Num.Link5c.J0S iv) (s 0) * W4 (G2Num.Link5c.J0S iv) (s 1) * W4 (G2Num.Link5c.J0S iv) (s 2)) * (cR iv * cR iv) * cR iv := by ring
      rw [e]
      nlinarith [mul_nonneg hA (mul_self_nonneg (cR iv))]
    rw [Real.sqrt_eq_zero'.mpr hneg] at hP0
    have hfac := mem_mvfac (G2Num.L5S.hQs iv) a (θ := 0) (hF_nonneg iv) ht (by
      rw [abs_zero]; exact mul_nonneg (div_nonneg hm (by positivity)) (abs_nonneg t))
    have h1 := SI.mem_mul hP0 hfac
    rw [zero_mul] at h1
    rw [dDiag_zero_of_nonpos (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) hc s hJt]
    exact h1

theorem dsBL_mem (iv : IvData) (hC : HypC iv) (hL59 : iv.L ≤ 59) {t : ℝ} (ht : InI iv t) (s : ℕ)
    (hl : (stOf iv).t[s]! ≤ iv.L ∧ (stOf iv).h[s]! ≤ iv.L ∧ (stOf iv).b[s]! ≤ iv.L) (i : ℕ) (hi : i ≤ 3) :
    ((dsBL (stOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv) s)[i]!).Mem (dRe iv t i s) := by
  have H := hyp4_of_hypC iv hC
  have hmod : iv.model = 4 := hC.1
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m4 iv hmod]; rfl
  have hAE : (cfOf iv).AE = iv.L + 20 := by rw [cfOf_m4 iv hmod]; rfl
  have hta := inI_abs iv hC ht
  have hJt := pos_of_abs iv hC hta
  obtain ⟨hlt, hlh, hlb⟩ := hl
  have hW : ∀ l ≤ iv.L, ((B0sOf iv).W[l]!).Mem (W4 (G2Num.Link5c.J0S iv) l * cR iv) := by
    intro l hl
    rw [B0sOf_W iv l (by omega)]
    exact SI.mem_mul (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H l (by omega)).2.1 (SI.mem_pt iv.cwQ)
  have hBr := fun (l : ℕ) (hl : l ≤ iv.L) (y : ℝ) (hy : |y| ≤ G2Num.Link5c.hS iv) =>
    G2Num.L5S.bessel_rS_holds iv (cfOf iv) H l (by omega) (G2Num.Link5c.J0S iv + y) (ivl_of_abs iv hy)
  have hs3 : ((SI.smulN 3 (kapOf iv)).divN 10).Mem (3 * kapR iv / 10) := by
    have h := SI.mem_divN 10 (by norm_num) (SI.mem_smulN 3 (SI.mem_pt iv.kapQ))
    have e : ((3 : ℤ) : ℝ) * ((iv.kapQ : ℝ) / 2 ^ Q) / ((10 : ℤ) : ℝ) = 3 * kapR iv / 10 := by
      unfold kapR; push_cast; ring
    rwa [e] at h
  set t0 := (stOf iv).t[s]! with ht0
  set h0 := (stOf iv).h[s]! with hh0
  set b0 := (stOf iv).b[s]! with hb0
  have hP0 := mem_sqrt' (SI.mem_mul (SI.mem_mul (hW t0 hlt) (hW h0 hlh)) (hW b0 hlb))
  have haY : ∀ y, |y| ≤ G2Num.Link5c.hS iv →
      (((BIOf iv).r[t0]! + (BIOf iv).r[h0]! + (BIOf iv).r[b0]!).divN 2 - (SI.smulN 3 (kapOf iv)).divN 10).Mem
        ((rate 4 t0 (G2Num.Link5c.J0S iv + y) + rate 4 h0 (G2Num.Link5c.J0S iv + y) + rate 4 b0 (G2Num.Link5c.J0S iv + y)) / 2 - 3 * kapR iv / 10) := fun y hy =>
    SI.mem_sub (mem_divN2 (SI.mem_add (SI.mem_add (hBr t0 hlt y hy).1 (hBr h0 hlh y hy).1) (hBr b0 hlb y hy).1)) hs3
  have hD0 := D0_mem iv hC ht ![t0, h0, b0] _ (by simpa only [vec3_0, vec3_1, vec3_2] using hP0) _
    (fun y hy => by simpa only [vec3_0, vec3_1, vec3_2] using haY y hy)
  have ha := haY t hta
  have ha1 := mem_divN2 (SI.mem_add (SI.mem_add (hBr t0 hlt t hta).2.1 (hBr h0 hlh t hta).2.1) (hBr b0 hlb t hta).2.1)
  have ha2 := mem_divN2 (SI.mem_add (SI.mem_add (hBr t0 hlt t hta).2.2.1 (hBr h0 hlh t hta).2.2.1) (hBr b0 hlb t hta).2.2.1)
  have hval : dRe iv t i s = iteratedDeriv i (dDiag (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) ![t0, h0, b0]) t := rfl
  rw [hval, dReT_val (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) t hJt ![t0, h0, b0] i hi]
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

/-! ### the tuple factors of the interval family -/

theorem blA_mem (iv : IvData) (hC : HypC iv) (hL59 : iv.L ≤ 59) (κc : ℕ → ℝ) (hL : L53At iv κc) {t : ℝ} (ht : InI iv t)
    (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 3) :
    (((BLOf iv).A1M[f]!)[k]!).MemM (aRe iv (SOf iv).t1 (SOf iv).off1 κc t f k) ∧
      (((BLOf iv).A2M[f]!)[k]!).MemM (aRe iv (SOf iv).t2 (SOf iv).off2 κc t f k) := by
  have hmod : iv.model = 4 := hC.1
  obtain ⟨hwf1, hwf2, hce1, hce2⟩ := hL
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m4 iv hmod]; rfl
  have hfs : (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsBL; simp
  have hw : ∀ l < (wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k).size,
      ((((wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k).map toPlo)[l]! : ℤ) : ℝ) ≤
        iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) t * 2 ^ P ∧
      iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) t * 2 ^ P ≤
        ((((wsOf (famsBL (cfOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv)) f k).map toPhi)[l]! : ℤ) : ℝ) := by
    intro l hl'
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsBL_mem iv hC hL59 ht f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  constructor
  · rw [BLOf_eq, buildBL_eq, opfam_A1M _ _ _ _ _ _ f k hf hk]
    apply mem_toFacM
    unfold aRe
    refine mem_assembleF (w := fun l =>
      iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) t) hce1
      (fun l hl => hw l (by simpa using hl)) ?_
    intro e he q hq
    have := hwf1.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega
  · rw [BLOf_eq, buildBL_eq, opfam_A2M _ _ _ _ _ _ f k hf hk]
    apply mem_toFacM
    unfold aRe
    refine mem_assembleF (w := fun l =>
      iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) t) hce2
      (fun l hl => hw l (by simpa using hl)) ?_
    intro e he q hq
    have := hwf2.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

theorem blA_shape (iv : IvData) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 3) :
    (((BLOf iv).A1M[f]!)[k]!).nr = (SOf iv).t1.nr ∧ (((BLOf iv).A1M[f]!)[k]!).indptr = (SOf iv).t1.indptr ∧
      (((BLOf iv).A1M[f]!)[k]!).indices = (SOf iv).t1.indices ∧
    (((BLOf iv).A2M[f]!)[k]!).nr = (SOf iv).t2.nr ∧ (((BLOf iv).A2M[f]!)[k]!).indptr = (SOf iv).t2.indptr ∧
      (((BLOf iv).A2M[f]!)[k]!).indices = (SOf iv).t2.indices := by
  rw [BLOf_eq, buildBL_eq, opfam_A1M _ _ _ _ _ _ f k hf hk, opfam_A2M _ _ _ _ _ _ f k hf hk, toFacM_spec, toFacM_spec,
    assembleF_spec, assembleF_spec]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### the diagonal arrays of the interval family -/

theorem blD_mem (iv : IvData) (hC : HypC iv) (hL59 : iv.L ≤ 59) {t : ℝ} (ht : InI iv t) (hlab : StLabels iv.L) (i : ℕ)
    (hi : i ≤ 3) : ((BLOf iv).Dl[i]!).Mem (nSt iv) (dRe iv t i) ∧ ((BLOf iv).Dr[i]!).Mem (nSt iv) (dRe iv t i) := by
  have hmod : iv.model = 4 := hC.1
  have hsz := stOf_size iv hmod
  have hl : ∀ j < (stOf iv).t.size, (stOf iv).t[j]! ≤ iv.L ∧ (stOf iv).h[j]! ≤ iv.L ∧ (stOf iv).b[j]! ≤ iv.L := by
    intro j hj
    rw [hsz] at hj
    obtain ⟨a, b, c⟩ := hlab j hj
    rw [stOf_t iv hmod, stOf_h iv hmod, stOf_b iv hmod]
    exact ⟨a, b, c⟩
  rw [BLOf_eq, buildBL_Dr, buildBL_Dl, get_range_map _ (by omega : i < 4), get_range_map _ (by omega : i < 4),
    Array.map_map, Array.map_map, ← hsz]
  constructor
  · refine ivec_mem_of _ _ _ (fun j hj => ?_)
    have := SI.mem_mul (dsBL_mem iv hC hL59 ht j (hl j hj) i hi) mem_one'
    rw [mul_one] at this
    exact this
  · exact ivec_mem_of _ _ _ (fun j hj => dsBL_mem iv hC hL59 ht j (hl j hj) i hi)

/-! ### S0.2 -/

/-- **S0.2** (revised, L ≤ 59) with the state labels as a hypothesis -/
theorem blEncl3_of_labels (hlab : ∀ L, StLabels L) : stmt_S0_blEncl3 := by
  intro iv hC hL59 κc hL t ht
  refine ⟨fun i hi => blD_mem iv hC hL59 ht (hlab iv.L) i hi, fun f hf k hk => ?_⟩
  obtain ⟨hn1, hp1, hi1, hn2, hp2, hi2⟩ := blA_shape iv f hf k hk
  obtain ⟨hm1, hm2⟩ := blA_mem iv hC hL59 κc hL ht f hf k hk
  refine ⟨hm1, hm2, ?_, ?_, ?_, ?_⟩
  · rw [hn1]; exact hL.1.1
  · rw [hn2]; exact hL.2.1.1
  · rw [hp1, hi1]; exact rows_of_wf _ _ _ _ hL.1
  · rw [hp2, hi2]; exact rows_of_wf _ _ _ _ hL.2.1

/-- **S0.2** (revised, L ≤ 59) from enumeration of the cut states -/
theorem blEncl3_of_enum (hE : stmt_stRep_isEnum) : stmt_S0_blEncl3 :=
  blEncl3_of_labels (labels_of_enum hE)

#print axioms blEncl3_of_enum

end G2Num.CertSJ4.M
