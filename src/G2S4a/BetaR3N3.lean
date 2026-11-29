/-
G2S4a.BetaR3N3 (post-freeze;: stmt_betaR3 (G2NumX/L5StmtsR3 fd7853fb), the R-weighted vec-mode β of
core 5c at N = 3: ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ max(r_max, r_Q) β(xa)/2^Q. Port of BetaR (the frozen set) onto
model-3 CT chain: betaR3_holds is generated from betaV3_holds (G2Num/L5CTc3 0f8b37be) by
, the same β chain at the valid grid point d, with the main bound carrying the factor max(r_max, r_Q):
d = 0 by VecN3R's norm_QL_RT_vec0, d > 0 by VecN3R's norm_QL_RT_vec3 with M = max(r_max, r_Q) G_Q(δ) (rate_GQ_le3).
-/
import G2NumX.L5StmtsR3
import G2Num.L5CTc3
import G2S4a.VecN3R

set_option autoImplicit false

noncomputable section

namespace G2Num.L5R3

open G2Num.L5 G2S4a G2Kernel G2Num.PilotF5c Finset MeasureTheory
open scoped InnerProductSpace

/-- ★ stmt_betaR3: the R-weighted vec-mode bound at N = 3, conditional on β < BIG -/
theorem betaR3_holds : stmt_betaR3 := by
  intro hR3 h3 iv cf st m e hH hok hsg hE hSt J hJ τ rmax rQ hrmax hrQ x hx hPx xa hxa hbig
  obtain ⟨hJh, hJ0, hJJ, -, hkap, -, hkapQ, hkm0⟩ := trunc_common3 hH hJ
  have hks := ks3_holds iv cf hH
  have hH' := hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, _, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hPE : cf.PE = iv.L + 59 := by unfold Cfg.PE; omega
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have h2P : (0 : ℝ) < 2 ^ P := by positivity
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast; rw [hcl, hch, ← add_mul, mul_div_assoc, div_self (ne_of_gt h2Q), mul_one]
    rwa [e] at this
  have hkapt : (tcOf iv cf).kapt.Mem
      (kConc 3 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by
    unfold tcOf; rw [hmod, tc_kapt3]; exact hkap
  -- the valid grid point of β
  obtain ⟨i, hi, hvi, hbeta⟩ := beta_lt_big hbig
  unfold ctOfL at hi hvi hbeta ⊢
  rw [hmod] at hi hvi hbeta ⊢
  rw [hbeta]
  rw [mkCT_con_size] at hi
  rw [mkCT_valid_get _ _ _ _ _ _ _ hi] at hvi
  unfold betaTerm
  rw [mkCT_con_get _ _ _ _ _ _ _ hi, mkCT_G_get _ _ _ _ _ _ _ hi]
  set Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv with hJhd
  set ks := ksOf iv cf with hksd
  set Ja := SI.pt (J0Q iv + hQ iv) with hJad
  set d := (unpackI iv.grid)[i]! with hd
  have hdn : (0 : ℤ) ≤ d := unpackI_nonneg iv.grid hsg i
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdn) h2Q.le
  have hkaptR0 : 0 ≤ kConc 3 (iv.L + 1) Jh * ((kmaxOf cf ks : ℝ) / 2 ^ Q) :=
    mul_nonneg (kConc3_nonneg hJh.le _) (div_nonneg hkm0 h2Q.le)
  have hm0 : 0 ≤ max rmax rQ := ((abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))).trans (le_max_left _ _)
  -- the state sum
  have hGj : ∀ j : Fin m, Real.sqrt (kS 3 J (e j)) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi (e j)) ≤
      (((ctG cf ks st d)[j.val]! : ℤ) : ℝ) / 2 ^ Q := by
    intro j
    obtain ⟨hjt, _, _, hej⟩ := hSt j
    have hin : e j ∈ admBox iv.L := (hE.2 (e j)).mpr ⟨j, rfl⟩
    have hbox : e j ∈ G2S4a.box iv.L := (Finset.mem_filter.mp hin).1
    rw [mem_box_iff] at hbox
    rw [hej] at hbox
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hbox
    have hksL : ∀ l ≤ cf.LL, (ks[l]!).Mem (kConc 3 l Jh) := fun l hl => hks l (by omega)
    have hg := ctG_ge3 (cf := cf) (ks := ks) (st := st) (d := d) hJh.le hksL hjt (by omega) (by omega) (by omega)
    rw [← hej] at hg
    have hmono : Real.sqrt (kS 3 J (e j)) ≤ Real.sqrt (kS 3 Jh (e j)) :=
      Real.sqrt_le_sqrt (kS_mono3 hJ0.le hJJ (e j))
    exact le_trans (mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le) hg
  have hsum := state_sum_le3 hE hJ0.le hGj hxa
  have hsq : Real.sqrt (∑ s ∈ admBox iv.L, Real.exp (2 * ((d : ℝ) / 2 ^ Q) * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2) ≤
      ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) := by
    have h1 := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (SI.sqrt_le_ceilSqrt _) (by positivity))
  -- the main bound: d = 0 by norm_QL_RT_vec0, d ≠ 0 by norm_QL_RT_vec3 with M = max(r_max, r_Q) G_Q(δ)
  have hmain : ‖QL 3 iv.L (RKhalf 3 J τ (Vop 3 J (Khalf 3 J x)))‖ ≤ max rmax rQ *
      (((ctCon 3 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q *
        (((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P))) := by
    by_cases hdz : d = 0
    · have hv0 : ctValid 3 cf Ja 0 = true := by rw [← hdz]; exact hvi
      have hc := con0_ge (cf := cf) (ks := ks) (L := iv.L) hv0 hkapt hkaptR0 hkapQ hJa hJJ
      rw [← hdz] at hc
      have hT0 := norm_QL_RT_vec0 (N := 3) (by norm_num) hJ0
        (hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hR3) iv.L τ rmax rQ hrmax hrQ x hx
      have hK := norm_Khalf_PL3 hR3 hJ0 iv.L x hx hPx
      have hsq0 : Real.sqrt (∑ s ∈ admBox iv.L, kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2) ≤
          ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) := by
        have e0 : ∀ s : Fin 3 → ℕ, Real.exp (2 * ((d : ℝ) / 2 ^ Q) * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 =
            kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := by
          intro s; rw [hdz]; simp
        simp only [e0] at hsq
        exact hsq
      have hc0 : 0 ≤ ((ctCon 3 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q :=
        le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hc
      rw [hK] at hT0
      exact le_trans hT0 (mul_le_mul_of_nonneg_left (mul_le_mul hc hsq0 (Real.sqrt_nonneg _) hc0) hm0)
    · have hdpos : 0 < (d : ℝ) / 2 ^ Q := by
        have : (0 : ℤ) < d := lt_of_le_of_ne hdn (Ne.symm hdz)
        exact div_pos (by exact_mod_cast this) h2Q
      have hflag : (ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi < SQ := by
        unfold ctValid at hvi
        have := (Bool.and_eq_true _ _).mp hvi
        exact of_decide_eq_true this.1
      have he2 : (expI (SI.smulN 2 (SI.pt d))).Mem (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
        have := mem_expI (SI.mem_smulN 2 (SI.mem_pt d))
        push_cast at this
        exact this
      have hq := ctQQ_mem3 (cf := cf) hJa he2
      have hq1 := lt_one_of_mem hq hflag
      have hq0 : 0 ≤ (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
          Real.exp (2 * ((d : ℝ) / 2 ^ Q)) := by
        have := (Real.exp_pos (2 * ((d : ℝ) / 2 ^ Q))).le
        have := hJh.le
        positivity
      have hksPE : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 3 p Jh) := fun p hp => hks p (by omega)
      have hlam := ctLamT_mem3 (cf := cf) (ks := ks) (d := d) hJa hksPE hflag
      have hrat : ∀ l, cf.PE ≤ l → ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh (l + 1) ≤
          ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
            Real.exp (2 * ((d : ℝ) / 2 ^ Q))) * ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh l :=
        fun l hl => ctA3_ratio hJh (Real.exp_pos _).le hl
      have hΛ := lam_partial_le3 (J := J) hJ0 hJJ hq0 hq1 hrat
      have hlamR0 : 0 ≤ ∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
          ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
            ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
              Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
            (1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
              Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
        have h1 : 0 ≤ ∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p :=
          Finset.sum_nonneg (fun p _ => ctA3_nonneg (Real.exp_pos _).le hJh.le p)
        have h2 := ctA3_nonneg (Real.exp_pos (2 * ((d : ℝ) / 2 ^ Q))).le hJh.le cf.PE
        have h3 : 0 < 1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
            Real.exp (2 * ((d : ℝ) / 2 ^ Q)) := sub_pos.mpr hq1
        exact add_nonneg h1 (div_nonneg (mul_nonneg h2 hq0) h3.le)
      have hcon := GQ_lam_le_con3 (J := J) (L := iv.L) hLL hvi hdz hkapt hkaptR0 hkapQ hlam hlamR0 le_rfl
      have hTop := norm_QL_RT_vec3 G2Num.Link.sixjR G2Num.Link.three0R hR3 h3 hJ0 hdpos iv.L τ _ hΛ
        (max rmax rQ * GQ 3 J ((d : ℝ) / 2 ^ Q) iv.L) (mul_nonneg hm0 (GQ_nonneg 3 J _ iv.L))
        (rate_GQ_le3 hJ0 hd0 iv.L τ rmax rQ hrmax hrQ) x hx hPx
      have hGQ0 : 0 ≤ GQ 3 J ((d : ℝ) / 2 ^ Q) iv.L *
          ((∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
            ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
              ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
                Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
              (1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
                Real.exp (2 * ((d : ℝ) / 2 ^ Q)))) ^ 2 / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))))) := by
        have hD : 0 < 1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))) := by
          have h := Real.exp_lt_exp.mpr (show -(2 * ((d : ℝ) / 2 ^ Q)) < 0 by linarith)
          rw [Real.exp_zero] at h
          linarith
        exact mul_nonneg (GQ_nonneg 3 J _ iv.L) (div_nonneg (sq_nonneg _) hD.le)
      rw [mul_assoc (max rmax rQ) (GQ 3 J ((d : ℝ) / 2 ^ Q) iv.L), mul_assoc (max rmax rQ)] at hTop
      exact le_trans hTop (mul_le_mul_of_nonneg_left (mul_le_mul hcon hsq (Real.sqrt_nonneg _) (le_trans hGQ0 hcon)) hm0)
  have hcd := le_cdiv (ctCon 3 cf ks (tcOf iv cf).kapt Ja d * ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℤ)) (SQ * SP)
    (mul_pos SQ_pos SP_pos)
  have hfin : ((ctCon 3 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q *
      (((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P)) =
      (((ctCon 3 cf ks (tcOf iv cf).kapt Ja d * ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℤ) : ℤ) : ℝ) /
        ((SQ * SP : ℤ) : ℝ)) / 2 ^ Q := by
    push_cast
    rw [SQ_cast, SP_cast]
    ring
  rw [hfin] at hmain
  exact le_trans hmain (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcd h2Q.le) hm0)

end G2Num.L5R3

#check @G2Num.L5R3.betaR3_holds
#print axioms G2Num.L5R3.betaR3_holds
#print axioms G2S4a.norm_QL_RT_vec3
#print axioms G2S4a.norm_QL_RT_vec0
