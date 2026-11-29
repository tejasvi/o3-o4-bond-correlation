/-
G2NumX.BetaR (kernel-only; D7,: stmt_betaR (G2Num/L5StmtsR e90602b2), the R-weighted
vec-mode β of core 5c, model 4: ‖Q_L R_τ K^{1/2} V K^{1/2} x‖ ≤ max(r_max, r_Q) β(xa)/2^Q. Route: norm_QL_RKhalf_vec
(VecMode2) with M = max(r_max, r_Q)·G_Q(δ), which rate_sqrt_kS_le_tri (VecMode3) and Psi_ge_of_not_box (VecMode1) justify
(rate_GQ_le), and β chain of betaV_holds (G2Num/L5CTc) restated once at the valid grid point δ = d/2^Q (beta_core:
betaV_holds is one proof, so its middle cannot be called), ending at G_Q(δ) Λ² ‖e^{δΨ} K^{1/2} x‖ ≤ β/2^Q.
-/
import G2Num.L5StmtsR
import G2Num.L5CTc
import G2S4a.VecMode3

set_option autoImplicit false

noncomputable section

namespace G2Num.L5R

open G2Num.L5 G2S4a G2Kernel G2Num.PilotF5c Finset MeasureTheory
open scoped InnerProductSpace

/-- ★ the β chain of betaV_holds at the valid grid point: G_Q(δ) Λ² ‖e^{δΨ} K^{1/2} x‖ ≤ β/2^Q -/
theorem beta_core (iv : IvData) (cf : Cfg) (st : States) {m : ℕ} (e : Fin m → Fin 3 → ℕ) (hH : Hyp4 iv cf)
    (hsg : iv.grid.signed = false) (hE : IsEnum iv.L e) (hSt : StEnum st e) (J : ℝ) (hJ : J ∈ Ivl iv)
    (x : Lp ℝ 2 (mu3 4)) (xa : Array Int) (hxa : ∀ j : Fin m, |⟪eS 4 (e j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ))
    (hbig : beta (ctOfL iv cf st) xa < SI.BIG) :
    ∃ δ Λ : ℝ, 0 ≤ δ ∧ (∀ A, ∑ p ∈ Finset.range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤ Λ) ∧
      GQ 4 J δ iv.L * Λ ^ 2 *
          Real.sqrt (∑ s ∈ admBox iv.L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) ≤
        (beta (ctOfL iv cf st) xa : ℝ) / 2 ^ Q := by
  obtain ⟨hJh, hJ0, hJJ, -, hkap, -, hkapQ, hkm0⟩ := trunc_common hH hJ
  have hks := ks_holds iv cf hH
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
      (kConc 4 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by
    unfold tcOf; rw [hmod, tc_kapt4]; exact hkap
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
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast unpackI_nonneg iv.grid hsg i) h2Q.le
  -- the tail ratio and lamT
  have hflag : (ctQQ 4 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi < SQ := by
    unfold ctValid at hvi
    have := (Bool.and_eq_true _ _).mp hvi
    exact of_decide_eq_true this.1
  have he2 : (expI (SI.smulN 2 (SI.pt d))).Mem (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
    have := mem_expI (SI.mem_smulN 2 (SI.mem_pt d))
    push_cast at this
    exact this
  have hq := ctQQ_mem (cf := cf) hJa he2
  have hq1 := lt_one_of_mem hq hflag
  have hm0 : 0 ≤ m2R cf.PE := by
    unfold m2R
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hPE3 : (0 : ℝ) ≤ 2 * (cf.PE : ℝ) + 3 := add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_three
  have hq0 : 0 ≤ m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hm0 hm0) hJh.le) hPE3) (Real.exp_pos _).le
  have hksPE : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 4 p Jh) := fun p hp => hks p (by omega)
  have hlam := ctLamT_mem (cf := cf) (ks := ks) (d := d) hJa hksPE hflag
  have hrat : ∀ l, cf.PE ≤ l → ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh (l + 1) ≤
      (m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) *
        ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh l :=
    fun l hl => ctA_ratio hJh (Real.exp_pos _).le hl
  have hΛ := lam_partial_le (J := J) hJ0 hJJ hq0 hq1 hrat
  have hlamR0 : 0 ≤ ∑ p ∈ range (cf.PE + 1), ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
      ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
        (m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
        (1 - m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
    have h1 : 0 ≤ ∑ p ∈ range (cf.PE + 1), ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p :=
      Finset.sum_nonneg (fun p _ => ctA_nonneg (Real.exp_pos _).le hJh.le p)
    have h2 := ctA_nonneg (Real.exp_pos (2 * ((d : ℝ) / 2 ^ Q))).le hJh.le cf.PE
    have h3 : 0 < 1 - m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q)) :=
      sub_pos.mpr hq1
    exact add_nonneg h1 (div_nonneg (mul_nonneg h2 hq0) h3.le)
  -- G_Q Λ² ≤ con/2^Q
  have hkaptR0 : 0 ≤ kConc 4 (iv.L + 1) Jh * ((kmaxOf cf ks : ℝ) / 2 ^ Q) :=
    mul_nonneg (kConc4_nonneg hJh.le _) (div_nonneg hkm0 h2Q.le)
  have hcon := GQ_lam_le_con (J := J) (L := iv.L) hLL hvi hkapt hkaptR0 hkapQ hlam hlamR0 le_rfl
  -- the state sum
  have hGj : ∀ j : Fin m, Real.sqrt (kS 4 J (e j)) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi (e j)) ≤
      (((ctG cf ks st d)[j.val]! : ℤ) : ℝ) / 2 ^ Q := by
    intro j
    obtain ⟨hjt, _, _, hej⟩ := hSt j
    have hin : e j ∈ admBox iv.L := (hE.2 (e j)).mpr ⟨j, rfl⟩
    have hbox : e j ∈ G2S4a.box iv.L := (Finset.mem_filter.mp hin).1
    rw [mem_box_iff] at hbox
    rw [hej] at hbox
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hbox
    have hksL : ∀ l ≤ cf.LL, (ks[l]!).Mem (kConc 4 l Jh) := fun l hl => hks l (by omega)
    have hg := ctG_ge (cf := cf) (ks := ks) (st := st) (d := d) hJh.le hksL hjt (by omega) (by omega) (by omega)
    rw [← hej] at hg
    have hmono : Real.sqrt (kS 4 J (e j)) ≤ Real.sqrt (kS 4 Jh (e j)) :=
      Real.sqrt_le_sqrt (kS_mono hJ0.le hJJ (e j))
    exact le_trans (mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le) hg
  have hsum := state_sum_le hE hJ0.le hGj hxa
  -- assembly
  have hS0' : 0 ≤ ∑ s ∈ admBox iv.L, Real.exp (2 * ((d : ℝ) / 2 ^ Q) * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2 :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (kS_nonneg (N := 4) (by norm_num) hJ0.le s))
      (sq_nonneg _))
  have hsq : Real.sqrt (∑ s ∈ admBox iv.L, Real.exp (2 * ((d : ℝ) / 2 ^ Q) * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) ≤
      ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) := by
    have h1 := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (SI.sqrt_le_ceilSqrt _) (by positivity))
  have hGQ0 : 0 ≤ GQ 4 J ((d : ℝ) / 2 ^ Q) iv.L * (∑ p ∈ range (cf.PE + 1), ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
      ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
        (m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
        (1 - m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q)))) ^ 2 :=
    mul_nonneg (GQ_nonneg 4 J _ iv.L) (sq_nonneg _)
  refine ⟨(d : ℝ) / 2 ^ Q, _, hd0, hΛ, ?_⟩
  have hmain := mul_le_mul hcon hsq (Real.sqrt_nonneg _) (le_trans hGQ0 hcon)
  have hcd := le_cdiv (ctCon 4 cf ks (tcOf iv cf).kapt Ja d * ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℤ)) (SQ * SP)
    (mul_pos SQ_pos SP_pos)
  have hfin : ((ctCon 4 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q *
      (((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P)) =
      (((ctCon 4 cf ks (tcOf iv cf).kapt Ja d * ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℤ) : ℤ) : ℝ) /
        ((SQ * SP : ℤ) : ℝ)) / 2 ^ Q := by
    push_cast
    rw [SQ_cast, SP_cast]
    ring
  rw [hfin] at hmain
  exact le_trans hmain (div_le_div_of_nonneg_right hcd h2Q.le)

/-- |r_{s_τ}| √k_s e^{-δΨ(s)} ≤ max(r_max, r_Q) G_Q(δ) on the admissible states above the cutoff -/
theorem rate_GQ_le {J : ℝ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) (τ : Fin 3) (rmax rQ : ℝ)
    (hrmax : ∀ l, l ≤ L → |rate 4 l J| ≤ rmax)
    (hrQ : ∀ l, L + 1 ≤ l → |rate 4 l J| * Real.sqrt (kConc 4 l J) ≤ rQ * Real.sqrt (kConc 4 (L + 1) J))
    (s : Fin 3 → ℕ) (hs : s ∉ box L) (ha : adm (s 0) (s 1) (s 2)) :
    |rate 4 (s τ) J| * (Real.sqrt (kS 4 J s) * Real.exp (-(δ * Psi s))) ≤ max rmax rQ * GQ 4 J δ L := by
  have h1 := rate_sqrt_kS_le_tri (N := 4) (by norm_num) hJ L τ rmax rQ hrmax hrQ s hs ha
  have h2 : Real.exp (-(δ * Psi s)) ≤ Real.exp (-(2 * δ * ((L : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have := Psi_ge_of_not_box L s hs ha
    nlinarith
  have hm0 : 0 ≤ max rmax rQ := ((abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))).trans (le_max_left _ _)
  unfold GQ
  calc |rate 4 (s τ) J| * (Real.sqrt (kS 4 J s) * Real.exp (-(δ * Psi s)))
      = (|rate 4 (s τ) J| * Real.sqrt (kS 4 J s)) * Real.exp (-(δ * Psi s)) := by ring
    _ ≤ (max rmax rQ * Real.sqrt (kapQtri 4 J L)) * Real.exp (-(2 * δ * ((L : ℝ) + 1))) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hm0 (Real.sqrt_nonneg _))
    _ = max rmax rQ * (Real.exp (-(2 * δ * ((L : ℝ) + 1))) * Real.sqrt (kapQtri 4 J L)) := by ring

/-- ★ stmt_betaR: the R-weighted vec-mode bound, conditional on β < BIG -/
theorem betaR_holds : G2Num.L5.stmt_betaR := by
  intro hR hnn htri iv cf st m e hH hok hsg hE hSt J hJ τ rmax rQ hrmax hrQ x hx hPx xa hxa hbig
  obtain ⟨-, hJ0, -, -, -, -, -, -⟩ := trunc_common hH hJ
  obtain ⟨δ, Λ, hδ, hΛ, hle⟩ := beta_core iv cf st e hH hsg hE hSt J hJ x xa hxa hbig
  have hm0 : 0 ≤ max rmax rQ := ((abs_nonneg _).trans (hrmax 0 (Nat.zero_le _))).trans (le_max_left _ _)
  have h := norm_QL_RKhalf_vec G2Num.Link.sixjSqR hR hnn htri hJ0 hδ iv.L τ Λ hΛ (max rmax rQ * GQ 4 J δ iv.L)
    (mul_nonneg hm0 (GQ_nonneg 4 J δ iv.L)) (rate_GQ_le hJ0 hδ iv.L τ rmax rQ hrmax hrQ) x hx hPx
  calc ‖QL 4 iv.L (RKhalf 4 J τ (Vop 4 J (Khalf 4 J x)))‖
      ≤ max rmax rQ * GQ 4 J δ iv.L * Λ ^ 2 *
          Real.sqrt (∑ s ∈ admBox iv.L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2) := h
    _ = max rmax rQ * (GQ 4 J δ iv.L * Λ ^ 2 *
          Real.sqrt (∑ s ∈ admBox iv.L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, x⟫_ℝ ^ 2)) := by ring
    _ ≤ max rmax rQ * ((beta (ctOfL iv cf st) xa : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_left hle hm0

end G2Num.L5R
