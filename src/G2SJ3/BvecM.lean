/- generated (mode M) from S3S7Bvec.lean 7d378820; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S7Bvec (S10 stage S7, part 2; core 5c, model 4): the shifted boundary vector bvtOf encloses
t ↦ e^{-kb t} ⟨e_s, b(J0 + t)⟩ on the cut states (VT.Encl). At N = 4 and s admissible, ⟨e_s, b⟩ = √(W_t W_h W_bb) k_t k_bb
(inner_eS_bvec, Theta4_eq). F = e^{-kb t} √(W_a W_b W_c) k_a k_c (at J0 + t) has F' = F ρ with
ρ = (3 r_a + r_b + 3 r_c)/2 - kb, so F'' = F (ρ² + ρ') and F''' = F (ρ³ + 3 ρ ρ' + ρ''); Taylor of order 2 (L5S0h.taylor3);
F on the interval lies in F(0) e^{±h sup|ρ|} (L5S0c.mv_exp).
-/
import G2SJ3.CertMirrorS4cb
import G2Num.SJ4.S3S1Frame
import G2Num.SJ4.L5S0c
import G2SJ.BridgeS0H
import G2S4a.L53a

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M.S10

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c
open scoped InnerProductSpace

/-! ### the cut states (my S3S7Rate, its first part, in this world) -/

/-- the label array of row τ in the mirror's states -/
def labA (iv : IvData) (τ : Fin 3) : Array ℕ := ![(stOf iv).t, (stOf iv).h, (stOf iv).b] τ

theorem labA_get (iv : IvData) (hm : iv.model = 4) (τ : Fin 3) {j : ℕ} (hj : j < nSt iv) :
    (labA iv τ)[j]! = stE iv ⟨j, hj⟩ τ := by
  fin_cases τ
  · show (stOf iv).t[j]! = _
    rw [stOf_t iv hm]; rfl
  · show (stOf iv).h[j]! = _
    rw [stOf_h iv hm]; rfl
  · show (stOf iv).b[j]! = _
    rw [stOf_b iv hm]; rfl

/-- the labels of the cut states are at most L -/
theorem stE_le (iv : IvData) {j : ℕ} (hj : j < nSt iv) (τ : Fin 3) : stE iv ⟨j, hj⟩ τ ≤ iv.L := by
  have h := labels_of_enum G2S4a.L53.stmt_stRep_isEnum_holds iv.L j hj
  fin_cases τ
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem rate_contDiffOn (l : ℕ) : ContDiffOn ℝ 3 (rate 4 l) (Set.Ioi 0) := by
  have e : rate 4 l = fun J => deriv (kConc 4 l) J / kConc 4 l J := funext fun J => rfl
  rw [e]
  exact (contDiff_dkConc4 l 3).contDiffOn.div (contDiff_kConc4 l 3).contDiffOn
    (fun x hx => (G2Kernel.kConc_pos (by norm_num) l hx).ne')

theorem abs_le_of_uIcc {s t : ℝ} (hs : s ∈ Set.uIcc 0 t) : |s| ≤ |t| := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith

/-! ### the boundary vector at N = 4 -/

theorem inner_eS_bvec4 {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) (ha : adm (s 0) (s 1) (s 2)) :
    ⟪eS 4 s, bvec 4 J⟫_ℝ = Real.sqrt (W4 J (s 0) * W4 J (s 1) * W4 J (s 2)) * (kConc 4 (s 0) J * kConc 4 (s 2) J) := by
  rw [inner_eS_bvec (by norm_num) hJ s, Theta4_eq, ite_eq_left ha, kS, Fin.prod_univ_three]
  have h0 := G2Kernel.kConc_pos (N := 4) (by norm_num) (s 0) hJ
  have h1 := G2Kernel.kConc_pos (N := 4) (by norm_num) (s 1) hJ
  have hk : 0 ≤ kConc 4 (s 0) J * kConc 4 (s 1) J * kConc 4 (s 2) J := by
    have := G2Kernel.kConc_pos (N := 4) (by norm_num) (s 2) hJ; positivity
  have e : W4 J (s 0) * W4 J (s 1) * W4 J (s 2) = kConc 4 (s 0) J * kConc 4 (s 1) J * kConc 4 (s 2) J *
      (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) := by unfold W4; ring
  rw [e, Real.sqrt_mul hk]
  ring

/-! ### F and ρ of three labels -/

/-- F = e^{-kb t} √(W_a W_b W_c)(J0 + t) k_a k_c (J0 + t) -/
def bF (J0 kb : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(kb * t)) * Real.sqrt (W4 (J0 + t) a * W4 (J0 + t) b * W4 (J0 + t) c) *
    (kConc 4 a (J0 + t) * kConc 4 c (J0 + t))

/-- ρ = (3 r_a + r_b + 3 r_c)/2 - kb at J0 + t -/
def bR0 (J0 kb : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * rate 4 a (J0 + t) + rate 4 b (J0 + t) + 3 * rate 4 c (J0 + t)) / 2 - kb

/-- ρ' -/
def bR1 (J0 : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * deriv (rate 4 a) (J0 + t) + deriv (rate 4 b) (J0 + t) + 3 * deriv (rate 4 c) (J0 + t)) / 2

/-- ρ'' -/
def bR2 (J0 : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * deriv (deriv (rate 4 a)) (J0 + t) + deriv (deriv (rate 4 b)) (J0 + t) +
    3 * deriv (deriv (rate 4 c)) (J0 + t)) / 2

theorem hasDerivAt_kshift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => kConc 4 l (J0 + t)) (kConc 4 l (J0 + y) * rate 4 l (J0 + y)) y := by
  have h := hasDerivAt_shift (hasDerivAt_kConc4 l (J0 + y))
  have hk := (G2Kernel.kConc_pos (N := 4) (by norm_num) l hy).ne'
  have e : deriv (kConc 4 l) (J0 + y) = kConc 4 l (J0 + y) * rate 4 l (J0 + y) := by
    unfold rate; field_simp
  rwa [e] at h

theorem rate_hasDerivAt (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (rate 4 l) (deriv (rate 4 l) J) J :=
  (((rate_contDiffOn l).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hJ)).hasDerivAt

theorem drate_contDiffOn (l : ℕ) : ContDiffOn ℝ 2 (deriv (rate 4 l)) (Set.Ioi 0) :=
  (rate_contDiffOn l).deriv_of_isOpen isOpen_Ioi (by norm_num)

theorem drate_hasDerivAt (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (rate 4 l)) (deriv (deriv (rate 4 l)) J) J :=
  (((drate_contDiffOn l).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hJ)).hasDerivAt

theorem hasDerivAt_bR0 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (bR0 J0 kb a b c) (bR1 J0 a b c y) y := by
  have ha := hasDerivAt_shift (rate_hasDerivAt a hy)
  have hb := hasDerivAt_shift (rate_hasDerivAt b hy)
  have hc := hasDerivAt_shift (rate_hasDerivAt c hy)
  have h := ((((ha.const_mul 3).add hb).add (hc.const_mul 3)).div_const 2).sub_const kb
  unfold bR0 bR1
  exact h

theorem hasDerivAt_bR1 (J0 : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (bR1 J0 a b c) (bR2 J0 a b c y) y := by
  have ha := hasDerivAt_shift (drate_hasDerivAt a hy)
  have hb := hasDerivAt_shift (drate_hasDerivAt b hy)
  have hc := hasDerivAt_shift (drate_hasDerivAt c hy)
  have h := (((ha.const_mul 3).add hb).add (hc.const_mul 3)).div_const 2
  unfold bR1 bR2
  exact h

theorem alg_bF (E S Ka Kc ra rb rc kb P : ℝ) (hS : S ≠ 0) (hP : S * S = P) :
    (E * -kb * S + E * (P * (ra + rb + rc) / (2 * S))) * (Ka * Kc) + E * S * (Ka * ra * Kc + Ka * (Kc * rc)) =
      E * S * (Ka * Kc) * ((3 * ra + rb + 3 * rc) / 2 - kb) := by
  rw [← hP]; field_simp; ring

theorem hasDerivAt_bF (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (bF J0 kb a b c) (bF J0 kb a b c y * bR0 J0 kb a b c y) y := by
  have hPa := W4_pos hy a
  have hPb := W4_pos hy b
  have hPc := W4_pos hy c
  have hP : HasDerivAt (fun t => W4 (J0 + t) a * W4 (J0 + t) b * W4 (J0 + t) c)
      (W4 (J0 + y) a * W4 (J0 + y) b * W4 (J0 + y) c * (rate 4 a (J0 + y) + rate 4 b (J0 + y) + rate 4 c (J0 + y))) y := by
    have h := ((hasDerivAt_W4 a hy).mul (hasDerivAt_W4 b hy)).mul (hasDerivAt_W4 c hy)
    convert h using 1; simp only [Pi.mul_apply]; ring
  have hPpos : 0 < W4 (J0 + y) a * W4 (J0 + y) b * W4 (J0 + y) c := by positivity
  have hS := hP.sqrt hPpos.ne'
  have hE : HasDerivAt (fun t => Real.exp (-(kb * t))) (Real.exp (-(kb * y)) * -kb) y := by
    have h := ((hasDerivAt_id y).const_mul kb).neg.exp
    simpa using h
  have hF := (hE.mul hS).mul ((hasDerivAt_kshift a hy).mul (hasDerivAt_kshift c hy))
  have hs0 : Real.sqrt (W4 (J0 + y) a * W4 (J0 + y) b * W4 (J0 + y) c) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
  have e : bF J0 kb a b c = fun t => Real.exp (-(kb * t)) * Real.sqrt (W4 (J0 + t) a * W4 (J0 + t) b * W4 (J0 + t) c) *
      (kConc 4 a (J0 + t) * kConc 4 c (J0 + t)) := rfl
  rw [e]
  convert hF using 1
  simp only [Pi.mul_apply, bR0]
  exact (alg_bF _ _ _ _ _ _ _ _ _ hs0 (Real.mul_self_sqrt hPpos.le)).symm

theorem hasDerivAt_bG1 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun z => bF J0 kb a b c z * bR0 J0 kb a b c z)
      (bF J0 kb a b c y * (bR0 J0 kb a b c y ^ 2 + bR1 J0 a b c y)) y := by
  have h := (hasDerivAt_bF J0 kb a b c hy).mul (hasDerivAt_bR0 J0 kb a b c hy)
  convert h using 1; ring

theorem hasDerivAt_bG2 (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun z => bF J0 kb a b c z * (bR0 J0 kb a b c z ^ 2 + bR1 J0 a b c z))
      (bF J0 kb a b c y * (bR0 J0 kb a b c y ^ 3 + 3 * bR0 J0 kb a b c y * bR1 J0 a b c y + bR2 J0 a b c y)) y := by
  have h := (hasDerivAt_bF J0 kb a b c hy).mul (((hasDerivAt_bR0 J0 kb a b c hy).pow 2).add (hasDerivAt_bR1 J0 a b c hy))
  convert h using 1; simp only [Pi.add_apply, Pi.pow_apply]; norm_num; ring

theorem bF_contDiffOn (J0 kb : ℝ) (a b c : ℕ) : ContDiffOn ℝ 3 (bF J0 kb a b c) {y | 0 < J0 + y} := by
  have hW : ∀ l, ContDiff ℝ 3 (fun t => W4 (J0 + t) l) := fun l => by
    unfold W4; exact contDiff_const.mul (contDiff_shift (contDiff_kConc4 l 3) J0)
  have hP : ContDiffOn ℝ 3 (fun t => Real.sqrt (W4 (J0 + t) a * W4 (J0 + t) b * W4 (J0 + t) c)) {y | 0 < J0 + y} :=
    (((hW a).mul (hW b)).mul (hW c)).contDiffOn.sqrt (fun y hy => by
      have := W4_pos hy a; have := W4_pos hy b; have := W4_pos hy c; positivity)
  have hE : ContDiff ℝ 3 (fun t => Real.exp (-(kb * t))) := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  exact (hE.contDiffOn.mul hP).mul ((contDiff_shift (contDiff_kConc4 a 3) J0).contDiffOn.mul
    (contDiff_shift (contDiff_kConc4 c 3) J0).contDiffOn)

theorem bF_pos (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) : 0 < bF J0 kb a b c y := by
  have := W4_pos hy a; have := W4_pos hy b; have := W4_pos hy c
  have := G2Kernel.kConc_pos (N := 4) (by norm_num) a hy
  have := G2Kernel.kConc_pos (N := 4) (by norm_num) c hy
  have hs : 0 < Real.sqrt (W4 (J0 + y) a * W4 (J0 + y) b * W4 (J0 + y) c) := Real.sqrt_pos.mpr (by positivity)
  unfold bF; positivity

/-- Taylor of order 2 for F, with F''' = F (ρ³ + 3 ρ ρ' + ρ'') at a point τ of [0, t] -/
theorem bF_taylor (J0 kb : ℝ) (a b c : ℕ) {t : ℝ} (hsub : Set.uIcc 0 t ⊆ {y | 0 < J0 + y}) :
    ∃ τ ∈ Set.uIcc 0 t, bF J0 kb a b c t = bF J0 kb a b c 0 + bF J0 kb a b c 0 * bR0 J0 kb a b c 0 * t +
      bF J0 kb a b c 0 * (bR0 J0 kb a b c 0 ^ 2 + bR1 J0 a b c 0) / 2 * t ^ 2 +
      bF J0 kb a b c τ * (bR0 J0 kb a b c τ ^ 3 + 3 * bR0 J0 kb a b c τ * bR1 J0 a b c τ + bR2 J0 a b c τ) / 6 * t ^ 3 := by
  have hUo : IsOpen {y : ℝ | 0 < J0 + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have h0U : (0 : ℝ) ∈ {y : ℝ | 0 < J0 + y} := hsub Set.left_mem_uIcc
  obtain ⟨τ, hτ, e⟩ := taylor3 hUo (bF_contDiffOn J0 kb a b c) hsub
  have hτU : τ ∈ {y : ℝ | 0 < J0 + y} := hsub hτ
  have d1 : ∀ y ∈ {y : ℝ | 0 < J0 + y}, deriv (bF J0 kb a b c) y = bF J0 kb a b c y * bR0 J0 kb a b c y :=
    fun y hy => (hasDerivAt_bF J0 kb a b c hy).deriv
  have d2 : ∀ y ∈ {y : ℝ | 0 < J0 + y}, deriv (deriv (bF J0 kb a b c)) y =
      bF J0 kb a b c y * (bR0 J0 kb a b c y ^ 2 + bR1 J0 a b c y) := fun y hy => by
    have hev : deriv (bF J0 kb a b c) =ᶠ[nhds y] (fun z => bF J0 kb a b c z * bR0 J0 kb a b c z) :=
      Filter.eventually_of_mem (hUo.mem_nhds hy) d1
    rw [hev.deriv_eq]
    exact (hasDerivAt_bG1 J0 kb a b c hy).deriv
  have d3 : deriv (deriv (deriv (bF J0 kb a b c))) τ =
      bF J0 kb a b c τ * (bR0 J0 kb a b c τ ^ 3 + 3 * bR0 J0 kb a b c τ * bR1 J0 a b c τ + bR2 J0 a b c τ) := by
    have hev : deriv (deriv (bF J0 kb a b c)) =ᶠ[nhds τ]
        (fun z => bF J0 kb a b c z * (bR0 J0 kb a b c z ^ 2 + bR1 J0 a b c z)) :=
      Filter.eventually_of_mem (hUo.mem_nhds hτU) d2
    rw [hev.deriv_eq]
    exact (hasDerivAt_bG2 J0 kb a b c hτU).deriv
  refine ⟨τ, hτ, ?_⟩
  have i2 : iteratedDeriv 2 (bF J0 kb a b c) 0 = deriv (deriv (bF J0 kb a b c)) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : iteratedDeriv 3 (bF J0 kb a b c) τ = deriv (deriv (deriv (bF J0 kb a b c))) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [e, iteratedDeriv_one, i2, i3, d1 0 h0U, d2 0 h0U, d3]


/-! ### the core's entries -/

/-- kb = kbQ / 2^Q -/
def kbR (iv : IvData) : ℝ := (iv.kbQ : ℝ) / 2 ^ Q

/-- e^{-kb t} ⟨e_s, b(J0 + t)⟩ at the cut state j (0 off the states) -/
def bFn (iv : IvData) (t : ℝ) (j : ℕ) : ℝ :=
  if h : j < nSt iv then Real.exp (-(kbR iv * t)) * ⟪eS 4 (stE iv ⟨j, h⟩), bvec 4 (J0S iv + t)⟫_ℝ else 0

theorem mem_congr {a : SI} {x y : ℝ} (h : a.Mem x) (e : x = y) : a.Mem y := e ▸ h

theorem get4_0 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[0]! = a := rfl
theorem get4_1 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[1]! = b := rfl
theorem get4_2 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[2]! = c := rfl
theorem get4_3 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[3]! = d := rfl

theorem lab_le (iv : IvData) (hC : HypC iv) {j : ℕ} (hj : j < nSt iv) (τ : Fin 3) : (labA iv τ)[j]! ≤ iv.L := by
  rw [labA_get iv hC.1 τ hj]; exact stE_le iv hj τ

/-- F on the interval lies in F(0) e^{±eh}: the core's bIt -/
theorem mem_bIt (iv : IvData) (hC : HypC iv) (a b c : ℕ) (b0 rrI : SI) (hb0 : b0.Mem (bF (J0S iv) (kbR iv) a b c 0))
    (hrr : ∀ y, |y| ≤ G2Num.Link5c.hS iv → rrI.Mem (bR0 (J0S iv) (kbR iv) a b c y)) {τ : ℝ} (hτ : InI iv τ) :
    (⟨(SI.pt b0.lo * expPt (-(cdQ (G2Num.L5S.hQs iv * SI.mag rrI)))).lo,
      (SI.pt b0.hi * expPt (cdQ (G2Num.L5S.hQs iv * SI.mag rrI))).hi⟩ : SI).Mem (bF (J0S iv) (kbR iv) a b c τ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have htF := inI_abs iv hC hτ
  obtain ⟨θ, hθ, eF⟩ := mv_exp (F := bF (J0S iv) (kbR iv) a b c) (ρ := bR0 (J0S iv) (kbR iv) a b c)
    (h := G2Num.Link5c.hS iv) (C := (SI.mag rrI : ℝ) / 2 ^ Q)
    (fun y hy => hasDerivAt_bF _ _ a b c (pos_of_abs iv hC hy))
    (fun y hy => bF_pos _ _ a b c (pos_of_abs iv hC hy))
    (fun y hy => abs_le_mag_div (hrr y hy)) htF
  set eh : ℤ := cdQ (G2Num.L5S.hQs iv * SI.mag rrI) with heh
  have hθe : |θ| ≤ (eh : ℝ) / 2 ^ Q := by
    have hm : (0 : ℝ) ≤ (SI.mag rrI : ℝ) := by unfold SI.mag; positivity
    have hc := le_cdQ (G2Num.L5S.hQs iv * SI.mag rrI)
    push_cast at hc
    have hτq : |τ| ≤ (G2Num.L5S.hQs iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hτ
    calc |θ| ≤ (SI.mag rrI : ℝ) / 2 ^ Q * |τ| := hθ
      _ ≤ (SI.mag rrI : ℝ) / 2 ^ Q * ((G2Num.L5S.hQs iv : ℝ) / 2 ^ Q) := by gcongr
      _ = ((G2Num.L5S.hQs iv : ℝ) * (SI.mag rrI : ℝ) / 2 ^ Q) / 2 ^ Q := by ring
      _ ≤ (eh : ℝ) / 2 ^ Q := by gcongr
  have hF0 : 0 < bF (J0S iv) (kbR iv) a b c 0 :=
    bF_pos _ _ a b c (pos_of_abs iv hC (by rw [abs_zero]; exact le_trans (abs_nonneg τ) htF))
  have hlo := (SI.mem_mul (SI.mem_pt b0.lo) (mem_expPt (-eh))).1
  have hhi := (SI.mem_mul (SI.mem_pt b0.hi) (mem_expPt eh)).2
  push_cast at hlo hhi
  have hb1 := hb0.1
  have hb2 := hb0.2
  have hexp1 : Real.exp (-(eh : ℝ) / 2 ^ Q) ≤ Real.exp θ := by
    apply Real.exp_le_exp.mpr
    have := neg_abs_le θ
    have : -(eh : ℝ) / 2 ^ Q = -((eh : ℝ) / 2 ^ Q) := by ring
    linarith
  have hexp2 : Real.exp θ ≤ Real.exp ((eh : ℝ) / 2 ^ Q) := Real.exp_le_exp.mpr (le_trans (le_abs_self θ) hθe)
  have hepos : 0 < Real.exp θ := Real.exp_pos θ
  refine ⟨?_, ?_⟩
  · show ((SI.pt b0.lo * expPt (-eh)).lo : ℝ) ≤ bF (J0S iv) (kbR iv) a b c τ * 2 ^ Q
    refine le_trans hlo ?_
    rw [eF]
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    rcases le_or_gt (b0.lo : ℝ) 0 with h0 | h0
    · have : (b0.lo : ℝ) / 2 ^ Q * Real.exp (-(eh : ℝ) / 2 ^ Q) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h0 hQ0.le) (Real.exp_pos _).le
      have : 0 < bF (J0S iv) (kbR iv) a b c 0 * Real.exp θ := mul_pos hF0 hepos
      linarith
    · have h1 : (b0.lo : ℝ) / 2 ^ Q ≤ bF (J0S iv) (kbR iv) a b c 0 := by rw [div_le_iff₀ hQ0]; exact hb1
      exact mul_le_mul h1 hexp1 (Real.exp_pos _).le hF0.le
  · show bF (J0S iv) (kbR iv) a b c τ * 2 ^ Q ≤ ((SI.pt b0.hi * expPt eh).hi : ℝ)
    refine le_trans ?_ hhi
    rw [eF]
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    have h1 : bF (J0S iv) (kbR iv) a b c 0 ≤ (b0.hi : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hb2
    exact mul_le_mul h1 hexp2 hepos.le (le_trans hF0.le h1)

theorem swl_mem (iv : IvData) (hC : HypC iv) {l : ℕ} (hl : l ≤ iv.L) :
    ((swlOf iv)[l]!).Mem (Real.sqrt (W4 (J0S iv) l)) := by
  have H4 := hyp4_of_hypC iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [cfOf_m4 iv hC.1]
  unfold swlOf
  rw [get_range_map _ (by unfold Cfg.LL; omega)]
  exact mem_sqrt' (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H4 l (by unfold Cfg.LV; omega)).2.1

/-- rbm of an array holding f at the three labels -/
theorem mem_rbm (iv : IvData) (x : Array SI) (j : ℕ) (f : ℕ → ℝ)
    (hx : ∀ τ : Fin 3, (x[(labA iv τ)[j]!]!).Mem (f (labA iv τ)[j]!)) :
    (rbmOf iv x j).Mem ((3 * f (labA iv 0)[j]! + f (labA iv 1)[j]! + 3 * f (labA iv 2)[j]!) / 2) := by
  have h := SI.mem_divN 2 (by norm_num) (SI.mem_add (SI.mem_add (SI.mem_smulN 3 (hx 0)) (hx 1)) (SI.mem_smulN 3 (hx 2)))
  push_cast at h
  exact h

/-- the four entries of the core's boundary values at the cut state j -/
theorem bvals_mem (iv : IvData) (hC : HypC iv) {j : ℕ} (hj : j < nSt iv) :
    (((bvalsOf iv)[j]!)[0]!).Mem (bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) ∧
    (((bvalsOf iv)[j]!)[1]!).Mem (bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) ∧
    (((bvalsOf iv)[j]!)[2]!).Mem (bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      (bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 ^ 2 +
        bR1 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) / 2) ∧
    ∀ τ, InI iv τ → (((bvalsOf iv)[j]!)[3]!).Mem (bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
      (bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ ^ 3 +
        3 * bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
          bR1 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ +
        bR2 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ) / 6) := by
  have hm := hC.1
  have H4 := hyp4_of_hypC iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [cfOf_m4 iv hm]
  have hnS := G2Num.CertSJ4.S3L.cfOf_nS iv hm
  have hJ0 : 0 < J0S iv := J0F_pos iv hC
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
  have hWa := W4_pos hJ0 a
  have hWb := W4_pos hJ0 b
  have hWc := W4_pos hJ0 c
  -- the entries at J0
  have hgS : gSOf iv a b c = SI.one := by unfold gSOf; simp [hm]
  have mb0 : ((swlOf iv)[a]! * (swlOf iv)[b]! * (swlOf iv)[c]! * (B0Of iv).k[a]! * (B0Of iv).k[c]! *
      gSOf iv a b c).Mem (bF (J0S iv) (kbR iv) a b c 0) := by
    rw [hgS]
    refine mem_congr (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (swl_mem iv hC hla) (swl_mem iv hC hlb))
      (swl_mem iv hC hlc)) (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H4 a (hLV 0)).1)
      (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H4 c (hLV 2)).1) mem_one') ?_
    unfold bF
    rw [add_zero, mul_zero, neg_zero, Real.exp_zero, Real.sqrt_mul (by positivity), Real.sqrt_mul hWa.le]
    ring
  have mr0 : (rbmOf iv (B0Of iv).r j - kbOf iv).Mem (bR0 (J0S iv) (kbR iv) a b c 0) := by
    refine mem_congr (SI.mem_sub (mem_rbm iv (B0Of iv).r j (fun l => rate 4 l (J0S iv))
      (fun τ => (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H4 _ (hLV τ)).2.2.1)) (SI.mem_pt iv.kbQ)) ?_
    unfold bR0 kbR; rw [add_zero]
  have mr1 : (rbmOf iv (B0Of iv).r1 j).Mem (bR1 (J0S iv) a b c 0) := by
    refine mem_congr (mem_rbm iv (B0Of iv).r1 j (fun l => deriv (rate 4 l) (J0S iv))
      (fun τ => (G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H4 _ (hLV τ)).2.2.2.1)) ?_
    unfold bR1; rw [add_zero]
  -- the entries on the interval
  have mrI : ∀ y, |y| ≤ G2Num.Link5c.hS iv → (rbmOf iv (BIOf iv).r j - kbOf iv).Mem (bR0 (J0S iv) (kbR iv) a b c y) :=
    fun y hy => mem_congr (SI.mem_sub (mem_rbm iv (BIOf iv).r j (fun l => rate 4 l (J0S iv + y))
      (fun τ => (G2Num.L5S.bessel_rS_holds iv (cfOf iv) H4 _ (hAE τ) _ (ivl_of_abs iv hy)).1)) (SI.mem_pt iv.kbQ)) (by unfold bR0 kbR; rfl)
  have mr1I : ∀ y, |y| ≤ G2Num.Link5c.hS iv → (rbmOf iv (BIOf iv).r1 j).Mem (bR1 (J0S iv) a b c y) :=
    fun y hy => mem_congr (mem_rbm iv (BIOf iv).r1 j (fun l => deriv (rate 4 l) (J0S iv + y))
      (fun τ => (G2Num.L5S.bessel_rS_holds iv (cfOf iv) H4 _ (hAE τ) _ (ivl_of_abs iv hy)).2.1)) (by unfold bR1; rfl)
  have mr2I : ∀ y, |y| ≤ G2Num.Link5c.hS iv → (rbmOf iv (BIOf iv).r2 j).Mem (bR2 (J0S iv) a b c y) :=
    fun y hy => mem_congr (mem_rbm iv (BIOf iv).r2 j (fun l => deriv (deriv (rate 4 l)) (J0S iv + y))
      (fun τ => (G2Num.L5S.bessel_rS_holds iv (cfOf iv) H4 _ (hAE τ) _ (ivl_of_abs iv hy)).2.2.1)) (by unfold bR2; rfl)
  -- the array of the cut state j
  have hget : (bvalsOf iv)[j]! = (fun s =>
      let st := stOf iv
      let B0 := B0Of iv
      let BI := BIOf iv
      let hq := G2Num.L5S.hQs iv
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
      let bIt : SI := ⟨(SI.pt b0.lo * expPt (-eh)).lo, (SI.pt b0.hi * expPt eh).hi⟩
      let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
      #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6]) j := by
    unfold bvalsOf; exact get_range_map _ (by rw [hnS]; exact hj)
  rw [hget]
  dsimp only
  rw [get4_0, get4_1, get4_2, get4_3]
  refine ⟨mb0, SI.mem_mul mb0 mr0, mem_congr (SI.mem_divN 2 (by norm_num) (SI.mem_mul mb0
    (SI.mem_add (SI.mem_mul mr0 mr0) mr1))) (by push_cast; ring), fun τ hτ => ?_⟩
  have hτF := inI_abs iv hC hτ
  exact mem_congr (SI.mem_divN 6 (by norm_num) (SI.mem_mul (mem_bIt iv hC a b c _ _ mb0 mrI hτ)
    (SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul (mrI τ hτF) (mrI τ hτF)) (mrI τ hτF))
      (SI.mem_smulN 3 (SI.mem_mul (mrI τ hτF) (mr1I τ hτF)))) (mr2I τ hτF)))) (by push_cast; ring)

/-- **the shifted boundary vector**: bvtOf encloses t ↦ e^{-kb t} ⟨e_s, b(J0 + t)⟩ on the cut states -/
theorem bvt_encl (iv : IvData) (hC : HypC iv) : VT.Encl (G2Num.L5S.hQs iv) (bvtOf iv) (nSt iv) (bFn iv) := by
  have hm := hC.1
  have hnS := G2Num.CertSJ4.S3L.cfOf_nS iv hm
  have hsz : (bvalsOf iv).size = nSt iv := by unfold bvalsOf; simp [hnS]
  have mk : ∀ (k : ℕ) (x : ℕ → ℝ), (∀ j < nSt iv, (((bvalsOf iv)[j]!)[k]!).Mem (x j)) →
      (ivecOfSI ((bvalsOf iv).map (·[k]!))).Mem (nSt iv) x := fun k x hx => by
    have := mem_ivecOfSI (xs := (bvalsOf iv).map (·[k]!)) (x := x) (fun j hj => by
      rw [Array.size_map, hsz] at hj
      rw [getElem!_amap _ _ (by rw [hsz]; exact hj)]
      exact hx j hj)
    rwa [Array.size_map, hsz] at this
  refine ⟨fun j => bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0,
    fun j => bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0,
    fun j => bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
      (bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 ^ 2 +
        bR1 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) / 2,
    mk 0 _ (fun j hj => (bvals_mem iv hC hj).1), mk 1 _ (fun j hj => (bvals_mem iv hC hj).2.1),
    mk 2 _ (fun j hj => (bvals_mem iv hC hj).2.2.1), fun t ht => ?_⟩
  have htF := inI_abs iv hC ht
  have hsub : Set.uIcc 0 t ⊆ {y | 0 < J0S iv + y} := fun s hs => pos_of_abs iv hC (le_trans (abs_le_of_uIcc hs) htF)
  have hT : ∀ j : ℕ, ∃ τ ∈ Set.uIcc 0 t, bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! t =
      bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 +
      bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
        bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 * t +
      bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 *
        (bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0 ^ 2 +
          bR1 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! 0) / 2 * t ^ 2 +
      bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
        (bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ ^ 3 +
          3 * bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ *
            bR1 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ +
          bR2 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! τ) / 6 * t ^ 3 :=
    fun j => bF_taylor _ _ _ _ _ hsub
  choose τf hτf hτe using hT
  have hτI : ∀ j, InI iv (τf j) := fun j => by
    unfold InI
    exact le_trans (mul_le_mul_of_nonneg_right (abs_le_of_uIcc (hτf j)) (by positivity)) ht
  refine ⟨fun j => bF (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) *
      (bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) ^ 3 +
        3 * bR0 (J0S iv) (kbR iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) *
          bR1 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j) +
        bR2 (J0S iv) (labA iv 0)[j]! (labA iv 1)[j]! (labA iv 2)[j]! (τf j)) / 6,
    mk 3 _ (fun j hj => (bvals_mem iv hC hj).2.2.2 (τf j) (hτI j)), fun j hj => ?_⟩
  rw [← hτe j]
  have hpos : 0 < J0S iv + t := pos_of_abs iv hC htF
  have hadm : stE iv ⟨j, hj⟩ ∈ admBox iv.L := (G2S4a.L53.stmt_stRep_isEnum_holds iv.L).2 _ |>.mpr ⟨⟨j, hj⟩, rfl⟩
  have ha := (Finset.mem_filter.mp hadm).2
  have e0 := labA_get iv hm 0 hj
  have e1 := labA_get iv hm 1 hj
  have e2 := labA_get iv hm 2 hj
  unfold bFn bF
  rw [dite_eq_left hj, inner_eS_bvec4 hpos _ ha, e0, e1, e2]
  ring

/-! ### the bridge to the staged world of G2SJ.Spec4h -/

/-- bFn over the staged cut states (G2Num.CertSJ4.nSt, stE: the states of buildStructV L L) -/
def bFnS (iv : IvData) (t : ℝ) (j : ℕ) : ℝ :=
  if h : j < G2Num.CertSJ4.nSt iv then
    Real.exp (-(kbR iv * t)) * ⟪eS 4 (G2Num.CertSJ4.stE iv ⟨j, h⟩), bvec 4 (J0S iv + t)⟫_ℝ
  else 0

theorem bFnS_eq (iv : IvData) : bFnS iv = bFn iv := by
  funext t j
  unfold bFnS bFn
  by_cases h : j < G2Num.CertSJ4.nSt iv
  · have h' : j < nSt iv := by rw [← G2Num.CertSJ4.BS0.nSt_eqM]; exact h
    rw [dif_pos h, dif_pos h', G2Num.CertSJ4.S0b.stE_eq iv ⟨j, h⟩]
    rfl
  · have h' : ¬ j < nSt iv := by rw [← G2Num.CertSJ4.BS0.nSt_eqM]; exact h
    rw [dif_neg h, dif_neg h']

/-- **the staged boundary vector**: the stage-7 bvt of the staged record encloses bFnS over the staged cut states (s7Of = boundS
gives mirror bvtOf by rfl; hq = hQs by rfl) -/
theorem bvt_encl_S (iv : IvData) (hH : G2Num.CertSJ4.HypSJ iv) :
    VT.Encl (G2Num.CertSJ4.s0Of iv).hq (G2Num.CertSJ4.s7Of iv).bvt (G2Num.CertSJ4.nSt iv) (bFnS iv) := by
  rw [bFnS_eq, G2Num.CertSJ4.BS0.nSt_eqM]
  exact bvt_encl iv (G2Num.CertSJ4.BS0.hypC_of iv hH)

end G2Num.CertSJ4.M.S10
