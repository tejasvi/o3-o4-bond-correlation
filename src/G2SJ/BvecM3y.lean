/- generated from G2SJ3.BvecM f8cd1161 -/
/- generated (mode M) from S3S7Bvec.lean 7d378820; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S7Bvec (S10 stage S7, part 2; core 5c, model 3): the shifted boundary vector bvtOf encloses
t ↦ e^{-kb t} ⟨e_s, b(J0 + t)⟩ on the cut states (VT.Encl). At N = 3 and s admissible, ⟨e_s, b⟩ = √(W_t W_h W_bb) k_t k_bb
(inner_eS_bvec, Theta4_eq). F = e^{-kb t} √(W_a W_b W_c) k_a k_c (at J0 + t) has F' = F ρ with
ρ = (3 r_a + r_b + 3 r_c)/2 - kb, so F'' = F (ρ² + ρ') and F''' = F (ρ³ + 3 ρ ρ' + ρ''); Taylor of order 2 (L5S0h.taylor3);
F on the interval lies in F(0) e^{±h sup|ρ|} (L5S0c.mv_exp).
-/
import G2Num.CertMirrorS3yb
import G2SJ.S3S1Frame3y
import G2Num.SJ3N.L5S0r3
import G2SJ.BridgeS03y2
import G2S4a.L53a
import G2S4a.L53Va
import G2SJ.S0bA3y2
import G2NumX.S10N3Base

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertS3y
open scoped InnerProductSpace

/-! ### the cut states (my S3S7Rate, its first part, in this world) -/

/-- the N = 3 weight W3 = k (S0b.W3) has W3' = W3 · rate 3 (at N = 4: W4 = (l + 1) k, hasDerivAt_W4) -/
theorem hasDerivAt_W3 (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => G2Num.CertSJ3Y.S0b.W3 (J0 + t) l) (G2Num.CertSJ3Y.S0b.W3 (J0 + y) l * rate 3 l (J0 + y)) y := by
  have h := (hasDerivAt_kConc3 l (J0 + y)).comp y ((hasDerivAt_id y).const_add J0)
  have hk := (G2Kernel.kConc_pos (N := 3) (by norm_num) l hy).ne'
  unfold G2Num.CertSJ3Y.S0b.W3
  refine h.congr_deriv ?_
  show deriv (kConc 3 l) (J0 + y) * 1 = kConc 3 l (J0 + y) * (deriv (kConc 3 l) (J0 + y) / kConc 3 l (J0 + y))
  field_simp

/-- the label array of row τ in the mirror's states -/
def labA (iv : IvData) (τ : Fin 3) : Array ℕ := ![(stOf iv).t, (stOf iv).h, (stOf iv).b] τ

theorem labA_get (iv : IvData) (hm : iv.model = 3) (τ : Fin 3) {j : ℕ} (hj : j < nSt iv) :
    (labA iv τ)[j]! = stE iv ⟨j, hj⟩ τ := by
  fin_cases τ
  · show (stOf iv).t[j]! = _
    rw [show (stOf iv).t = _ from stOf_t3 iv hm G2S4a.L53V.stmt_states3V_eq_holds]; rfl
  · show (stOf iv).h[j]! = _
    rw [show (stOf iv).h = _ from stOf_h3 iv hm G2S4a.L53V.stmt_states3V_eq_holds]; rfl
  · show (stOf iv).b[j]! = _
    rw [show (stOf iv).b = _ from stOf_b3 iv hm G2S4a.L53V.stmt_states3V_eq_holds]; rfl

/-- the labels of the cut states are at most L -/
theorem stE_le (iv : IvData) {j : ℕ} (hj : j < nSt iv) (τ : Fin 3) : stE iv ⟨j, hj⟩ τ ≤ iv.L := by
  have h := labels_of_enum G2S4a.L53.stmt_stRep_isEnum_holds iv.L j hj
  fin_cases τ
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem rate_contDiffOn (l : ℕ) : ContDiffOn ℝ 3 (rate 3 l) (Set.Ioi 0) := by
  have e : rate 3 l = fun J => deriv (kConc 3 l) J / kConc 3 l J := funext fun J => rfl
  rw [e]
  exact (G2Num.CertSJ3Y.S0b.contDiff_dkConc4 l 3).contDiffOn.div (G2Num.CertSJ3Y.S0b.contDiff_kConc4 l 3).contDiffOn
    (fun x hx => (G2Kernel.kConc_pos (by norm_num) l hx).ne')

theorem abs_le_of_uIcc {s t : ℝ} (hs : s ∈ Set.uIcc 0 t) : |s| ≤ |t| := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith

/-! ### the boundary vector at N = 3 -/

/-- N = 3: the boundary vector in the signed basis carries gFac (my S10N3Base.inner_eS3_bvec3; at N = 4 the factor is 1) -/
theorem inner_eS_bvec4 {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) (_ha : adm (s 0) (s 1) (s 2)) :
    ⟪eS3 s, bvec 3 J⟫_ℝ = Real.sqrt (G2Num.CertSJ3Y.S0b.W3 J (s 0) * G2Num.CertSJ3Y.S0b.W3 J (s 1) * G2Num.CertSJ3Y.S0b.W3 J (s 2)) *
      (kConc 3 (s 0) J * kConc 3 (s 2) J) * G2Num.SixJ.gFac (s 0) (s 1) (s 2) :=
  G2Num.L5.inner_eS3_bvec3 hJ s

/-! ### F and ρ of three labels -/

/-- F = e^{-kb t} √(W_a W_b W_c)(J0 + t) k_a k_c (J0 + t) -/
def bF (J0 kb : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(kb * t)) * Real.sqrt (G2Num.CertSJ3Y.S0b.W3 (J0 + t) a * G2Num.CertSJ3Y.S0b.W3 (J0 + t) b * G2Num.CertSJ3Y.S0b.W3 (J0 + t) c) *
    (kConc 3 a (J0 + t) * kConc 3 c (J0 + t))

/-- ρ = (3 r_a + r_b + 3 r_c)/2 - kb at J0 + t -/
def bR0 (J0 kb : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * rate 3 a (J0 + t) + rate 3 b (J0 + t) + 3 * rate 3 c (J0 + t)) / 2 - kb

/-- ρ' -/
def bR1 (J0 : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * deriv (rate 3 a) (J0 + t) + deriv (rate 3 b) (J0 + t) + 3 * deriv (rate 3 c) (J0 + t)) / 2

/-- ρ'' -/
def bR2 (J0 : ℝ) (a b c : ℕ) (t : ℝ) : ℝ :=
  (3 * deriv (deriv (rate 3 a)) (J0 + t) + deriv (deriv (rate 3 b)) (J0 + t) +
    3 * deriv (deriv (rate 3 c)) (J0 + t)) / 2

theorem hasDerivAt_kshift (l : ℕ) {J0 y : ℝ} (hy : 0 < J0 + y) :
    HasDerivAt (fun t => kConc 3 l (J0 + t)) (kConc 3 l (J0 + y) * rate 3 l (J0 + y)) y := by
  have h := hasDerivAt_shift (hasDerivAt_kConc3 l (J0 + y))
  have hk := (G2Kernel.kConc_pos (N := 3) (by norm_num) l hy).ne'
  have e : deriv (kConc 3 l) (J0 + y) = kConc 3 l (J0 + y) * rate 3 l (J0 + y) := by
    unfold rate; field_simp
  rwa [e] at h

theorem rate_hasDerivAt (l : ℕ) {J : ℝ} (hJ : 0 < J) : HasDerivAt (rate 3 l) (deriv (rate 3 l) J) J :=
  (((rate_contDiffOn l).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hJ)).hasDerivAt

theorem drate_contDiffOn (l : ℕ) : ContDiffOn ℝ 2 (deriv (rate 3 l)) (Set.Ioi 0) :=
  (rate_contDiffOn l).deriv_of_isOpen isOpen_Ioi (by norm_num)

theorem drate_hasDerivAt (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (deriv (rate 3 l)) (deriv (deriv (rate 3 l)) J) J :=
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
  have hPa := G2Num.CertSJ3Y.S0b.W4_pos hy a
  have hPb := G2Num.CertSJ3Y.S0b.W4_pos hy b
  have hPc := G2Num.CertSJ3Y.S0b.W4_pos hy c
  have hP : HasDerivAt (fun t => G2Num.CertSJ3Y.S0b.W3 (J0 + t) a * G2Num.CertSJ3Y.S0b.W3 (J0 + t) b * G2Num.CertSJ3Y.S0b.W3 (J0 + t) c)
      (G2Num.CertSJ3Y.S0b.W3 (J0 + y) a * G2Num.CertSJ3Y.S0b.W3 (J0 + y) b * G2Num.CertSJ3Y.S0b.W3 (J0 + y) c * (rate 3 a (J0 + y) + rate 3 b (J0 + y) + rate 3 c (J0 + y))) y := by
    have h := ((hasDerivAt_W3 a hy).mul (hasDerivAt_W3 b hy)).mul (hasDerivAt_W3 c hy)
    convert h using 1; simp only [Pi.mul_apply]; ring
  have hPpos : 0 < G2Num.CertSJ3Y.S0b.W3 (J0 + y) a * G2Num.CertSJ3Y.S0b.W3 (J0 + y) b * G2Num.CertSJ3Y.S0b.W3 (J0 + y) c := by positivity
  have hS := hP.sqrt hPpos.ne'
  have hE : HasDerivAt (fun t => Real.exp (-(kb * t))) (Real.exp (-(kb * y)) * -kb) y := by
    have h := ((hasDerivAt_id y).const_mul kb).neg.exp
    simpa using h
  have hF := (hE.mul hS).mul ((hasDerivAt_kshift a hy).mul (hasDerivAt_kshift c hy))
  have hs0 : Real.sqrt (G2Num.CertSJ3Y.S0b.W3 (J0 + y) a * G2Num.CertSJ3Y.S0b.W3 (J0 + y) b * G2Num.CertSJ3Y.S0b.W3 (J0 + y) c) ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
  have e : bF J0 kb a b c = fun t => Real.exp (-(kb * t)) * Real.sqrt (G2Num.CertSJ3Y.S0b.W3 (J0 + t) a * G2Num.CertSJ3Y.S0b.W3 (J0 + t) b * G2Num.CertSJ3Y.S0b.W3 (J0 + t) c) *
      (kConc 3 a (J0 + t) * kConc 3 c (J0 + t)) := rfl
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
  have hW : ∀ l, ContDiff ℝ 3 (fun t => G2Num.CertSJ3Y.S0b.W3 (J0 + t) l) := fun l => by
    unfold G2Num.CertSJ3Y.S0b.W3; exact contDiff_shift (G2Num.CertSJ3Y.S0b.contDiff_kConc4 l 3) J0
  have hP : ContDiffOn ℝ 3 (fun t => Real.sqrt (G2Num.CertSJ3Y.S0b.W3 (J0 + t) a * G2Num.CertSJ3Y.S0b.W3 (J0 + t) b * G2Num.CertSJ3Y.S0b.W3 (J0 + t) c)) {y | 0 < J0 + y} :=
    (((hW a).mul (hW b)).mul (hW c)).contDiffOn.sqrt (fun y hy => by
      have := G2Num.CertSJ3Y.S0b.W4_pos hy a; have := G2Num.CertSJ3Y.S0b.W4_pos hy b; have := G2Num.CertSJ3Y.S0b.W4_pos hy c; positivity)
  have hE : ContDiff ℝ 3 (fun t => Real.exp (-(kb * t))) := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  exact (hE.contDiffOn.mul hP).mul ((contDiff_shift (G2Num.CertSJ3Y.S0b.contDiff_kConc4 a 3) J0).contDiffOn.mul
    (contDiff_shift (G2Num.CertSJ3Y.S0b.contDiff_kConc4 c 3) J0).contDiffOn)

theorem bF_pos (J0 kb : ℝ) (a b c : ℕ) {y : ℝ} (hy : 0 < J0 + y) : 0 < bF J0 kb a b c y := by
  have := G2Num.CertSJ3Y.S0b.W4_pos hy a; have := G2Num.CertSJ3Y.S0b.W4_pos hy b; have := G2Num.CertSJ3Y.S0b.W4_pos hy c
  have := G2Kernel.kConc_pos (N := 3) (by norm_num) a hy
  have := G2Kernel.kConc_pos (N := 3) (by norm_num) c hy
  have hs : 0 < Real.sqrt (G2Num.CertSJ3Y.S0b.W3 (J0 + y) a * G2Num.CertSJ3Y.S0b.W3 (J0 + y) b * G2Num.CertSJ3Y.S0b.W3 (J0 + y) c) := Real.sqrt_pos.mpr (by positivity)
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
  if h : j < nSt iv then Real.exp (-(kbR iv * t)) * ⟪eS3 (stE iv ⟨j, h⟩), bvec 3 (J0S3 iv + t)⟫_ℝ else 0

theorem mem_congr {a : SI} {x y : ℝ} (h : a.Mem x) (e : x = y) : a.Mem y := e ▸ h

theorem get4_0 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[0]! = a := rfl
theorem get4_1 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[1]! = b := rfl
theorem get4_2 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[2]! = c := rfl
theorem get4_3 {α : Type} [Inhabited α] (a b c d : α) : (#[a, b, c, d] : Array α)[3]! = d := rfl

theorem lab_le (iv : IvData) (hC : HypC3 iv) {j : ℕ} (hj : j < nSt iv) (τ : Fin 3) : (labA iv τ)[j]! ≤ iv.L := by
  rw [labA_get iv hC.1 τ hj]; exact stE_le iv hj τ


theorem swl_mem (iv : IvData) (hC : HypC3 iv) {l : ℕ} (hl : l ≤ iv.L) :
    ((swlOf iv)[l]!).Mem (Real.sqrt (G2Num.CertSJ3Y.S0b.W3 (J0S3 iv) l)) := by
  have H4 := Hyp3_of_hypC3 iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [show cfOf iv = _ from cfOf_m3 iv hC.1]
  unfold swlOf
  rw [get_range_map _ (by unfold Cfg.LL; omega)]
  exact mem_sqrt' (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 l (by unfold Cfg.LV; omega)).2.1

/-- rbm of an array holding f at the three labels -/
theorem mem_rbm (iv : IvData) (x : Array SI) (j : ℕ) (f : ℕ → ℝ)
    (hx : ∀ τ : Fin 3, (x[(labA iv τ)[j]!]!).Mem (f (labA iv τ)[j]!)) :
    (rbmOf iv x j).Mem ((3 * f (labA iv 0)[j]! + f (labA iv 1)[j]! + 3 * f (labA iv 2)[j]!) / 2) := by
  have h := SI.mem_divN 2 (by norm_num) (SI.mem_add (SI.mem_add (SI.mem_smulN 3 (hx 0)) (hx 1)) (SI.mem_smulN 3 (hx 2)))
  push_cast at h
  exact h



/-! ### the bridge to the staged world of G2SJ.Spec4h -/

/-- bFn over the staged cut states (G2Num.CertSJ3Y.nSt, stE: the states of buildStruct3V L L) -/
def bFnS (iv : IvData) (t : ℝ) (j : ℕ) : ℝ :=
  if h : j < G2Num.CertSJ3Y.nSt iv then
    Real.exp (-(kbR iv * t)) * ⟪eS3 (G2Num.CertSJ3Y.stE iv ⟨j, h⟩), bvec 3 (J0S3 iv + t)⟫_ℝ
  else 0

theorem bFnS_eq (iv : IvData) : bFnS iv = bFn iv := by
  funext t j
  unfold bFnS bFn
  by_cases h : j < G2Num.CertSJ3Y.nSt iv
  · have h' : j < nSt iv := by rw [← G2Num.CertSJ3Y.BS0.nSt_eqM]; exact h
    rw [dif_pos h, dif_pos h', G2Num.CertSJ3Y.S0b.stE_eq iv ⟨j, h⟩]
    rfl
  · have h' : ¬ j < nSt iv := by rw [← G2Num.CertSJ3Y.BS0.nSt_eqM]; exact h
    rw [dif_neg h, dif_neg h']


end G2Num.CertSJ3N.M.S10
