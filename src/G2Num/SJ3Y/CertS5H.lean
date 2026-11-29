/- patched from CertS5H.lean 324ed0c3 with (1 replacements) -/
/- generated from G2Num.SJ4.CertS5H 52173c9a (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS5H (S5 of the small-J cert chain, N = 4, over G2SJ.Spec4h): the Schur transfer in op mode.
Port of G2S4a.CertS5a/CertS5b (core 5c, pins 2ab6ebe2, 5094eb2b) to the staged small-J core, with one new step.
In op mode the family is X~ = s MOp4 with the vertical labels cut at L (s = c₊⁵ e^{-κ t}), so its eigenvalues are not those of
P_L S0 P_L; the Weyl step (Link4 abs_quad_M4v_sub_le with GenLA1 abs_eigenvalues_sub_le, Link4 dLam_PL_S0_eq_M4) puts them
within s ε_v of s μ_k, μ_k = λ_k(P_L S0 P_L), and s ε_v ≤ epsVs (the S4 row epsV through P14.tail_vtl). The stage-5 record of
the small-J core carries epsVs in exactly these places: the radius of lamT (kt + (epsVs + cQ2/(rlo - τ))), lam5full
(lam5 + epsVs + cQ2/(lam5 - τ)) and the square-root branch of cQs ((lam1Sup + epsVs) τ).
- record equations at symbolic arguments (taus, cQs, lam5full), lifted to an interval by instantiation;
- generic interval bounds (the radius and lam5full with the epsVs term, lam1Sup, the square-root branch, umul);
- the truncation norms ‖Q_L S0 Q_L‖ ≤ τ∞, ‖Q_L S0 P_L‖ ≤ c (TriMode, κ^Δ ≤ κ^op, the S4 rows tauInf and cQ);
- eig_weyl: |eig_k(X~) - s μ_k| ≤ s ε_v for every k (both sides 0 beyond nSt);
- S5_pt / S5_main: lamT_k holds s λ_{k+1}, s λ_5 ≤ lam5full, s‖Q S P‖ ≤ cQs, s‖Q S Q‖ ≤ τ_s, and llo_k ≤ eig_k(X~);
- S5_of_link: stmt_S5_schur4 from S5_main and the link of eig_k(X~) to the deflation eigenvalue of P_L S0v P_L (the open
  point of the op-mode compression: GoodOp of P_L S0v P_L needs the truncated vertical weight to be ≥ 0, which the core does
  not check; main decides the route).
Record facts enter only through lemmas at symbolic arguments or through the IR/P3/P14 lemmas; no kernel check compares a
stage projection with an evaluated form.
-/
import G2Num.SJ3Y.CertS3aH
import G2S4a.GenLA4
import G2S4a.TriN3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P5

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### record equations of stage 5 (symbolic arguments) -/

theorem taus_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).taus = umul tc.tauInf (schurS r f lam5 g tc).sc := by
  unfold schurS
  rfl

theorem cQs_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).cQs = min (umul tc.cQ (schurS r f lam5 g tc).sc)
      (SI.sqrt (SI.pt ((SI.pt (TM.upper r.c f.rhos[0]!) + SI.pt f.rkh[0]! * SI.pt f.rkh[0]! / SI.pt g.gaps[0]! /
        SI.pt g.denlo[0]!).hi + (schurS r f lam5 g tc).epsVs) * SI.pt (schurS r f lam5 g tc).taus)).hi := by
  unfold schurS
  rfl

theorem lam5full_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).lam5full = max (SI.pt lam5 + SI.pt (schurS r f lam5 g tc).epsVs +
      (schurS r f lam5 g tc).cQ2 / (SI.pt lam5 - SI.pt (schurS r f lam5 g tc).taus)).hi (schurS r f lam5 g tc).taus := by
  unfold schurS
  rfl

/-- the upper end of λ1 of the truncated family (the let lam1Sup of schurS, at the interval) -/
def lam1R (iv : IvData) : ℤ :=
  (SI.pt (TM.upper (s0Of iv).c (s1Of iv).rhos[0]!) + SI.pt (s1Of iv).rkh[0]! * SI.pt (s1Of iv).rkh[0]! /
    SI.pt (s3Of iv).gaps[0]! / SI.pt (s3Of iv).denlo[0]!).hi

/-- the lamT radius of frame k (the record form of IR.s3_lamT_get) -/
def radT (iv : IvData) (k : ℕ) : ℤ :=
  (SI.pt (s1Of iv).rkh[k]! * SI.pt (s1Of iv).rkh[k]! / SI.pt (s3Of iv).gaps[k]! / SI.pt (s3Of iv).denlo[k]! +
    (SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 / (SI.pt (s5Of iv).rlo[k]! - SI.pt (s5Of iv).taus))).hi

theorem taus_eq (iv : IvData) : tausOf iv = umul (tcOf iv).tauInf (s5Of iv).sc :=
  taus_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)

theorem cQs_eq (iv : IvData) : cQsOf iv = min (umul (tcOf iv).cQ (s5Of iv).sc)
    (SI.sqrt (SI.pt (lam1R iv + (s5Of iv).epsVs) * SI.pt (s5Of iv).taus)).hi :=
  cQs_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)

theorem lam5full_eq (iv : IvData) : lam5fullOf iv = max (SI.pt (lam5Of iv) + SI.pt (s5Of iv).epsVs +
    (s5Of iv).cQ2 / (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi (s5Of iv).taus :=
  lam5full_rec (s0Of iv) (s1Of iv) (lam5Of iv) (s3Of iv) (tcOf iv)

theorem lamT_eq (iv : IvData) {k : ℕ} (hk : k < 4) : lamTOf iv k = TM.addball (frRho iv k) (radT iv k) :=
  IR.s3_lamT_get iv hk

theorem llo_get (iv : IvData) {k : ℕ} (hk : k < 4) : lloOf iv k = TM.lower (ctxOf iv) (lamTOf iv k) :=
  (P14.llo_eq iv hk).1

theorem schur1_lam5 {iv : IvData} (h : schurOk1 iv = true) : tausOf iv < lam5Of iv := by
  unfold schurOk1 schurOk1R at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem cQ2_mem (iv : IvData) : (s5Of iv).cQ2.Mem ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) := by
  rw [IR.s3_cQ2 iv]
  exact SI.mem_mul (SI.mem_pt _) (SI.mem_pt _)

/-! ### generic interval bounds -/

theorem divQ_le_of_mem {a : SI} {x : ℝ} (ha : a.Mem x) : x ≤ (a.hi : ℝ) / 2 ^ Q := by
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) Q)]
  exact ha.2

/-- the op-mode lamT radius: Temple radius plus (vertical constant + Schur shift), held by the interval sum -/
theorem rad_op (fr g d rl ta e : ℤ) (c2 : SI) (y : ℝ) (hc2 : c2.Mem y) (hg : 0 < g) (hd : 0 < d) (hrt : ta < rl) :
    ((fr : ℝ) / 2 ^ Q) ^ 2 / (((g : ℝ) / 2 ^ Q) * ((d : ℝ) / 2 ^ Q)) + ((e : ℝ) / 2 ^ Q + y / (((rl : ℝ) - ta) / 2 ^ Q)) ≤
      ((SI.pt fr * SI.pt fr / SI.pt g / SI.pt d + (SI.pt e + c2 / (SI.pt rl - SI.pt ta))).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_mul (SI.mem_pt fr) (SI.mem_pt fr)
  have h2 := SI.mem_div h1 (SI.mem_pt g) (Or.inl (show (0 : ℤ) < (SI.pt g).lo from hg))
  have h3 := SI.mem_div h2 (SI.mem_pt d) (Or.inl (show (0 : ℤ) < (SI.pt d).lo from hd))
  have h4 := SI.mem_sub (SI.mem_pt rl) (SI.mem_pt ta)
  have h5 := SI.mem_div hc2 h4 (Or.inl (show (0 : ℤ) < (SI.pt rl - SI.pt ta).lo by show (0 : ℤ) < rl - ta; omega))
  have h6 := divQ_le_of_mem (SI.mem_add h3 (SI.mem_add (SI.mem_pt e) h5))
  rw [div_div, ← sub_div] at h6
  rw [sq]
  exact h6

/-- lam5 plus the vertical constant plus the Schur shift -/
theorem l5_op (l e ta : ℤ) (c2 : SI) (y : ℝ) (hc2 : c2.Mem y) (hlt : ta < l) :
    (l : ℝ) / 2 ^ Q + (e : ℝ) / 2 ^ Q + y / (((l : ℝ) - ta) / 2 ^ Q) ≤
      ((SI.pt l + SI.pt e + c2 / (SI.pt l - SI.pt ta)).hi : ℝ) / 2 ^ Q := by
  have h4 := SI.mem_sub (SI.mem_pt l) (SI.mem_pt ta)
  have h5 := SI.mem_div hc2 h4 (Or.inl (show (0 : ℤ) < (SI.pt l - SI.pt ta).lo by show (0 : ℤ) < l - ta; omega))
  have h6 := divQ_le_of_mem (SI.mem_add (SI.mem_add (SI.mem_pt l) (SI.mem_pt e)) h5)
  rw [← sub_div] at h6
  exact h6

/-- the upper end of λ1 of the truncated family -/
theorem l1_gen (u fr g d : ℤ) (hg : 0 < g) (hd : 0 < d) :
    (u : ℝ) / 2 ^ Q + ((fr : ℝ) / 2 ^ Q) ^ 2 / (((g : ℝ) / 2 ^ Q) * ((d : ℝ) / 2 ^ Q)) ≤
      ((SI.pt u + SI.pt fr * SI.pt fr / SI.pt g / SI.pt d).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_mul (SI.mem_pt fr) (SI.mem_pt fr)
  have h2 := SI.mem_div h1 (SI.mem_pt g) (Or.inl (show (0 : ℤ) < (SI.pt g).lo from hg))
  have h3 := SI.mem_div h2 (SI.mem_pt d) (Or.inl (show (0 : ℤ) < (SI.pt d).lo from hd))
  have h6 := divQ_le_of_mem (SI.mem_add (SI.mem_pt u) h3)
  rw [div_div] at h6
  rw [sq]
  exact h6

/-- the square-root branch of cQs -/
theorem sq_gen (a b : ℤ) (x y : ℝ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (a : ℝ) / 2 ^ Q) (hy : y ≤ (b : ℝ) / 2 ^ Q) :
    Real.sqrt (x * y) ≤ ((SI.sqrt (SI.pt a * SI.pt b)).hi : ℝ) / 2 ^ Q := by
  have ha0 : 0 ≤ (a : ℝ) / 2 ^ Q := le_trans hx0 hx
  have hb0 : 0 ≤ (b : ℝ) / 2 ^ Q := le_trans hy0 hy
  have h1 := SI.mem_mul (SI.mem_pt a) (SI.mem_pt b)
  have h2 := SI.mem_sqrt h1 (mul_nonneg ha0 hb0)
  have h3 := divQ_le_of_mem h2
  exact le_trans (Real.sqrt_le_sqrt (mul_le_mul hx hy hy0 ha0)) h3

/-- the rounded-up product umul at scale 2^Q -/
theorem umul_scale (A B : ℤ) (s x : ℝ) (hs0 : 0 ≤ s) (hsB : s ≤ (B : ℝ) / 2 ^ Q) (hx0 : 0 ≤ x)
    (hxA : x ≤ (A : ℝ) / 2 ^ Q) : s * x ≤ (umul A B : ℝ) / 2 ^ Q :=
  calc s * x ≤ ((B : ℝ) / 2 ^ Q) * ((A : ℝ) / 2 ^ Q) := mul_le_mul hsB hxA hx0 (le_trans hs0 hsB)
    _ = ((A : ℝ) / 2 ^ Q) * ((B : ℝ) / 2 ^ Q) := mul_comm _ _
    _ ≤ (umul A B : ℝ) / 2 ^ Q := P14.umul_ge A B

/-- the Schur bound scaled by s -/
theorem schur_scale (s M C T : ℝ) (hs : 0 < s) (hMT : T < M) :
    s * (M / s + (C / s) ^ 2 / (M / s - T / s)) = M + C ^ 2 / (M - T) := by
  have h1 : M / s - T / s = (M - T) / s := by ring
  have hne : M - T ≠ 0 := (sub_pos.mpr hMT).ne'
  rw [h1]
  field_simp

/-- a Taylor model widened by r holds at t every value within r/2^Q of an enclosed function -/
theorem memAt_ball {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) {r : ℤ}
    {x : ℝ} (hx : |x - φ t| * 2 ^ Q ≤ (r : ℝ)) : TMMemAt (TM.addball f r) t x := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, hφ⟩ := hr t ht
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hn : -(|x - φ t| * 2 ^ Q) ≤ (x - φ t) * 2 ^ Q := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le (x - φ t)) hQp.le
    linarith
  have hp : (x - φ t) * 2 ^ Q ≤ |x - φ t| * 2 ^ Q := mul_le_mul_of_nonneg_right (le_abs_self _) hQp.le
  refine ⟨α0 + (x - φ t), α1, α2, ρ, ?_, h1, h2, hρ, ?_⟩
  · obtain ⟨hl, hh⟩ := h0
    constructor
    · show (((f.a0.lo - r : ℤ)) : ℝ) ≤ (α0 + (x - φ t)) * 2 ^ Q
      rw [Int.cast_sub, add_mul]
      linarith
    · show (α0 + (x - φ t)) * 2 ^ Q ≤ (((f.a0.hi + r : ℤ)) : ℝ)
      rw [Int.cast_add, add_mul]
      linarith
  · rw [hφ]
    ring

/-! ### the scale, the interval of the S4 rows, the truncation norms -/

/-- the scale c₊⁵ e^{-κ t} -/
def sF (iv : IvData) (t : ℝ) : ℝ := cP iv ^ 5 * Real.exp (-(kapR iv * t))

theorem sF_pos {iv : IvData} (hcR : 0 < cR iv) (t : ℝ) : 0 < sF iv t := by
  have hcP : 0 < cP iv := lt_of_lt_of_le hcR (le_max_left _ _)
  exact mul_pos (pow_pos hcP 5) (Real.exp_pos _)

theorem ivl_of {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hI : InI iv t) : J0S3 iv + t ∈ G2Num.L5S3.IvlS3 iv := by
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hE : iv.hExp ≤ Q := (S0b.setup_facts iv hH.2.2.1).2.1
  have h1 : |t| * 2 ^ Q ≤ G2Num.LinkS3c.hS3 iv * 2 ^ Q := by rw [← P14.hQ_castS8 iv hE]; exact hI
  have h2 : |t| ≤ G2Num.LinkS3c.hS3 iv := le_of_mul_le_mul_right h1 hQp
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  exact ⟨by linarith, by linarith⟩

theorem hypS_of {iv : IvData} (hH : HypSJ iv) : G2Num.L5S3.HypS3 iv (s0Of iv).cf :=
  M.hyp4_of_hypC iv (BS0.hypC_of iv hH)

theorem tc_ok {iv : IvData} (htr : truncOk iv = true) : (G2Num.L5S3.tcOfS3 iv (s0Of iv).cf).ok = true := by
  rw [← P14.tcOf_eq]
  exact htr

/-- τ∞: ‖Q_L S0 Q_L‖ ≤ tauInf/2^Q (TriMode, κ^Δ ≤ κ^op, the S4 row tauInf) -/
theorem norm_QQ_le (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) {t : ℝ}
    (hI : InI iv t) : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ ((tcOf iv).tauInf : ℝ) / 2 ^ Q := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH hI
  have hA := hAdmVanish_of_hRecoupling3 sixjR three0R hH.2.1
  have hk := kapQtri_le_kapQ (N := 3) (by norm_num) hJ iv.L
  have hrow := h4.2.2.2.2.2.2.2.1 iv _ (hypS_of hH) (tc_ok htr) _ (ivl_of hH hI)
  rw [← P14.tcOf_eq] at hrow
  calc ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ Real.exp (2 * (J0S3 iv + t)) * kapQtri 3 (J0S3 iv + t) iv.L :=
        norm_QL_S0_QL_le_tri (by norm_num) hJ hA iv.L
    _ ≤ Real.exp (2 * (J0S3 iv + t)) * (kConc 3 (iv.L + 1) (J0S3 iv + t) * kConc 3 0 (J0S3 iv + t) ^ 2) :=
        mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
    _ ≤ ((tcOf iv).tauInf : ℝ) / 2 ^ Q := hrow

/-- c: ‖Q_L S0 P_L‖ ≤ cQ/2^Q (TriMode, κ^Δ ≤ κ^op, the S4 row cQ) -/
theorem norm_QP_le (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) {t : ℝ}
    (hI : InI iv t) : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ ((tcOf iv).cQ : ℝ) / 2 ^ Q := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH hI
  have hA := hAdmVanish_of_hRecoupling3 sixjR three0R hH.2.1
  have hk := kapQtri_le_kapQ (N := 3) (by norm_num) hJ iv.L
  have hk0 : 0 ≤ kConc 3 0 (J0S3 iv + t) ^ 3 := pow_nonneg (kConc_nonneg' (N := 3) (by norm_num) 0 hJ.le) 3
  have hrow := h4.2.2.2.2.2.2.2.2.1 iv _ (hypS_of hH) (tc_ok htr) _ (ivl_of hH hI)
  rw [← P14.tcOf_eq] at hrow
  calc ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤
        Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 * kapQtri 3 (J0S3 iv + t) iv.L) :=
        norm_QL_S0_PL_le_tri (by norm_num) hJ hA iv.L
    _ ≤ Real.exp (2 * (J0S3 iv + t)) * Real.sqrt (kConc 3 0 (J0S3 iv + t) ^ 3 *
          (kConc 3 (iv.L + 1) (J0S3 iv + t) * kConc 3 0 (J0S3 iv + t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hk0)) (Real.exp_pos _).le
    _ ≤ ((tcOf iv).cQ : ℝ) / 2 ^ Q := hrow

/-- the vertical tail of kind S, scaled: s ε_v ≤ epsVs/2^Q (P14.tail_vtl, k = 0) -/
theorem tail_le_epsVs (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htr : truncOk iv = true) (hcR : 0 < cR iv)
    {t : ℝ} (hI : InI iv t) : sF iv t * P14.tailK .S (J0S3 iv + t) iv.L ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q :=
  P14.tail_vtl h4 hH htr hcR hI (k := 0) (by norm_num)

/-! ### the op-mode eigenvalue link (Weyl) -/

theorem eig_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) {T₁ T₂ : E →ₗ[ℝ] E} (e : T₁ = T₂) (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric)
    (i : Fin n) : h₁.eigenvalues hn i = h₂.eigenvalues hn i := by
  subst e
  rfl

/-- beyond the number of cut states, the deflation eigenvalues of P_L S0 P_L vanish -/
theorem dLam_PSP_zero {iv : IvData} (hH : HypSJ iv) {J : ℝ} (hJ : 0 < J) (k : ℕ) (hk : nSt iv ≤ k) :
    dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) k = 0 := by
  have hR := hH.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hG := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 J) (S0op_good (by norm_num) hJ)
  refine le_antisymm ?_ (dLam_nonneg _ hG k)
  refine dLam_le_of_orth _ hG k (fun i => if h : (i : ℕ) < nSt iv then eS3 (stE iv ⟨i, h⟩) else 0) 0 le_rfl
    fun x hx => ?_
  have hx' : ∀ j : Fin (nSt iv), ⟪eS3 (stE iv j), x⟫_ℝ = 0 := by
    intro j
    have h := hx ⟨j, lt_of_lt_of_le j.isLt hk⟩
    simpa using h
  rw [PL_S0_PL_apply3 sixjR three0R hR hJ hst x]
  simp [hx']

/-- ★ the op-mode Weyl link: the eigenvalues of X~ = s MOp4 (Lv = L) are within s ε_v of s μ_k, μ_k the deflation
eigenvalues of P_L S0 P_L (every index; both sides 0 beyond nSt) -/
theorem eig_weyl (h0b : stmt_S0_applyK) {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hI : InI iv t) (hs : 0 < sF iv t)
    (k : ℕ) :
    |eigR (Xtil iv .S t) k - sF iv t * dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) k| ≤
      sF iv t * P14.tailK .S (J0S3 iv + t) iv.L := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH hI
  have he0 : 0 ≤ P14.tailK .S (J0S3 iv + t) iv.L := (norm_nonneg _).trans (P14.norm_kOp_sub_le hJ iv.L .S)
  by_cases hk : k < nSt iv
  · have hR := hH.2.1 iv.L
    have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
    obtain ⟨A, hA⟩ : ∃ A, A = MOp3 sixjR three0R (J0S3 iv + t) iv.L iv.L (fun a => kConc 3 a (J0S3 iv + t))
        (fun a => kConc 3 a (J0S3 iv + t)) (stE iv) := ⟨_, rfl⟩
    have hXA : Xtil iv .S t = sF iv t • A := by
      rw [hA]
      rfl
    have hsymA : ∀ i j, A i j = A j i := fun i j => by
      have h := (h0b iv hH).1 t i j
      rw [hXA] at h
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hs.ne' h
    have hHA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
      rw [star_trivial]
      exact hsymA j i
    have hTA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHA
    have hM := M3_isSymmetric sixjR three0R hR hJ hst
    have hq : ∀ y : EuclideanSpace ℝ (Fin (nSt iv)),
        |⟪y, Matrix.toEuclideanLin A y⟫_ℝ - ⟪y, Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y⟫_ℝ| ≤
          P14.tailK .S (J0S3 iv + t) iv.L * ‖y‖ ^ 2 := by
      intro y
      rw [real_inner_comm (Matrix.toEuclideanLin A y) y,
        real_inner_comm (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) y) y, hA]
      exact abs_quad_M3v_sub_le sixjR three0R hR hJ (stE iv) hst iv.L y
    have hW := abs_eigenvalues_sub_le hn hTA hM _ hq ⟨k, hk⟩
    have hsT : (sF iv t • Matrix.toEuclideanLin A).IsSymmetric := by
      intro x y
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hTA x y]
    have he : Matrix.toEuclideanLin (Xtil iv .S t) = sF iv t • Matrix.toEuclideanLin A := by
      rw [hXA, map_smul]
    have hT : (Matrix.toEuclideanLin (Xtil iv .S t)).IsSymmetric := by
      rw [he]
      exact hsT
    have h1 : eigR (Xtil iv .S t) k = hT.eigenvalues hn ⟨k, hk⟩ := by
      unfold eigR
      rw [dif_pos ⟨hT, hk⟩]
    have h2 : eigR (Xtil iv .S t) k = sF iv t * hTA.eigenvalues hn ⟨k, hk⟩ := by
      rw [h1, eig_congr hn he hT hsT, eigenvalues_smul hn hTA hs hsT]
    have h3 := dLam_PL_S0_eq_M3 sixjR three0R hR hJ (stE iv) hst hM k hk
    rw [h2, h3, ← mul_sub, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hW hs.le
  · have h1 : eigR (Xtil iv .S t) k = 0 := by
      unfold eigR
      rw [dif_neg (fun h => hk h.2)]
    rw [h1, dLam_PSP_zero hH hJ k (not_lt.mp hk), mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hs.le he0

/-! ### the radii -/

/-- the real Temple radius frRk²/(gap·denlo) of frame k -/
def ktR (iv : IvData) (k : ℕ) : ℝ :=
  ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q))

/-- the real Schur shift cQs²/(rlo_k - τ_s) of frame k -/
def trR (iv : IvData) (k : ℕ) : ℝ :=
  ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((((s5Of iv).rlo[k]! : ℤ) : ℝ) - tausOf iv) / 2 ^ Q)

theorem ktR_nonneg {iv : IvData} {k : ℕ} (hg : 0 < gapOf iv k) (hd : 0 < denloOf iv k) : 0 ≤ ktR iv k := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  unfold ktR
  exact div_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (by exact_mod_cast hg.le) hQp.le)
    (div_nonneg (by exact_mod_cast hd.le) hQp.le))

theorem trR_nonneg {iv : IvData} {k : ℕ} (hr : tausOf iv < (s5Of iv).rlo[k]!) : 0 ≤ trR iv k := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h : (0 : ℝ) ≤ (((s5Of iv).rlo[k]! : ℤ) : ℝ) - tausOf iv := by
    have : ((tausOf iv : ℤ) : ℝ) < (((s5Of iv).rlo[k]! : ℤ) : ℝ) := by exact_mod_cast hr
    linarith
  unfold trR
  exact div_nonneg (mul_self_nonneg _) (div_nonneg h hQp.le)

/-- the radius of lamT_k bounds the Temple radius, the vertical constant and the Schur shift -/
theorem radT_bound (iv : IvData) {k : ℕ} (hg : (0 : ℤ) < (s3Of iv).gaps[k]!) (hd : (0 : ℤ) < (s3Of iv).denlo[k]!)
    (hr : tausOf iv < (s5Of iv).rlo[k]!) :
    ktR iv k + (((s5Of iv).epsVs : ℝ) / 2 ^ Q + trR iv k) ≤ (radT iv k : ℝ) / 2 ^ Q :=
  rad_op ((s1Of iv).rkh[k]!) ((s3Of iv).gaps[k]!) ((s3Of iv).denlo[k]!) ((s5Of iv).rlo[k]!) ((s5Of iv).taus)
    ((s5Of iv).epsVs) ((s5Of iv).cQ2) _ (cQ2_mem iv) hg hd hr

/-! ### S5 at one t -/

/-- ★ S5 at one t of a certified interval (op mode): with s = c₊⁵ e^{-κ t}, lamT_k holds s λ_k (k < 4), s λ_5 ≤ lam5full,
s‖Q_L S0 P_L‖ ≤ cQs, s‖Q_L S0 Q_L‖ ≤ τ_s, and llo_k ≤ eig_k(X~) (k < 4) -/
theorem S5_pt (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    {t : ℝ} (ht : InI iv t) :
    (∀ k < 4, TMMemAt (lamTOf iv k) t (sF iv t * dLam (S0op 3 (J0S3 iv + t)) k)) ∧
    sF iv t * dLam (S0op 3 (J0S3 iv + t)) 4 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q ∧
    sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
    sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
    ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) k := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH ht
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < sF iv t := sF_pos hcR t
  have hsc : sF iv t ≤ ((s5Of iv).sc : ℝ) / 2 ^ Q := P14.sc_ge hcR ht
  have he0 : 0 ≤ (s5Of iv).epsVs := IR.s3_epsVs_nonneg h4 hH htr hcR
  have heR : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he0) hQp.le
  have hev := tail_le_epsVs h4 hH htr hcR ht
  -- S3: the frame order and the Temple bound
  have hρ := P3.rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht
  have hM3 : ∀ k < 4, |eigR (Xtil iv .S t) k - rhoR iv k t| ≤ ktR iv k := fun k hk =>
    (P3.s3_core h0b h1 h2 hH hfr hpt hgp (P3.sepOk_of_X hX) ht hρ k hk).1
  -- Weyl, scaled: |eig_k(X~) - s μ_k| ≤ epsVs/2^Q
  have hWe : ∀ k, |eigR (Xtil iv .S t) k - sF iv t * dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) k| ≤
      ((s5Of iv).epsVs : ℝ) / 2 ^ Q := fun k => (eig_weyl h0b hH ht hs k).trans hev
  -- the checks
  obtain ⟨hden, hgap⟩ := IR.s3_gaps hgp
  obtain ⟨-, hrl⟩ := IR.s3_schur1 hs1
  have hl5 : tausOf iv < lam5Of iv := schur1_lam5 hs1
  have hS1 : ∀ k < 4, TM.Encl (s0Of iv).hq (frRho iv k) (rhoR iv k) := fun k hk => (h1 iv hH hfr k hk).2.1
  have hrlo : ∀ k < 4, (((s5Of iv).rlo[k]! : ℤ) : ℝ) / 2 ^ Q ≤ rhoR iv k t := fun k hk => by
    rw [IR.s3_rlo_get iv hk]
    exact IR.s3_lower_le_at (IR.s3_memAt_of_encl (hS1 k hk) ht) ht
  -- the truncation norms
  have hD := norm_QQ_le h4 hH htr ht
  have hB1 := norm_QP_le h4 hH htr ht
  have hTau : sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q := by
    rw [taus_eq]
    exact umul_scale _ _ _ _ hs.le hsc (norm_nonneg _) hD
  have hCQ1 : sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤
      (umul (tcOf iv).cQ (s5Of iv).sc : ℝ) / 2 ^ Q :=
    umul_scale _ _ _ _ hs.le hsc (norm_nonneg _) hB1
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  have hGc := good_compress (PL 3 iv.L) hPsa (S0op 3 (J0S3 iv + t)) hG
  -- s ‖P S P‖ = s μ_0 ≤ lam1Sup + epsVs
  have hP0 : sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤
      ((lam1R iv + (s5Of iv).epsVs : ℤ) : ℝ) / 2 ^ Q := by
    rw [← dLam_zero_eq_norm _ hGc]
    have hw := (abs_le.mp (hWe 0)).1
    have hm := (abs_le.mp (hM3 0 (by norm_num))).2
    have hup : rhoR iv 0 t ≤ (TM.upper (ctxOf iv) (frRho iv 0) : ℝ) / 2 ^ Q :=
      IR.s3_le_upper_at (IR.s3_memAt_of_encl (hS1 0 (by norm_num)) ht) ht
    have hl1 : ((TM.upper (ctxOf iv) (frRho iv 0) : ℤ) : ℝ) / 2 ^ Q + ktR iv 0 ≤ (lam1R iv : ℝ) / 2 ^ Q :=
      l1_gen (TM.upper (s0Of iv).c (s1Of iv).rhos[0]!) ((s1Of iv).rkh[0]!) ((s3Of iv).gaps[0]!)
        ((s3Of iv).denlo[0]!) (hgap 0 (by norm_num)) (hden 0 (by norm_num))
    rw [Int.cast_add, add_div]
    linarith
  have hCQ2 : sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤
      ((SI.sqrt (SI.pt (lam1R iv + (s5Of iv).epsVs) * SI.pt (s5Of iv).taus)).hi : ℝ) / 2 ^ Q := by
    have hsq : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤
        Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) :=
      norm_compl_comp_le_sqrt (PL 3 iv.L) hPsa hPP _ hG
    have e : sF iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) =
        Real.sqrt ((sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
          (sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖)) := by
      rw [show (sF iv t * ‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
          (sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) =
          (sF iv t * sF iv t) * (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
            ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hs.le]
    have hTau' : sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ ((s5Of iv).taus : ℝ) / 2 ^ Q := hTau
    calc sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖
        ≤ sF iv t * Real.sqrt (‖PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
          ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) := mul_le_mul_of_nonneg_left hsq hs.le
      _ = _ := e
      _ ≤ _ := sq_gen _ _ _ _ (mul_nonneg hs.le (norm_nonneg _)) (mul_nonneg hs.le (norm_nonneg _)) hP0 hTau'
  have hCQ : sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q := by
    rw [cQs_eq, Int.cast_min, le_div_iff₀ hQp]
    exact le_min ((le_div_iff₀ hQp).mp hCQ1) ((le_div_iff₀ hQp).mp hCQ2)
  -- the Schur hypotheses scaled by 1/s
  have hc : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ ((cQsOf iv : ℝ) / 2 ^ Q) / sF iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hCQ
  have hτ : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ ((tausOf iv : ℝ) / 2 ^ Q) / sF iv t := by
    rw [le_div_iff₀ hs, mul_comm]
    exact hTau
  -- frame k: |s λ_k - ρ_k| ≤ radT_k / 2^Q
  have hk_all : ∀ k < 4, |sF iv t * dLam (S0op 3 (J0S3 iv + t)) k - rhoR iv k t| ≤ (radT iv k : ℝ) / 2 ^ Q := by
    intro k hk
    have hg := hgap k hk
    have hd := hden k hk
    have hr : tausOf iv < (s5Of iv).rlo[k]! := hrl k hk
    have hkt0 : 0 ≤ ktR iv k := ktR_nonneg hg hd
    have htr0 := trR_nonneg hr
    have hrad := radT_bound iv hg hd hr
    have hm := abs_le.mp (hM3 k hk)
    have hw := abs_le.mp (hWe k)
    have hlow : dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) k ≤ dLam (S0op 3 (J0S3 iv + t)) k :=
      dLam_PL_le (by norm_num) hJ iv.L k
    have hρlo := hrlo k hk
    have hT0 : ((tausOf iv : ℤ) : ℝ) < (((s5Of iv).rlo[k]! : ℤ) : ℝ) := by exact_mod_cast hr
    have hTlo : (tausOf iv : ℝ) / 2 ^ Q < (((s5Of iv).rlo[k]! : ℤ) : ℝ) / 2 ^ Q := div_lt_div_of_pos_right hT0 hQp
    have hmu : dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) k ≤
        (rhoR iv k t + ktR iv k + ((s5Of iv).epsVs : ℝ) / 2 ^ Q) / sF iv t := by
      rw [le_div_iff₀ hs, mul_comm]
      linarith [hm.2, hw.1]
    have hTM : (tausOf iv : ℝ) / 2 ^ Q < rhoR iv k t + ktR iv k + ((s5Of iv).epsVs : ℝ) / 2 ^ Q := by linarith
    have hmτ : ((tausOf iv : ℝ) / 2 ^ Q) / sF iv t <
        (rhoR iv k t + ktR iv k + ((s5Of iv).epsVs : ℝ) / 2 ^ Q) / sF iv t := div_lt_div_of_pos_right hTM hs
    have hup := dLam_le_schur_of_le (PL 3 iv.L) hPsa hPP _ hG k _ _ _ hc hτ hmu hmτ
    have hup2 := mul_le_mul_of_nonneg_left hup hs.le
    rw [schur_scale _ _ _ _ hs hTM] at hup2
    have hden2 : ((((s5Of iv).rlo[k]! : ℤ) : ℝ) - tausOf iv) / 2 ^ Q ≤
        rhoR iv k t + ktR iv k + ((s5Of iv).epsVs : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
      rw [sub_div]
      linarith
    have hden0 : 0 < ((((s5Of iv).rlo[k]! : ℤ) : ℝ) - tausOf iv) / 2 ^ Q := div_pos (by linarith) hQp
    have hshift : ((cQsOf iv : ℝ) / 2 ^ Q) ^ 2 /
        (rhoR iv k t + ktR iv k + ((s5Of iv).epsVs : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) ≤ trR iv k := by
      unfold trR
      rw [← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden2
    rw [abs_le]
    constructor
    · have : sF iv t * dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) k ≤
          sF iv t * dLam (S0op 3 (J0S3 iv + t)) k := mul_le_mul_of_nonneg_left hlow hs.le
      linarith [hm.1, hw.2]
    · linarith
  refine ⟨fun k hk => ?_, ?_, hCQ, hTau, fun k hk => ?_⟩
  · -- lamT_k holds s λ_k at t
    rw [lamT_eq iv hk]
    exact memAt_ball (hS1 k hk) ht ((le_div_iff₀ hQp).mp (hk_all k hk))
  · -- s λ_5 ≤ lam5full
    have h2t := h2 iv hH hfr hpt t ht
    have hw := abs_le.mp (hWe 4)
    have hT5 : ((tausOf iv : ℤ) : ℝ) < (lam5Of iv : ℝ) := by exact_mod_cast hl5
    have hTl : (tausOf iv : ℝ) / 2 ^ Q < (lam5Of iv : ℝ) / 2 ^ Q := div_lt_div_of_pos_right hT5 hQp
    have hTM : (tausOf iv : ℝ) / 2 ^ Q < (lam5Of iv : ℝ) / 2 ^ Q + ((s5Of iv).epsVs : ℝ) / 2 ^ Q := by linarith
    have hmu : dLam (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) 4 ≤
        ((lam5Of iv : ℝ) / 2 ^ Q + ((s5Of iv).epsVs : ℝ) / 2 ^ Q) / sF iv t := by
      rw [le_div_iff₀ hs, mul_comm]
      linarith [hw.1]
    have hmτ : ((tausOf iv : ℝ) / 2 ^ Q) / sF iv t <
        ((lam5Of iv : ℝ) / 2 ^ Q + ((s5Of iv).epsVs : ℝ) / 2 ^ Q) / sF iv t := div_lt_div_of_pos_right hTM hs
    have hup := dLam_le_schur_of_le (PL 3 iv.L) hPsa hPP _ hG 4 _ _ _ hc hτ hmu hmτ
    have hup2 := mul_le_mul_of_nonneg_left hup hs.le
    rw [schur_scale _ _ _ _ hs hTM] at hup2
    have hden2 : ((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q ≤
        (lam5Of iv : ℝ) / 2 ^ Q + ((s5Of iv).epsVs : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
      rw [sub_div]
      linarith
    have hden0 : 0 < ((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q := div_pos (by linarith) hQp
    have hshift : ((cQsOf iv : ℝ) / 2 ^ Q) ^ 2 /
        ((lam5Of iv : ℝ) / 2 ^ Q + ((s5Of iv).epsVs : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) ≤
        ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q) := by
      rw [← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden2
    have hl : (lam5Of iv : ℝ) / 2 ^ Q + ((s5Of iv).epsVs : ℝ) / 2 ^ Q +
        ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((lam5Of iv : ℝ) - tausOf iv) / 2 ^ Q) ≤
        ((SI.pt (lam5Of iv) + SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 /
          (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi : ℝ) / 2 ^ Q :=
      l5_op (lam5Of iv) (s5Of iv).epsVs (s5Of iv).taus (s5Of iv).cQ2 _ (cQ2_mem iv) hl5
    have hfin : sF iv t * dLam (S0op 3 (J0S3 iv + t)) 4 ≤
        ((SI.pt (lam5Of iv) + SI.pt (s5Of iv).epsVs + (s5Of iv).cQ2 /
          (SI.pt (lam5Of iv) - SI.pt (s5Of iv).taus)).hi : ℝ) / 2 ^ Q := by
      linarith [hup2, hshift, hl]
    rw [lam5full_eq, Int.cast_max]
    exact hfin.trans (div_le_div_of_nonneg_right (le_max_left _ _) hQp.le)
  · -- llo_k ≤ eig_k(X~)
    have hg := hgap k hk
    have hd := hden k hk
    have hr : tausOf iv < (s5Of iv).rlo[k]! := hrl k hk
    have hrad := radT_bound iv hg hd hr
    have htr0 := trR_nonneg hr
    have hr0 : 0 ≤ radT iv k := IR.s3_lamT_r_nonneg hgp hs1 he0 hk
    have hm := abs_le.mp (hM3 k hk)
    have hr0' : (0 : ℝ) ≤ (radT iv k : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hr0) hQp.le
    have hmem : TMMemAt (lamTOf iv k) t (rhoR iv k t - (radT iv k : ℝ) / 2 ^ Q) := by
      rw [lamT_eq iv hk]
      refine memAt_ball (hS1 k hk) ht ?_
      rw [show rhoR iv k t - (radT iv k : ℝ) / 2 ^ Q - rhoR iv k t = -((radT iv k : ℝ) / 2 ^ Q) by ring, abs_neg,
        abs_of_nonneg hr0', div_mul_cancel₀ _ hQp.ne']
    have hlo := IR.s3_lower_le_at hmem ht
    rw [llo_get iv hk]
    linarith [hm.1]

/-- ★ S5 (op mode) at a certified interval: the first conjuncts of stmt_S5_schur4 and llo_k ≤ eig_k(X~) -/
theorem S5_main (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) :
    (∀ k < 4, ∀ t, InI iv t →
      TMMemAt (lamTOf iv k) t (cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) (k + 1))) ∧
    (∀ t, InI iv t → cP iv ^ 5 * Real.exp (-(kapR iv * t)) * lam 3 (J0S3 iv + t) 5 ≤ (lam5fullOf iv : ℝ) / 2 ^ Q) ∧
    ∀ t, InI iv t →
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q ∧
      cP iv ^ 5 * Real.exp (-(kapR iv * t)) * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q ∧
      ∀ k < 4, (lloOf iv k : ℝ) / 2 ^ Q ≤ eigR (Xtil iv .S t) k := by
  refine ⟨fun k hk t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := (S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).1 k hk
    have e : lam 3 (J0S3 iv + t) (k + 1) = dLam (S0op 3 (J0S3 iv + t)) k := by
      unfold lam
      rw [Nat.add_sub_cancel]
    rw [e]
    exact h
  · exact (S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).2.1
  · exact (S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht).2.2

/-- stmt_S5_schur4 from S5_main and the link of eig_k(X~) to the deflation eigenvalue of the op-mode compression
P_L S0v P_L (the one conjunct that needs GoodOp of P_L S0v P_L) -/
theorem S5_of_link (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    (hlink : ∀ iv : IvData, HypSJ iv → XOK_SJ iv → frameOk iv = true → pointOk iv = true → gapsOk iv = true →
      truncOk iv = true → schurOk1 iv = true → schurOk2 iv = true → orderOkOf iv = true → ∀ t, InI iv t → ∀ k < 4,
        eigR (Xtil iv .S t) k ≤
          cP iv ^ 5 * Real.exp (-(kapR iv * t)) * dLam (PL 3 iv.L ∘L S0v iv (J0S3 iv + t) ∘L PL 3 iv.L) k) :
    stmt_S5_schur4 := by
  intro iv hH hX hfr hpt hgp htr hs1 hs2 hord
  obtain ⟨hA, hB, hC⟩ := S5_main h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord
  refine ⟨hA, hB, fun t ht => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hC t ht
  exact ⟨c1, c2, fun k hk => (c3 k hk).trans (hlink iv hH hX hfr hpt hgp htr hs1 hs2 hord t ht k hk)⟩

end G2Num.CertSJ3Y.P5

#print axioms G2Num.CertSJ3Y.P5.S5_main
#print axioms G2Num.CertSJ3Y.P5.S5_of_link
