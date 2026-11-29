/- N = 3 port of G2S4a.CertS5a generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS5a (kernel-only; S5 of the cert chain for core 5c, model 4, part 1 of 2): the facts the Schur transfer uses.
- function equations for the stage-5 certificate quantities (rfl between functions: the kernel compares the two bodies
  syntactically and never reduces an interval projection such as `.hi` on symbolic data);
- generic interval bounds (all variables): the radius of lamT (Temple + Schur), lam5full, lam1Sup, the square-root branch
  of cQs, the scale sc, the rounded product umul;
- a Taylor model widened by r holds at t every value within r/2^Q of an enclosed function, and its lower end bounds it;
- the scale bound c⁵ e^{-κ t} ≤ sc/2^Q on the interval (mem_expPt);
- the frame order ρ_3 < ρ_2 < ρ_1 < ρ_0 from orderOkOf, with the lamT radii ≥ 0 from schurOk1;
- the eigenvalues of X~ = s M3 are s times the deflation eigenvalues of P_L S0 P_L, for every index (both 0 beyond nSt).
-/
import G2S4a.CertS3aN3
import G2NumX.CertStmts12
import G2Num.ExpSound5c
import G2S4a.GenLA4

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-! ### function equations (stage 5) -/

theorem eEupOf_defN3 : eEupOf = fun iv => (expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))).hi := rfl
theorem scOf_defN3 : scOf = fun iv => (cwOf iv * cwOf iv * cwOf iv * cwOf iv * cwOf iv * SI.pt (eEupOf iv)).hi := rfl
theorem tausOf_defN3 : tausOf = fun iv => umul (tcC iv).tauInf (scOf iv) := rfl
theorem lam1SupOf_defN3 : lam1SupOf = fun iv =>
    (SI.pt (TM.upper (ctxOf iv) (frRho iv 0)) +
      SI.pt (frRk iv 0) * SI.pt (frRk iv 0) / SI.pt (gapOf iv 0) / SI.pt (denloOf iv 0)).hi := rfl
theorem cQsOf_defN3 : cQsOf = fun iv =>
    min (umul (tcC iv).cQ (scOf iv)) (SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi := rfl
theorem cQ2Of_defN3 : cQ2Of = fun iv => SI.pt (cQsOf iv) * SI.pt (cQsOf iv) := rfl
theorem lamTOf_defN3 : lamTOf = fun iv k => TM.addball (frRho iv k)
    (SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k) +
      cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))).hi := rfl
theorem lam5fullOf_defN3 : lam5fullOf = fun iv =>
    max (SI.pt (lam5Of iv) + cQ2Of iv / (SI.pt (lam5Of iv) - SI.pt (tausOf iv))).hi (tausOf iv) := rfl
theorem lloOf_defN3 : lloOf = fun iv k => TM.lower (ctxOf iv) (lamTOf iv k) := rfl
theorem rloOf_defN3 : rloOf = fun iv k => TM.lower (ctxOf iv) (frRho iv k) := rfl
theorem tcC_defN3 : tcC = fun iv => G2Num.L5.tcOf iv (cfOf iv) := rfl

/-- the lamT radius of frame k (scale 2^Q) -/
def radTN3 (iv : IvData) (k : ℕ) : ℤ :=
  (SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k) +
    cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))).hi
theorem radT_defN3 : radTN3 = fun iv k =>
    (SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k) +
      cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))).hi := rfl

theorem eEupOf_eqN3 (iv : IvData) : eEupOf iv = (expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))).hi :=
  congrFun eEupOf_defN3 iv
theorem scOf_eqN3 (iv : IvData) :
    scOf iv = (cwOf iv * cwOf iv * cwOf iv * cwOf iv * cwOf iv * SI.pt (eEupOf iv)).hi := congrFun scOf_defN3 iv
theorem tausOf_eqN3 (iv : IvData) : tausOf iv = umul (tcC iv).tauInf (scOf iv) := congrFun tausOf_defN3 iv
theorem lam1SupOf_eqN3 (iv : IvData) : lam1SupOf iv =
    (SI.pt (TM.upper (ctxOf iv) (frRho iv 0)) +
      SI.pt (frRk iv 0) * SI.pt (frRk iv 0) / SI.pt (gapOf iv 0) / SI.pt (denloOf iv 0)).hi := congrFun lam1SupOf_defN3 iv
theorem cQsOf_eqN3 (iv : IvData) : cQsOf iv =
    min (umul (tcC iv).cQ (scOf iv)) (SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi := congrFun cQsOf_defN3 iv
theorem cQ2Of_eqN3 (iv : IvData) : cQ2Of iv = SI.pt (cQsOf iv) * SI.pt (cQsOf iv) := congrFun cQ2Of_defN3 iv
theorem lam5fullOf_eqN3 (iv : IvData) : lam5fullOf iv =
    max (SI.pt (lam5Of iv) + cQ2Of iv / (SI.pt (lam5Of iv) - SI.pt (tausOf iv))).hi (tausOf iv) :=
  congrFun lam5fullOf_defN3 iv
theorem lloOf_eqN3 (iv : IvData) (k : ℕ) : lloOf iv k = TM.lower (ctxOf iv) (lamTOf iv k) :=
  congrFun (congrFun lloOf_defN3 iv) k
theorem rloOf_eqN3 (iv : IvData) (k : ℕ) : rloOf iv k = TM.lower (ctxOf iv) (frRho iv k) :=
  congrFun (congrFun rloOf_defN3 iv) k
theorem tcC_eqN3 (iv : IvData) : tcC iv = G2Num.L5.tcOf iv (cfOf iv) := congrFun tcC_defN3 iv
theorem radT_eqN3 (iv : IvData) (k : ℕ) : radTN3 iv k =
    (SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k) +
      cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))).hi := congrFun (congrFun radT_defN3 iv) k
theorem lamTOf_eqN3 (iv : IvData) (k : ℕ) : lamTOf iv k = TM.addball (frRho iv k) (radTN3 iv k) := by
  rw [radT_eqN3]
  exact congrFun (congrFun lamTOf_defN3 iv) k

/-! ### generic interval bounds -/

theorem divQ_le_of_memN3 {a : SI} {x : ℝ} (ha : a.Mem x) : x ≤ (a.hi : ℝ) / 2 ^ Q := by
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) Q)]
  exact ha.2

/-- the lamT radius: Temple radius plus Schur shift, both held by the interval sum -/
theorem rad_genN3 (fr g d rl ta : ℤ) (c2 : SI) (y : ℝ) (hc2 : c2.Mem y) (hg : 0 < g) (hd : 0 < d) (hrt : ta < rl) :
    ((fr : ℝ) / 2 ^ Q) ^ 2 / (((g : ℝ) / 2 ^ Q) * ((d : ℝ) / 2 ^ Q)) + y / (((rl : ℝ) - ta) / 2 ^ Q) ≤
      ((SI.pt fr * SI.pt fr / SI.pt g / SI.pt d + c2 / (SI.pt rl - SI.pt ta)).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_mul (SI.mem_pt fr) (SI.mem_pt fr)
  have h2 := SI.mem_div h1 (SI.mem_pt g) (Or.inl (by rw [pt_loN3]; exact hg))
  have h3 := SI.mem_div h2 (SI.mem_pt d) (Or.inl (by rw [pt_loN3]; exact hd))
  have h4 := SI.mem_sub (SI.mem_pt rl) (SI.mem_pt ta)
  have h5 := SI.mem_div hc2 h4 (Or.inl (by show (0 : ℤ) < rl - ta; omega))
  have h6 := divQ_le_of_memN3 (SI.mem_add h3 h5)
  rw [div_div, ← sub_div] at h6
  rw [sq]
  exact h6

/-- lam5 plus the Schur shift -/
theorem l5_genN3 (l ta : ℤ) (c2 : SI) (y : ℝ) (hc2 : c2.Mem y) (hlt : ta < l) :
    (l : ℝ) / 2 ^ Q + y / (((l : ℝ) - ta) / 2 ^ Q) ≤ ((SI.pt l + c2 / (SI.pt l - SI.pt ta)).hi : ℝ) / 2 ^ Q := by
  have h4 := SI.mem_sub (SI.mem_pt l) (SI.mem_pt ta)
  have h5 := SI.mem_div hc2 h4 (Or.inl (by show (0 : ℤ) < l - ta; omega))
  have h6 := divQ_le_of_memN3 (SI.mem_add (SI.mem_pt l) h5)
  rw [← sub_div] at h6
  exact h6

/-- the upper end of λ1 of the truncated family -/
theorem l1_genN3 (u fr g d : ℤ) (hg : 0 < g) (hd : 0 < d) :
    (u : ℝ) / 2 ^ Q + ((fr : ℝ) / 2 ^ Q) ^ 2 / (((g : ℝ) / 2 ^ Q) * ((d : ℝ) / 2 ^ Q)) ≤
      ((SI.pt u + SI.pt fr * SI.pt fr / SI.pt g / SI.pt d).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_mul (SI.mem_pt fr) (SI.mem_pt fr)
  have h2 := SI.mem_div h1 (SI.mem_pt g) (Or.inl (by rw [pt_loN3]; exact hg))
  have h3 := SI.mem_div h2 (SI.mem_pt d) (Or.inl (by rw [pt_loN3]; exact hd))
  have h6 := divQ_le_of_memN3 (SI.mem_add (SI.mem_pt u) h3)
  rw [div_div] at h6
  rw [sq]
  exact h6

/-- the square-root branch of cQs -/
theorem sq_genN3 (a b : ℤ) (x y : ℝ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (a : ℝ) / 2 ^ Q) (hy : y ≤ (b : ℝ) / 2 ^ Q) :
    Real.sqrt (x * y) ≤ ((SI.sqrt (SI.pt a * SI.pt b)).hi : ℝ) / 2 ^ Q := by
  have ha0 : 0 ≤ (a : ℝ) / 2 ^ Q := le_trans hx0 hx
  have hb0 : 0 ≤ (b : ℝ) / 2 ^ Q := le_trans hy0 hy
  have h1 := SI.mem_mul (SI.mem_pt a) (SI.mem_pt b)
  have h2 := SI.mem_sqrt h1 (mul_nonneg ha0 hb0)
  have h3 := divQ_le_of_memN3 h2
  exact le_trans (Real.sqrt_le_sqrt (mul_le_mul hx hy hy0 ha0)) h3

/-- the scale c⁵ e -/
theorem sc_genN3 (a : SI) (c : ℝ) (ha : a.Mem c) (hc : 0 ≤ c) (E : ℤ) (e : ℝ) (he : e * 2 ^ Q ≤ (E : ℝ)) :
    c ^ 5 * e ≤ ((a * a * a * a * a * SI.pt E).hi : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h5 := SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul ha ha) ha) ha) ha) (SI.mem_pt E)
  have h6 := divQ_le_of_memN3 h5
  have he' : e ≤ (E : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQp]; exact he
  have hc5 : 0 ≤ c ^ 5 := pow_nonneg hc 5
  calc c ^ 5 * e ≤ c ^ 5 * ((E : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_left he' hc5
    _ = c * c * c * c * c * ((E : ℝ) / 2 ^ Q) := by ring
    _ ≤ _ := h6

/-- the rounded-up product umul at scale 2^Q -/
theorem umul_scaleN3 (A B : ℤ) (s x : ℝ) (hs0 : 0 ≤ s) (hsB : s ≤ (B : ℝ) / 2 ^ Q) (hx0 : 0 ≤ x)
    (hxA : x ≤ (A : ℝ) / 2 ^ Q) : s * x ≤ (umul A B : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h1 : ((A * B : ℤ) : ℝ) / 2 ^ Q ≤ (cdQ (A * B) : ℝ) := le_cdQ (A * B)
  calc s * x ≤ ((B : ℝ) / 2 ^ Q) * ((A : ℝ) / 2 ^ Q) := mul_le_mul hsB hxA hx0 (le_trans hs0 hsB)
    _ = (((A * B : ℤ) : ℝ) / 2 ^ Q) / 2 ^ Q := by rw [Int.cast_mul]; ring
    _ ≤ (cdQ (A * B) : ℝ) / 2 ^ Q := div_le_div_of_nonneg_right h1 hQp.le
    _ = (umul A B : ℝ) / 2 ^ Q := rfl

/-- the Schur bound scaled by s -/
theorem schur_scaleN3 (s M C T : ℝ) (hs : 0 < s) (hMT : T < M) :
    s * (M / s + (C / s) ^ 2 / (M / s - T / s)) = M + C ^ 2 / (M - T) := by
  have h1 : M / s - T / s = (M - T) / s := by ring
  have hne : M - T ≠ 0 := (sub_pos.mpr hMT).ne'
  rw [h1]
  field_simp

/-! ### Taylor models widened by a radius -/

theorem memAt_addballN3 {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) {r : ℤ}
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

theorem lower_le_memAtN3 {h : ℤ} {g : TM} {t x : ℝ} (hm : TMMemAt g t x) (ht : |t| * 2 ^ Q ≤ h) :
    (TM.lower (mkCtx h) g : ℝ) ≤ x * 2 ^ Q := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, hx⟩ := hm
  have hE : TM.Encl h g (fun s => α0 + α1 * s + α2 * s ^ 2 + ρ * s ^ 3) :=
    ⟨α0, α1, α2, h0, h1, h2, fun s _ => ⟨ρ, hρ, rfl⟩⟩
  have := TM.lower_le hE ht
  rw [hx]
  exact this

/-! ### the interval, the hypotheses of L5, the scale -/

theorem hyp4_ofN3 {iv : IvData} (hC : HypC3 iv) : Hyp3 iv (cfOf iv) := by
  obtain ⟨hmod, hD, _, hset⟩ := hC
  refine ⟨hmod, hD, hD.1.1, hD.1.2.1, setup_posN3 hset, ?_⟩
  unfold cfOf
  split <;> rfl

theorem mem_Ivl_of_InIN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (ht : InI iv t) :
    G2Num.Link5c.J0F iv + t ∈ G2Num.L5.Ivl iv := by
  have hh : iv.hExp ≤ Q := hC.2.1.1.2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h1 : |t| * 2 ^ Q ≤ G2Num.Link5c.hF iv * 2 ^ Q := by rw [← hQ_realN3 iv hh]; exact ht
  have h2 : |t| ≤ G2Num.Link5c.hF iv := le_of_mul_le_mul_right h1 hQp
  rw [abs_le] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- the scale c⁵ e^{-κ t} -/
def sFN3 (iv : IvData) (t : ℝ) : ℝ := cR iv ^ 5 * Real.exp (-(kapR iv * t))

theorem s_le_scN3 {iv : IvData} (hC2 : HypC2_3 iv) {t : ℝ} (ht : InI iv t) : sFN3 iv t ≤ (scOf iv : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hcwm : (cwOf iv).Mem (cR iv) := SI.mem_pt iv.cwQ
  have hm : |kapR iv| * 2 ^ Q ≤ (SI.mag (kapOf iv) : ℝ) := TM.mem_mag (SI.mem_pt iv.kapQ)
  have hX1 : ((SI.mag (kapOf iv) * G2Num.L5.hQ iv : ℤ) : ℝ) / 2 ^ Q ≤
      (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℝ) := le_cdQ _
  have h2 : |t| * 2 ^ Q ≤ (G2Num.L5.hQ iv : ℝ) := ht
  have h3 : |kapR iv| * 2 ^ Q * (|t| * 2 ^ Q) ≤ (SI.mag (kapOf iv) : ℝ) * (G2Num.L5.hQ iv : ℝ) :=
    mul_le_mul hm h2 (mul_nonneg (abs_nonneg _) hQp.le) (le_trans (mul_nonneg (abs_nonneg _) hQp.le) hm)
  have h4 : (SI.mag (kapOf iv) : ℝ) * (G2Num.L5.hQ iv : ℝ) ≤
      (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℝ) * 2 ^ Q := by
    rw [← Int.cast_mul]
    rwa [div_le_iff₀ hQp] at hX1
  have hexp : -(kapR iv * t) ≤ (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℝ) / 2 ^ Q := by
    have h5 : -(kapR iv * t) ≤ |kapR iv| * |t| := by
      rw [← abs_mul]
      exact neg_le_abs _
    have h6 : |kapR iv| * |t| * 2 ^ Q * 2 ^ Q ≤ (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℝ) * 2 ^ Q := by
      have e : |kapR iv| * |t| * 2 ^ Q * 2 ^ Q = |kapR iv| * 2 ^ Q * (|t| * 2 ^ Q) := by ring
      rw [e]
      exact le_trans h3 h4
    have h7 : |kapR iv| * |t| * 2 ^ Q ≤ (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℝ) :=
      le_of_mul_le_mul_right h6 hQp
    rw [le_div_iff₀ hQp]
    nlinarith [h5, h7]
  have hE := (mem_expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))).2
  have he : Real.exp (-(kapR iv * t)) * 2 ^ Q ≤ ((eEupOf iv : ℤ) : ℝ) := by
    rw [eEupOf_eqN3]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) hQp.le) hE
  rw [scOf_eqN3]
  exact sc_genN3 (cwOf iv) (cR iv) hcwm hcw (eEupOf iv) _ he

/-! ### the radii of lamT and the frame order -/

/-- the real Temple radius frRk²/(gap·denlo) of frame k -/
def ktRN3 (iv : IvData) (k : ℕ) : ℝ :=
  ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q))

/-- the real Schur shift cQs²/(rlo_k - τ_s) of frame k -/
def trRN3 (iv : IvData) (k : ℕ) : ℝ :=
  ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) / (((rloOf iv k : ℝ) - tausOf iv) / 2 ^ Q)

theorem cQ2_memN3 (iv : IvData) : (cQ2Of iv).Mem ((cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q)) := by
  rw [cQ2Of_eqN3]
  exact SI.mem_mul (SI.mem_pt _) (SI.mem_pt _)

theorem ktR_nonnegN3 {iv : IvData} {k : ℕ} (hg : 0 < gapOf iv k) (hd : 0 < denloOf iv k) : 0 ≤ ktRN3 iv k := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  unfold ktRN3
  exact div_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (by exact_mod_cast hg.le) hQp.le)
    (div_nonneg (by exact_mod_cast hd.le) hQp.le))

theorem trR_nonnegN3 {iv : IvData} {k : ℕ} (hr : tausOf iv < rloOf iv k) : 0 ≤ trRN3 iv k := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h : (0 : ℝ) ≤ (rloOf iv k : ℝ) - tausOf iv := by
    have : ((tausOf iv : ℤ) : ℝ) < ((rloOf iv k : ℤ) : ℝ) := by exact_mod_cast hr
    linarith
  unfold trRN3
  exact div_nonneg (mul_self_nonneg _) (div_nonneg h hQp.le)

theorem rad_boundN3 {iv : IvData} {k : ℕ} (hg : 0 < gapOf iv k) (hd : 0 < denloOf iv k) (hr : tausOf iv < rloOf iv k) :
    ktRN3 iv k + trRN3 iv k ≤ (radTN3 iv k : ℝ) / 2 ^ Q := by
  rw [radT_eqN3]
  exact rad_genN3 (frRk iv k) (gapOf iv k) (denloOf iv k) (rloOf iv k) (tausOf iv) (cQ2Of iv) _ (cQ2_memN3 iv) hg hd hr

theorem radT_nonnegN3 {iv : IvData} {k : ℕ} (hg : 0 < gapOf iv k) (hd : 0 < denloOf iv k) (hr : tausOf iv < rloOf iv k) :
    0 ≤ radTN3 iv k := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h := rad_boundN3 hg hd hr
  have h0 : (0 : ℝ) ≤ (radTN3 iv k : ℝ) / 2 ^ Q := le_trans (add_nonneg (ktR_nonnegN3 hg hd) (trR_nonnegN3 hr)) h
  have h1 : (0 : ℝ) ≤ (radTN3 iv k : ℝ) := by
    have := mul_nonneg h0 hQp.le
    rwa [div_mul_cancel₀ _ hQp.ne'] at this
  exact_mod_cast h1

/-- the checks of gapsOk and schurOk1 at the four frames -/
theorem checks_atN3 {iv : IvData} (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) :
    (∀ k < 4, 0 < gapOf iv k ∧ 0 < denloOf iv k ∧ tausOf iv < rloOf iv k) ∧ tausOf iv < lam5Of iv ∧
      0 ≤ tausOf iv := by
  simp only [gapsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgp
  obtain ⟨⟨hden, hgap⟩, _⟩ := hgp
  simp only [schurOk1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs1
  obtain ⟨⟨hrlo, hl5⟩, ht0⟩ := hs1
  refine ⟨fun k hk => ?_, hl5, ht0⟩
  have hm : k ∈ List.range' 0 4 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  exact ⟨hgap k hm, hden k hm, hrlo k hm⟩

theorem lamT_enclN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) {k : ℕ} (hk : k < 4) :
    (lamTOf iv k).Encl (G2Num.L5.hQ iv) (rhoR3 iv k) := by
  obtain ⟨hc, _, _⟩ := checks_atN3 hgp hs1
  obtain ⟨hg, hd, hr⟩ := hc k hk
  rw [lamTOf_eqN3]
  exact TM.encl_addball (radT_nonnegN3 hg hd hr) (h1 iv hC2 hfr k hk).2.1

/-- ★ the frame order from orderOkOf (the lamT radii are ≥ 0 by schurOk1) -/
theorem rho_orderN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) :
    ∀ a b : ℕ, a < b → b < 4 → rhoR3 iv b t < rhoR3 iv a t := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  simp only [orderOkOf, Bool.and_eq_true, decide_eq_true_eq] at hord
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, _⟩ := hord
  have step : ∀ k j : ℕ, k < 4 → j < 4 → (0 : ℤ) < TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv j) →
      rhoR3 iv j t < rhoR3 iv k t := by
    intro k j hk hj hlow
    have e : (TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv j) : ℝ) ≤ (rhoR3 iv k t - rhoR3 iv j t) * 2 ^ Q :=
      TM.lower_le (TM.encl_sub (lamT_enclN3 h1 hC2 hfr hgp hs1 hk) (lamT_enclN3 h1 hC2 hfr hgp hs1 hj)) ht
    have h0 : (0 : ℝ) < (TM.lower (ctxOf iv) (lamTOf iv k - lamTOf iv j) : ℝ) := by exact_mod_cast hlow
    have h3 : 0 < (rhoR3 iv k t - rhoR3 iv j t) * 2 ^ Q := lt_of_lt_of_le h0 e
    have h4 := (mul_pos_iff_of_pos_right hQp).mp h3
    linarith
  have r01 := step 0 1 (by norm_num) (by norm_num) o1
  have r12 := step 1 2 (by norm_num) (by norm_num) o2
  have r23 := step 2 3 (by norm_num) (by norm_num) o3
  intro a b hab hb
  interval_cases b <;> interval_cases a <;> linarith

/-! ### the eigenvalue link -/

theorem eig_congrN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) {T₁ T₂ : E →ₗ[ℝ] E} (e : T₁ = T₂) (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric)
    (i : Fin n) : h₁.eigenvalues hn i = h₂.eigenvalues hn i := by
  subst e
  rfl

/-- beyond the number of cut states, the deflation eigenvalues of P_L S0 P_L vanish -/
theorem dLam_PSP_zeroN3 {iv : IvData} (hC : HypC3 iv) {J : ℝ} (hJ : 0 < J) (k : ℕ) (hk : nSt iv ≤ k) :
    dLam (PL 3 iv.L ∘L S0op 3 J ∘L PL 3 iv.L) k = 0 := by
  have hR := hC.2.2.1 iv.L
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hG := good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 J) (S0op_good (by norm_num) hJ)
  refine le_antisymm ?_ (dLam_nonneg _ hG k)
  refine dLam_le_of_orth _ hG k (fun i => if h : (i : ℕ) < nSt iv then eS3 (stE iv ⟨i, h⟩) else 0) 0 le_rfl
    fun x hx => ?_
  have hx' : ∀ j : Fin (nSt iv), ⟪eS3 (stE iv j), x⟫_ℝ = 0 := by
    intro j
    have h := hx ⟨j, lt_of_lt_of_le j.isLt hk⟩
    simpa using h
  rw [PL_S0_PL_apply3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst x]
  simp [hx']

/-- ★ the eigenvalues of X~ are s times the deflation eigenvalues of P_L S0 P_L (every index) -/
theorem eigR_XtilN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (ht : InI iv t) (hs : 0 < sFN3 iv t) (k : ℕ) :
    eigR (Xtil3 iv .S t) k = sFN3 iv t * dLam (PL 3 iv.L ∘L S0op 3 (G2Num.Link5c.J0F iv + t) ∘L PL 3 iv.L) k := by
  have hJ := pos_of_InIN3 hC ht
  by_cases hk : k < nSt iv
  · have hR := hC.2.2.1 iv.L
    have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
    have hM := M3_isSymmetric G2Num.Link.sixjR G2Num.Link.three0R hR hJ hst
    have hX : Xtil3 iv .S t = sFN3 iv t • M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv) := by
      ext i j
      rw [Xs_entryN3, Matrix.smul_apply, smul_eq_mul]
      rfl
    have he : Matrix.toEuclideanLin (Xtil3 iv .S t) =
        sFN3 iv t • Matrix.toEuclideanLin (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv)) := by
      rw [hX, map_smul]
    have hsT : (sFN3 iv t • Matrix.toEuclideanLin
        (M3 G2Num.Link.sixjR G2Num.Link.three0R (G2Num.Link5c.J0F iv + t) iv.L (stE iv))).IsSymmetric := by
      intro x y
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hM x y]
    have hT : (Matrix.toEuclideanLin (Xtil3 iv .S t)).IsSymmetric := by
      rw [he]
      exact hsT
    have h1 : eigR (Xtil3 iv .S t) k = hT.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
      unfold eigR
      rw [dif_pos ⟨hT, hk⟩]
    rw [h1, eig_congrN3 finrank_euclideanSpace_fin he hT hsT, eigenvalues_smul finrank_euclideanSpace_fin hM hs hsT,
      ← dLam_PL_S0_eq_M3 G2Num.Link.sixjR G2Num.Link.three0R hR hJ (stE iv) hst hM k hk]
  · have h1 : eigR (Xtil3 iv .S t) k = 0 := by
      unfold eigR
      rw [dif_neg (fun h => hk h.2)]
    rw [h1, dLam_PSP_zeroN3 hC hJ k (not_lt.mp hk), mul_zero]

/-- the scale is positive once two Rayleigh quotients differ (c = 0 makes X~ = 0) -/
theorem s_pos_of_orderN3 {iv : IvData} {t : ℝ} (hcw : 0 ≤ cR iv) (hρ : rhoR3 iv 1 t < rhoR3 iv 0 t) : 0 < sFN3 iv t := by
  rcases hcw.lt_or_eq with h | h
  · exact mul_pos (pow_pos h 5) (Real.exp_pos _)
  · exfalso
    have hX0 : Xtil3 iv .S t = 0 := by
      ext i j
      rw [Xs_entryN3, ← h]
      simp
    have hz : ∀ k, rhoR3 iv k t = 0 := by
      intro k
      unfold rhoR3
      rw [hX0, Matrix.zero_mulVec]
      simp [dotR]
    rw [hz 0, hz 1] at hρ
    exact lt_irrefl 0 hρ

end G2S4a.Cert

#check @G2S4a.Cert.rho_orderN3
#check @G2S4a.Cert.eigR_XtilN3
#check @G2S4a.Cert.s_le_scN3
