/-
G2NumX.CertS11cN3 (kernel-only; generated from G2NumX.CertS11c with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertS11c in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertS11cN3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertS11c.
-/
import G2NumX.CertS11c
import G2NumX.CertS11bN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
theorem cf_at2N3 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2_3 iv dataF) {t : ℝ} (hI : InI iv t) (ty : EType)
    (i : ℕ) :
    TMMemAt (XCof dataF ty i).al[0]! t (sigF3 iv 0 t * sigF3 iv 1 t * ahat 3 (J0F iv + t) ty i 2) ∧
      TMMemAt (XCof dataF ty i).al[1]! t (sigF3 iv 0 t * sigF3 iv 2 t * ahat 3 (J0F iv + t) ty i 3) ∧
      TMMemAt (XCof dataF ty i).al[2]! t (sigF3 iv 0 t * sigF3 iv 3 t * ahat 3 (J0F iv + t) ty i 4) ∧
      ‖uTil 3 (J0F iv + t) ty i‖ ≤ ((XCof dataF ty i).nut : ℝ) / 2 ^ Q ∧
      ‖epsL 3 (J0F iv + t) ty i‖ ≤ ((XCof dataF ty i).neps : ℝ) / 2 ^ Q ∧
      ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) ty i)‖ ≤ ((XCof dataF ty i).q5 : ℝ) / 2 ^ Q := by
  obtain ⟨hal, h1, h2, h3⟩ := hCF t hI ty i
  exact ⟨hal 0 (by norm_num), hal 1 (by norm_num), hal 2 (by norm_num), h1, h2, h3⟩

/-- the three pair products of the classes of d hold p_2, p_3, p_4 at t ((sigF3 0 · sigF3 l)² = 1) -/
theorem pair_atN3 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2_3 iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    TMMemAt (pp2 iv (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR)) t (pl 3 (J0F iv + t) d 2) ∧
      TMMemAt (pp3 iv (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR)) t (pl 3 (J0F iv + t) d 3) ∧
      TMMemAt (pp4 iv (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR)) t (pl 3 (J0F iv + t) d 4) := by
  obtain ⟨a0L, a1L, a2L, -, -, -⟩ := cf_at2N3 hCF hI d.tyL d.iL
  obtain ⟨a0R, a1R, a2R, -, -, -⟩ := cf_at2N3 hCF hI d.tyR d.iR
  have sq : ∀ (l : ℕ) (x y : ℝ), sigF3 iv 0 t * sigF3 iv l t * x * (sigF3 iv 0 t * sigF3 iv l t * y) = x * y := by
    intro l x y
    calc sigF3 iv 0 t * sigF3 iv l t * x * (sigF3 iv 0 t * sigF3 iv l t * y) =
        (sigF3 iv 0 t * sigF3 iv 0 t) * (sigF3 iv l t * sigF3 iv l t) * (x * y) := by ring
      _ = x * y := by rw [sigF_sqN3, sigF_sqN3, one_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h := memAt_mul a0L a0R hI
    rw [sq] at h; exact h
  · have h := memAt_mul a1L a1R hI
    rw [sq] at h; exact h
  · have h := memAt_mul a2L a2R hI
    rw [sq] at h; exact h

theorem q55_bound2N3 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2_3 iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) d.tyL d.iL)‖ * ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) d.tyR d.iR)‖ ≤
      (q55C (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) / 2 ^ Q := by
  obtain ⟨-, -, -, -, -, hL⟩ := cf_at2N3 hCF hI d.tyL d.iL
  obtain ⟨-, -, -, -, -, hR⟩ := cf_at2N3 hCF hI d.tyR d.iR
  exact (mul_le_mul hL hR (norm_nonneg _) ((norm_nonneg _).trans hL)).trans (umul_ge _ _)

theorem AA_bound2N3 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2_3 iv dataF) {t : ℝ} (hI : InI iv t) (d : PairD) :
    ‖uTil 3 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0F iv + t) d.tyL d.iL‖ * ‖uTil 3 (J0F iv + t) d.tyR d.iR‖ *
        ‖epsL 3 (J0F iv + t) d.tyR d.iR‖ ≤ (AAC (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) / 2 ^ Q := by
  obtain ⟨-, -, -, huL, heL, -⟩ := cf_at2N3 hCF hI d.tyL d.iL
  obtain ⟨-, -, -, huR, heR, -⟩ := cf_at2N3 hCF hI d.tyR d.iR
  have k1 := (mul_le_mul huL heL (norm_nonneg _) ((norm_nonneg _).trans huL)).trans (umul_ge _ _)
  have p1 : 0 ≤ ‖uTil 3 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0F iv + t) d.tyL d.iL‖ := by positivity
  have k2 := (mul_le_mul k1 huR (norm_nonneg _) (p1.trans k1)).trans (umul_ge _ _)
  have p2 : 0 ≤ ‖uTil 3 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0F iv + t) d.tyL d.iL‖ *
      ‖uTil 3 (J0F iv + t) d.tyR d.iR‖ := by positivity
  exact (mul_le_mul k2 heR (norm_nonneg _) (p2.trans k2)).trans (umul_ge _ _)

theorem q55_nonneg2N3 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2_3 iv dataF) {t : ℝ} (hI : InI iv t)
    (d : PairD) : (0 : ℝ) ≤ (q55C (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) := by
  have h := (by positivity : (0 : ℝ) ≤ ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) d.tyL d.iL)‖ *
    ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) d.tyR d.iR)‖).trans (q55_bound2N3 hCF hI d)
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr twoQ_pos))

theorem AA_nonneg2N3 {iv : IvData} {dataF : Array CData} (hCF : ClassFacts2_3 iv dataF) {t : ℝ} (hI : InI iv t)
    (d : PairD) : (0 : ℝ) ≤ (AAC (XCof dataF d.tyL d.iL) (XCof dataF d.tyR d.iR) : ℝ) := by
  have h := (by positivity : (0 : ℝ) ≤ ‖uTil 3 (J0F iv + t) d.tyL d.iL‖ * ‖epsL 3 (J0F iv + t) d.tyL d.iL‖ *
    ‖uTil 3 (J0F iv + t) d.tyR d.iR‖ * ‖epsL 3 (J0F iv + t) d.tyR d.iR‖).trans (AA_bound2N3 hCF hI d)
  exact (div_nonneg_iff.mp h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr twoQ_pos))

end G2Num.Cert5c
