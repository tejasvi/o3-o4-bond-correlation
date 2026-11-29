/-
G2S1.W2cA3HN3 (W2c part 3, the N = 3 port of G2S1.W2cA3H by with hand patches for the
√N, β_0, γ_0 and unit steps;: Lemma A.3(a) for the middle-row type h at N = 3. The h-type boxes
of the authors carry, in small_h, the term w·w·sigh_w2·J·gamJ3 where the overlap needs w·w·sigh_w2·gamJ3 (enclosures.py l.137);
d2hC3, d4hC3 are the corrected formulas, and their boxes enter as the named hypotheses BoxD2hN3, BoxD4hN3 until 
re-emission. The identity d24_h_eq3 is exact; â_3 = 0 for h is exact.
-/
import G2S1.W2cA3TAN3

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a G2Num

/-- h-type delta formulas with the γ term of enclosures.py l.137 corrected -/
def d2hC3 (ρ : List ℝ) : ℝ :=
  PyN3.bx_d2h ρ + PyN3.pref0 ρ * (nthR ρ 20 * (nthR ρ 1 * nthR ρ 1 * PyN3.sigh_w2 ρ * PyN3.gamJ3 ρ * (1 - nthR ρ 0)))
def d4hC3 (ρ : List ℝ) : ℝ :=
  PyN3.bx_d4h ρ + PyN3.pref0 ρ * (nthR ρ 21 * (nthR ρ 1 * nthR ρ 1 * PyN3.sigh_w2 ρ * PyN3.gamJ3 ρ * (1 - nthR ρ 0)))
/-- the re-emitted box d2h, stated as W2c boxes are (named hypothesis until the module lands) -/
def BoxD2hN3 : Prop :=
  ∀ J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ, 0 ≤ J → J ≤ 1 / 100 → (-1 ≤ z ∧ z ≤ 1) → (-1 ≤ z' ∧ z' ≤ 1) →
    (833333 / 1000000 ≤ m ∧ m ≤ 833373 / 1000000) →
    (106021206181 / 1000000000000 ≤ S2 ∧ S2 ≤ 106114260313 / 1000000000000) →
    (106021206181 / 1000000000000 ≤ S4 ∧ S4 ≤ 106114260313 / 1000000000000) →
    (-(5630118121 / 1000000000000) ≤ C2 ∧ C2 ≤ 0) → (-(5630118121 / 1000000000000) ≤ C4 ∧ C4 ≤ 0) →
    (-(1852163 / 250000000000) ≤ V2 ∧ V2 ≤ 0) → (-(1852163 / 250000000000) ≤ V4 ∧ V4 ≤ 0) →
    (-1 ≤ t1 ∧ t1 ≤ 1) → (-1 ≤ t2 ∧ t2 ≤ 1) → (-1 ≤ t3 ∧ t3 ≤ 1) → (-1 ≤ t4 ∧ t4 ≤ 1) →
    (-1 ≤ t5 ∧ t5 ≤ 1) → (-1 ≤ t6 ∧ t6 ≤ 1) → (-1 ≤ t7 ∧ t7 ≤ 1) → (-1 ≤ t8 ∧ t8 ≤ 1) →
    -(21546 / 100000) ≤ d2hC3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4,
      t1, t2, t3, t4, t5, t6, t7, t8] ∧
    d2hC3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4,
      t1, t2, t3, t4, t5, t6, t7, t8] ≤ -(21203 / 100000)
/-- the re-emitted box d4h (named hypothesis until the module lands) -/
def BoxD4hN3 : Prop :=
  ∀ J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ, 0 ≤ J → J ≤ 1 / 100 → (-1 ≤ z ∧ z ≤ 1) → (-1 ≤ z' ∧ z' ≤ 1) →
    (833333 / 1000000 ≤ m ∧ m ≤ 833373 / 1000000) →
    (106021206181 / 1000000000000 ≤ S2 ∧ S2 ≤ 106114260313 / 1000000000000) →
    (106021206181 / 1000000000000 ≤ S4 ∧ S4 ≤ 106114260313 / 1000000000000) →
    (-(5630118121 / 1000000000000) ≤ C2 ∧ C2 ≤ 0) → (-(5630118121 / 1000000000000) ≤ C4 ∧ C4 ≤ 0) →
    (-(1852163 / 250000000000) ≤ V2 ∧ V2 ≤ 0) → (-(1852163 / 250000000000) ≤ V4 ∧ V4 ≤ 0) →
    (-1 ≤ t1 ∧ t1 ≤ 1) → (-1 ≤ t2 ∧ t2 ≤ 1) → (-1 ≤ t3 ∧ t3 ≤ 1) → (-1 ≤ t4 ∧ t4 ≤ 1) →
    (-1 ≤ t5 ∧ t5 ≤ 1) → (-1 ≤ t6 ∧ t6 ≤ 1) → (-1 ≤ t7 ∧ t7 ≤ 1) → (-1 ≤ t8 ∧ t8 ≤ 1) →
    20881 / 100000 ≤ d4hC3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4,
      t1, t2, t3, t4, t5, t6, t7, t8] ∧
    d4hC3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4,
      t1, t2, t3, t4, t5, t6, t7, t8] ≤ 21223 / 100000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the h-type deltas of the four-state model are the corrected box formulas d2hC3, d4hC3 -/
theorem d24_h_eq3 {ρ : List ℝ} {J m β γ e2 e4 n2 n4 q2 q4 : ℝ} (hJ : 0 < J) (hρ : EnvOK3 ρ J 0 m)
    (hx : EnvX3 ρ (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2) 0 0 0 0
      (-(q2 + γ * (n2 * Real.sin (π / 4 + e2))) / (J ^ 2 * (272188377807 / 1000000000000) + γ))
      (-(q4 - γ * (n4 * Real.cos (π / 4 + e4))) / (J ^ 2 * (272188377807 / 1000000000000) + γ)) 0 0)
    (hR : PyN3.Jrho ρ = 1 + J ^ 2 * PyN3.u_rho ρ) (hRho : PyN3.Jrho ρ = J * rhoE 3 J)
    (hn : PyN3.N1 ρ = 1 + J ^ 2 * PyN3.u_N ρ) (hN1 : PyN3.N1 ρ = (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2))
    (hb : PyN3.betaw ρ = PyN3.beta0 ρ * (1 + J ^ 2 * PyN3.u_beta ρ)) (hbeta : PyN3.betaw ρ = β / J ^ 2)
    (hg : PyN3.gamJ3 ρ = γ / J ^ 3) (hb0 : PyN3.beta0 ρ = Real.sqrt 3 / 9) (hden : J ^ 2 * (272188377807 / 1000000000000) + γ ≠ 0) :
    d2hC3 ρ = (18 / (Real.sqrt 3 * J) * ⟪v4 q2 (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2) (n2 * Real.sin (π / 4 + e2))
        (n2 * Real.cos (π / 4 + e2) / Real.sqrt 2),
        cvec (rhoE 3 J) Dh ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
          ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ - 2) / J ∧
    d4hC3 ρ = (18 / (Real.sqrt 3 * J) * ⟪v4 q4 (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2) (-(n4 * Real.cos (π / 4 + e4)))
        (n4 * Real.sin (π / 4 + e4) / Real.sqrt 2),
        cvec (rhoE 3 J) Dh ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
          ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ - 2) / J := by
  have hs : 0 < 1 + 2 * β ^ 2 + γ ^ 2 := by positivity
  have hJ0 : J ≠ 0 := hJ.ne'
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hσ : 2 * β ^ 2 / (1 + 2 * β ^ 2 + γ ^ 2) = ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 * (2 * β ^ 2) := by
    rw [rpow_neg_half_sq hs]; ring
  have hrho : rhoE 3 J = (1 + J ^ 2 * PyN3.u_rho ρ) / J := by rw [← hR, hRho]; field_simp
  have hN1' : (1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) = 1 + J ^ 2 * PyN3.u_N ρ := by rw [← hN1, hn]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβ : β = J ^ 2 * (Real.sqrt 3 / 9 * (1 + J ^ 2 * PyN3.u_beta ρ)) := by
    rw [← hb0, ← hb, hbeta]; field_simp
  have hγ : γ = J ^ 3 * PyN3.gamJ3 ρ := by rw [hg]; field_simp
  rw [(cvec_deep (rhoE 3 J) β γ).2, hσ, hN1', hrho, v4_smul, inner_v4, inner_v4, mcos_div3 n2 e2, msin_div3 n4 e4,
    sin_pi43' e2, cos_pi43' e4]
  simp only [d2hC3, d4hC3, PyN3.bx_d2h, PyN3.bx_d4h, PyN3.inner_h2, PyN3.inner_h4, PyN3.x640, PyN3.x646, PyN3.x652,
    PyN3.x658, PyN3.x673, PyN3.x679, PyN3.x685, PyN3.x691, PyN3.u_sigh, PyN3.Php, PyN3.nu2, PyN3.nu4, PyN3.small_h2,
    PyN3.small_h4, PyN3.pref0, PyN3.sigh_w2, PyN3.cq, hρ.e0, hρ.e1, hx.x10, hx.x11, hx.x12, hx.x13, hx.x14, hx.x15,
    hx.x20, hx.x21, hR, hn, hb, hb0, hg, sin_pi43', cos_pi43']
  rw [hβ]
  have hden2 : J ^ 2 * 272188377807 + γ * 1000000000000 ≠ 0 := by
    intro h0; apply hden; linear_combination h0 / 1000000000000
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring


/-- â_3 = 0 for the type h (ψ_3 = e_-) -/
theorem a3h_zero3 (ρ β γ : ℝ) :
    ⟪v4 0 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)), cvec ρ Dh ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)
      ((1 + 2 * β ^ 2 + γ ^ 2) ^ (-(1 : ℝ) / 2) • v4 1 β γ β)⟫_ℝ = 0 := by
  rw [(cvec_deep ρ β γ).2, v4_smul, inner_v4]; ring

set_option maxHeartbeats 2000000 in
/-- Lemma A.3(a), type h, from the named box hypotheses: δ_2/J ∈ [-0.17902, -0.17670], δ_4/J ∈ [0.17454, 0.17685] -/
theorem delta_h_box3 (hd2h : BoxD2hN3) (hd4h : BoxD4hN3) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) {t zp zm : ℝ}
    (ht : t ∈ Set.Icc (dE 3 J) (dE 3 J + 2 * (aE 3 J ^ 2 + bE 3 J ^ 2)))
    (htfix : phi1 (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J * hPE 3 J) (kapE 3 J * omE 3 J) (kapE 3 J * h1E 3 J) t = t)
    (hzp : zp ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J)))
    (hzm : zm ∈ Set.Icc (kapE 3 J * (1 - 3 / 5 * J)) (kapE 3 J * (1 + 3 / 5 * J))) :
    -(21546 / 100000) * J ≤ 18 / (Real.sqrt 3 * J) * ⟪v4 (x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2)
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.sin (thZ3 J zp))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2),
      cvec (rhoE 3 J) Dh ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
        ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 2 ∧
    18 / (Real.sqrt 3 * J) * ⟪v4 (x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2)
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.sin (thZ3 J zp))
        (1 / Real.sqrt (1 + x0P3 J zp ^ 2) * Real.cos (thZ3 J zp) / Real.sqrt 2),
      cvec (rhoE 3 J) Dh ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
        ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 2 ≤ -(21203 / 100000) * J ∧
    20881 / 100000 * J ≤ 18 / (Real.sqrt 3 * J) * ⟪v4 (x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2)
        (-(1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.cos (thZ3 J zm)))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2),
      cvec (rhoE 3 J) Dh ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
        ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 2 ∧
    18 / (Real.sqrt 3 * J) * ⟪v4 (x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2)
        (-(1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.cos (thZ3 J zm)))
        (1 / Real.sqrt (1 + x0M3 J zm ^ 2) * Real.sin (thZ3 J zm) / Real.sqrt 2),
      cvec (rhoE 3 J) Dh ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))
        ((1 + 2 * (x1T3 J t / Real.sqrt 2) ^ 2 + x2T3 J t ^ 2) ^ (-(1 : ℝ) / 2) •
          v4 1 (x1T3 J t / Real.sqrt 2) (x2T3 J t) (x1T3 J t / Real.sqrt 2))⟫_ℝ - 2 ≤ 21223 / 100000 * J := by
  have h := rg3 hJ hJ1
  have hJ0 : J ≠ 0 := hJ.ne'
  have hJ2 : 0 < J ^ 2 := by positivity
  set e2 := epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zp) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zp)
    (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zp) with he2
  set e4 := epsA (sP (dE 3 J) (aE 3 J) (kapE 3 J) (hPE 3 J) zm) (sQ (dE 3 J) (aE 3 J) (bE 3 J) (kapE 3 J) (omE 3 J) zm)
    (sS (dE 3 J) (bE 3 J) (kapE 3 J) (h1E 3 J) zm) with he4
  have hth2 : thZ3 J zp = π / 4 + e2 := rfl
  have hth4 : thZ3 J zm = π / 4 + e4 := rfl
  obtain ⟨s2l, s2u, c2l, c2u⟩ := sc_box3 hJ hJ1 (eps_box3 hJ hJ1 hzp)
  obtain ⟨s4l, s4u, c4l, c4u⟩ := sc_box3 hJ hJ1 (eps_box3 hJ hJ1 hzm)
  set q2 := x0P3 J zp / Real.sqrt (1 + x0P3 J zp ^ 2) with hq2
  set q4 := x0M3 J zm / Real.sqrt (1 + x0M3 J zm ^ 2) with hq4
  set n2 := 1 / Real.sqrt (1 + x0P3 J zp ^ 2) with hn2
  set n4 := 1 / Real.sqrt (1 + x0M3 J zm ^ 2) with hn4
  have c1 := Real.cos_sq_add_sin_sq (thZ3 J zp)
  have c2 : Real.sin (thZ3 J zm) ^ 2 + (-Real.cos (thZ3 J zm)) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  have hp2 : |q2| ≤ 272188377807 / 1000000000000 * J ^ 2 := (h.psi0_nu hzp c1).1
  have hp4 : |q4| ≤ 272188377807 / 1000000000000 * J ^ 2 := (h.psi0_nu hzm c2).1
  have hnu2 : Real.sqrt (1 - q2 ^ 2) = n2 := sqrt_one_sub_div _
  have hnu4 : Real.sqrt (1 - q4 ^ 2) = n4 := sqrt_one_sub_div _
  have hp2' : |q2| ≤ ((272188377807 / 1000000000000 : ℚ) : ℝ) * J ^ 2 := by push_cast; linarith
  have hp4' : |q4| ≤ ((272188377807 / 1000000000000 : ℚ) : ℝ) * J ^ 2 := by push_cast; linarith
  obtain ⟨v2l, v2u⟩ := G2Num.WeakW2cN3.nuJ_range hJ hJ1 hp2'
  obtain ⟨v4l, v4u⟩ := G2Num.WeakW2cN3.nuJ_range hJ hJ1 hp4'
  rw [hnu2] at v2l v2u
  rw [hnu4] at v4l v4u
  -- γ, ν bounds for the unknown-sign factors t5, t6
  have hγ0 : 0 < x2T3 J t := by
    have := (h.gamma_bounds ht).1; have : 0 < Real.sqrt 3 / 27 * J ^ 3 * (9998 / 10000) := by positivity
    unfold x2T3; linarith
  have hn2p : 0 < n2 := by rw [hn2]; positivity
  have hn4p : 0 < n4 := by rw [hn4]; positivity
  have hn2le : n2 ≤ 1 := by
    rw [hn2, div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (x0P3 J zp)])
  have hn4le : n4 ≤ 1 := by
    rw [hn4, div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (x0M3 J zm)])
  have hden : J ^ 2 * (272188377807 / 1000000000000) + x2T3 J t ≠ 0 := by positivity
  set t5 := -(q2 + x2T3 J t * (n2 * Real.sin (π / 4 + e2))) / (J ^ 2 * (272188377807 / 1000000000000) + x2T3 J t) with ht5
  set t6 := -(q4 - x2T3 J t * (n4 * Real.cos (π / 4 + e4))) / (J ^ 2 * (272188377807 / 1000000000000) + x2T3 J t) with ht6
  have ht5b : -1 ≤ t5 ∧ t5 ≤ 1 := by
    rw [ht5, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < J ^ 2 * (272188377807 / 1000000000000) + x2T3 J t), div_le_one (by positivity),
      abs_neg]
    have hs : |n2 * Real.sin (π / 4 + e2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hn2p]; nlinarith [Real.abs_sin_le_one (π / 4 + e2), abs_nonneg (Real.sin (π / 4 + e2))]
    have := abs_add_le q2 (x2T3 J t * (n2 * Real.sin (π / 4 + e2)))
    rw [abs_mul, abs_of_pos hγ0] at this
    nlinarith
  have ht6b : -1 ≤ t6 ∧ t6 ≤ 1 := by
    rw [ht6, ← abs_le, abs_div, abs_of_pos (by positivity : (0:ℝ) < J ^ 2 * (272188377807 / 1000000000000) + x2T3 J t), div_le_one (by positivity),
      abs_neg]
    have hs : |n4 * Real.cos (π / 4 + e4)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hn4p]; nlinarith [Real.abs_cos_le_one (π / 4 + e4), abs_nonneg (Real.cos (π / 4 + e4))]
    have := abs_sub q4 (x2T3 J t * (n4 * Real.cos (π / 4 + e4)))
    rw [abs_mul, abs_of_pos hγ0] at this
    nlinarith
  -- μ_1 and the value lemmas
  set m := (t - 1) / J ^ 2 with hm
  obtain ⟨ml, mu⟩ := mu1_box3 hJ hJ1 ht htfix
  have hD : (t - kapE 3 J * hPE 3 J) * (t - kapE 3 J * h1E 3 J) - (kapE 3 J * omE 3 J) ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (h.D_pos ht.1)).ne'
  have hρ : EnvOK3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m, Real.sin e2 / J, Real.sin e4 / J,
      (Real.cos e2 - 1) / J ^ 2, (Real.cos e4 - 1) / J ^ 2, (n2 - 1) / J ^ 2, (n4 - 1) / J ^ 2, 0, 0, 0, 0, t5, t6, 0, 0]
      J 0 m := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx : EnvX3 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m, Real.sin e2 / J, Real.sin e4 / J,
      (Real.cos e2 - 1) / J ^ 2, (Real.cos e4 - 1) / J ^ 2, (n2 - 1) / J ^ 2, (n4 - 1) / J ^ 2, 0, 0, 0, 0, t5, t6, 0, 0]
      (Real.sin e2 / J) (Real.sin e4 / J) ((Real.cos e2 - 1) / J ^ 2) ((Real.cos e4 - 1) / J ^ 2)
      ((n2 - 1) / J ^ 2) ((n4 - 1) / J ^ 2) 0 0 0 0 t5 t6 0 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmu0 : PyN3.mu1 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, 0, 0, m, Real.sin e2 / J, Real.sin e4 / J,
      (Real.cos e2 - 1) / J ^ 2, (Real.cos e4 - 1) / J ^ 2, (n2 - 1) / J ^ 2, (n4 - 1) / J ^ 2, 0, 0, 0, 0, t5, t6, 0, 0] ≠ 0 := by
    rw [v3_mu1 hρ hJ hJ1]; positivity
  have hdet0 := v3_det hρ hJ hJ1 (t := t) rfl
  have key := d24_h_eq3 hJ hρ hx (v3_urho hρ hJ hJ1) (v3_Jrho hρ hJ hJ1) (v3_uN hρ hJ hJ1) (v3_N1 hρ hJ hJ1 rfl hD)
    (v3_ubeta hρ hJ hJ1 hmu0 (by rw [hdet0]; exact hD)) (v3_betaw hρ hJ hJ1 rfl hD) (v3_gamJ3 hρ hJ hJ1 rfl hD)
    (v3_beta0 hρ hJ hJ1) hden
  push_cast at s2l s2u s4l s4u c2l c2u c4l c4u v2l v2u v4l v4u
  have hb2 := hd2h J 0 0 m _ _ _ _ _ _ 0 0 0 0 t5 t6 0 0 hJ.le hJ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨ml, mu⟩ ⟨s2l, s2u⟩ ⟨s4l, s4u⟩ ⟨by linarith [c2l], c2u⟩ ⟨by linarith [c4l], c4u⟩ ⟨by linarith [v2l], v2u⟩ ⟨by linarith [v4l], v4u⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ht5b ht6b ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hb4 := hd4h J 0 0 m _ _ _ _ _ _ 0 0 0 0 t5 t6 0 0 hJ.le hJ1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨ml, mu⟩ ⟨s2l, s2u⟩ ⟨s4l, s4u⟩ ⟨by linarith [c2l], c2u⟩ ⟨by linarith [c4l], c4u⟩ ⟨by linarith [v2l], v2u⟩ ⟨by linarith [v4l], v4u⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ht5b ht6b ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  rw [key.1] at hb2
  rw [key.2] at hb4
  obtain ⟨b2l, b2u⟩ := hb2
  obtain ⟨b4l, b4u⟩ := hb4
  rw [le_div_iff₀ hJ] at b2l b4l
  rw [div_le_iff₀ hJ] at b2u b4u
  rw [hth2, hth4]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end G2S1W
