/-
G2Num.WeakA2N3 (generated 3): kernel-only boxes for the scalar constants of Appendix A, §A.2
("Scalar and level bounds", tex l.2756-2776) at N = 3, for every J in [0, 1/100]. Inputs: J, w = J², the five remainders of
G2Num.WeakN3, the second remainders K0rr = ser N 2 4, K1rrr = ser N 3 5, M2rr = ser N 3 4, M3rr = ser N 3 3, and
E2 = eser 2 (2J). The paper-facing statements are in G2Num.WeakA2PaperN3.
-/
import G2Num.WeakN3
import G2Num.Series2

set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 100000

namespace G2Num.WeakA2N3

open G2Num G2Num.WeakN3

theorem K0rr_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 120) : ℚ) : ℝ) ≤ ser 3 2 4 (J ^ 2) ∧ ser 3 2 4 (J ^ 2) ≤ ((((2835693142651462111532377589620583211 : ℚ) / 340282366920938463463374607431768211456) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 2 4 8 (1 / 10000) ((1 : ℚ) / 120) ((2835693142651462111532377589620583211 : ℚ) / 340282366920938463463374607431768211456) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem K1rrr_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 840) : ℚ) : ℝ) ≤ ser 3 3 5 (J ^ 2) ∧ ser 3 3 5 (J ^ 2) ≤ ((((101274701510174369496252337340938245 : ℚ) / 85070591730234615865843651857942052864) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 3 5 8 (1 / 10000) ((1 : ℚ) / 840) ((101274701510174369496252337340938245 : ℚ) / 85070591730234615865843651857942052864) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem M2rr_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 168) : ℚ) : ℝ) ≤ ser 3 3 4 (J ^ 2) ∧ ser 3 3 4 (J ^ 2) ≤ ((((506373882642516788890589722723269313 : ℚ) / 85070591730234615865843651857942052864) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 3 4 8 (1 / 10000) ((1 : ℚ) / 168) ((506373882642516788890589722723269313 : ℚ) / 85070591730234615865843651857942052864) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem M3rr_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 42) : ℚ) : ℝ) ≤ ser 3 3 3 (J ^ 2) ∧ ser 3 3 3 (J ^ 2) ≤ ((((4050996312426573415019459832800947441 : ℚ) / 170141183460469231731687303715884105728) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 3 3 8 (1 / 10000) ((1 : ℚ) / 42) ((4050996312426573415019459832800947441 : ℚ) / 170141183460469231731687303715884105728) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem E2_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 2) : ℚ) : ℝ) ≤ eser 2 (2 * J) ∧ eser 2 (2 * J) ≤ ((((2676268002359068766202449358735982723 : ℚ) / 5316911983139663491615228241121378304) : ℚ) : ℝ) :=
  eser_encl 2 12 (1 / 50) ((1 : ℚ) / 2) ((2676268002359068766202449358735982723 : ℚ) / 5316911983139663491615228241121378304) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by linarith) (by push_cast; linarith)

/-- the input intervals: J, w, K0r, K1r, K1rr, M2r, M3r, K0rr, K1rrr, M2rr, M3rr, E2 -/
def σ12 : List DI := [DI.ofQ P (0 : ℚ) ((1 : ℚ) / 100), DI.ofQ P (0 : ℚ) ((1 : ℚ) / 10000), DI.ofQ P ((1 : ℚ) / 6) ((56714011389470675723440254476386997301 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P ((1 : ℚ) / 3) ((28357147479730053085769180459782734135 : ℚ) / 85070591730234615865843651857942052864), DI.ofQ P ((1 : ℚ) / 30) ((177231032404873221643650292947820991 : ℚ) / 5316911983139663491615228241121378304), DI.ofQ P ((1 : ℚ) / 10) ((17014219620823451676526508489532955227 : ℚ) / 170141183460469231731687303715884105728), DI.ofQ P ((1 : ℚ) / 5) ((68057283583450178007357925378320202481 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P ((1 : ℚ) / 120) ((2835693142651462111532377589620583211 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P ((1 : ℚ) / 840) ((101274701510174369496252337340938245 : ℚ) / 85070591730234615865843651857942052864), DI.ofQ P ((1 : ℚ) / 168) ((506373882642516788890589722723269313 : ℚ) / 85070591730234615865843651857942052864), DI.ofQ P ((1 : ℚ) / 42) ((4050996312426573415019459832800947441 : ℚ) / 170141183460469231731687303715884105728), DI.ofQ P ((1 : ℚ) / 2) ((2676268002359068766202449358735982723 : ℚ) / 5316911983139663491615228241121378304)]

/-- the real environment of the boxes -/
noncomputable def ρ12 (J : ℝ) : List ℝ := [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, ser 3 2 4 (J ^ 2), ser 3 3 5 (J ^ 2), ser 3 3 4 (J ^ 2), ser 3 3 3 (J ^ 2), eser 2 (2 * J)]

theorem env12 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) : EnvOK P σ12 (ρ12 J) := by
  obtain ⟨K0r_l, K0r_u⟩ := K0r_encl h0 h1
  obtain ⟨K1r_l, K1r_u⟩ := K1r_encl h0 h1
  obtain ⟨K1rr_l, K1rr_u⟩ := K1rr_encl h0 h1
  obtain ⟨M2r_l, M2r_u⟩ := M2r_encl h0 h1
  obtain ⟨M3r_l, M3r_u⟩ := M3r_encl h0 h1
  obtain ⟨K0rr_l, K0rr_u⟩ := K0rr_encl h0 h1
  obtain ⟨K1rrr_l, K1rrr_u⟩ := K1rrr_encl h0 h1
  obtain ⟨M2rr_l, M2rr_u⟩ := M2rr_encl h0 h1
  obtain ⟨M3rr_l, M3rr_u⟩ := M3rr_encl h0 h1
  obtain ⟨E2_l, E2_u⟩ := E2_encl h0 h1
  exact .cons (mem_J P h0 h1) (.cons (mem_w P h0 h1) (.cons (DI.mem_ofQ K0r_l K0r_u) (.cons (DI.mem_ofQ K1r_l K1r_u) (.cons (DI.mem_ofQ K1rr_l K1rr_u) (.cons (DI.mem_ofQ M2r_l M2r_u) (.cons (DI.mem_ofQ M3r_l M3r_u) (.cons (DI.mem_ofQ K0rr_l K0rr_u) (.cons (DI.mem_ofQ K1rrr_l K1rrr_u) (.cons (DI.mem_ofQ M2rr_l M2rr_u) (.cons (DI.mem_ofQ M3rr_l M3rr_u) (.cons (DI.mem_ofQ E2_l E2_u) .nil)))))))))))

/-- (J rho - 1 - (-2/15) J²)/J⁴ = P2/(K1r k0), rho = m2/k1 - k1/k0; DAG of 58 nodes, 2 shared -/
def e_rho_R : Ex :=
  (.lett (.pow (.var 1) 3)
    (.lett (.sq (.var 2))
    (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.cst (1) 1350) (.var 11)) (.mul (.cst (-1) 1) (.var 10))) (.mul (.cst (-1) 2700) (.var 3))) (.mul (.mul (.cst (-1) 1) (.sq (.var 10))) (.var 1))) (.mul (.mul (.cst (-7) 10) (.var 10)) (.var 3))) (.mul (.mul (.cst (-2) 45) (.var 10)) (.var 0))) (.mul (.mul (.cst (1) 6) (.var 11)) (.var 3))) (.mul (.mul (.cst (1) 9) (.var 9)) (.var 3))) (.mul (.mul (.cst (1) 225) (.var 9)) (.var 0))) (.mul (.mul (.var 9) (.var 11)) (.var 0))) (.mul (.mul (.mul (.cst (-1) 1) (.var 9)) (.var 10)) (.var 0))) (.mul (.mul (.mul (.cst (2) 15) (.var 9)) (.var 10)) (.var 1))) (.inv (.mul (.var 5) (.add (.cst (1) 1) (.mul (.var 3) (.var 4))))))))

theorem box_rho_R {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((16507 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_rho_R.eval (ρ12 J) ∧ e_rho_R.eval (ρ12 J) ≤ ((((16509 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- (k0³ - 1)/J²; DAG of 12 nodes, 0 shared -/
def e_kappa0 : Ex :=
  (.mul (.var 2) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 1)) (.var 2))) (.mul (.sq (.var 1)) (.sq (.var 2)))))

theorem box_kappa0 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((499999 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_kappa0.eval (ρ12 J) ∧ e_kappa0.eval (ρ12 J) ≤ ((((500011 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- (9 k1² k0/J² - 1)/J²; DAG of 58 nodes, 4 shared -/
def e_kappa1_R1 : Ex :=
  (.lett (.sq (.var 1))
    (.lett (.sq (.var 9))
    (.lett (.pow (.var 3) 3)
    (.lett (.pow (.var 4) 4)
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.cst (11) 30) (.mul (.cst (1) 600) (.var 3))) (.mul (.cst (13) 300) (.var 5))) (.mul (.var 11) (.var 5))) (.mul (.mul (.cst (6) 1) (.var 12)) (.var 5))) (.mul (.mul (.cst (9) 1) (.var 2)) (.var 1))) (.mul (.mul (.cst (1) 5) (.var 11)) (.var 3))) (.mul (.mul (.cst (1) 10) (.var 12)) (.var 1))) (.mul (.mul (.cst (1) 100) (.var 11)) (.var 1))) (.mul (.mul (.cst (3) 2) (.var 2)) (.var 0))) (.mul (.mul (.cst (8) 5) (.var 12)) (.var 3))) (.mul (.mul (.mul (.cst (6) 1) (.var 11)) (.var 12)) (.var 1))) (.mul (.mul (.mul (.cst (9) 1) (.var 11)) (.var 2)) (.pow (.var 5) 5))) (.mul (.mul (.mul (.cst (3) 5) (.var 11)) (.var 12)) (.var 0)))))))

theorem box_kappa1_R1 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((183333 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_kappa1_R1.eval (ρ12 J) ∧ e_kappa1_R1.eval (ρ12 J) ≤ ((((366673 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- (k1² k2/(J⁴ 1/135) - 1)/J²; DAG of 76 nodes, 4 shared -/
def e_kappa2_R1 : Ex :=
  (.lett (.sq (.var 8))
    (.lett (.pow (.var 2) 3)
    (.lett (.sq (.var 3))
    (.lett (.pow (.var 4) 4)
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.cst (1) 5) (.mul (.cst (-15) 2) (.var 11))) (.mul (.cst (1) 100) (.var 5))) (.mul (.cst (45) 2) (.var 13))) (.mul (.mul (.cst (6) 1) (.var 12)) (.var 5))) (.mul (.mul (.cst (9) 1) (.var 3)) (.var 2))) (.mul (.mul (.cst (-3) 2) (.var 11)) (.var 5))) (.mul (.mul (.cst (-3) 40) (.var 11)) (.var 1))) (.mul (.mul (.cst (3) 5) (.var 12)) (.var 1))) (.mul (.mul (.cst (9) 2) (.var 13)) (.var 5))) (.mul (.mul (.cst (9) 40) (.var 13)) (.var 1))) (.mul (.mul (.mul (.cst (-45) 1) (.var 11)) (.var 12)) (.var 1))) (.mul (.mul (.mul (.cst (135) 1) (.var 12)) (.var 13)) (.var 1))) (.mul (.mul (.mul (.cst (-135) 2) (.var 11)) (.var 3)) (.var 0))) (.mul (.mul (.mul (.cst (-9) 2) (.var 11)) (.var 12)) (.var 2))) (.mul (.mul (.mul (.cst (27) 2) (.var 12)) (.var 13)) (.var 2))) (.mul (.mul (.mul (.cst (405) 2) (.var 13)) (.var 3)) (.var 0)))))))

theorem box_kappa2_R1 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (((0 : ℚ) : ℚ) : ℝ) ≤ e_kappa2_R1.eval (ρ12 J) ∧ e_kappa2_R1.eval (ρ12 J) ≤ ((((3 : ℚ) / 10) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- (k2/J² - 1/15)/J² = (N M2rr - K0rr)/(N - 1); DAG of 7 nodes, 0 shared -/
def e_k2_R : Ex :=
  (.mul (.sub (.mul (.cst (3) 1) (.var 9)) (.var 7)) (.cst (1) 2))

theorem box_k2_R {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((4761 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_k2_R.eval (ρ12 J) ∧ e_k2_R.eval (ρ12 J) ≤ ((((2381 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- e^{2J} k1² k2 / J⁴; DAG of 22 nodes, 0 shared -/
def e_tau : Ex :=
  (.mul (.mul (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.var 0))) (.mul (.mul (.cst (4) 1) (.var 1)) (.var 11))) (.sq (.var 3))) (.mul (.sub (.mul (.cst (3) 1) (.var 5)) (.var 2)) (.cst (1) 2)))

theorem box_tau {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((7407 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_tau.eval (ρ12 J) ∧ e_tau.eval (ρ12 J) ≤ ((((1 : ℚ) / 132) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- (rho2 sqrt(kappa0 kappa2))² / J⁸; DAG of 21 nodes, 0 shared -/
def e_c0sq : Ex :=
  (.mul (.mul (.mul (.mul (.cst (16) 1) (.sq (.var 11))) (.pow (.add (.cst (1) 1) (.mul (.var 1) (.var 2))) 3)) (.sq (.var 3))) (.mul (.sub (.mul (.cst (3) 1) (.var 5)) (.var 2)) (.cst (1) 2)))

theorem box_c0sq {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((29629 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_c0sq.eval (ρ12 J) ∧ e_c0sq.eval (ρ12 J) ≤ ((((30031 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

/-- ((2J + rho2) sqrt(kappa1 kappa2))² / J⁸; DAG of 26 nodes, 0 shared -/
def e_c1sq : Ex :=
  (.mul (.mul (.sq (.add (.cst (2) 1) (.mul (.mul (.cst (4) 1) (.var 0)) (.var 11)))) (.mul (.sq (.var 3)) (.add (.cst (1) 1) (.mul (.var 1) (.var 2))))) (.mul (.sq (.var 3)) (.mul (.sub (.mul (.cst (3) 1) (.var 5)) (.var 2)) (.cst (1) 2))))

theorem box_c1sq {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((823 : ℚ) / 250000) : ℚ) : ℝ) ≤ e_c1sq.eval (ρ12 J) ∧ e_c1sq.eval (ρ12 J) ≤ ((((21 : ℚ) / 6250) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env12 h0 h1) (by decide +kernel)

end G2Num.WeakA2N3
