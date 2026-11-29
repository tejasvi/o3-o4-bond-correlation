/-
G2Num.WeakW2cN3 (generated 3): the W2c boxes of the weak-coupling enclosures at N = 3
(records/weak_coupling/enclosures.py, blocks Lemma 5.1-5.3; paper Appendix A, Lemmas A.2 and A.3), for every J in [0, 1/100],
in the style of G2Num.WeakN3 (one Boolean check each, decide +kernel, and `Ex.checkInQ_sound`). The formulas are those of
enclosures.py up to names. Boxes on env10 (inputs of WeakN3.env10) and boxes on env24, whose 14 extra inputs are the interval
shortcuts of enclosures.py made explicit: S2, S4 = sin(eps_k)/J, C2, C4 = (cos eps_k - 1)/J², V2, V4 = (nu_k - 1)/J² (k = 2, 4),
t1..t8 ∈ [-1, 1] for its eight I(-1, 1) factors (t1: the cos eps_2 - cos eps_4 term, t2: the nu_2 - nu_4 term of (delta2 - delta4),
t3, t4: psi_2(0) - psi_4(0) in delta2 - delta4 and in delta2 + delta4, t5, t6: the small terms of delta2^h and delta4^h, t7, t8:
psi_k(0) in the a - t
differences). Their ranges come from box_t2e and box_psi0w through G2Num.WeakW2cHand (eps_of_t2e, sinJ_range, cosJ_range,
nuJ_range below). b and bb are the reflections of a and t. The links from these real quantities to the eigen-data of the
four-state block are the glue lemmas of S4(d) (W2c).
-/
import G2Num.WeakN3
import G2Num.WeakW2cHand

set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 100000

namespace G2Num.WeakW2cN3

open G2Num G2Num.WeakN3

/-- the 24 input intervals: those of WeakN3.σ10, then S2, S4 ∈ [106021206181/1000000000000, 106114260313/1000000000000], C2, C4 ∈ [-5630118121/1000000000000, 0], V2, V4 ∈ [-1852163/250000000000, 0], t1..t8 ∈ [-1, 1] -/
def σ24 : List DI := [DI.ofQ P 0 (1 / 100), DI.ofQ P 0 (1 / 10000), DI.ofQ P ((1 : ℚ) / 6) ((56714011389470675723440254476386997301 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P ((1 : ℚ) / 3) ((28357147479730053085769180459782734135 : ℚ) / 85070591730234615865843651857942052864), DI.ofQ P ((1 : ℚ) / 30) ((177231032404873221643650292947820991 : ℚ) / 5316911983139663491615228241121378304), DI.ofQ P ((1 : ℚ) / 10) ((17014219620823451676526508489532955227 : ℚ) / 170141183460469231731687303715884105728), DI.ofQ P ((1 : ℚ) / 5) ((68057283583450178007357925378320202481 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P ((833333 : ℚ) / 1000000) ((833373 : ℚ) / 1000000), DI.ofQ P ((106021206181 : ℚ) / 1000000000000) ((106114260313 : ℚ) / 1000000000000), DI.ofQ P ((106021206181 : ℚ) / 1000000000000) ((106114260313 : ℚ) / 1000000000000), DI.ofQ P ((-5630118121 : ℚ) / 1000000000000) 0, DI.ofQ P ((-5630118121 : ℚ) / 1000000000000) 0, DI.ofQ P ((-1852163 : ℚ) / 250000000000) 0, DI.ofQ P ((-1852163 : ℚ) / 250000000000) 0, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P (-1) 1]

theorem env24 {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    EnvOK P σ24 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] := by
  obtain ⟨K0r_l, K0r_u⟩ := K0r_encl h0 h1
  obtain ⟨K1r_l, K1r_u⟩ := K1r_encl h0 h1
  obtain ⟨K1rr_l, K1rr_u⟩ := K1rr_encl h0 h1
  obtain ⟨M2r_l, M2r_u⟩ := M2r_encl h0 h1
  obtain ⟨M3r_l, M3r_u⟩ := M3r_encl h0 h1
  exact .cons (mem_J P h0 h1) (.cons (mem_w P h0 h1) (.cons (DI.mem_ofQ K0r_l K0r_u) (.cons (DI.mem_ofQ K1r_l K1r_u) (.cons (DI.mem_ofQ K1rr_l K1rr_u) (.cons (DI.mem_ofQ M2r_l M2r_u) (.cons (DI.mem_ofQ M3r_l M3r_u) (.cons (mem_unit P hz) (.cons (mem_unit P hz') (.cons (DI.mem_ofQ hm.1 hm.2) (.cons (DI.mem_ofQ hS2.1 hS2.2) (.cons (DI.mem_ofQ hS4.1 hS4.2) (.cons (DI.mem_ofQ hC2.1 hC2.2) (.cons (DI.mem_ofQ hC4.1 hC4.2) (.cons (DI.mem_ofQ hV2.1 hV2.2) (.cons (DI.mem_ofQ hV4.1 hV4.2) (.cons (mem_unit P ht1) (.cons (mem_unit P ht2) (.cons (mem_unit P ht3) (.cons (mem_unit P ht4) (.cons (mem_unit P ht5) (.cons (mem_unit P ht6) (.cons (mem_unit P ht7) (.cons (mem_unit P ht8) .nil)))))))))))))))))))))))

/-- Lemma A.2(b): (mu4^ - 1)/J (mu4^ >= 1 - 0.36J at N = 4) (enclosures.py: "(mu4^ - 1)/J"); DAG of 107 nodes, 7 shared -/
def e_mu4J : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.pow (.var 0) 5) (.mul (.mul (.var 2) (.mul (.sq (.var 4)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 1)) (.var 8)))))
    (.lett (.sub (.add (.add (.add (.var 4) (.mul (.cst (3) 1) (.var 7))) (.mul (.mul (.mul (.cst (3) 1) (.var 3)) (.var 4)) (.var 7))) (.mul (.cst (3) 1) (.sq (.var 5)))) (.mul (.mul (.mul (.cst (6) 1) (.pow (.var 1) 5)) (.sq (.var 5))) (.inv (.var 0))))
    (.lett (.mul (.sub (.var 5) (.var 8)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 9)) (.var 6)) (.cst (1) 2))
    (.lett (.sub (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 6) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0)))))) (.mul (.mul (.var 6) (.mul (.mul (.cst (3) 1) (.pow (.var 4) 3)) (.pow (.var 8) 4))) (.inv (.var 3))))
    (.lett (.sqrt (.cst (2) 1))
    (.sub (.mul (.mul (.var 7) (.add (.var 4) (.var 1))) (.cst (1) 2)) (.sqrt (.add (.sq (.mul (.mul (.var 7) (.sub (.var 1) (.var 4))) (.cst (1) 2))) (.sq (.sub (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 10)) (.add (.cst (1) 3) (.mul (.var 8) (.var 12)))) (.mul (.mul (.var 8) (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.pow (.var 6) 4)) (.pow (.var 10) 3))) (.inv (.var 5)))))))))))))))

theorem box_mu4J {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((-18857 : ℚ) / 40000) : ℚ) : ℝ) ≤ e_mu4J.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_mu4J.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((-93811 : ℚ) / 200000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(b): gap (mu3^ - mu4^)/J (>= 0.3516 at N = 4) (enclosures.py: "gap (mu3^ - mu4^)/J"); DAG of 121 nodes, 7 shared -/
def e_gap34 : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.pow (.var 0) 5) (.mul (.mul (.var 2) (.mul (.sq (.var 4)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 1)) (.var 8)))))
    (.lett (.sub (.add (.add (.add (.var 4) (.mul (.cst (3) 1) (.var 7))) (.mul (.mul (.mul (.cst (3) 1) (.var 3)) (.var 4)) (.var 7))) (.mul (.cst (3) 1) (.sq (.var 5)))) (.mul (.mul (.mul (.cst (6) 1) (.pow (.var 1) 5)) (.sq (.var 5))) (.inv (.var 0))))
    (.lett (.mul (.sub (.var 5) (.var 8)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 9)) (.var 6)) (.cst (1) 2))
    (.lett (.sub (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 6) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0)))))) (.mul (.mul (.var 6) (.mul (.mul (.cst (3) 1) (.pow (.var 4) 3)) (.pow (.var 8) 4))) (.inv (.var 3))))
    (.lett (.sqrt (.cst (2) 1))
    (.sub (.mul (.var 7) (.sub (.add (.add (.var 9) (.mul (.cst (3) 1) (.var 12))) (.mul (.mul (.mul (.cst (3) 1) (.var 8)) (.var 9)) (.var 12))) (.mul (.cst (3) 1) (.sq (.var 10))))) (.sub (.mul (.mul (.var 7) (.add (.var 4) (.var 1))) (.cst (1) 2)) (.sqrt (.add (.sq (.mul (.mul (.var 7) (.sub (.var 1) (.var 4))) (.cst (1) 2))) (.sq (.sub (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 10)) (.add (.cst (1) 3) (.mul (.var 8) (.var 12)))) (.mul (.mul (.var 8) (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.pow (.var 6) 4)) (.pow (.var 10) 3))) (.inv (.var 5))))))))))))))))

theorem box_gap34 {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((93811 : ℚ) / 200000) : ℚ) : ℝ) ≤ e_gap34.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_gap34.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((236379 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(c): tan(2 eps)/J = (s - p)/(2q) (12 decimals; feeds eps_of_t2e) (enclosures.py: "tan(2 eps)/J"); DAG of 99 nodes, 5 shared -/
def e_t2e : Ex :=
  (.lett (.mul (.sub (.var 2) (.var 5)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 4)))
    (.lett (.sub (.pow (.var 0) 5) (.mul (.mul (.var 4) (.mul (.sq (.var 6)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 3)) (.var 10)))))
    (.lett (.sqrt (.cst (2) 1))
    (.mul (.sub (.sub (.add (.add (.mul (.cst (6) 1) (.var 4)) (.mul (.cst (2) 1) (.var 3))) (.mul (.var 6) (.add (.add (.mul (.cst (9) 1) (.sq (.var 4))) (.mul (.mul (.cst (6) 1) (.var 4)) (.var 3))) (.mul (.cst (3) 1) (.sq (.var 3)))))) (.mul (.mul (.var 6) (.mul (.mul (.cst (3) 1) (.pow (.var 2) 3)) (.pow (.var 8) 4))) (.inv (.var 1)))) (.sub (.add (.add (.add (.var 7) (.mul (.cst (3) 1) (.var 10))) (.mul (.mul (.mul (.cst (3) 1) (.var 6)) (.var 7)) (.var 10))) (.mul (.cst (3) 1) (.sq (.var 8)))) (.mul (.mul (.mul (.cst (6) 1) (.pow (.var 2) 5)) (.sq (.var 8))) (.inv (.var 1))))) (.inv (.mul (.cst (2) 1) (.sub (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 8)) (.add (.cst (1) 3) (.mul (.var 6) (.var 10)))) (.mul (.mul (.var 6) (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.pow (.var 2) 4)) (.pow (.var 8) 3))) (.inv (.var 1))))))))))))

theorem box_t2e {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((212042770513 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ e_t2e.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_t2e.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((106114260313 : ℚ) / 500000000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(c): the bound sqrt(a^2 + b^2)/den of |psi_k(0)|/J^2 (12 decimals) (enclosures.py: "|psi_k(0)|/J^2 (k = 2, 4) <="); DAG of 39 nodes, 1 shared -/
def e_psi0w : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.mul (.sqrt (.add (.sq (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 0) 3)) (.sq (.var 4)))) (.mul (.sq (.var 1)) (.sq (.mul (.mul (.sqrt (.cst (3) 1)) (.sq (.var 0))) (.pow (.var 4) 3)))))) (.inv (.sub (.pow (.var 0) 5) (.mul (.mul (.var 2) (.mul (.sq (.var 4)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 1)) (.var 8))))))))

theorem box_psi0w {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((54428569507 : ℚ) / 200000000000) : ℚ) : ℝ) ≤ e_psi0w.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_psi0w.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((272188377807 : ℚ) / 1000000000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3: delta3/J for t (bb: the same with the sign of zeta) (enclosures.py: "delta3/J (t; bb: same with sign)"); DAG of 219 nodes, 23 shared -/
def e_d3 : Ex :=
  (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.sub (.mul (.sub (.var 7) (.var 6)) (.inv (.var 5))) (.mul (.var 5) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 4) (.var 12)))
    (.lett (.mul (.sq (.var 7)) (.var 2))
    (.lett (.mul (.var 6) (.var 0))
    (.lett (.mul (.sub (.var 8) (.var 11)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 12)) (.var 9)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 9) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 9) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 12)))
    (.lett (.mul (.mul (.mul (.var 9) (.cst (3) 1)) (.var 13)) (.add (.cst (1) 3) (.mul (.var 11) (.var 15))))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 10))) (.pow (.var 15) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 14) (.add (.add (.add (.var 15) (.mul (.cst (3) 1) (.var 18))) (.mul (.mul (.mul (.cst (3) 1) (.var 14)) (.var 15)) (.var 18))) (.mul (.cst (3) 1) (.sq (.var 16))))))
    (.lett (.mul (.var 14) (.var 3))
    (.lett (.sub (.mul (.sub (.var 11) (.mul (.var 9) (.var 1))) (.sub (.var 11) (.mul (.var 9) (.var 6)))) (.mul (.sq (.var 9)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 12) (.mul (.var 10) (.var 7))) (.var 6)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 11)) (.var 5)) (.var 3))) (.inv (.mul (.var 15) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 12)) (.var 6)) (.var 7)) (.mul (.sub (.var 13) (.mul (.var 11) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 19) (.var 1))))) (.sq (.mul (.mul (.var 19) (.var 18)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 20)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 20) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 21) (.var 17)))
    (.lett (.mul (.mul (.var 9) (.add (.mul (.sq (.var 24)) (.sub (.mul (.sub (.mul (.var 23) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 22)) (.var 23))) (.mul (.sq (.var 22)) (.sq (.var 23))))) (.var 30)) (.inv (.var 17))) (.mul (.mul (.mul (.neg (.pow (.var 19) 3)) (.var 16)) (.add (.add (.mul (.var 7) (.sub (.var 17) (.mul (.var 15) (.var 12)))) (.mul (.var 15) (.sq (.var 6)))) (.mul (.mul (.mul (.mul (.var 17) (.var 22)) (.var 10)) (.var 8)) (.inv (.var 11))))) (.inv (.mul (.var 17) (.var 5)))))) (.mul (.var 25) (.add (.var 24) (.cst (1) 3))))) (.inv (.mul (.var 9) (.cst (1) 9))))
    (.lett (.mul (.var 1) (.add (.cst (1) 1) (.mul (.var 23) (.var 2))))
    (.mul (.mul (.var 22) (.var 23)) (.add (.add (.add (.var 20) (.mul (.var 3) (.var 2))) (.mul (.var 1) (.var 0))) (.mul (.mul (.mul (.cst (-2) 1) (.var 24)) (.mul (.sq (.var 4)) (.add (.sq (.var 6)) (.mul (.var 24) (.sq (.var 5)))))) (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 24) (.var 1))))))))))))))))))))))))))))))

theorem box_d3 {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((-1101 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_d3.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_d3.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ (((0 : ℚ) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(b): f(0)/(gamma0^2 J^4), t0 - bb (end, deep) (enclosures.py: "t0 - bb (end, deep)"); DAG of 235 nodes, 24 shared -/
def e_f0_t0bb : Ex :=
  (.lett (.add (.cst (1) 3) (.mul (.var 1) (.var 5)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.sub (.mul (.var 1) (.inv (.var 5))) (.mul (.mul (.var 3) (.var 5)) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 4) (.var 12)))
    (.lett (.mul (.sq (.var 7)) (.var 2))
    (.lett (.mul (.var 6) (.var 0))
    (.lett (.mul (.sub (.var 8) (.var 11)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 12)) (.var 9)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 9) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 9) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 12)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 14)) (.var 10))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 11))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.sub (.mul (.sub (.var 11) (.mul (.var 9) (.var 0))) (.sub (.var 11) (.mul (.var 9) (.var 6)))) (.mul (.sq (.var 9)) (.sq (.mul (.var 15) (.var 3)))))
    (.lett (.mul (.add (.mul (.sub (.var 12) (.mul (.var 10) (.var 7))) (.var 6)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 11)) (.var 4)) (.var 2))) (.inv (.mul (.var 5) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 12)) (.var 5)) (.var 7)) (.mul (.sub (.var 13) (.mul (.var 11) (.var 2))) (.var 3))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 19) (.var 1))))) (.sq (.mul (.mul (.var 19) (.var 18)) (.var 0)))))))
    (.lett (.mul (.mul (.var 6) (.sq (.var 22))) (.inv (.sq (.var 17))))
    (.lett (.mul (.mul (.var 7) (.pow (.var 23) 3)) (.inv (.pow (.var 18) 3)))
    (.lett (.mul (.cst (1) 1) (.inv (.mul (.var 2) (.add (.add (.cst (1) 1) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 22)) (.var 22)) (.var 4)) (.var 1))) (.mul (.mul (.pow (.var 22) 3) (.var 3)) (.var 0))))))
    (.lett (.mul (.add (.mul (.var 5) (.var 2)) (.mul (.mul (.var 23) (.var 4)) (.var 1))) (.inv (.add (.add (.cst (1) 1) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 23)) (.var 23)) (.var 5)) (.var 2))) (.mul (.mul (.pow (.var 23) 3) (.var 4)) (.var 1)))))
    (.lett (.mul (.sq (.var 4)) (.add (.sq (.var 6)) (.mul (.var 24) (.sq (.var 5)))))
    (.mul (.add (.add (.add (.mul (.mul (.mul (.mul (.neg (.var 21)) (.var 2)) (.var 1)) (.mul (.mul (.neg (.var 21)) (.var 5)) (.var 0))) (.var 25)) (.mul (.mul (.mul (.mul (.mul (.var 21) (.var 2)) (.var 4)) (.sub (.cst (1) 1) (.mul (.mul (.var 25) (.var 25)) (.var 1)))) (.mul (.mul (.mul (.neg (.var 21)) (.var 5)) (.var 0)) (.var 7))) (.var 25))) (.mul (.mul (.mul (.mul (.var 21) (.var 2)) (.var 3)) (.sub (.cst (1) 1) (.mul (.mul (.var 25) (.var 25)) (.var 1)))) (.mul (.mul (.mul (.var 21) (.var 5)) (.var 6)) (.sub (.cst (1) 1) (.mul (.mul (.var 25) (.var 25)) (.var 0)))))) (.mul (.mul (.mul (.mul (.mul (.neg (.var 21)) (.var 2)) (.var 1)) (.var 4)) (.mul (.mul (.mul (.var 21) (.var 5)) (.var 7)) (.sub (.cst (1) 1) (.mul (.mul (.var 25) (.var 25)) (.var 0))))) (.var 25))) (.inv (.sq (.mul (.var 11) (.cst (1) 27)))))))))))))))))))))))))))))

theorem box_f0_t0bb {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((4997 : ℚ) / 5000) : ℚ) : ℝ) ≤ e_f0_t0bb.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_f0_t0bb.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((200063 : ℚ) / 200000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(b): f(0)/(gamma0^2 J^4), t0 - bb0 (both ends) (enclosures.py: "t0 - bb0 (both ends)"); DAG of 208 nodes, 26 shared -/
def e_f0_t0bb0 : Ex :=
  (.lett (.add (.cst (1) 3) (.mul (.var 1) (.var 5)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.sub (.mul (.var 1) (.inv (.var 5))) (.mul (.mul (.var 3) (.var 5)) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 4) (.var 12)))
    (.lett (.mul (.sq (.var 7)) (.var 2))
    (.lett (.mul (.var 6) (.var 0))
    (.lett (.mul (.sub (.var 8) (.var 11)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 12)) (.var 9)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 9) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 9) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 12)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 14)) (.var 10))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 11))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.sub (.mul (.sub (.var 11) (.mul (.var 9) (.var 0))) (.sub (.var 11) (.mul (.var 9) (.var 6)))) (.mul (.sq (.var 9)) (.sq (.mul (.var 15) (.var 3)))))
    (.lett (.mul (.add (.mul (.sub (.var 12) (.mul (.var 10) (.var 7))) (.var 6)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 11)) (.var 4)) (.var 2))) (.inv (.mul (.var 5) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 12)) (.var 5)) (.var 7)) (.mul (.sub (.var 13) (.mul (.var 11) (.var 2))) (.var 3))) (.inv (.var 1)))
    (.lett (.mul (.mul (.var 5) (.sq (.var 21))) (.inv (.sq (.var 16))))
    (.lett (.mul (.mul (.var 6) (.pow (.var 22) 3)) (.inv (.pow (.var 17) 3)))
    (.lett (.mul (.cst (1) 1) (.inv (.mul (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 21) (.var 3))))) (.sq (.mul (.mul (.var 21) (.var 20)) (.var 2))))))) (.add (.add (.cst (1) 1) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 21)) (.var 21)) (.var 3)) (.var 1))) (.mul (.mul (.pow (.var 21) 3) (.var 2)) (.var 0))))))
    (.lett (.mul (.add (.mul (.var 4) (.var 2)) (.mul (.mul (.var 22) (.var 3)) (.var 1))) (.inv (.add (.add (.cst (1) 1) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 22)) (.var 22)) (.var 4)) (.var 2))) (.mul (.mul (.pow (.var 22) 3) (.var 3)) (.var 1)))))
    (.lett (.mul (.mul (.neg (.var 19)) (.var 1)) (.var 0))
    (.lett (.mul (.mul (.mul (.var 20) (.var 2)) (.var 4)) (.sub (.cst (1) 1) (.mul (.mul (.var 24) (.var 24)) (.var 1))))
    (.lett (.mul (.mul (.mul (.neg (.var 21)) (.var 3)) (.var 2)) (.var 5))
    (.lett (.mul (.mul (.mul (.var 22) (.var 4)) (.var 5)) (.sub (.cst (1) 1) (.mul (.mul (.var 26) (.var 26)) (.var 3))))
    (.mul (.add (.add (.add (.mul (.mul (.var 3) (.var 3)) (.var 27)) (.mul (.mul (.var 2) (.var 1)) (.var 27))) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 2)) (.var 27))) (.inv (.sq (.mul (.var 13) (.cst (1) 27)))))))))))))))))))))))))))))))

theorem box_f0_t0bb0 {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((4997 : ℚ) / 5000) : ℚ) : ℝ) ≤ e_f0_t0bb0.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_f0_t0bb0.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((500077 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(b): f(0)/(gamma0^2 J^4), a - bb (deep) (enclosures.py: "a - bb (deep)"); DAG of 496 nodes, 28 shared -/
def e_f0_abb : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 9)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.mul (.sq (.var 5)) (.var 0))
    (.lett (.mul (.var 4) (.var 0))
    (.lett (.mul (.sub (.var 6) (.var 9)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 10)) (.var 7)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 7) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 7) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 5) 3)) (.sq (.var 10)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 10) (.var 14)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 13)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 10))) (.pow (.var 15) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 14) (.add (.add (.add (.var 15) (.mul (.cst (3) 1) (.var 18))) (.mul (.mul (.mul (.cst (3) 1) (.var 14)) (.var 15)) (.var 18))) (.mul (.cst (3) 1) (.sq (.var 16))))))
    (.lett (.mul (.var 14) (.var 3))
    (.lett (.sub (.mul (.sub (.var 14) (.mul (.var 11) (.var 1))) (.sub (.var 14) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 15) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 16) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 19) (.var 1))))) (.sq (.mul (.mul (.var 19) (.var 18)) (.var 0)))))))
    (.lett (.add (.cst (1) 3) (.mul (.var 20) (.var 14)))
    (.lett (.mul (.sub (.var 23) (.var 26)) (.cst (1) 2))
    (.lett (.mul (.var 22) (.var 15))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 28)) (.var 25)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 27)) (.pow (.var 22) 3)) (.var 7)) (.var 12)) (.var 14)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.var 6)) (.var 12)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.pow (.var 27) 3)) (.sq (.var 22))) (.var 7)) (.var 12))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.sq (.var 7))) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 25) 3)) (.pow (.var 27) 3)) (.var 22)) (.var 7)) (.var 6)) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 25) 3) (.sq (.var 27))) (.var 22)) (.sq (.var 6))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.sq (.var 27))) (.var 22)) (.var 6)) (.var 7)) (.cst (3) 1)) (.sq (.var 14)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14)))
    (.lett (.sub (.mul (.var 15) (.inv (.var 28))) (.mul (.mul (.var 26) (.var 28)) (.inv (.var 23))))
    (.lett (.mul (.sq (.var 7)) (.add (.sq (.var 9)) (.mul (.var 27) (.sq (.var 8)))))
    (.lett (.mul (.mul (.sq (.var 8)) (.add (.mul (.pow (.var 25) 4) (.var 30)) (.mul (.var 28) (.var 2)))) (.inv (.var 26)))
    (.mul (.add (.add (.add (.mul (.mul (.mul (.mul (.var 9) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 26) 4) (.var 31)) (.sq (.var 9))) (.var 29)) (.add (.mul (.cst (2) 1) (.sq (.var 11))) (.mul (.var 29) (.sq (.var 10))))) (.mul (.mul (.mul (.var 31) (.sq (.var 26))) (.var 16)) (.add (.add (.mul (.mul (.var 26) (.var 18)) (.var 11)) (.mul (.mul (.mul (.var 29) (.var 31)) (.var 18)) (.var 10))) (.mul (.mul (.var 29) (.sq (.var 31))) (.var 11))))) (.mul (.sq (.var 9)) (.var 3)))) (.inv (.var 27))) (.mul (.mul (.neg (.var 2)) (.var 9)) (.var 1))) (.var 29)) (.mul (.mul (.sub (.mul (.mul (.var 9) (.add (.mul (.mul (.mul (.var 31) (.pow (.var 26) 3)) (.var 16)) (.var 18)) (.mul (.mul (.mul (.mul (.sq (.var 29)) (.sq (.var 31))) (.var 26)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 26) (.var 34)) (.var 11)) (.mul (.mul (.mul (.var 29) (.var 31)) (.var 34)) (.var 10))) (.mul (.mul (.var 31) (.var 18)) (.var 11)))))) (.inv (.var 27))) (.mul (.mul (.mul (.var 0) (.var 9)) (.var 29)) (.var 11))) (.mul (.mul (.mul (.neg (.var 2)) (.var 9)) (.var 1)) (.var 11))) (.var 29))) (.mul (.sub (.mul (.mul (.var 9) (.add (.add (.add (.mul (.mul (.mul (.sq (.var 31)) (.sq (.var 26))) (.var 16)) (.var 18)) (.mul (.mul (.mul (.mul (.mul (.sq (.var 29)) (.pow (.var 31) 3)) (.var 26)) (.cst (3) 1)) (.var 34)) (.var 11))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 29)) (.sq (.var 31))) (.var 26)) (.cst (3) 1)) (.var 4)) (.var 10))) (.mul (.mul (.mul (.mul (.mul (.var 29) (.sq (.var 31))) (.var 26)) (.cst (3) 1)) (.sq (.var 18))) (.var 11)))) (.inv (.var 27))) (.mul (.mul (.mul (.var 29) (.var 0)) (.var 9)) (.var 10))) (.mul (.mul (.mul (.var 2) (.var 9)) (.var 10)) (.sub (.cst (1) 1) (.mul (.mul (.var 29) (.var 29)) (.var 1)))))) (.mul (.mul (.add (.mul (.mul (.mul (.var 9) (.var 16)) (.sq (.var 31))) (.sub (.mul (.mul (.mul (.var 31) (.sq (.var 26))) (.inv (.var 27))) (.add (.mul (.add (.sub (.var 37) (.mul (.var 30) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 29)) (.var 30))) (.mul (.mul (.cst (10) 1) (.sq (.var 29))) (.sq (.var 30)))) (.mul (.mul (.cst (5) 1) (.pow (.var 29) 3)) (.pow (.var 30) 3))) (.mul (.pow (.var 29) 4) (.pow (.var 30) 4))))) (.mul (.mul (.mul (.sq (.var 9)) (.var 29)) (.add (.mul (.cst (2) 1) (.sq (.var 11))) (.mul (.var 29) (.sq (.var 10))))) (.pow (.var 26) 5))) (.inv (.var 27))) (.mul (.mul (.sq (.var 9)) (.sq (.var 26))) (.mul (.mul (.mul (.neg (.pow (.var 26) 3)) (.var 25)) (.add (.add (.mul (.var 14) (.sub (.var 27) (.mul (.var 24) (.var 21)))) (.mul (.var 24) (.sq (.var 13)))) (.mul (.mul (.mul (.mul (.var 27) (.var 29)) (.var 17)) (.var 15)) (.inv (.var 20))))) (.inv (.mul (.var 27) (.var 12))))))) (.mul (.mul (.mul (.sq (.var 9)) (.var 3)) (.inv (.var 27))) (.mul (.var 11) (.inv (.mul (.var 16) (.sq (.var 31)))))))) (.mul (.mul (.var 9) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 31) 3)) (.var 26)) (.cst (3) 1)) (.var 18)) (.var 11)) (.mul (.mul (.mul (.mul (.sq (.var 31)) (.var 26)) (.cst (3) 1)) (.sq (.var 18))) (.var 10)))) (.inv (.var 27)))) (.mul (.mul (.mul (.var 2) (.var 9)) (.var 11)) (.sub (.cst (1) 1) (.mul (.mul (.var 29) (.var 29)) (.var 1))))) (.var 29))) (.inv (.sq (.mul (.var 16) (.cst (1) 27)))))))))))))))))))))))))))))))))

theorem box_f0_abb {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((4997 : ℚ) / 5000) : ℚ) : ℝ) ≤ e_f0_abb.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_f0_abb.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((1000349 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(b): f(0)/(gamma0^2 J^4), a - b (deep) (enclosures.py: "a - b (deep)"); DAG of 463 nodes, 30 shared -/
def e_f0_ab : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 9)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.mul (.sq (.var 5)) (.var 0))
    (.lett (.mul (.var 4) (.var 0))
    (.lett (.mul (.sub (.var 6) (.var 9)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 10)) (.var 7)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 7) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 7) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 5) 3)) (.sq (.var 10)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 10) (.var 14)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 13)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 10))) (.pow (.var 15) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 14) (.add (.add (.add (.var 15) (.mul (.cst (3) 1) (.var 18))) (.mul (.mul (.mul (.cst (3) 1) (.var 14)) (.var 15)) (.var 18))) (.mul (.cst (3) 1) (.sq (.var 16))))))
    (.lett (.mul (.var 14) (.var 3))
    (.lett (.sub (.mul (.sub (.var 14) (.mul (.var 11) (.var 1))) (.sub (.var 14) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 15) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 16) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 19) (.var 1))))) (.sq (.mul (.mul (.var 19) (.var 18)) (.var 0)))))))
    (.lett (.add (.cst (1) 3) (.mul (.var 20) (.var 14)))
    (.lett (.mul (.sub (.var 23) (.var 26)) (.cst (1) 2))
    (.lett (.mul (.var 22) (.var 15))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 28)) (.var 25)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 27)) (.pow (.var 22) 3)) (.var 7)) (.var 12)) (.var 14)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.var 6)) (.var 12)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.pow (.var 27) 3)) (.sq (.var 22))) (.var 7)) (.var 12))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.sq (.var 7))) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 25) 3)) (.pow (.var 27) 3)) (.var 22)) (.var 7)) (.var 6)) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 25) 3) (.sq (.var 27))) (.var 22)) (.sq (.var 6))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.sq (.var 27))) (.var 22)) (.var 6)) (.var 7)) (.cst (3) 1)) (.sq (.var 14)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14)))
    (.lett (.mul (.mul (.var 6) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 23) 4) (.var 28)) (.sq (.var 6))) (.var 26)) (.add (.mul (.cst (2) 1) (.sq (.var 8))) (.mul (.var 26) (.sq (.var 7))))) (.mul (.mul (.mul (.var 28) (.sq (.var 23))) (.var 13)) (.add (.add (.mul (.mul (.var 23) (.var 15)) (.var 8)) (.mul (.mul (.mul (.var 26) (.var 28)) (.var 15)) (.var 7))) (.mul (.mul (.var 26) (.sq (.var 28))) (.var 8))))) (.mul (.sq (.var 6)) (.var 0)))) (.inv (.var 24)))
    (.lett (.mul (.mul (.sq (.var 7)) (.add (.mul (.pow (.var 24) 4) (.var 29)) (.mul (.var 27) (.var 1)))) (.inv (.var 25)))
    (.lett (.sub (.mul (.mul (.var 8) (.add (.mul (.mul (.mul (.var 30) (.pow (.var 25) 3)) (.var 15)) (.var 17)) (.mul (.mul (.mul (.mul (.sq (.var 28)) (.sq (.var 30))) (.var 25)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 25) (.var 33)) (.var 10)) (.mul (.mul (.mul (.var 28) (.var 30)) (.var 33)) (.var 9))) (.mul (.mul (.var 30) (.var 17)) (.var 10)))))) (.inv (.var 26))) (.mul (.mul (.mul (.var 0) (.var 8)) (.var 28)) (.var 10)))
    (.lett (.add (.mul (.mul (.mul (.var 9) (.var 16)) (.sq (.var 31))) (.sub (.mul (.mul (.mul (.var 31) (.sq (.var 26))) (.inv (.var 27))) (.add (.mul (.add (.sub (.var 37) (.mul (.var 30) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 29)) (.var 30))) (.mul (.mul (.cst (10) 1) (.sq (.var 29))) (.sq (.var 30)))) (.mul (.mul (.cst (5) 1) (.pow (.var 29) 3)) (.pow (.var 30) 3))) (.mul (.pow (.var 29) 4) (.pow (.var 30) 4))))) (.mul (.mul (.mul (.sq (.var 9)) (.var 29)) (.add (.mul (.cst (2) 1) (.sq (.var 11))) (.mul (.var 29) (.sq (.var 10))))) (.pow (.var 26) 5))) (.inv (.var 27))) (.mul (.mul (.sq (.var 9)) (.sq (.var 26))) (.mul (.mul (.mul (.neg (.pow (.var 26) 3)) (.var 25)) (.add (.add (.mul (.var 14) (.sub (.var 27) (.mul (.var 24) (.var 21)))) (.mul (.var 24) (.sq (.var 13)))) (.mul (.mul (.mul (.mul (.var 27) (.var 29)) (.var 17)) (.var 15)) (.inv (.var 20))))) (.inv (.mul (.var 27) (.var 12))))))) (.mul (.mul (.mul (.sq (.var 9)) (.var 3)) (.inv (.var 27))) (.mul (.var 11) (.inv (.mul (.var 16) (.sq (.var 31)))))))) (.mul (.mul (.var 9) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 31) 3)) (.var 26)) (.cst (3) 1)) (.var 18)) (.var 11)) (.mul (.mul (.mul (.mul (.sq (.var 31)) (.var 26)) (.cst (3) 1)) (.sq (.var 18))) (.var 10)))) (.inv (.var 27))))
    (.lett (.sub (.mul (.mul (.var 10) (.add (.add (.add (.mul (.mul (.mul (.sq (.var 32)) (.sq (.var 27))) (.var 17)) (.var 19)) (.mul (.mul (.mul (.mul (.mul (.sq (.var 30)) (.pow (.var 32) 3)) (.var 27)) (.cst (3) 1)) (.var 35)) (.var 12))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 30)) (.sq (.var 32))) (.var 27)) (.cst (3) 1)) (.var 5)) (.var 11))) (.mul (.mul (.mul (.mul (.mul (.var 30) (.sq (.var 32))) (.var 27)) (.cst (3) 1)) (.sq (.var 19))) (.var 12)))) (.inv (.var 28))) (.mul (.mul (.mul (.var 30) (.var 2)) (.var 10)) (.var 11)))
    (.mul (.add (.add (.add (.mul (.mul (.var 4) (.var 4)) (.var 31)) (.mul (.mul (.var 2) (.var 1)) (.var 31))) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 2)) (.var 31))) (.inv (.sq (.mul (.var 18) (.cst (1) 27)))))))))))))))))))))))))))))))))))

theorem box_f0_ab {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((4997 : ℚ) / 5000) : ℚ) : ℝ) ≤ e_f0_ab.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_f0_ab.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((1000223 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(b): f(0)/(gamma0^2 J^4), t0 - b (end, deep vertical) (enclosures.py: "t0 - b (end, deep vertical)"); DAG of 532 nodes, 31 shared -/
def e_f0_t0b : Ex :=
  (.lett (.add (.cst (1) 3) (.mul (.var 1) (.var 5)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.sub (.mul (.var 1) (.inv (.var 5))) (.mul (.mul (.var 3) (.var 5)) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 4) (.var 12)))
    (.lett (.mul (.sq (.var 7)) (.var 2))
    (.lett (.mul (.var 6) (.var 0))
    (.lett (.mul (.sub (.var 8) (.var 11)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 12)) (.var 9)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 9) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 9) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 12)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 14)) (.var 10))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 11))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 12) (.mul (.var 10) (.var 1))) (.sub (.var 12) (.mul (.var 10) (.var 7)))) (.mul (.sq (.var 10)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 13) (.mul (.var 11) (.var 8))) (.var 7)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 12)) (.var 5)) (.var 3))) (.inv (.mul (.var 6) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 13)) (.var 6)) (.var 8)) (.mul (.sub (.var 14) (.mul (.var 12) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.var 7) (.sq (.var 23))) (.inv (.sq (.var 18))))
    (.lett (.mul (.mul (.var 8) (.pow (.var 24) 3)) (.inv (.pow (.var 19) 3)))
    (.lett (.mul (.cst (1) 1) (.inv (.mul (.var 2) (.add (.add (.cst (1) 1) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 23)) (.var 23)) (.var 4)) (.var 1))) (.mul (.mul (.pow (.var 23) 3) (.var 3)) (.var 0))))))
    (.lett (.mul (.add (.mul (.var 5) (.var 2)) (.mul (.mul (.var 24) (.var 4)) (.var 1))) (.inv (.add (.add (.cst (1) 1) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 24)) (.var 24)) (.var 5)) (.var 2))) (.mul (.mul (.pow (.var 24) 3) (.var 4)) (.var 1)))))
    (.lett (.add (.cst (1) 3) (.mul (.var 25) (.var 17)))
    (.lett (.mul (.sub (.var 28) (.var 31)) (.cst (1) 2))
    (.lett (.mul (.var 27) (.var 18))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 33)) (.var 30)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 32)) (.pow (.var 27) 3)) (.var 11)) (.var 16)) (.var 28)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 30)) (.sq (.var 32))) (.sq (.var 27))) (.var 10)) (.var 16)) (.var 28))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 30)) (.pow (.var 32) 3)) (.sq (.var 27))) (.var 11)) (.var 16))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 30)) (.sq (.var 32))) (.sq (.var 27))) (.sq (.var 11))) (.cst (3) 1)) (.var 35))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 30) 3)) (.pow (.var 32) 3)) (.var 27)) (.var 11)) (.var 10)) (.cst (3) 1)) (.var 35))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 30))) (.pow (.var 32) 3)) (.var 27)) (.sq (.var 11))) (.cst (3) 1)) (.var 28))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 30) 3) (.sq (.var 32))) (.var 27)) (.sq (.var 10))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 30))) (.sq (.var 32))) (.var 27)) (.var 10)) (.var 11)) (.cst (3) 1)) (.sq (.var 28)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 30)) (.pow (.var 32) 3)) (.var 27)) (.sq (.var 11))) (.cst (3) 1)) (.var 28)))
    (.lett (.mul (.mul (.sq (.var 10)) (.add (.mul (.pow (.var 28) 4) (.var 33)) (.mul (.var 31) (.var 0)))) (.inv (.var 26)))
    (.mul (.add (.add (.add (.mul (.mul (.mul (.mul (.neg (.var 28)) (.var 8)) (.var 7)) (.mul (.mul (.var 11) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 29) 4) (.var 34)) (.sq (.var 11))) (.var 32)) (.add (.mul (.cst (2) 1) (.sq (.var 13))) (.mul (.var 32) (.sq (.var 12))))) (.mul (.mul (.mul (.var 34) (.sq (.var 29))) (.var 18)) (.add (.add (.mul (.mul (.var 29) (.var 30)) (.var 13)) (.mul (.mul (.mul (.var 32) (.var 34)) (.var 30)) (.var 12))) (.mul (.mul (.var 32) (.sq (.var 34))) (.var 13))))) (.mul (.sq (.var 11)) (.var 1)))) (.inv (.var 27)))) (.var 32)) (.mul (.mul (.mul (.mul (.mul (.var 28) (.var 8)) (.var 10)) (.sub (.cst (1) 1) (.mul (.mul (.var 32) (.var 32)) (.var 7)))) (.add (.mul (.mul (.mul (.var 11) (.var 18)) (.sq (.var 34))) (.sub (.mul (.mul (.mul (.var 34) (.sq (.var 29))) (.inv (.var 27))) (.add (.mul (.add (.sub (.var 40) (.mul (.var 33) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 32)) (.var 33))) (.mul (.mul (.cst (10) 1) (.sq (.var 32))) (.sq (.var 33)))) (.mul (.mul (.cst (5) 1) (.pow (.var 32) 3)) (.pow (.var 33) 3))) (.mul (.pow (.var 32) 4) (.pow (.var 33) 4))))) (.mul (.mul (.mul (.sq (.var 11)) (.var 32)) (.add (.mul (.cst (2) 1) (.sq (.var 13))) (.mul (.var 32) (.sq (.var 12))))) (.pow (.var 29) 5))) (.inv (.var 27))) (.mul (.mul (.sq (.var 11)) (.sq (.var 29))) (.mul (.mul (.mul (.neg (.pow (.var 29) 3)) (.var 26)) (.add (.add (.mul (.var 16) (.sub (.var 27) (.mul (.var 25) (.var 22)))) (.mul (.var 25) (.sq (.var 15)))) (.mul (.mul (.mul (.mul (.var 27) (.var 32)) (.var 19)) (.var 17)) (.inv (.var 21))))) (.inv (.mul (.var 27) (.var 14))))))) (.mul (.mul (.mul (.sq (.var 11)) (.var 1)) (.inv (.var 27))) (.mul (.var 13) (.inv (.mul (.var 18) (.sq (.var 34)))))))) (.mul (.mul (.var 11) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 34) 3)) (.var 29)) (.cst (3) 1)) (.var 30)) (.var 13)) (.mul (.mul (.mul (.mul (.sq (.var 34)) (.var 29)) (.cst (3) 1)) (.sq (.var 30))) (.var 12)))) (.inv (.var 27))))) (.var 32))) (.mul (.mul (.mul (.mul (.var 28) (.var 8)) (.var 9)) (.sub (.cst (1) 1) (.mul (.mul (.var 32) (.var 32)) (.var 7)))) (.sub (.mul (.mul (.var 11) (.add (.add (.add (.mul (.mul (.mul (.sq (.var 34)) (.sq (.var 29))) (.var 18)) (.var 30)) (.mul (.mul (.mul (.mul (.mul (.sq (.var 32)) (.pow (.var 34) 3)) (.var 29)) (.cst (3) 1)) (.var 37)) (.var 13))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 32)) (.sq (.var 34))) (.var 29)) (.cst (3) 1)) (.var 2)) (.var 12))) (.mul (.mul (.mul (.mul (.mul (.var 32) (.sq (.var 34))) (.var 29)) (.cst (3) 1)) (.sq (.var 30))) (.var 13)))) (.inv (.var 27))) (.mul (.mul (.mul (.var 32) (.var 0)) (.var 11)) (.var 12))))) (.mul (.mul (.mul (.mul (.mul (.neg (.var 28)) (.var 8)) (.var 7)) (.var 10)) (.sub (.mul (.mul (.var 11) (.add (.mul (.mul (.mul (.var 34) (.pow (.var 29) 3)) (.var 18)) (.var 30)) (.mul (.mul (.mul (.mul (.sq (.var 32)) (.sq (.var 34))) (.var 29)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 29) (.var 37)) (.var 13)) (.mul (.mul (.mul (.var 32) (.var 34)) (.var 37)) (.var 12))) (.mul (.mul (.var 34) (.var 30)) (.var 13)))))) (.inv (.var 27))) (.mul (.mul (.mul (.var 0) (.var 11)) (.var 32)) (.var 13)))) (.var 32))) (.inv (.sq (.mul (.var 18) (.cst (1) 27))))))))))))))))))))))))))))))))))))

theorem box_f0_t0b {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((4997 : ℚ) / 5000) : ℚ) : ℝ) ≤ e_f0_t0b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_f0_t0b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((250047 : ℚ) / 250000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(a): (delta2 - delta4)/J, t and bb (enclosures.py: "(delta2 - delta4)/J"); DAG of 219 nodes, 20 shared -/
def e_dmd : Ex :=
  (.lett (.add (.cst (1) 3) (.mul (.var 1) (.var 5)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 1))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 6) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 13)) (.var 9))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 10))) (.pow (.var 15) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 14) (.add (.add (.add (.var 15) (.mul (.cst (3) 1) (.var 18))) (.mul (.mul (.mul (.cst (3) 1) (.var 14)) (.var 15)) (.var 18))) (.mul (.cst (3) 1) (.sq (.var 16))))))
    (.lett (.sub (.mul (.sub (.var 11) (.mul (.var 9) (.var 0))) (.sub (.var 11) (.mul (.var 9) (.var 6)))) (.mul (.sq (.var 9)) (.sq (.mul (.var 14) (.var 3)))))
    (.lett (.mul (.add (.mul (.sub (.var 12) (.mul (.var 10) (.var 7))) (.var 6)) (.mul (.mul (.mul (.mul (.var 16) (.var 16)) (.var 11)) (.var 4)) (.var 2))) (.inv (.mul (.var 5) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 17) (.var 12)) (.var 5)) (.var 7)) (.mul (.sub (.var 13) (.mul (.var 11) (.var 2))) (.var 3))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 18) (.var 1))))) (.sq (.mul (.mul (.var 18) (.var 17)) (.var 0)))))))
    (.lett (.mul (.sq (.var 0)) (.add (.sq (.var 2)) (.mul (.var 19) (.sq (.var 1)))))
    (.lett (.add (.cst (1) 1) (.mul (.var 20) (.var 34)))
    (.mul (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 19) (.inv (.var 23))) (.mul (.mul (.var 21) (.var 23)) (.inv (.var 18))))) (.var 2)) (.inv (.mul (.var 8) (.cst (1) 9)))) (.add (.add (.mul (.mul (.var 4) (.sub (.cst (1) 1) (.mul (.mul (.mul (.cst (2) 1) (.var 21)) (.var 21)) (.var 1)))) (.add (.mul (.mul (.mul (.mul (.var 37) (.pow (.var 20) 3)) (.cst (74086513013206170129249) 1000000000000000000000000)) (.cst (1) 1)) (.inv (.var 10))) (.mul (.mul (.var 0) (.sub (.mul (.mul (.mul (.var 36) (.var 20)) (.cst (11260236241775126857969) 1000000000000000000000000)) (.cst (1) 2)) (.add (.var 30) (.var 31)))) (.cst (1) 2)))) (.mul (.mul (.var 3) (.sub (.cst (1) 1) (.mul (.mul (.var 21) (.var 21)) (.var 1)))) (.add (.mul (.add (.cst (1) 1) (.mul (.var 21) (.var 34))) (.mul (.add (.add (.cst (1) 1) (.mul (.var 21) (.var 32))) (.mul (.var 20) (.var 30))) (.inv (.var 10)))) (.mul (.var 0) (.mul (.sub (.add (.cst (1) 1) (.mul (.var 21) (.var 33))) (.mul (.var 20) (.var 31))) (.inv (.var 10))))))) (.mul (.mul (.neg (.pow (.var 20) 3)) (.var 1)) (.mul (.mul (.cst (2) 1) (.var 38)) (.cst (272188377807) 1000000000000)))))))))))))))))))))))))

theorem box_dmd {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((364893 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_dmd.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_dmd.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((182891 : ℚ) / 250000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): (delta2 + delta4)/J, t and bb (enclosures.py: "(delta2 + delta4)/J"); DAG of 340 nodes, 34 shared -/
def e_dpd : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.var 9) (.cst (1) 9))
    (.lett (.mul (.mul (.var 10) (.add (.mul (.sq (.var 26)) (.sub (.mul (.sub (.mul (.var 25) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 24)) (.var 25))) (.mul (.sq (.var 24)) (.sq (.var 25))))) (.var 32)) (.inv (.var 20))) (.mul (.mul (.mul (.neg (.pow (.var 22) 3)) (.var 19)) (.add (.add (.mul (.var 8) (.sub (.var 20) (.mul (.var 18) (.var 15)))) (.mul (.var 18) (.sq (.var 7)))) (.mul (.mul (.mul (.mul (.var 20) (.var 24)) (.var 11)) (.var 9)) (.inv (.var 14))))) (.inv (.mul (.var 20) (.var 6)))))) (.mul (.var 27) (.add (.var 26) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 25) (.var 3))))
    (.lett (.mul (.sq (.var 5)) (.add (.sq (.var 7)) (.mul (.var 26) (.sq (.var 6)))))
    (.lett (.mul (.mul (.cst (-2) 1) (.var 27)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 28) (.var 3))))
    (.lett (.add (.cst (1) 1) (.mul (.var 29) (.var 26)))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 8))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 31) (.var 6))))
    (.lett (.add (.cst (1) 1) (.mul (.var 32) (.var 46)))
    (.lett (.add (.cst (1) 1) (.mul (.var 33) (.var 46)))
    (.lett (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 22) (.inv (.var 36))) (.mul (.mul (.var 34) (.var 36)) (.inv (.var 32))))) (.var 13)) (.inv (.var 10)))
    (.add (.add (.add (.mul (.var 34) (.add (.add (.add (.add (.add (.var 32) (.mul (.var 13) (.var 12))) (.mul (.var 10) (.var 9))) (.mul (.var 7) (.var 6))) (.mul (.add (.add (.var 46) (.var 48)) (.mul (.mul (.var 35) (.var 46)) (.var 48))) (.mul (.var 6) (.add (.cst (1) 1) (.mul (.var 35) (.var 7)))))) (.add (.add (.add (.add (.var 32) (.mul (.var 13) (.var 5))) (.mul (.var 10) (.var 4))) (.mul (.var 7) (.var 3))) (.mul (.add (.add (.var 47) (.var 49)) (.mul (.mul (.var 35) (.var 47)) (.var 49))) (.mul (.var 3) (.add (.cst (1) 1) (.mul (.var 35) (.var 7)))))))) (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 35) (.var 32))) (.add (.cst (1) 1) (.mul (.var 35) (.var 13)))) (.add (.cst (1) 1) (.mul (.var 35) (.var 10)))) (.add (.cst (1) 1) (.mul (.var 35) (.var 7))))) (.mul (.sub (.mul (.var 2) (.var 45)) (.mul (.var 1) (.var 44))) (.cst (1) 2)))) (.mul (.mul (.mul (.var 0) (.var 15)) (.sub (.cst (1) 1) (.mul (.mul (.var 35) (.var 35)) (.var 8)))) (.add (.mul (.sub (.mul (.var 1) (.add (.cst (1) 1) (.mul (.var 35) (.var 46)))) (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 35) (.var 47))))) (.inv (.var 24))) (.mul (.mul (.var 34) (.add (.mul (.var 1) (.var 44)) (.mul (.var 2) (.var 45)))) (.inv (.var 24)))))) (.mul (.mul (.mul (.neg (.var 0)) (.pow (.var 34) 3)) (.var 8)) (.mul (.mul (.cst (2) 1) (.var 53)) (.cst (272188377807) 1000000000000))))))))))))))))))))))))))))))))))))))

theorem box_dpd {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-83 : ℚ) / 25000) : ℚ) : ℝ) ≤ e_dpd.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_dpd.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((219 : ℚ) / 200000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta2/J, t and bb (enclosures.py: "delta2/J"); DAG of 401 nodes, 36 shared -/
def e_d2 : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.var 9) (.cst (1) 9))
    (.lett (.mul (.mul (.var 10) (.add (.mul (.sq (.var 26)) (.sub (.mul (.sub (.mul (.var 25) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 24)) (.var 25))) (.mul (.sq (.var 24)) (.sq (.var 25))))) (.var 32)) (.inv (.var 20))) (.mul (.mul (.mul (.neg (.pow (.var 22) 3)) (.var 19)) (.add (.add (.mul (.var 8) (.sub (.var 20) (.mul (.var 18) (.var 15)))) (.mul (.var 18) (.sq (.var 7)))) (.mul (.mul (.mul (.mul (.var 20) (.var 24)) (.var 11)) (.var 9)) (.inv (.var 14))))) (.inv (.mul (.var 20) (.var 6)))))) (.mul (.var 27) (.add (.var 26) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 25) (.var 3))))
    (.lett (.mul (.sq (.var 5)) (.add (.sq (.var 7)) (.mul (.var 26) (.sq (.var 6)))))
    (.lett (.mul (.mul (.cst (-2) 1) (.var 27)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 28) (.var 3))))
    (.lett (.add (.cst (1) 1) (.mul (.var 29) (.var 26)))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 8))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 31) (.var 6))))
    (.lett (.add (.cst (1) 1) (.mul (.var 32) (.var 46)))
    (.lett (.add (.cst (1) 1) (.mul (.var 33) (.var 46)))
    (.lett (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 22) (.inv (.var 36))) (.mul (.mul (.var 34) (.var 36)) (.inv (.var 32))))) (.var 13)) (.inv (.var 10)))
    (.lett (.add (.cst (1) 1) (.mul (.var 35) (.var 46)))
    (.lett (.add (.cst (1) 1) (.mul (.var 36) (.var 48)))
    (.mul (.add (.add (.add (.add (.mul (.var 36) (.add (.add (.add (.add (.add (.var 34) (.mul (.var 15) (.var 14))) (.mul (.var 12) (.var 11))) (.mul (.var 9) (.var 8))) (.mul (.add (.add (.var 48) (.var 50)) (.mul (.mul (.var 37) (.var 48)) (.var 50))) (.mul (.var 8) (.add (.cst (1) 1) (.mul (.var 37) (.var 9)))))) (.add (.add (.add (.add (.var 34) (.mul (.var 15) (.var 7))) (.mul (.var 12) (.var 6))) (.mul (.var 9) (.var 5))) (.mul (.add (.add (.var 49) (.var 51)) (.mul (.mul (.var 37) (.var 49)) (.var 51))) (.mul (.var 5) (.add (.cst (1) 1) (.mul (.var 37) (.var 9)))))))) (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 37) (.var 34))) (.add (.cst (1) 1) (.mul (.var 37) (.var 15)))) (.add (.cst (1) 1) (.mul (.var 37) (.var 12)))) (.add (.cst (1) 1) (.mul (.var 37) (.var 9))))) (.mul (.sub (.mul (.var 4) (.var 47)) (.mul (.var 3) (.var 46))) (.cst (1) 2)))) (.mul (.mul (.mul (.var 2) (.var 17)) (.sub (.cst (1) 1) (.mul (.mul (.var 37) (.var 37)) (.var 10)))) (.add (.mul (.sub (.mul (.var 3) (.var 1)) (.mul (.var 4) (.var 0))) (.inv (.var 26))) (.mul (.mul (.var 36) (.add (.mul (.var 3) (.var 46)) (.mul (.var 4) (.var 47)))) (.inv (.var 26)))))) (.mul (.mul (.mul (.neg (.var 2)) (.pow (.var 36) 3)) (.var 10)) (.mul (.mul (.cst (2) 1) (.var 55)) (.cst (272188377807) 1000000000000)))) (.mul (.var 2) (.add (.add (.mul (.mul (.var 18) (.sub (.cst (1) 1) (.mul (.mul (.mul (.cst (2) 1) (.var 37)) (.var 37)) (.var 10)))) (.add (.mul (.mul (.mul (.mul (.var 53) (.pow (.var 36) 3)) (.cst (74086513013206170129249) 1000000000000000000000000)) (.cst (1) 1)) (.inv (.var 26))) (.mul (.mul (.var 4) (.sub (.mul (.mul (.mul (.var 52) (.var 36)) (.cst (11260236241775126857969) 1000000000000000000000000)) (.cst (1) 2)) (.add (.var 46) (.var 47)))) (.cst (1) 2)))) (.mul (.mul (.var 17) (.sub (.cst (1) 1) (.mul (.mul (.var 37) (.var 37)) (.var 10)))) (.add (.mul (.var 3) (.mul (.add (.var 1) (.mul (.var 36) (.var 46))) (.inv (.var 26)))) (.mul (.var 4) (.mul (.sub (.var 0) (.mul (.var 36) (.var 47))) (.inv (.var 26))))))) (.mul (.mul (.neg (.pow (.var 36) 3)) (.var 10)) (.mul (.mul (.cst (2) 1) (.var 54)) (.cst (272188377807) 1000000000000)))))) (.cst (1) 2))))))))))))))))))))))))))))))))))))))

theorem box_d2 {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((36323 : ℚ) / 100000) : ℚ) : ℝ) ≤ e_d2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((36633 : ℚ) / 100000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta4/J, t and bb (enclosures.py: "delta4/J"); DAG of 401 nodes, 36 shared -/
def e_d4 : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.var 9) (.cst (1) 9))
    (.lett (.mul (.mul (.var 10) (.add (.mul (.sq (.var 26)) (.sub (.mul (.sub (.mul (.var 25) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 24)) (.var 25))) (.mul (.sq (.var 24)) (.sq (.var 25))))) (.var 32)) (.inv (.var 20))) (.mul (.mul (.mul (.neg (.pow (.var 22) 3)) (.var 19)) (.add (.add (.mul (.var 8) (.sub (.var 20) (.mul (.var 18) (.var 15)))) (.mul (.var 18) (.sq (.var 7)))) (.mul (.mul (.mul (.mul (.var 20) (.var 24)) (.var 11)) (.var 9)) (.inv (.var 14))))) (.inv (.mul (.var 20) (.var 6)))))) (.mul (.var 27) (.add (.var 26) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 25) (.var 3))))
    (.lett (.mul (.sq (.var 5)) (.add (.sq (.var 7)) (.mul (.var 26) (.sq (.var 6)))))
    (.lett (.mul (.mul (.cst (-2) 1) (.var 27)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 28) (.var 3))))
    (.lett (.add (.cst (1) 1) (.mul (.var 29) (.var 26)))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 8))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 31) (.var 6))))
    (.lett (.add (.cst (1) 1) (.mul (.var 32) (.var 46)))
    (.lett (.add (.cst (1) 1) (.mul (.var 33) (.var 46)))
    (.lett (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 22) (.inv (.var 36))) (.mul (.mul (.var 34) (.var 36)) (.inv (.var 32))))) (.var 13)) (.inv (.var 10)))
    (.lett (.add (.cst (1) 1) (.mul (.var 35) (.var 46)))
    (.lett (.add (.cst (1) 1) (.mul (.var 36) (.var 48)))
    (.mul (.sub (.add (.add (.add (.mul (.var 36) (.add (.add (.add (.add (.add (.var 34) (.mul (.var 15) (.var 14))) (.mul (.var 12) (.var 11))) (.mul (.var 9) (.var 8))) (.mul (.add (.add (.var 48) (.var 50)) (.mul (.mul (.var 37) (.var 48)) (.var 50))) (.mul (.var 8) (.add (.cst (1) 1) (.mul (.var 37) (.var 9)))))) (.add (.add (.add (.add (.var 34) (.mul (.var 15) (.var 7))) (.mul (.var 12) (.var 6))) (.mul (.var 9) (.var 5))) (.mul (.add (.add (.var 49) (.var 51)) (.mul (.mul (.var 37) (.var 49)) (.var 51))) (.mul (.var 5) (.add (.cst (1) 1) (.mul (.var 37) (.var 9)))))))) (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 37) (.var 34))) (.add (.cst (1) 1) (.mul (.var 37) (.var 15)))) (.add (.cst (1) 1) (.mul (.var 37) (.var 12)))) (.add (.cst (1) 1) (.mul (.var 37) (.var 9))))) (.mul (.sub (.mul (.var 4) (.var 47)) (.mul (.var 3) (.var 46))) (.cst (1) 2)))) (.mul (.mul (.mul (.var 2) (.var 17)) (.sub (.cst (1) 1) (.mul (.mul (.var 37) (.var 37)) (.var 10)))) (.add (.mul (.sub (.mul (.var 3) (.var 1)) (.mul (.var 4) (.var 0))) (.inv (.var 26))) (.mul (.mul (.var 36) (.add (.mul (.var 3) (.var 46)) (.mul (.var 4) (.var 47)))) (.inv (.var 26)))))) (.mul (.mul (.mul (.neg (.var 2)) (.pow (.var 36) 3)) (.var 10)) (.mul (.mul (.cst (2) 1) (.var 55)) (.cst (272188377807) 1000000000000)))) (.mul (.var 2) (.add (.add (.mul (.mul (.var 18) (.sub (.cst (1) 1) (.mul (.mul (.mul (.cst (2) 1) (.var 37)) (.var 37)) (.var 10)))) (.add (.mul (.mul (.mul (.mul (.var 53) (.pow (.var 36) 3)) (.cst (74086513013206170129249) 1000000000000000000000000)) (.cst (1) 1)) (.inv (.var 26))) (.mul (.mul (.var 4) (.sub (.mul (.mul (.mul (.var 52) (.var 36)) (.cst (11260236241775126857969) 1000000000000000000000000)) (.cst (1) 2)) (.add (.var 46) (.var 47)))) (.cst (1) 2)))) (.mul (.mul (.var 17) (.sub (.cst (1) 1) (.mul (.mul (.var 37) (.var 37)) (.var 10)))) (.add (.mul (.var 3) (.mul (.add (.var 1) (.mul (.var 36) (.var 46))) (.inv (.var 26)))) (.mul (.var 4) (.mul (.sub (.var 0) (.mul (.var 36) (.var 47))) (.inv (.var 26))))))) (.mul (.mul (.neg (.pow (.var 36) 3)) (.var 10)) (.mul (.mul (.cst (2) 1) (.var 54)) (.cst (272188377807) 1000000000000)))))) (.cst (1) 2))))))))))))))))))))))))))))))))))))))

theorem box_d4 {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-7349 : ℚ) / 20000) : ℚ) : ℝ) ≤ e_d4.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d4.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((-18217 : ℚ) / 50000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta2/J, h (enclosures.py: "delta2^h/J"); DAG of 280 nodes, 29 shared -/
def e_d2h : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.var 9) (.cst (1) 9))
    (.lett (.mul (.mul (.var 10) (.add (.mul (.sq (.var 26)) (.sub (.mul (.sub (.mul (.var 25) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 24)) (.var 25))) (.mul (.sq (.var 24)) (.sq (.var 25))))) (.var 32)) (.inv (.var 20))) (.mul (.mul (.mul (.neg (.pow (.var 22) 3)) (.var 19)) (.add (.add (.mul (.var 8) (.sub (.var 20) (.mul (.var 18) (.var 15)))) (.mul (.var 18) (.sq (.var 7)))) (.mul (.mul (.mul (.mul (.var 20) (.var 24)) (.var 11)) (.var 9)) (.inv (.var 14))))) (.inv (.mul (.var 20) (.var 6)))))) (.mul (.var 27) (.add (.var 26) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 25) (.var 3))))
    (.lett (.mul (.mul (.cst (2) 1) (.sq (.var 5))) (.sq (.var 7)))
    (.lett (.mul (.neg (.var 27)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 28) (.var 3))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 29) (.var 1))))
    (.add (.sub (.mul (.mul (.cst (2) 1) (.var 29)) (.add (.add (.add (.add (.add (.var 27) (.mul (.var 8) (.var 7))) (.mul (.var 5) (.var 4))) (.mul (.var 2) (.var 1))) (.mul (.var 43) (.var 0))) (.mul (.var 41) (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 43))))))) (.mul (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 30) (.var 27))) (.add (.cst (1) 1) (.mul (.var 30) (.var 8)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 5)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 2))))) (.add (.cst (1) 1) (.mul (.var 30) (.var 43)))) (.var 39))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 18) (.inv (.var 32))) (.mul (.mul (.var 30) (.var 32)) (.inv (.var 28))))) (.var 9)) (.inv (.var 6))) (.mul (.var 49) (.add (.mul (.mul (.mul (.var 30) (.var 3)) (.cst (272188377807) 1000000000000)) (.var 29)) (.mul (.mul (.mul (.mul (.var 30) (.var 30)) (.var 3)) (.var 29)) (.var 10)))))))))))))))))))))))))))))))))))

theorem box_d2h {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-43091 : ℚ) / 200000) : ℚ) : ℝ) ≤ e_d2h.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d2h.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((-106019 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta4/J, h (enclosures.py: "delta4^h/J"); DAG of 280 nodes, 29 shared -/
def e_d4h : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.var 9) (.cst (1) 9))
    (.lett (.mul (.mul (.var 10) (.add (.mul (.sq (.var 26)) (.sub (.mul (.sub (.mul (.var 25) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 24)) (.var 25))) (.mul (.sq (.var 24)) (.sq (.var 25))))) (.var 32)) (.inv (.var 20))) (.mul (.mul (.mul (.neg (.pow (.var 22) 3)) (.var 19)) (.add (.add (.mul (.var 8) (.sub (.var 20) (.mul (.var 18) (.var 15)))) (.mul (.var 18) (.sq (.var 7)))) (.mul (.mul (.mul (.mul (.var 20) (.var 24)) (.var 11)) (.var 9)) (.inv (.var 14))))) (.inv (.mul (.var 20) (.var 6)))))) (.mul (.var 27) (.add (.var 26) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 25) (.var 3))))
    (.lett (.mul (.mul (.cst (2) 1) (.sq (.var 5))) (.sq (.var 7)))
    (.lett (.mul (.neg (.var 27)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 28) (.var 3))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 29) (.var 1))))
    (.add (.add (.mul (.mul (.cst (2) 1) (.var 29)) (.add (.add (.add (.add (.add (.var 27) (.mul (.var 8) (.var 7))) (.mul (.var 5) (.var 4))) (.mul (.var 2) (.var 1))) (.mul (.var 44) (.var 0))) (.mul (.var 42) (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 44))))))) (.mul (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 30) (.var 27))) (.add (.cst (1) 1) (.mul (.var 30) (.var 8)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 5)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 2))))) (.add (.cst (1) 1) (.mul (.var 30) (.var 44)))) (.var 40))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 18) (.inv (.var 32))) (.mul (.mul (.var 30) (.var 32)) (.inv (.var 28))))) (.var 9)) (.inv (.var 6))) (.mul (.var 50) (.add (.mul (.mul (.mul (.var 30) (.var 3)) (.cst (272188377807) 1000000000000)) (.var 29)) (.mul (.mul (.mul (.mul (.var 30) (.var 30)) (.var 3)) (.var 29)) (.var 10)))))))))))))))))))))))))))))))))))

theorem box_d4h {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((208813 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_d4h.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d4h.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((212229 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): (delta2^a - delta2^t)/J (enclosures.py: "(delta2^a - delta2^t)/J"); DAG of 555 nodes, 33 shared -/
def e_dd2 : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 9)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.mul (.sq (.var 5)) (.var 0))
    (.lett (.mul (.var 4) (.var 0))
    (.lett (.mul (.sub (.var 6) (.var 9)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 10)) (.var 7)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 7) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 7) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 5) 3)) (.sq (.var 10)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 10) (.var 14)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 13)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 10))) (.pow (.var 15) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 14) (.add (.add (.add (.var 15) (.mul (.cst (3) 1) (.var 18))) (.mul (.mul (.mul (.cst (3) 1) (.var 14)) (.var 15)) (.var 18))) (.mul (.cst (3) 1) (.sq (.var 16))))))
    (.lett (.mul (.var 14) (.var 3))
    (.lett (.sub (.mul (.sub (.var 14) (.mul (.var 11) (.var 1))) (.sub (.var 14) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 15) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 16) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 19) (.var 1))))) (.sq (.mul (.mul (.var 19) (.var 18)) (.var 0)))))))
    (.lett (.add (.cst (1) 3) (.mul (.var 20) (.var 14)))
    (.lett (.mul (.sub (.var 23) (.var 26)) (.cst (1) 2))
    (.lett (.mul (.var 22) (.var 15))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 28)) (.var 25)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 27)) (.pow (.var 22) 3)) (.var 7)) (.var 12)) (.var 14)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.var 6)) (.var 12)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.pow (.var 27) 3)) (.sq (.var 22))) (.var 7)) (.var 12))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.sq (.var 7))) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 25) 3)) (.pow (.var 27) 3)) (.var 22)) (.var 7)) (.var 6)) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 25) 3) (.sq (.var 27))) (.var 22)) (.sq (.var 6))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.sq (.var 27))) (.var 22)) (.var 6)) (.var 7)) (.cst (3) 1)) (.sq (.var 14)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14)))
    (.lett (.sub (.mul (.var 15) (.inv (.var 28))) (.mul (.mul (.var 26) (.var 28)) (.inv (.var 23))))
    (.lett (.mul (.sq (.var 7)) (.add (.sq (.var 9)) (.mul (.var 27) (.sq (.var 8)))))
    (.lett (.add (.cst (1) 1) (.mul (.var 28) (.var 41)))
    (.lett (.add (.cst (1) 1) (.mul (.var 29) (.var 40)))
    (.lett (.mul (.sub (.var 0) (.mul (.var 29) (.var 39))) (.inv (.var 20)))
    (.lett (.mul (.mul (.mul (.neg (.pow (.var 28) 3)) (.var 27)) (.add (.add (.mul (.var 16) (.sub (.var 29) (.mul (.var 26) (.var 23)))) (.mul (.var 26) (.sq (.var 15)))) (.mul (.mul (.mul (.mul (.var 29) (.var 31)) (.var 19)) (.var 17)) (.inv (.var 22))))) (.inv (.mul (.var 29) (.var 14))))
    (.lett (.mul (.var 14) (.inv (.mul (.var 19) (.sq (.var 34)))))
    (.lett (.mul (.mul (.sq (.var 13)) (.add (.mul (.pow (.var 30) 4) (.var 35)) (.mul (.var 33) (.var 7)))) (.inv (.var 31)))
    (.mul (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 34)) (.var 33)) (.cst (272188377807) 1000000000000)) (.var 55)) (.add (.mul (.mul (.var 14) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 31) 4) (.var 36)) (.sq (.var 14))) (.var 34)) (.add (.mul (.cst (2) 1) (.sq (.var 16))) (.mul (.var 34) (.sq (.var 15))))) (.mul (.mul (.mul (.var 36) (.sq (.var 31))) (.var 21)) (.add (.add (.mul (.mul (.var 31) (.var 23)) (.var 16)) (.mul (.mul (.mul (.var 34) (.var 36)) (.var 23)) (.var 15))) (.mul (.mul (.var 34) (.sq (.var 36))) (.var 16))))) (.mul (.sq (.var 14)) (.var 8)))) (.inv (.var 32))) (.mul (.mul (.var 7) (.var 14)) (.var 6)))) (.mul (.mul (.mul (.mul (.var 24) (.var 5)) (.var 3)) (.var 33)) (.sub (.add (.add (.mul (.mul (.mul (.var 14) (.var 21)) (.var 36)) (.add (.mul (.var 23) (.var 2)) (.mul (.mul (.var 1) (.sq (.var 36))) (.inv (.var 31))))) (.mul (.mul (.mul (.mul (.var 7) (.var 14)) (.var 16)) (.var 34)) (.var 6))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 14) (.var 34)) (.sq (.var 36))) (.var 31)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 31) (.var 39)) (.var 16)) (.mul (.mul (.mul (.var 34) (.var 36)) (.var 39)) (.var 15))) (.mul (.mul (.var 36) (.var 23)) (.var 16)))) (.inv (.var 32)))) (.mul (.mul (.var 0) (.var 14)) (.var 16))))) (.mul (.mul (.mul (.mul (.mul (.var 24) (.var 5)) (.var 3)) (.var 33)) (.var 34)) (.add (.add (.mul (.mul (.mul (.var 14) (.var 21)) (.sq (.var 36))) (.sub (.mul (.mul (.mul (.var 36) (.sq (.var 31))) (.inv (.var 32))) (.add (.mul (.add (.sub (.var 42) (.mul (.var 35) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 34)) (.var 35))) (.mul (.mul (.cst (10) 1) (.sq (.var 34))) (.sq (.var 35)))) (.mul (.mul (.cst (5) 1) (.pow (.var 34) 3)) (.pow (.var 35) 3))) (.mul (.pow (.var 34) 4) (.pow (.var 35) 4))))) (.mul (.mul (.mul (.sq (.var 14)) (.var 34)) (.add (.mul (.cst (2) 1) (.sq (.var 16))) (.mul (.var 34) (.sq (.var 15))))) (.pow (.var 31) 5))) (.inv (.var 32))) (.mul (.mul (.sq (.var 14)) (.sq (.var 31))) (.var 2)))) (.mul (.mul (.mul (.sq (.var 14)) (.var 8)) (.inv (.var 32))) (.var 1)))) (.mul (.mul (.var 14) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 36) 3)) (.var 31)) (.cst (3) 1)) (.var 23)) (.var 16)) (.mul (.mul (.mul (.mul (.sq (.var 36)) (.var 31)) (.cst (3) 1)) (.sq (.var 23))) (.var 15)))) (.inv (.var 32)))) (.mul (.mul (.mul (.var 7) (.var 14)) (.var 6)) (.var 16))))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 5)) (.mul (.add (.var 4) (.mul (.var 33) (.var 43))) (.inv (.var 24)))) (.var 34)) (.add (.sub (.add (.mul (.mul (.mul (.mul (.var 14) (.var 21)) (.sq (.var 31))) (.sq (.var 36))) (.add (.mul (.var 23) (.mul (.mul (.neg (.var 30)) (.add (.add (.mul (.var 26) (.sub (.var 32) (.mul (.var 29) (.var 19)))) (.mul (.var 29) (.sq (.var 18)))) (.mul (.mul (.mul (.var 32) (.var 22)) (.var 25)) (.inv (.mul (.mul (.var 21) (.sq (.var 31))) (.pow (.var 36) 3)))))) (.inv (.mul (.var 32) (.var 17))))) (.mul (.mul (.mul (.var 15) (.inv (.mul (.mul (.var 21) (.sq (.var 31))) (.pow (.var 36) 3)))) (.sq (.var 36))) (.inv (.var 31))))) (.mul (.mul (.var 14) (.add (.add (.mul (.mul (.mul (.mul (.mul (.var 34) (.pow (.var 36) 3)) (.var 31)) (.cst (3) 1)) (.var 39)) (.var 16)) (.mul (.mul (.mul (.mul (.mul (.var 34) (.sq (.var 36))) (.var 31)) (.cst (3) 1)) (.var 9)) (.var 15))) (.mul (.mul (.mul (.mul (.sq (.var 36)) (.var 31)) (.cst (3) 1)) (.sq (.var 23))) (.var 16)))) (.inv (.var 32)))) (.mul (.mul (.var 0) (.var 14)) (.var 15))) (.mul (.mul (.mul (.mul (.var 7) (.var 14)) (.var 15)) (.var 34)) (.var 6))))) (.inv (.mul (.var 21) (.cst (1) 9)))))))))))))))))))))))))))))))))))))

theorem box_dd2 {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-281 : ℚ) / 250000) : ℚ) : ℝ) ≤ e_dd2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_dd2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((1 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): (delta4^a - delta4^t)/J (enclosures.py: "(delta4^a - delta4^t)/J"); DAG of 555 nodes, 33 shared -/
def e_dd4 : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 9)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.mul (.sq (.var 5)) (.var 0))
    (.lett (.mul (.var 4) (.var 0))
    (.lett (.mul (.sub (.var 6) (.var 9)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 10)) (.var 7)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 7) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 7) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 5) 3)) (.sq (.var 10)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 10) (.var 14)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 13)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 10))) (.pow (.var 15) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 14) (.add (.add (.add (.var 15) (.mul (.cst (3) 1) (.var 18))) (.mul (.mul (.mul (.cst (3) 1) (.var 14)) (.var 15)) (.var 18))) (.mul (.cst (3) 1) (.sq (.var 16))))))
    (.lett (.mul (.var 14) (.var 3))
    (.lett (.sub (.mul (.sub (.var 14) (.mul (.var 11) (.var 1))) (.sub (.var 14) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 15) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 17) (.var 17)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 18) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 16) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 19) (.var 1))))) (.sq (.mul (.mul (.var 19) (.var 18)) (.var 0)))))))
    (.lett (.add (.cst (1) 3) (.mul (.var 20) (.var 14)))
    (.lett (.mul (.sub (.var 23) (.var 26)) (.cst (1) 2))
    (.lett (.mul (.var 22) (.var 15))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 28)) (.var 25)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 27)) (.pow (.var 22) 3)) (.var 7)) (.var 12)) (.var 14)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.var 6)) (.var 12)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 25)) (.pow (.var 27) 3)) (.sq (.var 22))) (.var 7)) (.var 12))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.sq (.var 27))) (.sq (.var 22))) (.sq (.var 7))) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 25) 3)) (.pow (.var 27) 3)) (.var 22)) (.var 7)) (.var 6)) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 25) 3) (.sq (.var 27))) (.var 22)) (.sq (.var 6))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 25))) (.sq (.var 27))) (.var 22)) (.var 6)) (.var 7)) (.cst (3) 1)) (.sq (.var 14)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 25)) (.pow (.var 27) 3)) (.var 22)) (.sq (.var 7))) (.cst (3) 1)) (.var 14)))
    (.lett (.sub (.mul (.var 15) (.inv (.var 28))) (.mul (.mul (.var 26) (.var 28)) (.inv (.var 23))))
    (.lett (.mul (.sq (.var 7)) (.add (.sq (.var 9)) (.mul (.var 27) (.sq (.var 8)))))
    (.lett (.add (.cst (1) 1) (.mul (.var 28) (.var 42)))
    (.lett (.add (.cst (1) 1) (.mul (.var 29) (.var 41)))
    (.lett (.mul (.add (.var 0) (.mul (.var 29) (.var 40))) (.inv (.var 20)))
    (.lett (.mul (.mul (.mul (.neg (.pow (.var 28) 3)) (.var 27)) (.add (.add (.mul (.var 16) (.sub (.var 29) (.mul (.var 26) (.var 23)))) (.mul (.var 26) (.sq (.var 15)))) (.mul (.mul (.mul (.mul (.var 29) (.var 31)) (.var 19)) (.var 17)) (.inv (.var 22))))) (.inv (.mul (.var 29) (.var 14))))
    (.lett (.mul (.var 14) (.inv (.mul (.var 19) (.sq (.var 34)))))
    (.lett (.mul (.mul (.sq (.var 13)) (.add (.mul (.pow (.var 30) 4) (.var 35)) (.mul (.var 33) (.var 7)))) (.inv (.var 31)))
    (.mul (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 34)) (.var 33)) (.cst (272188377807) 1000000000000)) (.var 56)) (.add (.mul (.mul (.var 14) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 31) 4) (.var 36)) (.sq (.var 14))) (.var 34)) (.add (.mul (.cst (2) 1) (.sq (.var 16))) (.mul (.var 34) (.sq (.var 15))))) (.mul (.mul (.mul (.var 36) (.sq (.var 31))) (.var 21)) (.add (.add (.mul (.mul (.var 31) (.var 23)) (.var 16)) (.mul (.mul (.mul (.var 34) (.var 36)) (.var 23)) (.var 15))) (.mul (.mul (.var 34) (.sq (.var 36))) (.var 16))))) (.mul (.sq (.var 14)) (.var 8)))) (.inv (.var 32))) (.mul (.mul (.var 7) (.var 14)) (.var 6)))) (.mul (.mul (.mul (.mul (.var 24) (.var 5)) (.var 3)) (.var 33)) (.sub (.add (.add (.mul (.mul (.mul (.var 14) (.var 21)) (.var 36)) (.add (.mul (.var 23) (.var 2)) (.mul (.mul (.var 1) (.sq (.var 36))) (.inv (.var 31))))) (.mul (.mul (.mul (.mul (.var 7) (.var 14)) (.var 16)) (.var 34)) (.var 6))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 14) (.var 34)) (.sq (.var 36))) (.var 31)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 31) (.var 39)) (.var 16)) (.mul (.mul (.mul (.var 34) (.var 36)) (.var 39)) (.var 15))) (.mul (.mul (.var 36) (.var 23)) (.var 16)))) (.inv (.var 32)))) (.mul (.mul (.var 0) (.var 14)) (.var 16))))) (.mul (.mul (.mul (.mul (.mul (.var 24) (.var 5)) (.var 3)) (.var 33)) (.var 34)) (.add (.add (.mul (.mul (.mul (.var 14) (.var 21)) (.sq (.var 36))) (.sub (.mul (.mul (.mul (.var 36) (.sq (.var 31))) (.inv (.var 32))) (.add (.mul (.add (.sub (.var 42) (.mul (.var 35) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 34)) (.var 35))) (.mul (.mul (.cst (10) 1) (.sq (.var 34))) (.sq (.var 35)))) (.mul (.mul (.cst (5) 1) (.pow (.var 34) 3)) (.pow (.var 35) 3))) (.mul (.pow (.var 34) 4) (.pow (.var 35) 4))))) (.mul (.mul (.mul (.sq (.var 14)) (.var 34)) (.add (.mul (.cst (2) 1) (.sq (.var 16))) (.mul (.var 34) (.sq (.var 15))))) (.pow (.var 31) 5))) (.inv (.var 32))) (.mul (.mul (.sq (.var 14)) (.sq (.var 31))) (.var 2)))) (.mul (.mul (.mul (.sq (.var 14)) (.var 8)) (.inv (.var 32))) (.var 1)))) (.mul (.mul (.var 14) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 36) 3)) (.var 31)) (.cst (3) 1)) (.var 23)) (.var 16)) (.mul (.mul (.mul (.mul (.sq (.var 36)) (.var 31)) (.cst (3) 1)) (.sq (.var 23))) (.var 15)))) (.inv (.var 32)))) (.mul (.mul (.mul (.var 7) (.var 14)) (.var 6)) (.var 16))))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 5)) (.mul (.sub (.var 4) (.mul (.var 33) (.var 44))) (.inv (.var 24)))) (.var 34)) (.add (.sub (.add (.mul (.mul (.mul (.mul (.var 14) (.var 21)) (.sq (.var 31))) (.sq (.var 36))) (.add (.mul (.var 23) (.mul (.mul (.neg (.var 30)) (.add (.add (.mul (.var 26) (.sub (.var 32) (.mul (.var 29) (.var 19)))) (.mul (.var 29) (.sq (.var 18)))) (.mul (.mul (.mul (.var 32) (.var 22)) (.var 25)) (.inv (.mul (.mul (.var 21) (.sq (.var 31))) (.pow (.var 36) 3)))))) (.inv (.mul (.var 32) (.var 17))))) (.mul (.mul (.mul (.var 15) (.inv (.mul (.mul (.var 21) (.sq (.var 31))) (.pow (.var 36) 3)))) (.sq (.var 36))) (.inv (.var 31))))) (.mul (.mul (.var 14) (.add (.add (.mul (.mul (.mul (.mul (.mul (.var 34) (.pow (.var 36) 3)) (.var 31)) (.cst (3) 1)) (.var 39)) (.var 16)) (.mul (.mul (.mul (.mul (.mul (.var 34) (.sq (.var 36))) (.var 31)) (.cst (3) 1)) (.var 9)) (.var 15))) (.mul (.mul (.mul (.mul (.sq (.var 36)) (.var 31)) (.cst (3) 1)) (.sq (.var 23))) (.var 16)))) (.inv (.var 32)))) (.mul (.mul (.var 0) (.var 14)) (.var 15))) (.mul (.mul (.mul (.mul (.var 7) (.var 14)) (.var 15)) (.var 34)) (.var 6))))) (.inv (.mul (.var 21) (.cst (1) 9)))))))))))))))))))))))))))))))))))))

theorem box_dd4 {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-223 : ℚ) / 200000) : ℚ) : ℝ) ≤ e_dd4.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_dd4.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((11 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta2/J, a (b: the reflection) (enclosures.py: "delta2^a/J"); DAG of 791 nodes, 47 shared -/
def e_d2a : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.mul (.mul (.neg (.pow (.var 21) 3)) (.var 18)) (.add (.add (.mul (.var 7) (.sub (.var 19) (.mul (.var 17) (.var 14)))) (.mul (.var 17) (.sq (.var 6)))) (.mul (.mul (.mul (.mul (.var 19) (.var 23)) (.var 10)) (.var 8)) (.inv (.var 13))))) (.inv (.mul (.var 19) (.var 5))))
    (.lett (.mul (.var 10) (.cst (1) 9))
    (.lett (.mul (.mul (.var 11) (.add (.mul (.sq (.var 27)) (.sub (.mul (.sub (.mul (.var 26) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 25)) (.var 26))) (.mul (.sq (.var 25)) (.sq (.var 26))))) (.var 33)) (.inv (.var 21))) (.var 1))) (.mul (.var 28) (.add (.var 27) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 3) (.add (.cst (1) 1) (.mul (.var 26) (.var 4))))
    (.lett (.mul (.sq (.var 6)) (.add (.sq (.var 8)) (.mul (.var 27) (.sq (.var 7)))))
    (.lett (.mul (.mul (.cst (-2) 1) (.var 28)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 29) (.var 3))))
    (.lett (.add (.cst (1) 1) (.mul (.var 30) (.var 27)))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 31) (.var 9))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 32) (.var 6))))
    (.lett (.add (.cst (1) 1) (.mul (.var 33) (.var 47)))
    (.lett (.add (.cst (1) 1) (.mul (.var 34) (.var 47)))
    (.lett (.sub (.mul (.var 23) (.inv (.var 37))) (.mul (.mul (.var 35) (.var 37)) (.inv (.var 33))))
    (.lett (.mul (.mul (.mul (.cst (2) 1) (.var 0)) (.var 15)) (.inv (.var 11)))
    (.lett (.add (.cst (1) 1) (.mul (.var 37) (.var 48)))
    (.lett (.add (.cst (1) 1) (.mul (.var 38) (.var 50)))
    (.lett (.add (.cst (1) 3) (.mul (.var 39) (.var 32)))
    (.lett (.mul (.sub (.var 42) (.var 45)) (.cst (1) 2))
    (.lett (.mul (.var 41) (.var 33))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 47)) (.var 44)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 46)) (.pow (.var 42) 3)) (.var 25)) (.var 30)) (.var 32)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 44)) (.sq (.var 46))) (.sq (.var 42))) (.var 24)) (.var 30)) (.var 32))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 44)) (.pow (.var 46) 3)) (.sq (.var 42))) (.var 25)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 44)) (.sq (.var 46))) (.sq (.var 42))) (.sq (.var 25))) (.cst (3) 1)) (.var 49))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 44) 3)) (.pow (.var 46) 3)) (.var 42)) (.var 25)) (.var 24)) (.cst (3) 1)) (.var 49))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 44))) (.pow (.var 46) 3)) (.var 42)) (.sq (.var 25))) (.cst (3) 1)) (.var 32))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 44) 3) (.sq (.var 46))) (.var 42)) (.sq (.var 24))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 44))) (.sq (.var 46))) (.var 42)) (.var 24)) (.var 25)) (.cst (3) 1)) (.sq (.var 32)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 44)) (.pow (.var 46) 3)) (.var 42)) (.sq (.var 25))) (.cst (3) 1)) (.var 32)))
    (.lett (.mul (.sub (.var 7) (.mul (.var 44) (.var 54))) (.inv (.var 34)))
    (.lett (.mul (.var 27) (.inv (.mul (.var 32) (.sq (.var 48)))))
    (.lett (.mul (.mul (.sq (.var 26)) (.add (.mul (.pow (.var 45) 4) (.var 49)) (.mul (.var 47) (.var 2)))) (.inv (.var 43)))
    (.add (.mul (.add (.add (.add (.add (.mul (.var 47) (.add (.add (.add (.add (.add (.var 45) (.mul (.var 26) (.var 25))) (.mul (.var 22) (.var 21))) (.mul (.var 19) (.var 18))) (.mul (.add (.add (.var 59) (.var 61)) (.mul (.mul (.var 48) (.var 59)) (.var 61))) (.mul (.var 18) (.add (.cst (1) 1) (.mul (.var 48) (.var 19)))))) (.add (.add (.add (.add (.var 45) (.mul (.var 26) (.var 17))) (.mul (.var 22) (.var 16))) (.mul (.var 19) (.var 15))) (.mul (.add (.add (.var 60) (.var 62)) (.mul (.mul (.var 48) (.var 60)) (.var 62))) (.mul (.var 15) (.add (.cst (1) 1) (.mul (.var 48) (.var 19)))))))) (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 48) (.var 45))) (.add (.cst (1) 1) (.mul (.var 48) (.var 26)))) (.add (.cst (1) 1) (.mul (.var 48) (.var 22)))) (.add (.cst (1) 1) (.mul (.var 48) (.var 19))))) (.mul (.sub (.mul (.var 14) (.var 58)) (.mul (.var 13) (.var 57))) (.cst (1) 2)))) (.mul (.mul (.mul (.var 11) (.var 28)) (.sub (.cst (1) 1) (.mul (.mul (.var 48) (.var 48)) (.var 20)))) (.add (.mul (.sub (.mul (.var 13) (.var 10)) (.mul (.var 14) (.var 9))) (.inv (.var 37))) (.mul (.mul (.var 47) (.add (.mul (.var 13) (.var 57)) (.mul (.var 14) (.var 58)))) (.inv (.var 37)))))) (.mul (.mul (.mul (.neg (.var 11)) (.pow (.var 47) 3)) (.var 20)) (.mul (.mul (.cst (2) 1) (.var 66)) (.cst (272188377807) 1000000000000)))) (.mul (.var 11) (.add (.add (.mul (.mul (.var 29) (.sub (.cst (1) 1) (.mul (.mul (.mul (.cst (2) 1) (.var 48)) (.var 48)) (.var 20)))) (.add (.mul (.mul (.mul (.mul (.var 64) (.pow (.var 47) 3)) (.cst (74086513013206170129249) 1000000000000000000000000)) (.cst (1) 1)) (.inv (.var 37))) (.mul (.mul (.var 14) (.sub (.mul (.mul (.mul (.var 63) (.var 47)) (.cst (11260236241775126857969) 1000000000000000000000000)) (.cst (1) 2)) (.add (.var 57) (.var 58)))) (.cst (1) 2)))) (.mul (.mul (.var 28) (.sub (.cst (1) 1) (.mul (.mul (.var 48) (.var 48)) (.var 20)))) (.add (.mul (.var 13) (.mul (.add (.var 10) (.mul (.var 47) (.var 57))) (.inv (.var 37)))) (.mul (.var 14) (.mul (.sub (.var 9) (.mul (.var 47) (.var 58))) (.inv (.var 37))))))) (.mul (.mul (.neg (.pow (.var 47) 3)) (.var 20)) (.mul (.mul (.cst (2) 1) (.var 65)) (.cst (272188377807) 1000000000000)))))) (.cst (1) 2)) (.mul (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 48)) (.var 47)) (.cst (272188377807) 1000000000000)) (.var 69)) (.add (.mul (.mul (.var 27) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 46) 4) (.var 50)) (.sq (.var 27))) (.var 48)) (.add (.mul (.cst (2) 1) (.sq (.var 29))) (.mul (.var 48) (.sq (.var 28))))) (.mul (.mul (.mul (.var 50) (.sq (.var 46))) (.var 34)) (.add (.add (.mul (.mul (.var 46) (.var 36)) (.var 29)) (.mul (.mul (.mul (.var 48) (.var 50)) (.var 36)) (.var 28))) (.mul (.mul (.var 48) (.sq (.var 50))) (.var 29))))) (.mul (.sq (.var 27)) (.var 3)))) (.inv (.var 44))) (.mul (.mul (.var 12) (.var 27)) (.var 20)))) (.mul (.mul (.mul (.mul (.var 37) (.var 13)) (.var 2)) (.var 47)) (.sub (.add (.add (.mul (.mul (.mul (.var 27) (.var 34)) (.var 50)) (.add (.mul (.var 36) (.var 24)) (.mul (.mul (.var 1) (.sq (.var 50))) (.inv (.var 46))))) (.mul (.mul (.mul (.mul (.var 12) (.var 27)) (.var 29)) (.var 48)) (.var 20))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 27) (.var 48)) (.sq (.var 50))) (.var 46)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 46) (.var 53)) (.var 29)) (.mul (.mul (.mul (.var 48) (.var 50)) (.var 53)) (.var 28))) (.mul (.mul (.var 50) (.var 36)) (.var 29)))) (.inv (.var 44)))) (.mul (.mul (.var 0) (.var 27)) (.var 29))))) (.mul (.mul (.mul (.mul (.mul (.var 37) (.var 13)) (.var 2)) (.var 47)) (.var 48)) (.add (.add (.mul (.mul (.mul (.var 27) (.var 34)) (.sq (.var 50))) (.sub (.mul (.mul (.mul (.var 50) (.sq (.var 46))) (.inv (.var 44))) (.add (.mul (.add (.sub (.var 56) (.mul (.var 49) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 48)) (.var 49))) (.mul (.mul (.cst (10) 1) (.sq (.var 48))) (.sq (.var 49)))) (.mul (.mul (.cst (5) 1) (.pow (.var 48) 3)) (.pow (.var 49) 3))) (.mul (.pow (.var 48) 4) (.pow (.var 49) 4))))) (.mul (.mul (.mul (.sq (.var 27)) (.var 48)) (.add (.mul (.cst (2) 1) (.sq (.var 29))) (.mul (.var 48) (.sq (.var 28))))) (.pow (.var 46) 5))) (.inv (.var 44))) (.mul (.mul (.sq (.var 27)) (.sq (.var 46))) (.var 24)))) (.mul (.mul (.mul (.sq (.var 27)) (.var 3)) (.inv (.var 44))) (.var 1)))) (.mul (.mul (.var 27) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 50) 3)) (.var 46)) (.cst (3) 1)) (.var 36)) (.var 29)) (.mul (.mul (.mul (.mul (.sq (.var 50)) (.var 46)) (.cst (3) 1)) (.sq (.var 36))) (.var 28)))) (.inv (.var 44)))) (.mul (.mul (.mul (.var 12) (.var 27)) (.var 20)) (.var 29))))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 13)) (.mul (.add (.var 10) (.mul (.var 47) (.var 57))) (.inv (.var 37)))) (.var 48)) (.add (.sub (.add (.mul (.mul (.mul (.mul (.var 27) (.var 34)) (.sq (.var 46))) (.sq (.var 50))) (.add (.mul (.var 36) (.mul (.mul (.neg (.var 43)) (.add (.add (.mul (.var 39) (.sub (.var 44) (.mul (.var 42) (.var 32)))) (.mul (.var 42) (.sq (.var 31)))) (.mul (.mul (.mul (.var 44) (.var 35)) (.var 38)) (.inv (.mul (.mul (.var 34) (.sq (.var 46))) (.pow (.var 50) 3)))))) (.inv (.mul (.var 44) (.var 30))))) (.mul (.mul (.mul (.var 28) (.inv (.mul (.mul (.var 34) (.sq (.var 46))) (.pow (.var 50) 3)))) (.sq (.var 50))) (.inv (.var 46))))) (.mul (.mul (.var 27) (.add (.add (.mul (.mul (.mul (.mul (.mul (.var 48) (.pow (.var 50) 3)) (.var 46)) (.cst (3) 1)) (.var 53)) (.var 29)) (.mul (.mul (.mul (.mul (.mul (.var 48) (.sq (.var 50))) (.var 46)) (.cst (3) 1)) (.var 4)) (.var 28))) (.mul (.mul (.mul (.mul (.sq (.var 50)) (.var 46)) (.cst (3) 1)) (.sq (.var 36))) (.var 29)))) (.inv (.var 44)))) (.mul (.mul (.var 0) (.var 27)) (.var 28))) (.mul (.mul (.mul (.mul (.var 12) (.var 27)) (.var 28)) (.var 48)) (.var 20))))) (.inv (.var 23)))))))))))))))))))))))))))))))))))))))))))))))))))

theorem box_d2a {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((3621 : ℚ) / 10000) : ℚ) : ℝ) ≤ e_d2a.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d2a.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((36633 : ℚ) / 100000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta4/J, a (b: the reflection) (enclosures.py: "delta4^a/J"); DAG of 791 nodes, 47 shared -/
def e_d4a : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.mul (.sub (.var 6) (.var 5)) (.inv (.var 4))) (.mul (.var 4) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 3) (.var 11)))
    (.lett (.mul (.sq (.var 6)) (.var 2))
    (.lett (.mul (.var 5) (.var 0))
    (.lett (.mul (.sub (.var 7) (.var 10)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 11)) (.var 8)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 8) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 8) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 11)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 3) (.mul (.var 11) (.var 15)))
    (.lett (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 14)) (.var 0))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 12))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 13) (.mul (.var 11) (.var 1))) (.sub (.var 13) (.mul (.var 11) (.var 8)))) (.mul (.sq (.var 11)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 14) (.mul (.var 12) (.var 9))) (.var 8)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 13)) (.var 5)) (.var 3))) (.inv (.mul (.var 7) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 14)) (.var 6)) (.var 9)) (.mul (.sub (.var 15) (.mul (.var 13) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.mul (.mul (.neg (.var 0)) (.var 21)) (.add (.mul (.cst (2) 1) (.sq (.var 2))) (.mul (.var 21) (.sq (.var 1))))) (.inv (.add (.mul (.cst (1) 1) (.inv (.var 0))) (.cst (1) 1))))
    (.lett (.add (.cst (1) 1) (.mul (.var 22) (.var 19)))
    (.lett (.mul (.mul (.mul (.neg (.pow (.var 21) 3)) (.var 18)) (.add (.add (.mul (.var 7) (.sub (.var 19) (.mul (.var 17) (.var 14)))) (.mul (.var 17) (.sq (.var 6)))) (.mul (.mul (.mul (.mul (.var 19) (.var 23)) (.var 10)) (.var 8)) (.inv (.var 13))))) (.inv (.mul (.var 19) (.var 5))))
    (.lett (.mul (.var 10) (.cst (1) 9))
    (.lett (.mul (.mul (.var 11) (.add (.mul (.sq (.var 27)) (.sub (.mul (.sub (.mul (.var 26) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 25)) (.var 26))) (.mul (.sq (.var 25)) (.sq (.var 26))))) (.var 33)) (.inv (.var 21))) (.var 1))) (.mul (.var 28) (.add (.var 27) (.cst (1) 3))))) (.inv (.var 0)))
    (.lett (.mul (.var 3) (.add (.cst (1) 1) (.mul (.var 26) (.var 4))))
    (.lett (.mul (.sq (.var 6)) (.add (.sq (.var 8)) (.mul (.var 27) (.sq (.var 7)))))
    (.lett (.mul (.mul (.cst (-2) 1) (.var 28)) (.var 0))
    (.lett (.mul (.var 2) (.add (.cst (1) 1) (.mul (.var 29) (.var 3))))
    (.lett (.add (.cst (1) 1) (.mul (.var 30) (.var 27)))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 31) (.var 9))))
    (.lett (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 32) (.var 6))))
    (.lett (.add (.cst (1) 1) (.mul (.var 33) (.var 47)))
    (.lett (.add (.cst (1) 1) (.mul (.var 34) (.var 47)))
    (.lett (.sub (.mul (.var 23) (.inv (.var 37))) (.mul (.mul (.var 35) (.var 37)) (.inv (.var 33))))
    (.lett (.mul (.mul (.mul (.cst (2) 1) (.var 0)) (.var 15)) (.inv (.var 11)))
    (.lett (.add (.cst (1) 1) (.mul (.var 37) (.var 48)))
    (.lett (.add (.cst (1) 1) (.mul (.var 38) (.var 50)))
    (.lett (.add (.cst (1) 3) (.mul (.var 39) (.var 32)))
    (.lett (.mul (.sub (.var 42) (.var 45)) (.cst (1) 2))
    (.lett (.mul (.var 41) (.var 33))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 47)) (.var 44)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 46)) (.pow (.var 42) 3)) (.var 25)) (.var 30)) (.var 32)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 44)) (.sq (.var 46))) (.sq (.var 42))) (.var 24)) (.var 30)) (.var 32))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 44)) (.pow (.var 46) 3)) (.sq (.var 42))) (.var 25)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 44)) (.sq (.var 46))) (.sq (.var 42))) (.sq (.var 25))) (.cst (3) 1)) (.var 49))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 44) 3)) (.pow (.var 46) 3)) (.var 42)) (.var 25)) (.var 24)) (.cst (3) 1)) (.var 49))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 44))) (.pow (.var 46) 3)) (.var 42)) (.sq (.var 25))) (.cst (3) 1)) (.var 32))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 44) 3) (.sq (.var 46))) (.var 42)) (.sq (.var 24))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 44))) (.sq (.var 46))) (.var 42)) (.var 24)) (.var 25)) (.cst (3) 1)) (.sq (.var 32)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 44)) (.pow (.var 46) 3)) (.var 42)) (.sq (.var 25))) (.cst (3) 1)) (.var 32)))
    (.lett (.mul (.add (.var 6) (.mul (.var 44) (.var 55))) (.inv (.var 34)))
    (.lett (.mul (.var 27) (.inv (.mul (.var 32) (.sq (.var 48)))))
    (.lett (.mul (.mul (.sq (.var 26)) (.add (.mul (.pow (.var 45) 4) (.var 49)) (.mul (.var 47) (.var 2)))) (.inv (.var 43)))
    (.add (.mul (.sub (.add (.add (.add (.mul (.var 47) (.add (.add (.add (.add (.add (.var 45) (.mul (.var 26) (.var 25))) (.mul (.var 22) (.var 21))) (.mul (.var 19) (.var 18))) (.mul (.add (.add (.var 59) (.var 61)) (.mul (.mul (.var 48) (.var 59)) (.var 61))) (.mul (.var 18) (.add (.cst (1) 1) (.mul (.var 48) (.var 19)))))) (.add (.add (.add (.add (.var 45) (.mul (.var 26) (.var 17))) (.mul (.var 22) (.var 16))) (.mul (.var 19) (.var 15))) (.mul (.add (.add (.var 60) (.var 62)) (.mul (.mul (.var 48) (.var 60)) (.var 62))) (.mul (.var 15) (.add (.cst (1) 1) (.mul (.var 48) (.var 19)))))))) (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 48) (.var 45))) (.add (.cst (1) 1) (.mul (.var 48) (.var 26)))) (.add (.cst (1) 1) (.mul (.var 48) (.var 22)))) (.add (.cst (1) 1) (.mul (.var 48) (.var 19))))) (.mul (.sub (.mul (.var 14) (.var 58)) (.mul (.var 13) (.var 57))) (.cst (1) 2)))) (.mul (.mul (.mul (.var 11) (.var 28)) (.sub (.cst (1) 1) (.mul (.mul (.var 48) (.var 48)) (.var 20)))) (.add (.mul (.sub (.mul (.var 13) (.var 10)) (.mul (.var 14) (.var 9))) (.inv (.var 37))) (.mul (.mul (.var 47) (.add (.mul (.var 13) (.var 57)) (.mul (.var 14) (.var 58)))) (.inv (.var 37)))))) (.mul (.mul (.mul (.neg (.var 11)) (.pow (.var 47) 3)) (.var 20)) (.mul (.mul (.cst (2) 1) (.var 66)) (.cst (272188377807) 1000000000000)))) (.mul (.var 11) (.add (.add (.mul (.mul (.var 29) (.sub (.cst (1) 1) (.mul (.mul (.mul (.cst (2) 1) (.var 48)) (.var 48)) (.var 20)))) (.add (.mul (.mul (.mul (.mul (.var 64) (.pow (.var 47) 3)) (.cst (74086513013206170129249) 1000000000000000000000000)) (.cst (1) 1)) (.inv (.var 37))) (.mul (.mul (.var 14) (.sub (.mul (.mul (.mul (.var 63) (.var 47)) (.cst (11260236241775126857969) 1000000000000000000000000)) (.cst (1) 2)) (.add (.var 57) (.var 58)))) (.cst (1) 2)))) (.mul (.mul (.var 28) (.sub (.cst (1) 1) (.mul (.mul (.var 48) (.var 48)) (.var 20)))) (.add (.mul (.var 13) (.mul (.add (.var 10) (.mul (.var 47) (.var 57))) (.inv (.var 37)))) (.mul (.var 14) (.mul (.sub (.var 9) (.mul (.var 47) (.var 58))) (.inv (.var 37))))))) (.mul (.mul (.neg (.pow (.var 47) 3)) (.var 20)) (.mul (.mul (.cst (2) 1) (.var 65)) (.cst (272188377807) 1000000000000)))))) (.cst (1) 2)) (.mul (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 48)) (.var 47)) (.cst (272188377807) 1000000000000)) (.var 70)) (.add (.mul (.mul (.var 27) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 46) 4) (.var 50)) (.sq (.var 27))) (.var 48)) (.add (.mul (.cst (2) 1) (.sq (.var 29))) (.mul (.var 48) (.sq (.var 28))))) (.mul (.mul (.mul (.var 50) (.sq (.var 46))) (.var 34)) (.add (.add (.mul (.mul (.var 46) (.var 36)) (.var 29)) (.mul (.mul (.mul (.var 48) (.var 50)) (.var 36)) (.var 28))) (.mul (.mul (.var 48) (.sq (.var 50))) (.var 29))))) (.mul (.sq (.var 27)) (.var 3)))) (.inv (.var 44))) (.mul (.mul (.var 12) (.var 27)) (.var 20)))) (.mul (.mul (.mul (.mul (.var 37) (.var 14)) (.var 2)) (.var 47)) (.sub (.add (.add (.mul (.mul (.mul (.var 27) (.var 34)) (.var 50)) (.add (.mul (.var 36) (.var 24)) (.mul (.mul (.var 1) (.sq (.var 50))) (.inv (.var 46))))) (.mul (.mul (.mul (.mul (.var 12) (.var 27)) (.var 29)) (.var 48)) (.var 20))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 27) (.var 48)) (.sq (.var 50))) (.var 46)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 46) (.var 53)) (.var 29)) (.mul (.mul (.mul (.var 48) (.var 50)) (.var 53)) (.var 28))) (.mul (.mul (.var 50) (.var 36)) (.var 29)))) (.inv (.var 44)))) (.mul (.mul (.var 0) (.var 27)) (.var 29))))) (.mul (.mul (.mul (.mul (.mul (.var 37) (.var 14)) (.var 2)) (.var 47)) (.var 48)) (.add (.add (.mul (.mul (.mul (.var 27) (.var 34)) (.sq (.var 50))) (.sub (.mul (.mul (.mul (.var 50) (.sq (.var 46))) (.inv (.var 44))) (.add (.mul (.add (.sub (.var 56) (.mul (.var 49) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 48)) (.var 49))) (.mul (.mul (.cst (10) 1) (.sq (.var 48))) (.sq (.var 49)))) (.mul (.mul (.cst (5) 1) (.pow (.var 48) 3)) (.pow (.var 49) 3))) (.mul (.pow (.var 48) 4) (.pow (.var 49) 4))))) (.mul (.mul (.mul (.sq (.var 27)) (.var 48)) (.add (.mul (.cst (2) 1) (.sq (.var 29))) (.mul (.var 48) (.sq (.var 28))))) (.pow (.var 46) 5))) (.inv (.var 44))) (.mul (.mul (.sq (.var 27)) (.sq (.var 46))) (.var 24)))) (.mul (.mul (.mul (.sq (.var 27)) (.var 3)) (.inv (.var 44))) (.var 1)))) (.mul (.mul (.var 27) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 50) 3)) (.var 46)) (.cst (3) 1)) (.var 36)) (.var 29)) (.mul (.mul (.mul (.mul (.sq (.var 50)) (.var 46)) (.cst (3) 1)) (.sq (.var 36))) (.var 28)))) (.inv (.var 44)))) (.mul (.mul (.mul (.var 12) (.var 27)) (.var 20)) (.var 29))))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 14)) (.mul (.sub (.var 9) (.mul (.var 47) (.var 58))) (.inv (.var 37)))) (.var 48)) (.add (.sub (.add (.mul (.mul (.mul (.mul (.var 27) (.var 34)) (.sq (.var 46))) (.sq (.var 50))) (.add (.mul (.var 36) (.mul (.mul (.neg (.var 43)) (.add (.add (.mul (.var 39) (.sub (.var 44) (.mul (.var 42) (.var 32)))) (.mul (.var 42) (.sq (.var 31)))) (.mul (.mul (.mul (.var 44) (.var 35)) (.var 38)) (.inv (.mul (.mul (.var 34) (.sq (.var 46))) (.pow (.var 50) 3)))))) (.inv (.mul (.var 44) (.var 30))))) (.mul (.mul (.mul (.var 28) (.inv (.mul (.mul (.var 34) (.sq (.var 46))) (.pow (.var 50) 3)))) (.sq (.var 50))) (.inv (.var 46))))) (.mul (.mul (.var 27) (.add (.add (.mul (.mul (.mul (.mul (.mul (.var 48) (.pow (.var 50) 3)) (.var 46)) (.cst (3) 1)) (.var 53)) (.var 29)) (.mul (.mul (.mul (.mul (.mul (.var 48) (.sq (.var 50))) (.var 46)) (.cst (3) 1)) (.var 4)) (.var 28))) (.mul (.mul (.mul (.mul (.sq (.var 50)) (.var 46)) (.cst (3) 1)) (.sq (.var 36))) (.var 29)))) (.inv (.var 44)))) (.mul (.mul (.var 0) (.var 27)) (.var 28))) (.mul (.mul (.mul (.mul (.var 12) (.var 27)) (.var 28)) (.var 48)) (.var 20))))) (.inv (.var 23)))))))))))))))))))))))))))))))))))))))))))))))))))

theorem box_d4a {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-4607 : ℚ) / 12500) : ℚ) : ℝ) ≤ e_d4a.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d4a.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((-36433 : ℚ) / 100000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): (delta2 - delta4)/J, a (b: the reflection) (enclosures.py: "(delta2^a - delta4^a)/J"); DAG of 664 nodes, 41 shared -/
def e_dmda : Ex :=
  (.lett (.add (.cst (1) 3) (.mul (.var 1) (.var 5)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.sub (.mul (.var 1) (.inv (.var 5))) (.mul (.mul (.var 3) (.var 5)) (.inv (.var 0))))
    (.lett (.add (.cst (1) 1) (.mul (.var 4) (.var 12)))
    (.lett (.mul (.sq (.var 7)) (.var 2))
    (.lett (.mul (.var 6) (.var 0))
    (.lett (.mul (.sub (.var 8) (.var 11)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 12)) (.var 9)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 9) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 9) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 7) 3)) (.sq (.var 12)))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 14)) (.var 10))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.mul (.var 0) (.sq (.var 11))) (.pow (.var 16) 3))
    (.lett (.add (.cst (1) 1) (.mul (.var 15) (.add (.add (.add (.var 16) (.mul (.cst (3) 1) (.var 19))) (.mul (.mul (.mul (.cst (3) 1) (.var 15)) (.var 16)) (.var 19))) (.mul (.cst (3) 1) (.sq (.var 17))))))
    (.lett (.mul (.var 15) (.var 3))
    (.lett (.sub (.mul (.sub (.var 12) (.mul (.var 10) (.var 1))) (.sub (.var 12) (.mul (.var 10) (.var 7)))) (.mul (.sq (.var 10)) (.sq (.var 0))))
    (.lett (.mul (.add (.mul (.sub (.var 13) (.mul (.var 11) (.var 8))) (.var 7)) (.mul (.mul (.mul (.mul (.var 18) (.var 18)) (.var 12)) (.var 5)) (.var 3))) (.inv (.mul (.var 6) (.var 0))))
    (.lett (.mul (.add (.mul (.mul (.mul (.var 19) (.var 13)) (.var 6)) (.var 8)) (.mul (.sub (.var 14) (.mul (.var 12) (.var 3))) (.var 4))) (.inv (.var 1)))
    (.lett (.mul (.cst (1) 1) (.inv (.sqrt (.add (.add (.cst (1) 1) (.mul (.cst (2) 1) (.sq (.mul (.var 20) (.var 1))))) (.sq (.mul (.mul (.var 20) (.var 19)) (.var 0)))))))
    (.lett (.mul (.var 7) (.cst (1) 9))
    (.lett (.mul (.sq (.var 1)) (.add (.sq (.var 3)) (.mul (.var 22) (.sq (.var 2)))))
    (.lett (.add (.cst (1) 1) (.mul (.var 23) (.var 37)))
    (.lett (.add (.cst (1) 1) (.mul (.var 24) (.var 37)))
    (.lett (.add (.cst (1) 1) (.mul (.var 25) (.var 36)))
    (.lett (.add (.cst (1) 1) (.mul (.var 26) (.var 38)))
    (.lett (.add (.cst (1) 3) (.mul (.var 27) (.var 19)))
    (.lett (.mul (.sub (.var 30) (.var 33)) (.cst (1) 2))
    (.lett (.mul (.var 29) (.var 20))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 35)) (.var 32)) (.cst (1) 2))
    (.lett (.add (.add (.add (.mul (.mul (.cst (3) 1) (.var 3)) (.var 2)) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 0))) (.mul (.var 1) (.var 0)))
    (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 34)) (.pow (.var 29) 3)) (.var 13)) (.var 18)) (.var 30)) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 32)) (.sq (.var 34))) (.sq (.var 29))) (.var 12)) (.var 18)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 32)) (.pow (.var 34) 3)) (.sq (.var 29))) (.var 13)) (.var 18))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 32)) (.sq (.var 34))) (.sq (.var 29))) (.sq (.var 13))) (.cst (3) 1)) (.var 37))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 32) 3)) (.pow (.var 34) 3)) (.var 29)) (.var 13)) (.var 12)) (.cst (3) 1)) (.var 37))) (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 32))) (.pow (.var 34) 3)) (.var 29)) (.sq (.var 13))) (.cst (3) 1)) (.var 30))) (.mul (.mul (.mul (.mul (.mul (.pow (.var 32) 3) (.sq (.var 34))) (.var 29)) (.sq (.var 12))) (.cst (3) 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.sq (.var 32))) (.sq (.var 34))) (.var 29)) (.var 12)) (.var 13)) (.cst (3) 1)) (.sq (.var 30)))) (.mul (.mul (.mul (.mul (.mul (.sq (.var 32)) (.pow (.var 34) 3)) (.var 29)) (.sq (.var 13))) (.cst (3) 1)) (.var 30)))
    (.lett (.add (.mul (.mul (.var 12) (.sub (.add (.mul (.mul (.mul (.mul (.pow (.var 30) 4) (.var 35)) (.sq (.var 12))) (.var 33)) (.add (.mul (.cst (2) 1) (.sq (.var 14))) (.mul (.var 33) (.sq (.var 13))))) (.mul (.mul (.mul (.var 35) (.sq (.var 30))) (.var 19)) (.add (.add (.mul (.mul (.var 30) (.var 31)) (.var 14)) (.mul (.mul (.mul (.var 33) (.var 35)) (.var 31)) (.var 13))) (.mul (.mul (.var 33) (.sq (.var 35))) (.var 14))))) (.mul (.sq (.var 12)) (.var 0)))) (.inv (.var 28))) (.mul (.mul (.var 29) (.var 12)) (.var 10)))
    (.lett (.mul (.sub (.var 8) (.mul (.var 33) (.var 43))) (.inv (.var 22)))
    (.lett (.mul (.mul (.mul (.neg (.pow (.var 32) 3)) (.var 29)) (.add (.add (.mul (.var 19) (.sub (.var 30) (.mul (.var 28) (.var 25)))) (.mul (.var 28) (.sq (.var 18)))) (.mul (.mul (.mul (.mul (.var 30) (.var 35)) (.var 22)) (.var 20)) (.inv (.var 24))))) (.inv (.mul (.var 30) (.var 17))))
    (.lett (.mul (.var 17) (.inv (.mul (.var 22) (.sq (.var 38)))))
    (.lett (.mul (.mul (.sq (.var 16)) (.add (.mul (.pow (.var 34) 4) (.var 39)) (.mul (.var 37) (.var 4)))) (.inv (.var 32)))
    (.lett (.sub (.add (.add (.mul (.mul (.mul (.var 17) (.var 24)) (.var 40)) (.add (.mul (.var 36) (.var 2)) (.mul (.mul (.var 1) (.sq (.var 40))) (.inv (.var 35))))) (.mul (.mul (.mul (.mul (.var 34) (.var 17)) (.var 19)) (.var 38)) (.var 15))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 17) (.var 38)) (.sq (.var 40))) (.var 35)) (.cst (3) 1)) (.add (.add (.mul (.mul (.var 35) (.var 43)) (.var 19)) (.mul (.mul (.mul (.var 38) (.var 40)) (.var 43)) (.var 18))) (.mul (.mul (.var 40) (.var 36)) (.var 19)))) (.inv (.var 33)))) (.mul (.mul (.var 0) (.var 17)) (.var 19)))
    (.lett (.add (.add (.mul (.mul (.mul (.var 18) (.var 25)) (.sq (.var 41))) (.sub (.mul (.mul (.mul (.var 41) (.sq (.var 36))) (.inv (.var 34))) (.add (.mul (.add (.sub (.var 47) (.mul (.var 40) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 39)) (.var 40))) (.mul (.mul (.cst (10) 1) (.sq (.var 39))) (.sq (.var 40)))) (.mul (.mul (.cst (5) 1) (.pow (.var 39) 3)) (.pow (.var 40) 3))) (.mul (.pow (.var 39) 4) (.pow (.var 40) 4))))) (.mul (.mul (.mul (.sq (.var 18)) (.var 39)) (.add (.mul (.cst (2) 1) (.sq (.var 20))) (.mul (.var 39) (.sq (.var 19))))) (.pow (.var 36) 5))) (.inv (.var 34))) (.mul (.mul (.sq (.var 18)) (.sq (.var 36))) (.var 3)))) (.mul (.mul (.mul (.sq (.var 18)) (.var 6)) (.inv (.var 34))) (.var 2)))) (.mul (.mul (.var 18) (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.pow (.var 41) 3)) (.var 36)) (.cst (3) 1)) (.var 37)) (.var 20)) (.mul (.mul (.mul (.mul (.sq (.var 41)) (.var 36)) (.cst (3) 1)) (.sq (.var 37))) (.var 19)))) (.inv (.var 34)))) (.mul (.mul (.mul (.var 35) (.var 18)) (.var 16)) (.var 20)))
    (.lett (.add (.sub (.add (.mul (.mul (.mul (.mul (.var 19) (.var 26)) (.sq (.var 37))) (.sq (.var 42))) (.add (.mul (.var 38) (.mul (.mul (.neg (.var 34)) (.add (.add (.mul (.var 30) (.sub (.var 35) (.mul (.var 33) (.var 24)))) (.mul (.var 33) (.sq (.var 23)))) (.mul (.mul (.mul (.var 35) (.var 27)) (.var 29)) (.inv (.mul (.mul (.var 26) (.sq (.var 37))) (.pow (.var 42) 3)))))) (.inv (.mul (.var 35) (.var 22))))) (.mul (.mul (.mul (.var 20) (.inv (.mul (.mul (.var 26) (.sq (.var 37))) (.pow (.var 42) 3)))) (.sq (.var 42))) (.inv (.var 37))))) (.mul (.mul (.var 19) (.add (.add (.mul (.mul (.mul (.mul (.mul (.var 40) (.pow (.var 42) 3)) (.var 37)) (.cst (3) 1)) (.var 45)) (.var 21)) (.mul (.mul (.mul (.mul (.mul (.var 40) (.sq (.var 42))) (.var 37)) (.cst (3) 1)) (.var 8)) (.var 20))) (.mul (.mul (.mul (.mul (.sq (.var 42)) (.var 37)) (.cst (3) 1)) (.sq (.var 38))) (.var 21)))) (.inv (.var 35)))) (.mul (.mul (.var 2) (.var 19)) (.var 20))) (.mul (.mul (.mul (.mul (.var 36) (.var 19)) (.var 20)) (.var 40)) (.var 17)))
    (.lett (.mul (.add (.var 14) (.mul (.var 40) (.var 51))) (.inv (.var 29)))
    (.sub (.add (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 38)) (.var 21)) (.inv (.var 20))) (.add (.add (.mul (.mul (.var 23) (.sub (.cst (1) 1) (.mul (.mul (.mul (.cst (2) 1) (.var 42)) (.var 42)) (.var 19)))) (.add (.mul (.mul (.mul (.mul (.var 58) (.pow (.var 41) 3)) (.cst (74086513013206170129249) 1000000000000000000000000)) (.cst (1) 1)) (.inv (.var 30))) (.mul (.mul (.var 18) (.sub (.mul (.mul (.mul (.var 57) (.var 41)) (.cst (11260236241775126857969) 1000000000000000000000000)) (.cst (1) 2)) (.add (.var 51) (.var 52)))) (.cst (1) 2)))) (.mul (.mul (.var 22) (.sub (.cst (1) 1) (.mul (.mul (.var 42) (.var 42)) (.var 19)))) (.add (.mul (.var 17) (.mul (.add (.var 16) (.mul (.var 41) (.var 51))) (.inv (.var 30)))) (.mul (.var 18) (.mul (.sub (.var 15) (.mul (.var 41) (.var 52))) (.inv (.var 30))))))) (.mul (.mul (.neg (.pow (.var 41) 3)) (.var 19)) (.mul (.mul (.cst (2) 1) (.var 59)) (.cst (272188377807) 1000000000000))))) (.mul (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 42)) (.var 41)) (.cst (272188377807) 1000000000000)) (.var 63)) (.var 8)) (.mul (.mul (.mul (.mul (.var 30) (.var 17)) (.var 7)) (.var 41)) (.var 3))) (.mul (.mul (.mul (.mul (.mul (.var 30) (.var 17)) (.var 7)) (.var 41)) (.var 42)) (.var 2))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 17)) (.mul (.add (.var 16) (.mul (.var 41) (.var 51))) (.inv (.var 30)))) (.var 42)) (.var 1))) (.inv (.var 20)))) (.mul (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 42)) (.var 41)) (.cst (272188377807) 1000000000000)) (.var 64)) (.var 8)) (.mul (.mul (.mul (.mul (.var 30) (.var 18)) (.var 0)) (.var 41)) (.var 3))) (.mul (.mul (.mul (.mul (.mul (.var 30) (.var 18)) (.var 0)) (.var 41)) (.var 42)) (.var 2))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 18)) (.mul (.sub (.var 15) (.mul (.var 41) (.var 52))) (.inv (.var 30)))) (.var 42)) (.var 1))) (.inv (.var 20)))))))))))))))))))))))))))))))))))))))))))))

theorem box_dmda {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((182163 : ℚ) / 250000) : ℚ) : ℝ) ≤ e_dmda.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_dmda.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((366339 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- eps from tan(2 eps)/J ∈ box_t2e: arctan(J t)/(2J) ∈ [106021226079/1000000000000, 106114260313/1000000000000] (enclosures.py "eps/J": [0.106021, 0.106114]) -/
theorem eps_of_t2e {J t : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (ht : ((((212042770513 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ t ∧ t ≤ ((((106114260313 : ℚ) / 500000000000) : ℚ) : ℝ)) :
    ((((106021226079 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ Real.arctan (J * t) / (2 * J) ∧ Real.arctan (J * t) / (2 * J) ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := WeakW2c.eps_range h0 h1 (by norm_num) ht.1 ht.2 (by norm_num)
  exact ⟨le_trans (by norm_num) a, le_trans b (by norm_num)⟩

theorem sinJ_range {J e : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (he : ((((106021226079 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ e / J ∧ e / J ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) :
    ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ Real.sin e / J ∧ Real.sin e / J ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := WeakW2c.sin_range h0 h1 (by norm_num) he.1 he.2 (by norm_num)
  exact ⟨le_trans (by norm_num) a, le_trans b (by norm_num)⟩

theorem cosJ_range {J e : ℝ} (h0 : 0 < J) (he : |e / J| ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) :
    ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ (Real.cos e - 1) / J ^ 2 ∧ (Real.cos e - 1) / J ^ 2 ≤ ((0 : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := WeakW2c.cos_range h0 he
  exact ⟨le_trans (by norm_num) a, by simpa using b⟩

theorem nuJ_range {J ψ : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hψ : |ψ| ≤ ((((272188377807 : ℚ) / 1000000000000) : ℚ) : ℝ) * J ^ 2) :
    ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ (Real.sqrt (1 - ψ ^ 2) - 1) / J ^ 2 ∧ (Real.sqrt (1 - ψ ^ 2) - 1) / J ^ 2 ≤ ((0 : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := WeakW2c.nu_range h0 h1 (by norm_num) (by norm_num) hψ
  exact ⟨le_trans (by norm_num) a, by simpa using b⟩

/-- Lemma A.2(c), nu_k = (1 - psi_k(0)^2)^{1/2} ∈ [1 - J⁴/26, 1] from |psi_k(0)| ≤ 272188377807/1000000000000 J² (paper, N = 4: [1 - J⁴/63, 1]) -/
theorem nu_paper {J ψ : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) (hψ : |ψ| ≤ ((((272188377807 : ℚ) / 1000000000000) : ℚ) : ℝ) * J ^ 2) :
    1 - J ^ 4 / 26 ≤ Real.sqrt (1 - ψ ^ 2) ∧ Real.sqrt (1 - ψ ^ 2) ≤ 1 :=
  WeakW2c.nu_lower h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hψ

end G2Num.WeakW2cN3
