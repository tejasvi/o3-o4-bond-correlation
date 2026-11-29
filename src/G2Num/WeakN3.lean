/-
G2Num.WeakN3 (generated 3): kernel-only replay of the weak-coupling enclosures at N = 3
(records/weak_coupling/enclosures.py; paper Appendix A, Lemmas A.2 and A.3, tex l.2776-2830), for every J in [0, 1/100].
Base series boxes: `ser_encl` with one rational inequality each (decide +kernel). Expression boxes: the formulas of
enclosures.py as G2Num.Ex terms (inputs J, w = J², the five remainders; boxes with z, z' in [-1, 1] and the remainder m of
mu1 = 1 + w m take them as extra inputs), one Boolean check each (decide +kernel) and `Ex.checkInQ_sound`.
The links from these real quantities to the eigen-data of the four-state block (Schur complement, z-range self-consistency,
the arctan step for eps) are the glue lemmas of S4(d); here only `hminus_encl` is stated in the paper's own terms.
-/
import G2Num.Box

set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 100000

namespace G2Num.WeakN3

open G2Num

/-- the precision of the replay (bits) -/
abbrev P : ℕ := 128

theorem K0r_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 6) : ℚ) : ℝ) ≤ K0r 3 J ∧ K0r 3 J ≤ ((((56714011389470675723440254476386997301 : ℚ) / 340282366920938463463374607431768211456) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 1 2 8 (1 / 10000) ((1 : ℚ) / 6) ((56714011389470675723440254476386997301 : ℚ) / 340282366920938463463374607431768211456) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem K1r_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 3) : ℚ) : ℝ) ≤ K1r 3 J ∧ K1r 3 J ≤ ((((28357147479730053085769180459782734135 : ℚ) / 85070591730234615865843651857942052864) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 1 1 8 (1 / 10000) ((1 : ℚ) / 3) ((28357147479730053085769180459782734135 : ℚ) / 85070591730234615865843651857942052864) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem K1rr_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 30) : ℚ) : ℝ) ≤ K1rr 3 J ∧ K1rr 3 J ≤ ((((177231032404873221643650292947820991 : ℚ) / 5316911983139663491615228241121378304) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 2 3 8 (1 / 10000) ((1 : ℚ) / 30) ((177231032404873221643650292947820991 : ℚ) / 5316911983139663491615228241121378304) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem M2r_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 10) : ℚ) : ℝ) ≤ M2r 3 J ∧ M2r 3 J ≤ ((((17014219620823451676526508489532955227 : ℚ) / 170141183460469231731687303715884105728) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 2 2 8 (1 / 10000) ((1 : ℚ) / 10) ((17014219620823451676526508489532955227 : ℚ) / 170141183460469231731687303715884105728) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

theorem M3r_encl {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1 : ℚ) / 5) : ℚ) : ℝ) ≤ M3r 3 J ∧ M3r 3 J ≤ ((((68057283583450178007357925378320202481 : ℚ) / 340282366920938463463374607431768211456) : ℚ) : ℝ) :=
  ser_encl (N := 3) (by norm_num) 2 1 8 (1 / 10000) ((1 : ℚ) / 5) ((68057283583450178007357925378320202481 : ℚ) / 340282366920938463463374607431768211456) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (sq_nonneg J) (jsq_le h0 h1)

/-- the input intervals: J, w = J², K0r, K1r, K1rr, M2r, M3r -/
def σ7 : List DI := [DI.ofQ P 0 (1 / 100), DI.ofQ P 0 (1 / 10000), DI.ofQ P ((1 : ℚ) / 6) ((56714011389470675723440254476386997301 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P ((1 : ℚ) / 3) ((28357147479730053085769180459782734135 : ℚ) / 85070591730234615865843651857942052864), DI.ofQ P ((1 : ℚ) / 30) ((177231032404873221643650292947820991 : ℚ) / 5316911983139663491615228241121378304), DI.ofQ P ((1 : ℚ) / 10) ((17014219620823451676526508489532955227 : ℚ) / 170141183460469231731687303715884105728), DI.ofQ P ((1 : ℚ) / 5) ((68057283583450178007357925378320202481 : ℚ) / 340282366920938463463374607431768211456)]

/-- with z, z' ∈ [-1, 1] and m ∈ [833333/1000000, 833373/1000000] -/
def σ10 : List DI := [DI.ofQ P 0 (1 / 100), DI.ofQ P 0 (1 / 10000), DI.ofQ P ((1 : ℚ) / 6) ((56714011389470675723440254476386997301 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P ((1 : ℚ) / 3) ((28357147479730053085769180459782734135 : ℚ) / 85070591730234615865843651857942052864), DI.ofQ P ((1 : ℚ) / 30) ((177231032404873221643650292947820991 : ℚ) / 5316911983139663491615228241121378304), DI.ofQ P ((1 : ℚ) / 10) ((17014219620823451676526508489532955227 : ℚ) / 170141183460469231731687303715884105728), DI.ofQ P ((1 : ℚ) / 5) ((68057283583450178007357925378320202481 : ℚ) / 340282366920938463463374607431768211456), DI.ofQ P (-1) 1, DI.ofQ P (-1) 1, DI.ofQ P ((833333 : ℚ) / 1000000) ((833373 : ℚ) / 1000000)]

theorem env7 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    EnvOK P σ7 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] := by
  obtain ⟨K0r_l, K0r_u⟩ := K0r_encl h0 h1
  obtain ⟨K1r_l, K1r_u⟩ := K1r_encl h0 h1
  obtain ⟨K1rr_l, K1rr_u⟩ := K1rr_encl h0 h1
  obtain ⟨M2r_l, M2r_u⟩ := M2r_encl h0 h1
  obtain ⟨M3r_l, M3r_u⟩ := M3r_encl h0 h1
  exact .cons (mem_J P h0 h1) (.cons (mem_w P h0 h1) (.cons (DI.mem_ofQ K0r_l K0r_u) (.cons (DI.mem_ofQ K1r_l K1r_u) (.cons (DI.mem_ofQ K1rr_l K1rr_u) (.cons (DI.mem_ofQ M2r_l M2r_u) (.cons (DI.mem_ofQ M3r_l M3r_u) .nil))))))

theorem env10 {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) : EnvOK P σ10 [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] := by
  obtain ⟨K0r_l, K0r_u⟩ := K0r_encl h0 h1
  obtain ⟨K1r_l, K1r_u⟩ := K1r_encl h0 h1
  obtain ⟨K1rr_l, K1rr_u⟩ := K1rr_encl h0 h1
  obtain ⟨M2r_l, M2r_u⟩ := M2r_encl h0 h1
  obtain ⟨M3r_l, M3r_u⟩ := M3r_encl h0 h1
  exact .cons (mem_J P h0 h1) (.cons (mem_w P h0 h1) (.cons (DI.mem_ofQ K0r_l K0r_u) (.cons (DI.mem_ofQ K1r_l K1r_u) (.cons (DI.mem_ofQ K1rr_l K1rr_u) (.cons (DI.mem_ofQ M2r_l M2r_u) (.cons (DI.mem_ofQ M3r_l M3r_u) (.cons (mem_unit P hz) (.cons (mem_unit P hz') (.cons (DI.mem_ofQ hm.1 hm.2) .nil)))))))))

/-- Lemma A.2(a): (mu3^ - 1)/J^2, mu3^ = h- (enclosures.py: "(b) (mu3^ - 1)/J^2"); DAG of 16 nodes, 0 shared -/
def e_e_hm : Ex :=
  (.sub (.add (.add (.var 2) (.mul (.cst (3) 1) (.var 5))) (.mul (.mul (.mul (.cst (3) 1) (.var 1)) (.var 2)) (.var 5))) (.mul (.cst (3) 1) (.sq (.var 3))))

theorem box_e_hm {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((66663 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_e_hm.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_e_hm.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((66671 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound (h+ - 1)/J^2 (enclosures.py: "(h+ - 1)/J^2"); DAG of 16 nodes, 0 shared -/
def e_e_hp : Ex :=
  (.add (.add (.add (.var 2) (.mul (.cst (3) 1) (.var 5))) (.mul (.mul (.mul (.cst (3) 1) (.var 1)) (.var 2)) (.var 5))) (.mul (.cst (3) 1) (.sq (.var 3))))

theorem box_e_hp {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((799999 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_e_hp.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_e_hp.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((160003 : ℚ) / 200000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound (h1 - 1)/J^2 (enclosures.py: "(h1 - 1)/J^2"); DAG of 29 nodes, 2 shared -/
def e_e_h1 : Ex :=
  (.lett (.mul (.sub (.var 2) (.var 5)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2))
    (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 3) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))

theorem box_e_h1 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((33333 : ℚ) / 100000) : ℚ) : ℝ) ≤ e_e_h1.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_e_h1.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((166671 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound (k0^5 - 1)/J^2 (enclosures.py: "(k0^5 - 1)/J^2"); DAG of 24 nodes, 0 shared -/
def e_e_k05 : Ex :=
  (.mul (.var 2) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 1)) (.var 2))) (.mul (.mul (.cst (10) 1) (.sq (.var 1))) (.sq (.var 2)))) (.mul (.mul (.cst (5) 1) (.pow (.var 1) 3)) (.pow (.var 2) 3))) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))))

theorem box_e_k05 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_e_k05.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_e_k05.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((416683 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound omega/J (enclosures.py: "omega/J"); DAG of 12 nodes, 0 shared -/
def e_omJ : Ex :=
  (.mul (.mul (.mul (.sqrt (.cst (2) 1)) (.cst (3) 1)) (.var 3)) (.add (.cst (1) 3) (.mul (.var 1) (.var 5))))

theorem box_omJ {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((117851 : ℚ) / 250000) : ℚ) : ℝ) ≤ e_omJ.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_omJ.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((7366 : ℚ) / 15625) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound a/J^2 (enclosures.py: "a/J^2"); DAG of 12 nodes, 0 shared -/
def e_aw : Ex :=
  (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.add (.cst (1) 1) (.mul (.var 1) (.var 2))) 3)) (.sq (.var 3)))

theorem box_aw {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((54433 : ℚ) / 200000) : ℚ) : ℝ) ≤ e_aw.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_aw.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((54437 : ℚ) / 200000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound b/J^3 (enclosures.py: "b/J^3"); DAG of 12 nodes, 0 shared -/
def e_bJ3 : Ex :=
  (.mul (.mul (.sqrt (.cst (3) 1)) (.sq (.add (.cst (1) 1) (.mul (.var 1) (.var 2))))) (.pow (.var 3) 3))

theorem box_bJ3 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((1283 : ℚ) / 20000) : ℚ) : ℝ) ≤ e_bJ3.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_bJ3.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((12831 : ℚ) / 200000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound a^2/(kappa1 J^2) (enclosures.py: "a^2/(kappa1 J^2)"); DAG of 11 nodes, 0 shared -/
def e_a2kw : Ex :=
  (.mul (.mul (.cst (6) 1) (.pow (.add (.cst (1) 1) (.mul (.var 1) (.var 2))) 5)) (.sq (.var 3)))

theorem box_a2kw {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((333333 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_a2kw.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_a2kw.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((41671 : ℚ) / 62500) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- entry bound kappa1/J^2 (enclosures.py: "kappa1/J^2"); DAG of 8 nodes, 0 shared -/
def e_k1w : Ex :=
  (.mul (.sq (.var 3)) (.add (.cst (1) 1) (.mul (.var 1) (.var 2))))

theorem box_k1w {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((111111 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_k1w.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_k1w.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((27779 : ℚ) / 250000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- Lemma A.2(a): upper end of (mu1 - 1)/J^2 (enclosures.py: "(a) (mu1 - 1)/J^2"); DAG of 56 nodes, 1 shared -/
def e_m1r_hi : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.add (.mul (.var 3) (.add (.add (.add (.add (.cst (5) 1) (.mul (.mul (.cst (10) 1) (.var 2)) (.var 3))) (.mul (.mul (.cst (10) 1) (.sq (.var 2))) (.sq (.var 3)))) (.mul (.mul (.cst (5) 1) (.pow (.var 2) 3)) (.pow (.var 3) 3))) (.mul (.pow (.var 2) 4) (.pow (.var 3) 4)))) (.mul (.add (.mul (.var 2) (.sq (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 0) 3)) (.sq (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.sq (.mul (.mul (.sqrt (.cst (3) 1)) (.sq (.var 0))) (.pow (.var 4) 3))))) (.inv (.sub (.pow (.var 0) 5) (.mul (.mul (.cst (2) 1) (.var 2)) (.mul (.sq (.var 4)) (.var 0))))))))

theorem box_m1r_hi {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_m1r_hi.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_m1r_hi.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

/-- q/J, z in kappa1[1 +- 0.6J] (enclosures.py: "q/J"); DAG of 39 nodes, 2 shared -/
def e_qJ : Ex :=
  (.lett (.sqrt (.cst (2) 1))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.sub (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.var 5)) (.add (.cst (1) 3) (.mul (.var 3) (.var 7)))) (.mul (.mul (.var 3) (.mul (.mul (.mul (.var 1) (.cst (3) 1)) (.pow (.var 0) 4)) (.pow (.var 5) 3))) (.inv (.sub (.pow (.var 0) 5) (.mul (.mul (.var 3) (.mul (.sq (.var 5)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 2)) (.var 9))))))))))

theorem box_qJ {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((117847 : ℚ) / 250000) : ℚ) : ℝ) ≤ e_qJ.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_qJ.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((7366 : ℚ) / 15625) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(b): (mu2^ - 1)/J (enclosures.py: "(c) (mu2^ - 1)/J"); DAG of 107 nodes, 7 shared -/
def e_mu2J : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.pow (.var 0) 5) (.mul (.mul (.var 2) (.mul (.sq (.var 4)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 1)) (.var 8)))))
    (.lett (.sub (.add (.add (.add (.var 4) (.mul (.cst (3) 1) (.var 7))) (.mul (.mul (.mul (.cst (3) 1) (.var 3)) (.var 4)) (.var 7))) (.mul (.cst (3) 1) (.sq (.var 5)))) (.mul (.mul (.mul (.cst (6) 1) (.pow (.var 1) 5)) (.sq (.var 5))) (.inv (.var 0))))
    (.lett (.mul (.sub (.var 5) (.var 8)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 9)) (.var 6)) (.cst (1) 2))
    (.lett (.sub (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 6) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0)))))) (.mul (.mul (.var 6) (.mul (.mul (.cst (3) 1) (.pow (.var 4) 3)) (.pow (.var 8) 4))) (.inv (.var 3))))
    (.lett (.sqrt (.cst (2) 1))
    (.add (.mul (.mul (.var 7) (.add (.var 4) (.var 1))) (.cst (1) 2)) (.sqrt (.add (.sq (.mul (.mul (.var 7) (.sub (.var 1) (.var 4))) (.cst (1) 2))) (.sq (.sub (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 10)) (.add (.cst (1) 3) (.mul (.var 8) (.var 12)))) (.mul (.mul (.var 8) (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.pow (.var 6) 4)) (.pow (.var 10) 3))) (.inv (.var 5)))))))))))))))

theorem box_mu2J {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((117847 : ℚ) / 250000) : ℚ) : ℝ) ≤ e_mu2J.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_mu2J.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((473759 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(b): gap (mu2^ - mu3^)/J (enclosures.py: "(d) gap (mu2^ - mu3^)/J"); DAG of 121 nodes, 7 shared -/
def e_gap23 : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.pow (.var 0) 5) (.mul (.mul (.var 2) (.mul (.sq (.var 4)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 1)) (.var 8)))))
    (.lett (.sub (.add (.add (.add (.var 4) (.mul (.cst (3) 1) (.var 7))) (.mul (.mul (.mul (.cst (3) 1) (.var 3)) (.var 4)) (.var 7))) (.mul (.cst (3) 1) (.sq (.var 5)))) (.mul (.mul (.mul (.cst (6) 1) (.pow (.var 1) 5)) (.sq (.var 5))) (.inv (.var 0))))
    (.lett (.mul (.sub (.var 5) (.var 8)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 9)) (.var 6)) (.cst (1) 2))
    (.lett (.sub (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 6) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0)))))) (.mul (.mul (.var 6) (.mul (.mul (.cst (3) 1) (.pow (.var 4) 3)) (.pow (.var 8) 4))) (.inv (.var 3))))
    (.lett (.sqrt (.cst (2) 1))
    (.sub (.add (.mul (.mul (.var 7) (.add (.var 4) (.var 1))) (.cst (1) 2)) (.sqrt (.add (.sq (.mul (.mul (.var 7) (.sub (.var 1) (.var 4))) (.cst (1) 2))) (.sq (.sub (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 10)) (.add (.cst (1) 3) (.mul (.var 8) (.var 12)))) (.mul (.mul (.var 8) (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.pow (.var 6) 4)) (.pow (.var 10) 3))) (.inv (.var 5)))))))) (.mul (.var 7) (.sub (.add (.add (.var 9) (.mul (.cst (3) 1) (.var 12))) (.mul (.mul (.mul (.cst (3) 1) (.var 8)) (.var 9)) (.var 12))) (.mul (.cst (3) 1) (.sq (.var 10)))))))))))))

theorem box_gap23 {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((94011 : ℚ) / 200000) : ℚ) : ℝ) ≤ e_gap23.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_gap23.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((473759 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(b): (mu2 + mu4 - 2 mu3)/(kappa1 J^2) (enclosures.py: "(d) convexity (mu2^+mu4^-2mu3^)/J^2"); DAG of 115 nodes, 4 shared -/
def e_conv : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.sub (.pow (.var 0) 5) (.mul (.mul (.var 2) (.mul (.sq (.var 4)) (.var 0))) (.add (.cst (1) 1) (.mul (.mul (.cst (3) 5) (.var 1)) (.var 8)))))
    (.lett (.mul (.sub (.var 4) (.var 7)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 8)) (.var 5)) (.cst (1) 2))
    (.add (.sub (.add (.sub (.add (.add (.add (.var 6) (.mul (.cst (3) 1) (.var 9))) (.mul (.mul (.mul (.cst (3) 1) (.var 5)) (.var 6)) (.var 9))) (.mul (.cst (3) 1) (.sq (.var 7)))) (.mul (.mul (.mul (.cst (6) 1) (.pow (.var 3) 5)) (.sq (.var 7))) (.inv (.var 2)))) (.sub (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 5) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0)))))) (.mul (.mul (.var 5) (.mul (.mul (.cst (3) 1) (.pow (.var 3) 3)) (.pow (.var 7) 4))) (.inv (.var 2))))) (.mul (.cst (2) 1) (.sub (.add (.add (.var 6) (.mul (.cst (3) 1) (.var 9))) (.mul (.mul (.mul (.cst (3) 1) (.var 5)) (.var 6)) (.var 9))) (.mul (.cst (3) 1) (.sq (.var 7)))))) (.mul (.var 12) (.mul (.mul (.mul (.mul (.cst (3) 5) (.var 4)) (.var 5)) (.sq (.add (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 3) 3)) (.sq (.var 7))) (.mul (.var 4) (.mul (.mul (.sqrt (.cst (3) 1)) (.sq (.var 3))) (.pow (.var 7) 3)))))) (.inv (.sq (.var 2))))))))))

theorem box_conv {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((1999 : ℚ) / 10000) : ℚ) : ℝ) ≤ e_conv.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_conv.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((2001 : ℚ) / 10000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(c): beta/(beta0 J^2) (enclosures.py: "beta / (leading beta0 J^2)"); DAG of 105 nodes, 10 shared -/
def e_beta_ratio : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 9)))
    (.lett (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))
    (.lett (.mul (.sq (.var 5)) (.var 0))
    (.lett (.mul (.var 4) (.var 0))
    (.lett (.mul (.sub (.var 6) (.var 9)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 10)) (.var 7)) (.cst (1) 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 7) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 7) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))
    (.lett (.sqrt (.cst (2) 1))
    (.lett (.mul (.mul (.mul (.var 0) (.cst (3) 1)) (.var 11)) (.add (.cst (1) 3) (.mul (.var 9) (.var 13))))
    (.lett (.sqrt (.cst (3) 1))
    (.mul (.mul (.add (.mul (.sub (.var 9) (.mul (.var 6) (.var 3))) (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 8) 3)) (.sq (.var 13)))) (.mul (.mul (.mul (.mul (.var 11) (.var 11)) (.var 7)) (.var 1)) (.mul (.mul (.var 0) (.sq (.var 8))) (.pow (.var 13) 3)))) (.inv (.mul (.var 2) (.sub (.mul (.sub (.var 9) (.mul (.var 6) (.add (.cst (1) 1) (.mul (.var 11) (.add (.add (.add (.var 12) (.mul (.cst (3) 1) (.var 15))) (.mul (.mul (.mul (.cst (3) 1) (.var 11)) (.var 12)) (.var 15))) (.mul (.cst (3) 1) (.sq (.var 13)))))))) (.sub (.var 9) (.mul (.var 6) (.var 3)))) (.mul (.sq (.var 6)) (.sq (.mul (.var 10) (.var 1)))))))) (.inv (.mul (.var 0) (.cst (1) 9))))))))))))))

theorem box_beta_ratio {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((499911 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_beta_ratio.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_beta_ratio.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((62511 : ℚ) / 62500) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(c): gamma/(gamma0 J^3) (enclosures.py: "gamma / (leading gamma0 J^3)"); DAG of 103 nodes, 9 shared -/
def e_gamma_ratio : Ex :=
  (.lett (.add (.cst (1) 1) (.mul (.var 1) (.var 2)))
    (.lett (.mul (.sq (.var 4)) (.var 0))
    (.lett (.mul (.mul (.mul (.sqrt (.cst (2) 1)) (.cst (3) 1)) (.var 5)) (.add (.cst (1) 3) (.mul (.var 3) (.var 7))))
    (.lett (.add (.cst (1) 1) (.mul (.var 4) (.var 12)))
    (.lett (.mul (.var 5) (.var 2))
    (.lett (.add (.cst (1) 1) (.mul (.var 6) (.add (.add (.add (.var 7) (.mul (.cst (3) 1) (.var 10))) (.mul (.mul (.mul (.cst (3) 1) (.var 6)) (.var 7)) (.var 10))) (.mul (.cst (3) 1) (.sq (.var 8))))))
    (.lett (.sqrt (.cst (3) 1))
    (.lett (.mul (.sub (.var 9) (.var 12)) (.cst (1) 2))
    (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 13)) (.var 10)) (.cst (1) 2))
    (.mul (.mul (.add (.mul (.mul (.mul (.var 10) (.var 7)) (.var 6)) (.mul (.mul (.sqrt (.cst (6) 1)) (.pow (.var 8) 3)) (.sq (.var 12)))) (.mul (.sub (.var 5) (.mul (.var 4) (.var 3))) (.mul (.mul (.var 2) (.sq (.var 8))) (.pow (.var 12) 3)))) (.inv (.sub (.mul (.sub (.var 5) (.mul (.var 4) (.var 3))) (.sub (.var 5) (.mul (.var 4) (.add (.cst (1) 1) (.mul (.var 10) (.add (.add (.mul (.cst (6) 1) (.var 1)) (.mul (.cst (2) 1) (.var 0))) (.mul (.var 10) (.add (.add (.mul (.cst (9) 1) (.sq (.var 1))) (.mul (.mul (.cst (6) 1) (.var 1)) (.var 0))) (.mul (.cst (3) 1) (.sq (.var 0))))))))))) (.mul (.sq (.var 4)) (.sq (.mul (.var 9) (.var 6))))))) (.inv (.mul (.var 2) (.cst (1) 27)))))))))))))

theorem box_gamma_ratio {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((499911 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_gamma_ratio.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_gamma_ratio.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((15628 : ℚ) / 15625) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.3(b): f(0) deep t-bb / (gamma0^2 J^4) (enclosures.py: "f(0) deep t-bb / (N J^4/N^6)"); DAG of 166 nodes, 19 shared -/
def e_f0 : Ex :=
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
    (.mul (.mul (.mul (.sq (.sub (.mul (.var 18) (.inv (.var 22))) (.mul (.mul (.var 20) (.var 22)) (.inv (.var 17))))) (.sq (.var 1))) (.add (.sub (.mul (.sq (.var 2)) (.sq (.sub (.cst (1) 1) (.mul (.mul (.var 20) (.var 20)) (.var 0))))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.var 20)) (.sq (.var 3))) (.var 0)) (.sub (.cst (1) 1) (.mul (.mul (.var 20) (.var 20)) (.var 0))))) (.mul (.var 20) (.sq (.var 0))))) (.inv (.sq (.mul (.var 7) (.cst (1) 27))))))))))))))))))))))))

theorem box_f0 {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((4997 : ℚ) / 5000) : ℚ) : ℝ) ≤ e_f0.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_f0.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ ((((250119 : ℚ) / 250000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

/-- Lemma A.2(a), second part, at N = 3 (paper tex l.2780; N = 3 list l.2905): for every J ∈ (0, 1/100],
(h₋ - 1)/J² ∈ [66663/500000, 66671/500000] with h₋ = N (k0 m2 - k1²). In the paper μ̂3 = μ3/κ1 = h₋ (the odd block of T4, §A.1),
so this is the claim on μ̂3 - 1. -/
theorem hminus_encl {J : ℝ} (h0 : 0 < J) (h1 : J ≤ 1 / 100) :
    ((((66663 : ℚ) / 500000) : ℚ) : ℝ) ≤ (3 * (k0 3 J * m2 3 J - k1 3 J ^ 2) - 1) / J ^ 2 ∧
      (3 * (k0 3 J * m2 3 J - k1 3 J ^ 2) - 1) / J ^ 2 ≤ ((((66671 : ℚ) / 500000) : ℚ) : ℝ) := by
  have hJ1 := jsq_le_one h0.le h1
  have hJ : J ≠ 0 := ne_of_gt h0
  have key : (3 * (k0 3 J * m2 3 J - k1 3 J ^ 2) - 1) / J ^ 2 = e_e_hm.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] := by
    rw [k0_rem (by norm_num) hJ1, m2_rem (by norm_num) hJ1, k1_eq]
    simp only [e_e_hm, Ex.eval, nthR]
    push_cast
    field_simp
    ring
  rw [key]
  exact box_e_hm h0.le h1

end G2Num.WeakN3
