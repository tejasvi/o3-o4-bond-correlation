/-
G2Num.WeakW2cFixN3 (generated 3): corrected W2c boxes at N = 3 (fit check).
box_d2hc, box_d4hc: delta2^h/J, delta4^h/J of Lemma A.3(a) with the small term of enclosures.py corrected. SCRIPT ERRATUM: in
records/weak_coupling/enclosures.py (fb58c1f1) l.137 the gamma term of small_h carries an extra factor J; in delta/J units the
e_101 term of a_k^h is pref0 w^2 sigh_w2 gamJ3 nu_k sin theta_k (cos theta_4 for k = 4), so t5 and t6 multiply
(w sigh_w2 psi_hi J + w^2 sigh_w2 gamJ3). box_d3e: delta3/J for t with P1 over u_rho, u_N, u_beta only (for (E5); A.3 does
not state delta3). Inputs and their ranges as in G2Num.WeakW2cN3 (env24) and G2Num.WeakN3 (env10), which stay unchanged.
-/
import G2Num.WeakW2cN3

set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 100000

namespace G2Num.WeakW2cFixN3

open G2Num G2Num.WeakN3 G2Num.WeakW2cN3

/-- Lemma A.3(a): delta2/J, h (small term corrected); DAG of 279 nodes, 29 shared -/
def e_d2hc : Ex :=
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
    (.add (.sub (.mul (.mul (.cst (2) 1) (.var 29)) (.add (.add (.add (.add (.add (.var 27) (.mul (.var 8) (.var 7))) (.mul (.var 5) (.var 4))) (.mul (.var 2) (.var 1))) (.mul (.var 43) (.var 0))) (.mul (.var 41) (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 43))))))) (.mul (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 30) (.var 27))) (.add (.cst (1) 1) (.mul (.var 30) (.var 8)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 5)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 2))))) (.add (.cst (1) 1) (.mul (.var 30) (.var 43)))) (.var 39))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 18) (.inv (.var 32))) (.mul (.mul (.var 30) (.var 32)) (.inv (.var 28))))) (.var 9)) (.inv (.var 6))) (.mul (.var 49) (.add (.mul (.mul (.mul (.var 30) (.var 3)) (.cst (272188377807) 1000000000000)) (.var 29)) (.mul (.mul (.mul (.var 30) (.var 30)) (.var 3)) (.var 10)))))))))))))))))))))))))))))))))))

theorem box_d2hc {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((-43091 : ℚ) / 200000) : ℚ) : ℝ) ≤ e_d2hc.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d2hc.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((-106019 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- Lemma A.3(a): delta4/J, h (small term corrected); DAG of 279 nodes, 29 shared -/
def e_d4hc : Ex :=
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
    (.add (.add (.mul (.mul (.cst (2) 1) (.var 29)) (.add (.add (.add (.add (.add (.var 27) (.mul (.var 8) (.var 7))) (.mul (.var 5) (.var 4))) (.mul (.var 2) (.var 1))) (.mul (.var 44) (.var 0))) (.mul (.var 42) (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 30) (.var 44))))))) (.mul (.mul (.mul (.cst (2) 1) (.mul (.mul (.mul (.add (.cst (1) 1) (.mul (.var 30) (.var 27))) (.add (.cst (1) 1) (.mul (.var 30) (.var 8)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 5)))) (.add (.cst (1) 1) (.mul (.var 30) (.var 2))))) (.add (.cst (1) 1) (.mul (.var 30) (.var 44)))) (.var 40))) (.mul (.mul (.mul (.mul (.cst (2) 1) (.sub (.mul (.var 18) (.inv (.var 32))) (.mul (.mul (.var 30) (.var 32)) (.inv (.var 28))))) (.var 9)) (.inv (.var 6))) (.mul (.var 50) (.add (.mul (.mul (.mul (.var 30) (.var 3)) (.cst (272188377807) 1000000000000)) (.var 29)) (.mul (.mul (.mul (.var 30) (.var 30)) (.var 3)) (.var 10)))))))))))))))))))))))))))))))))))

theorem box_d4hc {J z z' m S2 S4 C2 C4 V2 V4 t1 t2 t3 t4 t5 t6 t7 t8 : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1)
    (hz' : -1 ≤ z' ∧ z' ≤ 1) (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ))
    (hS2 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S2 ∧ S2 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ)) (hS4 : ((((106021206181 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ S4 ∧ S4 ≤ ((((106114260313 : ℚ) / 1000000000000) : ℚ) : ℝ))
    (hC2 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C2 ∧ C2 ≤ ((0 : ℚ) : ℝ)) (hC4 : ((((-5630118121 : ℚ) / 1000000000000) : ℚ) : ℝ) ≤ C4 ∧ C4 ≤ ((0 : ℚ) : ℝ))
    (hV2 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V2 ∧ V2 ≤ ((0 : ℚ) : ℝ)) (hV4 : ((((-1852163 : ℚ) / 250000000000) : ℚ) : ℝ) ≤ V4 ∧ V4 ≤ ((0 : ℚ) : ℝ))
    (ht1 : -1 ≤ t1 ∧ t1 ≤ 1) (ht2 : -1 ≤ t2 ∧ t2 ≤ 1) (ht3 : -1 ≤ t3 ∧ t3 ≤ 1) (ht4 : -1 ≤ t4 ∧ t4 ≤ 1)
    (ht5 : -1 ≤ t5 ∧ t5 ≤ 1) (ht6 : -1 ≤ t6 ∧ t6 ≤ 1) (ht7 : -1 ≤ t7 ∧ t7 ≤ 1) (ht8 : -1 ≤ t8 ∧ t8 ≤ 1) :
    ((((208813 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_d4hc.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ∧ e_d4hc.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m, S2, S4, C2, C4, V2, V4, t1, t2, t3, t4, t5, t6, t7, t8] ≤ ((((212229 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env24 h0 h1 hz hz' hm hS2 hS4 hC2 hC4 hV2 hV4 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8) (by decide +kernel)

/-- (E5): delta3/J for t, P1 over u_rho, u_N, u_beta; DAG of 204 nodes, 21 shared -/
def e_d3e : Ex :=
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
    (.mul (.mul (.var 20) (.var 21)) (.add (.add (.var 18) (.mul (.var 1) (.var 0))) (.mul (.mul (.mul (.var 9) (.add (.mul (.sq (.var 24)) (.sub (.mul (.sub (.mul (.var 23) (.add (.add (.cst (3) 1) (.mul (.mul (.cst (3) 1) (.var 22)) (.var 23))) (.mul (.sq (.var 22)) (.sq (.var 23))))) (.var 30)) (.inv (.var 17))) (.mul (.mul (.mul (.neg (.pow (.var 19) 3)) (.var 16)) (.add (.add (.mul (.var 7) (.sub (.var 17) (.mul (.var 15) (.var 12)))) (.mul (.var 15) (.sq (.var 6)))) (.mul (.mul (.mul (.mul (.var 17) (.var 22)) (.var 10)) (.var 8)) (.inv (.var 11))))) (.inv (.mul (.var 17) (.var 5)))))) (.mul (.var 25) (.add (.var 24) (.cst (1) 3))))) (.inv (.mul (.var 9) (.cst (1) 9)))) (.mul (.var 0) (.add (.cst (1) 1) (.mul (.var 22) (.var 1))))))))))))))))))))))))))))

theorem box_d3e {J z z' m : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) (hz : -1 ≤ z ∧ z ≤ 1) (hz' : -1 ≤ z' ∧ z' ≤ 1)
    (hm : ((((833333 : ℚ) / 1000000) : ℚ) : ℝ) ≤ m ∧ m ≤ ((((833373 : ℚ) / 1000000) : ℚ) : ℝ)) :
    ((((-1101 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_d3e.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ∧ e_d3e.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J, z, z', m] ≤ (((0 : ℚ) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env10 h0 h1 hz hz' hm) (by decide +kernel)

end G2Num.WeakW2cFixN3
