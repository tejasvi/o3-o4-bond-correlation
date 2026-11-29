/-
G2Num.WeakW3N3 (generated 3): W3 boxes B3, B1, B2 at N = 3 (a4c46ee5),
kernel-only, for every J in [0, 1/100], on env7 = [J, J², K0r, K1r, K1rr, M2r, M3r] of G2Num.WeakN3 (unchanged).
Br = (N M2r - K0r)/(N - 1), Bpr = (N M3r - K1r)/(N - 1), k0 = 1 + J² K0r, m2 = 1/N + J² M2r. Each box: a G2Num.Ex term, one
Boolean check (decide +kernel) and Ex.checkInQ_sound; each paper-facing theorem restates the box in closed real form.
B3: u_rho = (M2r - K1rr)/K1r - K1r/k0 ≤ 0 (J ρ ≤ 1). B1: Q1 = Bpr K1r/√Br ≤ 5/29 (P target), Q1b = m2 √Br ≤ 9/10 Q1, Q1c = Bpr √k0 ≤ 9/10 Q1.
B2: Q2 = Bpr K1r² ≤ 149/10000 (P target), Q2b = m2 K1r Br ≤ Q2, Q2c = Bpr Br k0 ≤ Q2.
-/
import G2Num.WeakN3

set_option maxRecDepth 100000

namespace G2Num.WeakW3N3

open G2Num G2Num.WeakN3

/-- B3: J rho <= 1, u_rho = (M2r - K1rr)/K1r - K1r/k0 <= 0 (enclosures.py l.85; tex l.2896, N = 3 l.2941); DAG of 14 nodes, 0 shared -/
def e_u_rho : Ex :=
  (.sub (.mul (.sub (.var 5) (.var 4)) (.inv (.var 3))) (.mul (.var 3) (.inv (.add (.cst (1) 1) (.mul (.var 1) (.var 2))))))

theorem box_u_rho {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((-6667 : ℚ) / 50000) : ℚ) : ℝ) ≤ e_u_rho.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_u_rho.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((-5333 : ℚ) / 40000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_u_rho (J : ℝ) : e_u_rho.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = (M2r 3 J - K1rr 3 J) / K1r 3 J - K1r 3 J / (1 + J ^ 2 * K0r 3 J) := by
  simp only [e_u_rho, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B3: J rho <= 1, u_rho = (M2r - K1rr)/K1r - K1r/k0 <= 0 (enclosures.py l.85; tex l.2896, N = 3 l.2941) -/
theorem u_rho_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (M2r 3 J - K1rr 3 J) / K1r 3 J - K1r 3 J / (1 + J ^ 2 * K0r 3 J) ≤ 0 := by
  have hb := (box_u_rho h0 h1).2
  rw [eval_u_rho] at hb
  have hc : ((((-5333 : ℚ) / 40000) : ℚ) : ℝ) ≤ 0 := by norm_num
  linarith

/-- B1a: the (E2) supremum, dominant state (2,1,1) label 2 in row tau: Q1 = Bpr K1r/sqrt(Br) (tex l.2883, N = 3 l.2960); DAG of 18 nodes, 0 shared -/
def e_Q1 : Ex :=
  (.mul (.mul (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2)) (.var 3)) (.inv (.sqrt (.mul (.sub (.mul (.cst (3) 1) (.var 5)) (.var 2)) (.cst (1) 2)))))

theorem box_Q1 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((172129 : ℚ) / 1000000) : ℚ) : ℝ) ≤ e_Q1.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_Q1.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((5 : ℚ) / 29) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_Q1 (J : ℝ) : e_Q1.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = (((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J / Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2)) := by
  simp only [e_Q1, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B1a: the (E2) supremum, dominant state (2,1,1) label 2 in row tau: Q1 = Bpr K1r/sqrt(Br) (tex l.2883, N = 3 l.2960) -/
theorem Q1_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J / Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2)) ≤ ((5 : ℚ) / 29) := by
  have hb := (box_Q1 h0 h1).2
  rw [eval_Q1] at hb
  have hc : ((((5 : ℚ) / 29) : ℚ) : ℝ) ≤ ((5 : ℚ) / 29) := by norm_num
  linarith

/-- B1b: state (2,1,1) label 1 in row tau: Q1b = m2 sqrt(Br) <= 9/10 Q1; DAG of 27 nodes, 1 shared -/
def e_G1b : Ex :=
  (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 5)) (.var 2)) (.cst (1) 2))
    (.sub (.mul (.cst (9) 10) (.mul (.mul (.mul (.sub (.mul (.cst (3) 1) (.var 7)) (.var 4)) (.cst (1) 2)) (.var 4)) (.inv (.sqrt (.var 0))))) (.mul (.add (.cst (1) 3) (.mul (.var 2) (.var 6))) (.sqrt (.var 0)))))

theorem box_G1b {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((34423 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_G1b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_G1b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((3443 : ℚ) / 50000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_G1b (J : ℝ) : e_G1b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = 9 / 10 * (((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J / Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2)) - (1 / 3 + J ^ 2 * M2r 3 J) * Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2) := by
  simp only [e_G1b, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B1b: state (2,1,1) label 1 in row tau: Q1b = m2 sqrt(Br) <= 9/10 Q1 -/
theorem G1b_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (1 / 3 + J ^ 2 * M2r 3 J) * Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2) ≤ 9 / 10 * (((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J / Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2)) := by
  have hb := (box_G1b h0 h1).1
  rw [eval_G1b] at hb
  have hc : ((((34423 : ℚ) / 500000) : ℚ) : ℝ) ≥ 0 := by norm_num
  linarith

/-- B1b: state (2,2,0) label 2 in row tau: Q1c = Bpr sqrt(k0) <= 9/10 Q1; DAG of 27 nodes, 1 shared -/
def e_G1c : Ex :=
  (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2))
    (.sub (.mul (.cst (9) 10) (.mul (.mul (.var 0) (.var 4)) (.inv (.sqrt (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2)))))) (.mul (.var 0) (.sqrt (.add (.cst (1) 1) (.mul (.var 2) (.var 3)))))))

theorem box_G1c {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((10789 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_G1c.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_G1c.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((10797 : ℚ) / 500000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_G1c (J : ℝ) : e_G1c.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = 9 / 10 * (((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J / Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2)) - ((3 * M3r 3 J - K1r 3 J) / 2) * Real.sqrt (1 + J ^ 2 * K0r 3 J) := by
  simp only [e_G1c, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B1b: state (2,2,0) label 2 in row tau: Q1c = Bpr sqrt(k0) <= 9/10 Q1 -/
theorem G1c_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((3 * M3r 3 J - K1r 3 J) / 2) * Real.sqrt (1 + J ^ 2 * K0r 3 J) ≤ 9 / 10 * (((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J / Real.sqrt ((3 * M2r 3 J - K0r 3 J) / 2)) := by
  have hb := (box_G1c h0 h1).1
  rw [eval_G1c] at hb
  have hc : ((((10789 : ℚ) / 500000) : ℚ) : ℝ) ≥ 0 := by norm_num
  linarith

/-- B2: sup of r(tau_s) k_s on levels >= 2, state (2,1,1) label 2 in row tau: Q2 = Bpr K1r^2 (tex l.2980); DAG of 9 nodes, 0 shared -/
def e_Q2 : Ex :=
  (.mul (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2)) (.sq (.var 3)))

theorem box_Q2 {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((7407 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_Q2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_Q2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((149 : ℚ) / 10000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_Q2 (J : ℝ) : e_Q2.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = ((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J ^ 2 := by
  simp only [e_Q2, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B2: sup of r(tau_s) k_s on levels >= 2, state (2,1,1) label 2 in row tau: Q2 = Bpr K1r^2 (tex l.2980) -/
theorem Q2_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J ^ 2 ≤ ((149 : ℚ) / 10000) := by
  have hb := (box_Q2 h0 h1).2
  rw [eval_Q2] at hb
  have hc : ((((149 : ℚ) / 10000) : ℚ) : ℝ) ≤ ((149 : ℚ) / 10000) := by norm_num
  linarith

/-- B2: competitor label 1 in row tau: Q2b = m2 K1r Br <= Q2; DAG of 23 nodes, 0 shared -/
def e_G2b : Ex :=
  (.sub (.mul (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2)) (.sq (.var 3))) (.mul (.mul (.add (.cst (1) 3) (.mul (.var 1) (.var 5))) (.var 3)) (.mul (.sub (.mul (.cst (3) 1) (.var 5)) (.var 2)) (.cst (1) 2))))

theorem box_G2b {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((3703 : ℚ) / 500000) : ℚ) : ℝ) ≤ e_G2b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_G2b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((7409 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_G2b (J : ℝ) : e_G2b.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = ((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J ^ 2 - (1 / 3 + J ^ 2 * M2r 3 J) * K1r 3 J * ((3 * M2r 3 J - K0r 3 J) / 2) := by
  simp only [e_G2b, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B2: competitor label 1 in row tau: Q2b = m2 K1r Br <= Q2 -/
theorem G2b_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    (1 / 3 + J ^ 2 * M2r 3 J) * K1r 3 J * ((3 * M2r 3 J - K0r 3 J) / 2) ≤ ((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J ^ 2 := by
  have hb := (box_G2b h0 h1).1
  rw [eval_G2b] at hb
  have hc : ((((3703 : ℚ) / 500000) : ℚ) : ℝ) ≥ 0 := by norm_num
  linarith

/-- B2: competitor state (2,2,0) label 2 in row tau: Q2c = Bpr Br k0 <= Q2; DAG of 23 nodes, 1 shared -/
def e_G2c : Ex :=
  (.lett (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2))
    (.sub (.mul (.var 0) (.sq (.var 4))) (.mul (.mul (.var 0) (.mul (.sub (.mul (.cst (3) 1) (.var 6)) (.var 3)) (.cst (1) 2))) (.add (.cst (1) 1) (.mul (.var 2) (.var 3))))))

theorem box_G2c {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((((237 : ℚ) / 40000) : ℚ) : ℝ) ≤ e_G2c.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ∧ e_G2c.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] ≤ ((((5927 : ℚ) / 1000000) : ℚ) : ℝ) :=
  Ex.checkInQ_sound (env7 h0 h1) (by decide +kernel)

theorem eval_G2c (J : ℝ) : e_G2c.eval [J, J ^ 2, K0r 3 J, K1r 3 J, K1rr 3 J, M2r 3 J, M3r 3 J] = ((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J ^ 2 - ((3 * M3r 3 J - K1r 3 J) / 2) * ((3 * M2r 3 J - K0r 3 J) / 2) * (1 + J ^ 2 * K0r 3 J) := by
  simp only [e_G2c, Ex.eval, nthR]
  push_cast
  ring_nf

/-- B2: competitor state (2,2,0) label 2 in row tau: Q2c = Bpr Br k0 <= Q2 -/
theorem G2c_paper {J : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1 / 100) :
    ((3 * M3r 3 J - K1r 3 J) / 2) * ((3 * M2r 3 J - K0r 3 J) / 2) * (1 + J ^ 2 * K0r 3 J) ≤ ((3 * M3r 3 J - K1r 3 J) / 2) * K1r 3 J ^ 2 := by
  have hb := (box_G2c h0 h1).1
  rw [eval_G2c] at hb
  have hc : ((((237 : ℚ) / 40000) : ℚ) : ℝ) ≥ 0 := by norm_num
  linarith

end G2Num.WeakW3N3
