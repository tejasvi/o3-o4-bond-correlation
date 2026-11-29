/- patched from S3LeibCalc.lean ba7cdea6 with (0 replacements) -/
/- generated (mode m2s4c) from S3LeibCalc.lean 7ec09e64 -/
/-
G2Num.SJ4.S3LeibCalc (package S0.3;: the calculus of the corrected S0.3 statement
(G2Num.S3StmtsS0). Finite sums over lists and the CSR row sums csrRow are differentiated termwise with Mathlib's local Leibniz
rule (`iteratedDeriv_mul`, ContDiffAt); `iteratedDeriv_dcsr2` is the derivative of D_r(t) · A2(t)(A1(t)(D(t) ξ))_r as the
multinomial sum over i + j + k + l = n with the coefficients C(n, i) C(n − i, j) C(n − i − j, k) = n!/(i! j! k! l!)
(`multinom_eq`, with the core's `fact`). The Bessel coefficient kConc 4 l is Cⁿ for every n (G2S0.KData's `deriv_kSer`), so the
plain and inserted label weights wPl, wIn and the diagonal dDiag of L5StmtsF are Cⁿ at every J0 + t > 0 (dDiag for c ≥ 0).
-/
import G2Num.SJ4.CertStmtsS0b
import G2S0.KData

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.S3L

open G2S4a G2Kernel G2Num.PilotS4c G2Num.CertSJ4.L5

/-! ### finite sums over lists -/

theorem contDiffAt_list_sum {l : List ℕ} {g : ℕ → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (h : ∀ e ∈ l, ContDiffAt ℝ n (g e) x) : ContDiffAt ℝ n (fun t => (l.map (fun e => g e t)).sum) x := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact contDiffAt_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun e he => h e (by simp [he]))

theorem iteratedDeriv_list_sum {l : List ℕ} {g : ℕ → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (h : ∀ e ∈ l, ContDiffAt ℝ n (g e) x) :
    iteratedDeriv n (fun t => (l.map (fun e => g e t)).sum) x = (l.map (fun e => iteratedDeriv n (g e) x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [iteratedDeriv_fun_add (h a (by simp)) (contDiffAt_list_sum fun e he => h e (by simp [he])),
      ih fun e he => h e (by simp [he])]

theorem list_sum_finset_sum (l : List ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (l.map (fun e => ∑ j ∈ s, f e j)).sum = ∑ j ∈ s, (l.map (fun e => f e j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- the derivative of a weighted list sum of weights w (the CSR entries of a tuple factor) -/
theorem iteratedDeriv_tupSum (l : List ℕ) (cf : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (lab : ℕ → ℕ) (k : ℕ) {x : ℝ}
    (hw : ∀ q, ContDiffAt ℝ k (w (lab q)) x) :
    iteratedDeriv k (fun t => (l.map (fun q => cf q * w (lab q) t)).sum) x =
      (l.map (fun q => cf q * iteratedDeriv k (w (lab q)) x)).sum := by
  rw [iteratedDeriv_list_sum (g := fun q t => cf q * w (lab q) t) fun q _ => contDiffAt_const.mul (hw q)]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  exact iteratedDeriv_const_mul_field (cf q) (w (lab q))

/-! ### CSR row sums -/

theorem contDiffAt_csrRow (p ix : Array ℕ) (B W : ℕ → ℝ → ℝ) (r : ℕ) {n : ℕ} {x : ℝ}
    (hB : ∀ e, ContDiffAt ℝ n (B e) x) (hW : ∀ s, ContDiffAt ℝ n (W s) x) :
    ContDiffAt ℝ n (fun t => csrRow p ix (fun e => B e t) (fun s => W s t) r) x := by
  unfold csrRow
  exact contDiffAt_list_sum (g := fun e t => B e t * W ix[e]! t) fun e _ => (hB e).mul (hW _)

/-- **the Leibniz rule for a CSR row sum** with entries B and vector W depending on t -/
theorem iteratedDeriv_csrRow (p ix : Array ℕ) (B W : ℕ → ℝ → ℝ) (r m : ℕ) {x : ℝ}
    (hB : ∀ e, ContDiffAt ℝ m (B e) x) (hW : ∀ s, ContDiffAt ℝ m (W s) x) :
    iteratedDeriv m (fun t => csrRow p ix (fun e => B e t) (fun s => W s t) r) x =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        csrRow p ix (fun e => iteratedDeriv j (B e) x) (fun s => iteratedDeriv (m - j) (W s) x) r := by
  unfold csrRow
  rw [iteratedDeriv_list_sum (g := fun e t => B e t * W ix[e]! t) fun e _ => (hB e).mul (hW _)]
  have h1 : ∀ e, iteratedDeriv m (fun t => B e t * W ix[e]! t) x =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        (iteratedDeriv j (B e) x * iteratedDeriv (m - j) (W ix[e]!) x) := by
    intro e
    rw [show (fun t => B e t * W ix[e]! t) = B e * W ix[e]! from rfl, iteratedDeriv_mul (hB e) (hW _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [h1]
  rw [list_sum_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.sum_map_mul_left]

/-- csrRow is linear in its vector: a finite sum of scaled vectors -/
theorem csrRow_sum_vec (p ix : Array ℕ) (a : ℕ → ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (r : ℕ) :
    csrRow p ix a (fun h => ∑ k ∈ s, c k * v k h) r = ∑ k ∈ s, c k * csrRow p ix a (v k) r := by
  unfold csrRow
  simp only [Finset.mul_sum]
  rw [list_sum_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  ring

/-- **the derivative of D_r · A2 (A1 (D ξ))_r**: the multinomial Leibniz sum over the CSR shapes of both factors -/
theorem iteratedDeriv_dcsr2 (p2 i2 p1 i1 : Array ℕ) (D B2 B1 : ℕ → ℝ → ℝ) (ξ : ℕ → ℝ) (r n : ℕ) {x : ℝ}
    (hD : ∀ s, ContDiffAt ℝ n (D s) x) (hB2 : ∀ e, ContDiffAt ℝ n (B2 e) x) (hB1 : ∀ e, ContDiffAt ℝ n (B1 e) x) :
    iteratedDeriv n (fun t => D r t * csrRow p2 i2 (fun e => B2 e t)
        (csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s)) r) x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), ∑ k ∈ Finset.range (n + 1 - i - j),
        ((n.choose i * (n - i).choose j * (n - i - j).choose k : ℕ) : ℝ) *
          (iteratedDeriv i (D r) x * csrRow p2 i2 (fun e => iteratedDeriv j (B2 e) x)
            (csrRow p1 i1 (fun e => iteratedDeriv k (B1 e) x)
              (fun s => iteratedDeriv (n - i - j - k) (D s) x * ξ s)) r) := by
  have hDξ : ∀ m : ℕ, m ≤ n → ∀ s, ContDiffAt ℝ m (fun t => D s t * ξ s) x := fun m hm s =>
    ((hD s).of_le (by exact_mod_cast hm)).mul contDiffAt_const
  have hV : ∀ m : ℕ, m ≤ n → ∀ h,
      ContDiffAt ℝ m (fun t => csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s) h) x :=
    fun m hm h => contDiffAt_csrRow p1 i1 B1 (fun s t => D s t * ξ s) h
      (fun e => (hB1 e).of_le (by exact_mod_cast hm)) (hDξ m hm)
  have hU : ContDiffAt ℝ n (fun t => csrRow p2 i2 (fun e => B2 e t)
      (fun h => csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s) h) r) x :=
    contDiffAt_csrRow p2 i2 B2 (fun h t => csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s) h) r hB2
      (hV n le_rfl)
  have e0 : (fun t => D r t * csrRow p2 i2 (fun e => B2 e t)
      (csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s)) r) =
      D r * (fun t => csrRow p2 i2 (fun e => B2 e t)
        (fun h => csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s) h) r) := rfl
  rw [e0, iteratedDeriv_mul (hD r) hU]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [iteratedDeriv_csrRow p2 i2 B2 (fun h t => csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s) h) r (n - i)
    (fun e => (hB2 e).of_le (by exact_mod_cast Nat.sub_le n i)) (hV (n - i) (Nat.sub_le n i)),
    show n - i + 1 = n + 1 - i by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n - i := by have := Finset.mem_range.1 hj; omega
  have hinner : ∀ h, iteratedDeriv (n - i - j)
      (fun t => csrRow p1 i1 (fun e => B1 e t) (fun s => D s t * ξ s) h) x =
      ∑ k ∈ Finset.range (n + 1 - i - j), ((n - i - j).choose k : ℝ) *
        csrRow p1 i1 (fun e => iteratedDeriv k (B1 e) x) (fun s => iteratedDeriv (n - i - j - k) (D s) x * ξ s) h := by
    intro h
    rw [iteratedDeriv_csrRow p1 i1 B1 (fun s t => D s t * ξ s) h (n - i - j)
      (fun e => (hB1 e).of_le (by exact_mod_cast (Nat.sub_le (n - i) j).trans (Nat.sub_le n i)))
      (hDξ (n - i - j) ((Nat.sub_le (n - i) j).trans (Nat.sub_le n i))),
      show n - i - j + 1 = n + 1 - i - j by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    funext s
    exact iteratedDeriv_mul_const_field (D s) (ξ s)
  simp only [hinner]
  rw [csrRow_sum_vec, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-! ### the multinomial coefficient -/

theorem fact_eq_factorial : ∀ m : ℕ, fact m = m.factorial
  | 0 => rfl
  | m + 1 => by rw [fact, fact_eq_factorial m, Nat.factorial_succ]

theorem multinom_eq (n i j k : ℕ) (hi : i ≤ n) (hj : j ≤ n - i) (hk : k ≤ n - i - j) :
    fact n / (fact i * fact j * fact k * fact (n - i - j - k)) =
      n.choose i * (n - i).choose j * (n - i - j).choose k := by
  simp only [fact_eq_factorial]
  have h1 := Nat.choose_mul_factorial_mul_factorial hi
  have h2 := Nat.choose_mul_factorial_mul_factorial hj
  have h3 := Nat.choose_mul_factorial_mul_factorial hk
  have hpos : 0 < i.factorial * j.factorial * k.factorial * (n - i - j - k).factorial := by positivity
  apply Nat.div_eq_of_eq_mul_left hpos
  rw [← h1, ← h2, ← h3]
  ring

/-! ### smoothness of the Bessel coefficient and of the factor weights -/

theorem iteratedDeriv_kSer {N : ℕ} (hN : 2 ≤ N) (l j m : ℕ) : iteratedDeriv m (kSer N l j) = kSer N l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_kSer hN, Nat.add_assoc]

theorem contDiff_kSer {N : ℕ} (hN : 2 ≤ N) (l j m : ℕ) : ContDiff ℝ m (kSer N l j) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kSer N l j) :=
    contDiff_of_differentiable_iteratedDeriv fun k _ => by
      rw [iteratedDeriv_kSer hN]
      exact differentiable_kSer hN l (j + k)
  exact contDiff_infty.1 h m

theorem contDiff_kConc4 (l m : ℕ) : ContDiff ℝ m (kConc 4 l) := by
  rw [kConc_eq_kSer]
  exact contDiff_kSer (by norm_num) l 0 m

theorem deriv_kConc4 (l : ℕ) : deriv (kConc 4 l) = kSer 4 l 1 := by
  rw [kConc_eq_kSer, deriv_kSer (by norm_num)]

theorem contDiff_W4shift (J0 : ℝ) (l m : ℕ) : ContDiff ℝ m (fun t => W4 (J0 + t) l) := by
  unfold W4
  exact contDiff_const.mul ((contDiff_kConc4 l m).comp (contDiff_const.add contDiff_id))

theorem contDiffAt_wPl (J0 c kap : ℝ) (l m : ℕ) (t : ℝ) : ContDiffAt ℝ m (wPl J0 c kap l) t := by
  have h : ContDiff ℝ m (wPl J0 c kap l) := by
    unfold wPl
    exact (contDiff_const.mul (contDiff_W4shift J0 l m)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  exact h.contDiffAt

theorem contDiffAt_wIn (J0 c kap : ℝ) (l m : ℕ) {t : ℝ} (ht : 0 < J0 + t) : ContDiffAt ℝ m (wIn J0 c kap l) t := by
  have hk : kConc 4 l (J0 + t) ≠ 0 := (kConc_pos (by norm_num) l ht).ne'
  have hr : ContDiffAt ℝ m (fun t => rate 4 l (J0 + t)) t := by
    unfold rate
    rw [deriv_kConc4]
    have h1 : ContDiff ℝ m (fun t => kSer 4 l 1 (J0 + t)) :=
      (contDiff_kSer (by norm_num) l 1 m).comp (contDiff_const.add contDiff_id)
    have h2 : ContDiff ℝ m (fun t => kConc 4 l (J0 + t)) :=
      (contDiff_kConc4 l m).comp (contDiff_const.add contDiff_id)
    exact h1.contDiffAt.div h2.contDiffAt hk
  unfold wIn
  exact ((contDiffAt_const.mul (contDiff_W4shift J0 l m).contDiffAt).mul hr).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).contDiffAt

theorem contDiffAt_dDiag (J0 c kap : ℝ) (s : Fin 3 → ℕ) (m : ℕ) {t : ℝ} (hc : 0 ≤ c) (ht : 0 < J0 + t) :
    ContDiffAt ℝ m (dDiag J0 c kap s) t := by
  have he : ContDiff ℝ m (fun t : ℝ => Real.exp (-(3 * kap / 10 * t))) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  rcases hc.eq_or_lt with h0 | hpos
  · have hz : dDiag J0 c kap s = fun _ => 0 := by
      funext t'
      simp [dDiag, ← h0]
    rw [hz]
    exact contDiffAt_const
  · have hW : ∀ k, 0 < W4 (J0 + t) (s k) := fun k => by
      unfold W4
      exact mul_pos (by positivity) (kConc_pos (by norm_num) _ ht)
    have hA : ContDiffAt ℝ m
        (fun t => c * W4 (J0 + t) (s 0) * (c * W4 (J0 + t) (s 1)) * (c * W4 (J0 + t) (s 2))) t :=
      (((contDiff_const.mul (contDiff_W4shift J0 (s 0) m)).mul (contDiff_const.mul (contDiff_W4shift J0 (s 1) m))).mul
        (contDiff_const.mul (contDiff_W4shift J0 (s 2) m))).contDiffAt
    have hne : c * W4 (J0 + t) (s 0) * (c * W4 (J0 + t) (s 1)) * (c * W4 (J0 + t) (s 2)) ≠ 0 :=
      (mul_pos (mul_pos (mul_pos hpos (hW 0)) (mul_pos hpos (hW 1))) (mul_pos hpos (hW 2))).ne'
    unfold dDiag
    exact (hA.sqrt hne).mul he.contDiffAt

/-- the product of two diagonal entries: c³ e^{-(3κ/5) t} √(W W W) √(W W W) (c ≥ 0) -/
theorem dDiag_mul (J0 c kap t : ℝ) (s s' : Fin 3 → ℕ) (hc : 0 ≤ c) :
    dDiag J0 c kap s t * dDiag J0 c kap s' t = c ^ 3 * Real.exp (-(3 * kap / 10 * t)) ^ 2 *
      (Real.sqrt (W4 (J0 + t) (s 0) * W4 (J0 + t) (s 1) * W4 (J0 + t) (s 2)) *
        Real.sqrt (W4 (J0 + t) (s' 0) * W4 (J0 + t) (s' 1) * W4 (J0 + t) (s' 2))) := by
  unfold dDiag
  have e1 : ∀ x y z : ℝ, c * x * (c * y) * (c * z) = c ^ 3 * (x * y * z) := fun x y z => by ring
  rw [e1, e1, Real.sqrt_mul (pow_nonneg hc 3), Real.sqrt_mul (pow_nonneg hc 3)]
  have h3 : Real.sqrt (c ^ 3) * Real.sqrt (c ^ 3) = c ^ 3 := Real.mul_self_sqrt (pow_nonneg hc 3)
  linear_combination (Real.sqrt (W4 (J0 + t) (s 0) * W4 (J0 + t) (s 1) * W4 (J0 + t) (s 2)) *
    Real.sqrt (W4 (J0 + t) (s' 0) * W4 (J0 + t) (s' 1) * W4 (J0 + t) (s' 2)) *
      Real.exp (-(3 * kap / 10 * t)) ^ 2) * h3

/-- the final algebra of the factorization identity -/
theorem final_alg (c e1 e5 e10 Wi Wj di dj S ξ : ℝ) (hd : di * dj = c ^ 3 * e10 ^ 2 * (Wi * Wj))
    (he : e1 = e10 ^ 2 * e5 ^ 2) :
    c ^ 5 * e1 * (Wi * Wj * S) * ξ = di * ((c * e5) ^ 2 * S * (dj * ξ)) := by
  rw [he]
  linear_combination (-(c ^ 2 * e5 ^ 2 * S * ξ)) * hd

end G2Num.CertSJ4.S3L
