/- G2Num.SJ3N.S3LeibCalc (generated from G2Num.S3LeibCalc; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5S0q3
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.S3L

open G2S4a G2Kernel G2Num.PilotS3c G2Num.CertSJ3N.L5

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

theorem iteratedDeriv_tupSum (l : List ℕ) (cf : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (lab : ℕ → ℕ) (k : ℕ) {x : ℝ}
    (hw : ∀ q, ContDiffAt ℝ k (w (lab q)) x) :
    iteratedDeriv k (fun t => (l.map (fun q => cf q * w (lab q) t)).sum) x =
      (l.map (fun q => cf q * iteratedDeriv k (w (lab q)) x)).sum := by
  rw [iteratedDeriv_list_sum (g := fun q t => cf q * w (lab q) t) fun q _ => contDiffAt_const.mul (hw q)]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  exact iteratedDeriv_const_mul_field (cf q) (w (lab q))

theorem contDiffAt_csrRow (p ix : Array ℕ) (B W : ℕ → ℝ → ℝ) (r : ℕ) {n : ℕ} {x : ℝ}
    (hB : ∀ e, ContDiffAt ℝ n (B e) x) (hW : ∀ s, ContDiffAt ℝ n (W s) x) :
    ContDiffAt ℝ n (fun t => csrRow p ix (fun e => B e t) (fun s => W s t) r) x := by
  unfold csrRow
  exact contDiffAt_list_sum (g := fun e t => B e t * W ix[e]! t) fun e _ => (hB e).mul (hW _)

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

theorem final_alg (c e1 e5 e10 Wi Wj di dj S ξ : ℝ) (hd : di * dj = c ^ 3 * e10 ^ 2 * (Wi * Wj))
    (he : e1 = e10 ^ 2 * e5 ^ 2) :
    c ^ 5 * e1 * (Wi * Wj * S) * ξ = di * ((c * e5) ^ 2 * S * (dj * ξ)) := by
  rw [he]
  linear_combination (-(c ^ 2 * e5 ^ 2 * S * ξ)) * hd

end G2Num.CertSJ3N.S3L
