/-
G2S4a.CertS2g (post-freeze; cert stage S2, part g;. The rank-one terms Fh, the Collatz term Rn, the powers
hp and the final bound of lam5Frob: |Q_n(x)| ≤ Fh[n]/2^Q ‖x‖², ra_i ≤ 6 u_i Rn/2^Q, hp[k] ≥ 2^Q |t|^k, and
Σ_{n<3} |t|^n fro[n] + Σ_{n=3..6} |t|^n Fh[n] + |t|³ Rn ≤ bound for |t| 2^Q ≤ h.
-/
import G2S4a.CertS2f

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Num.PilotF5c

/-! ### sums and folds -/

theorem lsumM {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range' 0 n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem foldl_ite_add (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℤ) (s0 : ℤ) :
    L.foldl (fun s b => if p b = true then s + g b else s) s0 = s0 + (L.map fun b => if p b = true then g b else 0).sum := by
  induction L generalizing s0 with
  | nil => simp
  | cons b L ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : p b = true
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring

theorem foldl_add_sum (L : List ℕ) (g : ℕ → ℤ) (s0 : ℤ) :
    L.foldl (fun s b => s + g b) s0 = s0 + (L.map g).sum := by
  induction L generalizing s0 with
  | nil => simp
  | cons b L ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem foldl_max_ge {α : Type} (L : List α) (g : α → ℤ) :
    ∀ R0 : ℤ, R0 ≤ L.foldl (fun R i => max R (g i)) R0 ∧ ∀ i ∈ L, g i ≤ L.foldl (fun R i => max R (g i)) R0 := by
  induction L with
  | nil => intro R0; simp
  | cons j L ih =>
    intro R0
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max R0 (g j))
    refine ⟨le_trans (le_max_left _ _) h1, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_trans (le_max_right _ _) h1
    · exact h2 i hi

theorem sum_c_eq (a b n : ℕ) (h : ℕ → ℝ) :
    ∑ c ∈ Finset.range 3, (if a + b + c = n then h c else 0) =
      if a + b ≤ n ∧ n - a - b ≤ 2 then h (n - a - b) else 0 := by
  by_cases hc : a + b ≤ n ∧ n - a - b ≤ 2
  · rw [if_pos hc, Finset.sum_eq_single (n - a - b)]
    · rw [if_pos (by omega)]
    · intro c _ hne
      rw [if_neg (by omega)]
    · intro hni
      exact absurd (Finset.mem_range.mpr (by omega)) hni
  · rw [if_neg hc]
    exact Finset.sum_eq_zero fun c hc' => by
      rw [Finset.mem_range] at hc'
      rw [if_neg (by omega)]

/-! ### the rank-one terms Fh -/

/-- the norm table entry of l5Fh -/
def nVE (V : Array (Array (Array Int))) (k b : ℕ) : ℤ :=
  ((V.map (fun vk => vk.map (fun x => normUpQ (IVec.ofPoint x))))[k]!)[b]!

/-- the term (k, a, b) of Fh[n] -/
def FhTerm (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n k a b : ℕ) : ℤ :=
  umul (umul ((((Cf[k]!)[a]!).natAbs : Int) * SQP) (nVE V k b)) (nVE V k (n - a - b))

def FhFold (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n : ℕ) : ℤ :=
  (List.range' 0 4).foldl (fun s kk => (List.range' 0 3).foldl (fun s a => (List.range' 0 3).foldl (fun s b =>
    if (decide (a + b ≤ n) && decide (n - a - b ≤ 2)) = true then s + FhTerm V Cf n kk a b else s) s) s) 0

set_option maxHeartbeats 1000000 in
theorem l5Fh_fold (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n : ℕ) (hn : n < 7) :
    (l5Fh V Cf)[n]! = FhFold V Cf n := by
  have hr : (Array.range 7)[n]! = n := by
    rw [getElem!_pos (Array.range 7) n (by rw [Array.size_range]; exact hn), Array.getElem_range]
  have hsz : n < (Array.range 7).size := by rw [Array.size_range]; exact hn
  unfold l5Fh
  rw [getElem!_amap _ _ hsz, hr]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right,
    Nat.div_one, G2S4a.L53.ite_pure_yield, ite_pure_id, ite_yield, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure,
    Id.run, Prod.mk.eta, bind_pure_comp, map_pure]
  rfl

theorem l5Fh_get (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n : ℕ) (hn : n < 7) :
    ((l5Fh V Cf)[n]! : ℝ) = ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
      if a + b ≤ n ∧ n - a - b ≤ 2 then (FhTerm V Cf n k a b : ℝ) else 0 := by
  rw [l5Fh_fold V Cf n hn]
  unfold FhFold
  simp only [foldl_ite_add]
  simp only [foldl_add_sum, zero_add]
  simp only [lsumM]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem QnE_red (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    QnE V Cf m x n = ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
      if a + b ≤ n ∧ n - a - b ≤ 2 then cfE Cf k a * (wE V m x k b * wE V m x k (n - a - b)) else 0 := by
  unfold QnE
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact sum_c_eq a b n (fun c => cfE Cf k a * (wE V m x k b * wE V m x k c))

theorem abs_wE_le (V : Array (Array (Array Int))) (m : ℕ) (x : ℕ → ℝ) (k b : ℕ) :
    |wE V m x k b| ≤ Real.sqrt (∑ r ∈ Finset.range m, vbE V k b r ^ 2) * Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun r _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sum_sq_prefix (v : Array ℤ) (m : ℕ) :
    ∑ r ∈ Finset.range m, ((v[r]! : ℝ) / 2 ^ P) ^ 2 ≤ ∑ r ∈ Finset.range v.size, ((v[r]! : ℝ) / 2 ^ P) ^ 2 := by
  rcases le_total m v.size with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun _ _ _ => sq_nonneg _)
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have h0 : ∑ r ∈ Finset.Ico v.size m, ((v[r]! : ℝ) / 2 ^ P) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [Finset.mem_Ico] at hr
        rw [getElem!_neg v r (by omega)]
        simp
    rw [h0, add_zero]

theorem nV_ge (v : Array ℤ) (m : ℕ) :
    Real.sqrt (∑ r ∈ Finset.range m, ((v[r]! : ℝ) / 2 ^ P) ^ 2) * 2 ^ Q ≤ (normUpQ (IVec.ofPoint v) : ℝ) :=
  le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sum_sq_prefix v m)) (by positivity))
    (normUpQ_ge (IVec.mem_ofPoint v))

theorem nVE_eq (V : Array (Array (Array Int))) (k b : ℕ) (hk : k < V.size) (hb : b < (V[k]!).size) :
    nVE V k b = normUpQ (IVec.ofPoint ((V[k]!)[b]!)) := by
  unfold nVE
  rw [getElem!_amap _ _ hk]
  exact getElem!_amap _ _ hb

theorem umul2_ge (X Y Z : ℤ) (c A C : ℝ) (hX : (X : ℝ) = 2 ^ Q * |c|) (hY : A * 2 ^ Q ≤ (Y : ℝ))
    (hZ : C * 2 ^ Q ≤ (Z : ℝ)) (hA : 0 ≤ A) (hC : 0 ≤ C) : |c| * (A * C) ≤ (umul (umul X Y) Z : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hQ0 : (0 : ℝ) ≤ 2 ^ Q := hQ.le
  have h1 := le_cdQ (X * Y)
  have h2 := le_cdQ (cdQ (X * Y) * Z)
  push_cast at h1 h2
  unfold umul
  have hx0 : (0 : ℝ) ≤ X := le_of_le_of_eq (mul_nonneg hQ0 (abs_nonneg c)) hX.symm
  have hy0 : (0 : ℝ) ≤ Y := le_trans (mul_nonneg hA hQ0) hY
  have hz0 : (0 : ℝ) ≤ Z := le_trans (mul_nonneg hC hQ0) hZ
  have k1 : (X : ℝ) * Y ≤ (cdQ (X * Y) : ℝ) * 2 ^ Q := by rwa [div_le_iff₀ hQ] at h1
  have k2 : (cdQ (X * Y) : ℝ) * Z ≤ (cdQ (cdQ (X * Y) * Z) : ℝ) * 2 ^ Q := by rwa [div_le_iff₀ hQ] at h2
  have k3 : (2 ^ Q * |c|) * (A * 2 ^ Q) * (C * 2 ^ Q) ≤ (X : ℝ) * Y * Z :=
    mul_le_mul (mul_le_mul (le_of_eq hX.symm) hY (mul_nonneg hA hQ0) hx0) hZ (mul_nonneg hC hQ0) (mul_nonneg hx0 hy0)
  have k4 : (X : ℝ) * Y * Z ≤ (cdQ (X * Y) : ℝ) * 2 ^ Q * Z := mul_le_mul_of_nonneg_right k1 hz0
  have k6 : (cdQ (X * Y) : ℝ) * Z * 2 ^ Q ≤ (cdQ (cdQ (X * Y) * Z) : ℝ) * 2 ^ Q * 2 ^ Q :=
    mul_le_mul_of_nonneg_right k2 hQ0
  rw [le_div_iff₀ hQ]
  have key : (|c| * (A * C) * 2 ^ Q) * (2 ^ Q * 2 ^ Q) ≤ (cdQ (cdQ (X * Y) * Z) : ℝ) * (2 ^ Q * 2 ^ Q) := by
    calc (|c| * (A * C) * 2 ^ Q) * (2 ^ Q * 2 ^ Q) = (2 ^ Q * |c|) * (A * 2 ^ Q) * (C * 2 ^ Q) := by ring
      _ ≤ (X : ℝ) * Y * Z := k3
      _ ≤ (cdQ (X * Y) : ℝ) * 2 ^ Q * Z := k4
      _ = (cdQ (X * Y) : ℝ) * Z * 2 ^ Q := by ring
      _ ≤ (cdQ (cdQ (X * Y) * Z) : ℝ) * 2 ^ Q * 2 ^ Q := k6
      _ = (cdQ (cdQ (X * Y) * Z) : ℝ) * (2 ^ Q * 2 ^ Q) := by ring
  exact le_of_mul_le_mul_right key (mul_pos hQ hQ)

theorem cf_cast (Cf : Array (Array Int)) (k a : ℕ) :
    (((((Cf[k]!)[a]!).natAbs : ℤ) * SQP : ℤ) : ℝ) = 2 ^ Q * |cfE Cf k a| := by
  have hP : (0 : ℝ) < 2 ^ P := pow_pos (by norm_num) P
  push_cast
  rw [SQP_cast, pow_sub₀ _ (by norm_num) P_le_Q]
  unfold cfE
  rw [abs_div, abs_of_pos hP, div_eq_mul_inv]
  ring

theorem FhTerm_ge (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m n k a b : ℕ) (hk : k < V.size)
    (hb : b < (V[k]!).size) (hc : n - a - b < (V[k]!).size) :
    |cfE Cf k a| * (Real.sqrt (∑ r ∈ Finset.range m, vbE V k b r ^ 2) *
      Real.sqrt (∑ r ∈ Finset.range m, vbE V k (n - a - b) r ^ 2)) ≤ (FhTerm V Cf n k a b : ℝ) / 2 ^ Q := by
  unfold FhTerm
  refine umul2_ge _ _ _ _ _ _ (cf_cast Cf k a) ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [nVE_eq V k b hk hb]
    exact nV_ge _ m
  · rw [nVE_eq V k _ hk hc]
    exact nV_ge _ m

/-- ★ the rank-one bound of lam5Frob: |Q_n(x)| ≤ Fh[n]/2^Q ‖x‖² (orders n < 7) -/
theorem Fh_bound (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (m : ℕ) (x : ℕ → ℝ) (n : ℕ) (hn : n < 7)
    (hV : V.size = 4) (hV3 : ∀ k < 4, (V[k]!).size = 3) :
    |QnE V Cf m x n| ≤ ((l5Fh V Cf)[n]! : ℝ) / 2 ^ Q * ∑ r ∈ Finset.range m, x r ^ 2 := by
  rw [QnE_red, l5Fh_get V Cf n hn, Finset.sum_div, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.sum_div, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a ha => ?_)
  rw [Finset.sum_div, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b hb => ?_)
  rw [Finset.mem_range] at hk ha hb
  by_cases hc : a + b ≤ n ∧ n - a - b ≤ 2
  · rw [if_pos hc, if_pos hc]
    have hk' : k < V.size := by rw [hV]; exact hk
    have hb' : b < (V[k]!).size := by rw [hV3 k hk]; exact hb
    have hc' : n - a - b < (V[k]!).size := by rw [hV3 k hk]; omega
    have t1 := FhTerm_ge V Cf m n k a b hk' hb' hc'
    have w1 := abs_wE_le V m x k b
    have w2 := abs_wE_le V m x k (n - a - b)
    have hN := Real.mul_self_sqrt (Finset.sum_nonneg fun r (_ : r ∈ Finset.range m) => sq_nonneg (x r))
    rw [abs_mul, abs_mul]
    calc |cfE Cf k a| * (|wE V m x k b| * |wE V m x k (n - a - b)|)
        ≤ |cfE Cf k a| * ((Real.sqrt (∑ r ∈ Finset.range m, vbE V k b r ^ 2) *
            Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2)) * (Real.sqrt (∑ r ∈ Finset.range m, vbE V k (n - a - b) r ^ 2) *
            Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2))) := by gcongr
      _ = |cfE Cf k a| * (Real.sqrt (∑ r ∈ Finset.range m, vbE V k b r ^ 2) *
            Real.sqrt (∑ r ∈ Finset.range m, vbE V k (n - a - b) r ^ 2)) *
            (Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2) * Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2)) := by ring
      _ ≤ (FhTerm V Cf n k a b : ℝ) / 2 ^ Q *
            (Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2) * Real.sqrt (∑ r ∈ Finset.range m, x r ^ 2)) :=
          mul_le_mul_of_nonneg_right t1 (by positivity)
      _ = (FhTerm V Cf n k a b : ℝ) / 2 ^ Q * ∑ r ∈ Finset.range m, x r ^ 2 := by rw [hN]
  · rw [if_neg hc, if_neg hc]
    simp

theorem Fh_nonneg (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n : ℕ) (hn : n < 7)
    (hV : V.size = 4) (hV3 : ∀ k < 4, (V[k]!).size = 3) : (0 : ℝ) ≤ ((l5Fh V Cf)[n]! : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  rw [l5Fh_get V Cf n hn]
  refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
  rw [Finset.mem_range] at hk ha hb
  by_cases hc : a + b ≤ n ∧ n - a - b ≤ 2
  · rw [if_pos hc]
    have hk' : k < V.size := by rw [hV]; exact hk
    have hb' : b < (V[k]!).size := by rw [hV3 k hk]; exact hb
    have hc' : n - a - b < (V[k]!).size := by rw [hV3 k hk]; omega
    have t1 := FhTerm_ge V Cf 0 n k a b hk' hb' hc'
    have h0 : (0 : ℝ) ≤ (FhTerm V Cf n k a b : ℝ) / 2 ^ Q :=
      le_trans (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) t1
    rw [(div_mul_cancel₀ (FhTerm V Cf n k a b : ℝ) hQ.ne').symm]
    exact mul_nonneg h0 hQ.le
  · rw [if_neg hc]

/-! ### the Collatz term Rn and the weights u -/

def raOf (BL : OpFam) (V : Array (Array (Array Int))) : Array Int :=
  (((applyK BL ⟨(l5u V).map (fun x => -x), l5u V⟩ #[Kind.S] #[3]).1[0]!)[0]!).absMax

def RnFold (cf : Cfg) (BL : OpFam) (V : Array (Array (Array Int))) : Int :=
  (List.range' 0 cf.nS).foldl (fun R i => max R (cdiv ((raOf BL V)[i]! * SQ) (6 * (l5u V)[i]!))) 0

theorem l5Rn_fold (cf : Cfg) (BL : OpFam) (V : Array (Array (Array Int))) : l5Rn cf BL V = RnFold cf BL V := by
  simp only [l5Rn, RnFold, raOf, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run, bind_pure_comp,
    map_pure]
  rfl

theorem Rn_nonneg (cf : Cfg) (BL : OpFam) (V : Array (Array (Array Int))) : (0 : ℝ) ≤ (l5Rn cf BL V : ℝ) := by
  rw [l5Rn_fold]
  unfold RnFold
  exact_mod_cast (foldl_max_ge _ _ 0).1

theorem Rn_ge (cf : Cfg) (BL : OpFam) (V : Array (Array (Array Int))) (i : ℕ) (hi : i < cf.nS)
    (hu : 0 < (l5u V)[i]!) :
    ((raOf BL V)[i]! : ℝ) ≤ 6 * ((l5u V)[i]! : ℝ) * (l5Rn cf BL V : ℝ) / 2 ^ Q := by
  have hd : (0 : ℤ) < 6 * (l5u V)[i]! := by omega
  have h1 := le_cdiv ((raOf BL V)[i]! * SQ) (6 * (l5u V)[i]!) hd
  have h2 : cdiv ((raOf BL V)[i]! * SQ) (6 * (l5u V)[i]!) ≤ l5Rn cf BL V := by
    rw [l5Rn_fold]
    unfold RnFold
    exact (foldl_max_ge _ _ 0).2 i (by rw [List.mem_range'_1]; omega)
  have h2r : ((cdiv ((raOf BL V)[i]! * SQ) (6 * (l5u V)[i]!) : ℤ) : ℝ) ≤ (l5Rn cf BL V : ℝ) := by exact_mod_cast h2
  push_cast at h1
  rw [SQ_cast] at h1
  have hur : (0 : ℝ) < 6 * ((l5u V)[i]! : ℝ) := by exact_mod_cast hd
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h3 := le_trans h1 h2r
  rw [div_le_iff₀ hur] at h3
  rw [le_div_iff₀ hQ]
  linarith

theorem l5u_size (V : Array (Array (Array Int))) : (l5u V).size = ((V[0]!)[0]!).size := by
  unfold l5u
  exact Array.size_map ..

theorem l5u_ge (V : Array (Array (Array Int))) (i : ℕ) (hi : i < ((V[0]!)[0]!).size) : 1 ≤ (l5u V)[i]! := by
  unfold l5u
  rw [getElem!_amap _ _ hi]
  have hM : 0 ≤ ((V[0]!)[0]!).foldl (fun a x => max a (x.natAbs : Int)) 0 := by
    rw [← Array.foldl_toList]
    exact (foldl_max_ge _ (fun x : ℤ => (x.natAbs : ℤ)) 0).1
  have h1 := Int.ediv_nonneg hM (by norm_num : (0 : ℤ) ≤ 1000)
  have h2 : (0 : ℤ) ≤ ((((V[0]!)[0]!)[i]!).natAbs : ℤ) := Int.natCast_nonneg _
  show 1 ≤ (((((V[0]!)[0]!)[i]!).natAbs : ℤ) + ((V[0]!)[0]!).foldl (fun a x => max a (x.natAbs : Int)) 0 / 1000 + 1)
  omega

/-! ### the powers hp -/

theorem hp_fold (h : ℤ) (τ : ℝ) (hτ : |τ| * 2 ^ Q ≤ (h : ℝ)) :
    ∀ (L : List ℕ) (A : Array ℤ), 0 < A.size → (∀ k < A.size, 2 ^ Q * |τ| ^ k ≤ (A[k]! : ℝ)) →
      (L.foldl (fun (acc : Array ℤ) _ => acc.push (umul acc[acc.size - 1]! h)) A).size = A.size + L.length ∧
      ∀ k < A.size + L.length,
        2 ^ Q * |τ| ^ k ≤ ((L.foldl (fun (acc : Array ℤ) _ => acc.push (umul acc[acc.size - 1]! h)) A)[k]! : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hQ0 : (0 : ℝ) ≤ 2 ^ Q := hQ.le
  intro L
  induction L with
  | nil =>
    intro A _ hk
    exact ⟨by simp, fun k hk2 => hk k (by simpa using hk2)⟩
  | cons j L ih =>
    intro A hA hk
    rw [List.foldl_cons]
    have hsz : (A.push (umul A[A.size - 1]! h)).size = A.size + 1 := Array.size_push _
    have hk' : ∀ k < (A.push (umul A[A.size - 1]! h)).size,
        2 ^ Q * |τ| ^ k ≤ ((A.push (umul A[A.size - 1]! h))[k]! : ℝ) := by
      intro k hk2
      have hk3 : k < A.size + 1 := by rw [← hsz]; exact hk2
      rw [getElem!_pos _ k hk2]
      by_cases hlt : k < A.size
      · rw [Array.getElem_push_lt hlt, ← getElem!_pos A k hlt]
        exact hk k hlt
      · have hkA : k = A.size := by omega
        subst hkA
        rw [Array.getElem_push_eq]
        have hl := hk (A.size - 1) (by omega)
        have hc := le_cdQ (A[A.size - 1]! * h)
        push_cast at hc
        unfold umul
        have e : |τ| ^ A.size = |τ| ^ (A.size - 1) * |τ| := by
          rw [← pow_succ]
          congr 1
          omega
        rw [e]
        refine le_trans ?_ hc
        rw [le_div_iff₀ hQ]
        calc 2 ^ Q * (|τ| ^ (A.size - 1) * |τ|) * 2 ^ Q = (2 ^ Q * |τ| ^ (A.size - 1)) * (|τ| * 2 ^ Q) := by ring
          _ ≤ (A[A.size - 1]! : ℝ) * h :=
            mul_le_mul hl hτ (mul_nonneg (abs_nonneg τ) hQ0)
              (le_trans (mul_nonneg hQ0 (pow_nonneg (abs_nonneg τ) _)) hl)
    obtain ⟨i1, i2⟩ := ih _ (by rw [hsz]; omega) hk'
    refine ⟨by rw [i1, hsz, List.length_cons]; ring, fun k hk2 => i2 k ?_⟩
    rw [hsz]
    rw [List.length_cons] at hk2
    omega

theorem hp_ge (c : Ctx) (τ : ℝ) (hτ : |τ| * 2 ^ Q ≤ (c.h : ℝ)) (k : ℕ) (hk : k < 8) :
    2 ^ Q * |τ| ^ k ≤ ((l5hp c)[k]! : ℝ) := by
  unfold l5hp
  rw [← Array.foldl_toList, Array.toList_range]
  have h0 : ∀ k < (#[SQ] : Array ℤ).size, 2 ^ Q * |τ| ^ k ≤ (((#[SQ] : Array ℤ))[k]! : ℝ) := by
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have e : (#[SQ] : Array ℤ)[0]! = SQ := rfl
    rw [pow_zero, mul_one, e, SQ_cast]
  exact (hp_fold c.h τ hτ (List.range 7) #[SQ] (by simp) h0).2 k (by simp; omega)

/-! ### the final bound -/

theorem umul_ge_tau (H Z : ℤ) (τ : ℝ) (n : ℕ) (hH : 2 ^ Q * |τ| ^ n ≤ (H : ℝ)) (hZ : 0 ≤ (Z : ℝ)) :
    |τ| ^ n * (Z : ℝ) ≤ (umul H Z : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hc := le_cdQ (H * Z)
  push_cast at hc
  unfold umul
  refine le_trans ?_ hc
  rw [le_div_iff₀ hQ]
  calc |τ| ^ n * Z * 2 ^ Q = (2 ^ Q * |τ| ^ n) * Z := by ring
    _ ≤ H * Z := mul_le_mul_of_nonneg_right hH hZ

theorem fro_nonneg (cf : Cfg) (PT : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (n : ℕ) (hn : n < 3) :
    (0 : ℝ) ≤ ((((l5acc cf PT V Cf).map (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) := by
  have hsz : n < (l5acc cf PT V Cf).size := by rw [l5acc_size]; exact hn
  rw [getElem!_amap _ _ hsz]
  show (0 : ℝ) ≤ (((ceilSqrt ((l5acc cf PT V Cf)[n]! * 2 ^ (2 * (Q - 3 * P))) : ℕ) : ℤ) : ℝ)
  rw [Int.cast_natCast]
  exact Nat.cast_nonneg _

/-- ★ the bound of lam5Frob dominates Σ_{n<3} |t|^n fro[n] + Σ_{n=3..6} |t|^n Fh[n] + |t|³ Rn for |t| 2^Q ≤ h -/
theorem bound_ge (cf : Cfg) (c : Ctx) (PT BL : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (τ : ℝ)
    (hτ : |τ| * 2 ^ Q ≤ (c.h : ℝ)) (hV : V.size = 4) (hV3 : ∀ k < 4, (V[k]!).size = 3) :
    ∑ n ∈ Finset.range 3, |τ| ^ n *
        ((((l5acc cf PT V Cf).map (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[n]! : ℤ) : ℝ) +
      ∑ i ∈ Finset.range 4, |τ| ^ (i + 3) * (((l5Fh V Cf)[i + 3]! : ℤ) : ℝ) + |τ| ^ 3 * ((l5Rn cf BL V : ℤ) : ℝ) ≤
      ((l5bound cf c PT BL V Cf : ℤ) : ℝ) := by
  unfold l5bound
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_range, Array.toList_range, List.range_eq_range',
    List.range_eq_range', foldl_add_sum, foldl_add_sum, zero_add, zero_add, lsumM, lsumM]
  rw [Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_sum]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun n hn => ?_) (Finset.sum_le_sum fun i hi => ?_)) ?_
  · rw [Finset.mem_range] at hn
    exact umul_ge_tau _ _ τ n (hp_ge c τ hτ n (by omega)) (fro_nonneg cf PT V Cf n hn)
  · rw [Finset.mem_range] at hi
    exact umul_ge_tau _ _ τ (i + 3) (hp_ge c τ hτ (i + 3) (by omega)) (Fh_nonneg V Cf (i + 3) (by omega) hV hV3)
  · exact umul_ge_tau _ _ τ 3 (hp_ge c τ hτ 3 (by omega)) (Rn_nonneg cf BL V)

end G2S4a.Cert
