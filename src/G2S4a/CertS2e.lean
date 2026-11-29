/-
G2S4a.CertS2e (post-freeze; cert stage S2, part e;. The Frobenius part of lam5Frob: the rank-4 model column
l5F is exact (FzI), the symmetric-half square sum l5sacc bounds Σ_i0 w(i0) (2^{3P}(T - F))² for any enclosed column T, the
accumulated sums l5acc are the sums over the columns, and ceilSqrt(acc 2^{2(Q-3P)}) ≥ 2^Q √(Σ ...).
-/
import G2S4a.CertS2d

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Num.PilotF5c

/-! ### the rank-4 model column -/

/-- β of (kk, b): Σ_a [a + b ≤ nn, nn - a - b ≤ 2] Cf_kk,a V_kk,nn-a-b[s] -/
def betaF (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (kk b nn s : ℕ) : ℤ :=
  (List.range' 0 3).foldl (fun beta a =>
    if (decide (a + b ≤ nn) && decide (nn - a - b ≤ 2)) = true then beta + (Cf[kk]!)[a]! * ((V[kk]!)[nn - a - b]!)[s]!
    else beta) 0

def addCol (F : Array ℤ) (beta : ℤ) (vb : Array ℤ) (len s : ℕ) : Array ℤ :=
  (List.range' 0 len).foldl (fun F i0 => F.set! i0 (F[i0]! + beta * vb[s + i0]!)) F

def l5Ffold (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (len s nn : ℕ) : Array ℤ :=
  (List.range' 0 4).foldl (fun F kk => (List.range' 0 (nn + 1)).foldl (fun F b =>
    if b ≤ 2 then (if (betaF V Cf kk b nn s != 0) = true then addCol F (betaF V Cf kk b nn s) ((V[kk]!)[b]!) len s else F)
    else F) F) (Array.replicate len 0)

set_option maxHeartbeats 1000000 in
theorem l5F_eq (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (len s nn : ℕ) :
    l5F V Cf len s nn = l5Ffold V Cf len s nn := by
  simp only [l5F, l5Ffold, betaF, addCol, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, G2S4a.L53.ite_pure_yield, ite_pure_id, ite_yield, List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure, Id.run, Prod.mk.eta, bind_pure_comp, map_pure, Array.mkEmpty_eq]
  rfl

theorem setI_get (A : Array ℤ) (k : ℕ) (v : ℤ) (j : ℕ) (hj : j < A.size) :
    (A.set! k v)[j]! = if k = j then v else A[j]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (A.setIfInBounds k v) j (by rw [Array.size_setIfInBounds]; exact hj),
    getElem!_pos A j hj, Array.getElem_setIfInBounds hj]

theorem addCol_spec (beta : ℤ) (vb : Array ℤ) (len s : ℕ) :
    ∀ (L : List ℕ) (F : Array ℤ), F.size = len → (∀ i ∈ L, i < len) → L.Nodup →
      (L.foldl (fun F i0 => F.set! i0 (F[i0]! + beta * vb[s + i0]!)) F).size = len ∧
      ∀ j < len, (L.foldl (fun F i0 => F.set! i0 (F[i0]! + beta * vb[s + i0]!)) F)[j]! =
        F[j]! + if j ∈ L then beta * vb[s + j]! else 0 := by
  intro L
  induction L with
  | nil =>
    intro F hF _ _
    exact ⟨hF, fun j _ => by simp⟩
  | cons i L ih =>
    intro F hF hL hnd
    rw [List.foldl_cons]
    have hi : i < len := hL i (List.mem_cons_self ..)
    have hsz : (F.set! i (F[i]! + beta * vb[s + i]!)).size = len := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hF]
    obtain ⟨h1, h2⟩ := ih _ hsz (fun i' h' => hL i' (List.mem_cons_of_mem _ h')) (List.nodup_cons.mp hnd).2
    refine ⟨h1, fun j hj => ?_⟩
    rw [h2 j hj, setI_get _ _ _ _ (by rw [hF]; exact hj)]
    have hni : i ∉ L := (List.nodup_cons.mp hnd).1
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_neg hni, if_pos (List.mem_cons_self ..)]
      ring
    · rw [if_neg hij]
      by_cases hjL : j ∈ L
      · rw [if_pos hjL, if_pos (List.mem_cons_of_mem _ hjL)]
      · rw [if_neg hjL, if_neg (fun h => by rcases List.mem_cons.mp h with h | h; exact hij h.symm; exact hjL h)]

theorem addCol_get (F : Array ℤ) (beta : ℤ) (vb : Array ℤ) (len s : ℕ) (hF : F.size = len) :
    (addCol F beta vb len s).size = len ∧ ∀ j < len, (addCol F beta vb len s)[j]! = F[j]! + beta * vb[s + j]! := by
  obtain ⟨h1, h2⟩ := addCol_spec beta vb len s (List.range' 0 len) F hF (fun i hi => by rw [List.mem_range'_1] at hi; omega)
    List.nodup_range'
  refine ⟨h1, fun j hj => ?_⟩
  unfold addCol
  rw [h2 j hj, if_pos (show j ∈ List.range' 0 len by rw [List.mem_range'_1]; omega)]

/-- the exact model entry of the order nn at (r, s), scale 3P -/
def FzI (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (nn s r : ℕ) : ℤ :=
  ((List.range' 0 4).map fun kk => ((List.range' 0 (nn + 1)).map fun b =>
    if b ≤ 2 then betaF V Cf kk b nn s * ((V[kk]!)[b]!)[r]! else 0).sum).sum

theorem l5F_get (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (len s nn : ℕ) :
    (l5F V Cf len s nn).size = len ∧ ∀ j < len, (l5F V Cf len s nn)[j]! = FzI V Cf nn s (s + j) := by
  rw [l5F_eq]
  unfold l5Ffold FzI
  -- the b loop
  have hb : ∀ (kk : ℕ) (Lb : List ℕ) (F : Array ℤ), F.size = len →
      (Lb.foldl (fun F b => if b ≤ 2 then (if (betaF V Cf kk b nn s != 0) = true then
        addCol F (betaF V Cf kk b nn s) ((V[kk]!)[b]!) len s else F) else F) F).size = len ∧
      ∀ j < len, (Lb.foldl (fun F b => if b ≤ 2 then (if (betaF V Cf kk b nn s != 0) = true then
        addCol F (betaF V Cf kk b nn s) ((V[kk]!)[b]!) len s else F) else F) F)[j]! =
        F[j]! + (Lb.map fun b => if b ≤ 2 then betaF V Cf kk b nn s * ((V[kk]!)[b]!)[s + j]! else 0).sum := by
    intro kk Lb
    induction Lb with
    | nil => intro F hF; exact ⟨hF, fun j _ => by simp⟩
    | cons b Lb ih =>
      intro F hF
      rw [List.foldl_cons]
      by_cases h2 : b ≤ 2
      · by_cases hz : (betaF V Cf kk b nn s != 0) = true
        · obtain ⟨a1, a2⟩ := addCol_get F (betaF V Cf kk b nn s) ((V[kk]!)[b]!) len s hF
          rw [if_pos h2, if_pos hz]
          obtain ⟨i1, i2⟩ := ih _ a1
          refine ⟨i1, fun j hj => ?_⟩
          rw [i2 j hj, a2 j hj, List.map_cons, List.sum_cons, if_pos h2]
          ring
        · rw [if_pos h2, if_neg hz]
          obtain ⟨i1, i2⟩ := ih _ hF
          refine ⟨i1, fun j hj => ?_⟩
          have hz' : betaF V Cf kk b nn s = 0 := by simpa using hz
          rw [i2 j hj, List.map_cons, List.sum_cons, if_pos h2, hz', zero_mul, zero_add]
      · rw [if_neg h2]
        obtain ⟨i1, i2⟩ := ih _ hF
        refine ⟨i1, fun j hj => ?_⟩
        rw [i2 j hj, List.map_cons, List.sum_cons, if_neg h2, zero_add]
  -- the kk loop
  have hk : ∀ (Lk : List ℕ) (F : Array ℤ), F.size = len →
      (Lk.foldl (fun F kk => (List.range' 0 (nn + 1)).foldl (fun F b => if b ≤ 2 then
        (if (betaF V Cf kk b nn s != 0) = true then addCol F (betaF V Cf kk b nn s) ((V[kk]!)[b]!) len s else F)
        else F) F) F).size = len ∧
      ∀ j < len, (Lk.foldl (fun F kk => (List.range' 0 (nn + 1)).foldl (fun F b => if b ≤ 2 then
        (if (betaF V Cf kk b nn s != 0) = true then addCol F (betaF V Cf kk b nn s) ((V[kk]!)[b]!) len s else F)
        else F) F) F)[j]! =
        F[j]! + (Lk.map fun kk => ((List.range' 0 (nn + 1)).map fun b =>
          if b ≤ 2 then betaF V Cf kk b nn s * ((V[kk]!)[b]!)[s + j]! else 0).sum).sum := by
    intro Lk
    induction Lk with
    | nil => intro F hF; exact ⟨hF, fun j _ => by simp⟩
    | cons kk Lk ih =>
      intro F hF
      rw [List.foldl_cons]
      obtain ⟨b1, b2⟩ := hb kk (List.range' 0 (nn + 1)) F hF
      obtain ⟨i1, i2⟩ := ih _ b1
      refine ⟨i1, fun j hj => ?_⟩
      rw [i2 j hj, b2 j hj, List.map_cons, List.sum_cons]
      ring
  obtain ⟨k1, k2⟩ := hk (List.range' 0 4) (Array.replicate len 0) (Array.size_replicate ..)
  refine ⟨k1, fun j hj => ?_⟩
  rw [k2 j hj, getElem!_pos _ j (by rw [Array.size_replicate]; exact hj), Array.getElem_replicate, zero_add]

/-! ### the symmetric-half square sum -/

def sqW (i0 mg : ℕ) : ℕ := if i0 == 0 then mg * mg else 2 * (mg * mg)

theorem l5sacc_eq (T : IVec) (F : Array ℤ) (len : ℕ) :
    l5sacc T F len = ((List.range' 0 len).map fun i0 =>
      sqW i0 (max (T.lo[i0]! * (SP * SP) - F[i0]!).natAbs (T.hi[i0]! * (SP * SP) - F[i0]!).natAbs)).sum := by
  simp only [l5sacc, sqW, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right,
    Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run, bind_pure_comp, map_pure]
  generalize List.range' 0 len = L
  suffices h : ∀ c : ℕ, List.foldl (fun b a => b + if (a == 0) = true then
      max (T.lo[a]! * (SP * SP) - F[a]!).natAbs (T.hi[a]! * (SP * SP) - F[a]!).natAbs *
        max (T.lo[a]! * (SP * SP) - F[a]!).natAbs (T.hi[a]! * (SP * SP) - F[a]!).natAbs
      else 2 * (max (T.lo[a]! * (SP * SP) - F[a]!).natAbs (T.hi[a]! * (SP * SP) - F[a]!).natAbs *
        max (T.lo[a]! * (SP * SP) - F[a]!).natAbs (T.hi[a]! * (SP * SP) - F[a]!).natAbs)) c L =
      c + (L.map fun i0 => if (i0 == 0) = true then
        max (T.lo[i0]! * (SP * SP) - F[i0]!).natAbs (T.hi[i0]! * (SP * SP) - F[i0]!).natAbs *
          max (T.lo[i0]! * (SP * SP) - F[i0]!).natAbs (T.hi[i0]! * (SP * SP) - F[i0]!).natAbs
        else 2 * (max (T.lo[i0]! * (SP * SP) - F[i0]!).natAbs (T.hi[i0]! * (SP * SP) - F[i0]!).natAbs *
          max (T.lo[i0]! * (SP * SP) - F[i0]!).natAbs (T.hi[i0]! * (SP * SP) - F[i0]!).natAbs)).sum by
    rw [h 0, zero_add]
    rfl
  induction L with
  | nil => intro c; simp
  | cons x L ih => intro c; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

/-- the entry bound: |T 2^{3P} - F| ≤ mg for an enclosed T -/
theorem mg_bound {lo hi Fz : ℤ} {x : ℝ} (h1 : (lo : ℝ) ≤ x * 2 ^ P) (h2 : x * 2 ^ P ≤ (hi : ℝ)) :
    |x * 2 ^ (3 * P) - (Fz : ℝ)| ≤ ((max (lo * (SP * SP) - Fz).natAbs (hi * (SP * SP) - Fz).natAbs : ℕ) : ℝ) := by
  have hP2 : ((SP * SP : ℤ) : ℝ) = 2 ^ P * 2 ^ P := by push_cast; rw [SP_cast]
  have hpos : (0 : ℝ) < 2 ^ P * 2 ^ P := by positivity
  have e3 : x * 2 ^ (3 * P) = (x * 2 ^ P) * (2 ^ P * 2 ^ P) := by
    rw [show 3 * P = P + P + P by ring, pow_add, pow_add]; ring
  have l1 : ((lo * (SP * SP) - Fz : ℤ) : ℝ) ≤ x * 2 ^ (3 * P) - Fz := by
    push_cast; rw [SP_cast, e3]; nlinarith
  have l2 : x * 2 ^ (3 * P) - Fz ≤ ((hi * (SP * SP) - Fz : ℤ) : ℝ) := by
    push_cast; rw [SP_cast, e3]; nlinarith
  have a1 : |((lo * (SP * SP) - Fz : ℤ) : ℝ)| = (((lo * (SP * SP) - Fz).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have a2 : |((hi * (SP * SP) - Fz : ℤ) : ℝ)| = (((hi * (SP * SP) - Fz).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.cast_max, abs_le]
  constructor
  · have := neg_abs_le ((lo * (SP * SP) - Fz : ℤ) : ℝ)
    rw [a1] at this
    have := le_max_left (((lo * (SP * SP) - Fz).natAbs : ℕ) : ℝ) (((hi * (SP * SP) - Fz).natAbs : ℕ) : ℝ)
    linarith
  · have := le_abs_self ((hi * (SP * SP) - Fz : ℤ) : ℝ)
    rw [a2] at this
    have := le_max_right (((lo * (SP * SP) - Fz).natAbs : ℕ) : ℝ) (((hi * (SP * SP) - Fz).natAbs : ℕ) : ℝ)
    linarith

/-- ★ the column square sum bounds the weighted squares of an enclosed column minus the model -/
theorem l5sacc_ge (T : IVec) (F : Array ℤ) (len : ℕ) (x : ℕ → ℝ) (hT : T.Mem len x) :
    ((List.range' 0 len).map fun i0 => ((if i0 = 0 then 1 else 2 : ℕ) : ℝ) * (x i0 * 2 ^ (3 * P) - (F[i0]! : ℝ)) ^ 2).sum ≤
      ((l5sacc T F len : ℕ) : ℝ) := by
  rw [l5sacc_eq, Nat.cast_list_sum, List.map_map]
  apply List.sum_le_sum
  intro i0 hi0
  rw [List.mem_range'_1] at hi0
  simp only [Function.comp_apply]
  have hb := mg_bound (hT.2.2 i0 (by omega)).1 (hT.2.2 i0 (by omega)).2 (Fz := F[i0]!)
  generalize ((max (T.lo[i0]! * (SP * SP) - F[i0]!).natAbs (T.hi[i0]! * (SP * SP) - F[i0]!).natAbs : ℕ)) = mg at hb ⊢
  have hsq : (x i0 * 2 ^ (3 * P) - (F[i0]! : ℝ)) ^ 2 ≤ (mg : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (x i0 * 2 ^ (3 * P) - (F[i0]! : ℝ))]) (le_trans (le_abs_self _) hb)
  unfold sqW
  by_cases hz : i0 = 0
  · subst hz
    simp only [eq_self_iff_true, if_true, ite_true, beq_self_eq_true, Nat.cast_one, one_mul, Nat.cast_mul]
    nlinarith [hsq]
  · have hz' : (i0 == 0) = false := by simpa using hz
    simp only [hz, if_false, ite_false, hz', Bool.false_eq_true, Nat.cast_ofNat, Nat.cast_mul]
    nlinarith [hsq]

/-! ### the accumulated sums -/

theorem acc3_step (A : Array ℕ) (hA : A.size = 3) (g : ℕ → ℕ) :
    ((List.range' 0 3).foldl (fun acc nn => acc.set! nn (acc[nn]! + g nn)) A).size = 3 ∧
      ∀ nn < 3, ((List.range' 0 3).foldl (fun acc nn => acc.set! nn (acc[nn]! + g nn)) A)[nn]! = A[nn]! + g nn := by
  have e : List.range' 0 3 = [0, 1, 2] := rfl
  rw [e]
  simp only [List.foldl_cons, List.foldl_nil]
  refine ⟨by simp only [G2S4a.LimbCol.size_setb]; exact hA, fun nn hnn => ?_⟩
  interval_cases nn <;> simp [G2S4a.LimbCol.setb_get', G2S4a.LimbCol.size_setb, hA]

theorem l5acc_get (cf : Cfg) (PT : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (nn : ℕ) (hnn : nn < 3) :
    ((l5acc cf PT V Cf)[nn]! : ℕ) =
      ((List.range' 0 cf.nS).map fun s => l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s)).sum := by
  unfold l5acc
  have key : ∀ (L : List ℕ) (A : Array ℕ), A.size = 3 →
      (L.foldl (fun acc s => (List.range' 0 3).foldl (fun acc nn =>
        acc.set! nn (acc[nn]! + l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s))) acc) A).size = 3 ∧
      ∀ nn < 3, (L.foldl (fun acc s => (List.range' 0 3).foldl (fun acc nn =>
        acc.set! nn (acc[nn]! + l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s))) acc) A)[nn]! =
        A[nn]! + (L.map fun s => l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s)).sum := by
    intro L
    induction L with
    | nil => intro A hA; exact ⟨hA, fun nn _ => by simp⟩
    | cons s L ih =>
      intro A hA
      rw [List.foldl_cons]
      obtain ⟨a1, a2⟩ := acc3_step A hA (fun nn => l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s))
      obtain ⟨i1, i2⟩ := ih _ a1
      refine ⟨i1, fun nn hnn => ?_⟩
      rw [i2 nn hnn, a2 nn hnn, List.map_cons, List.sum_cons]
      ring
  rw [(key (List.range' 0 cf.nS) #[0, 0, 0] rfl).2 nn hnn]
  have h0 : (#[0, 0, 0] : Array ℕ)[nn]! = 0 := by interval_cases nn <;> rfl
  rw [h0, zero_add]

/-! ### the square root -/

theorem fro_ge (a : ℕ) (X : ℝ) (hX : 0 ≤ X) (h : X * 2 ^ (6 * P) ≤ (a : ℝ)) :
    Real.sqrt X * 2 ^ Q ≤ ((ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : ℕ) : ℝ) := by
  have hQ : 3 * P ≤ Q := by norm_num [P, Q]
  have e : (2 : ℝ) ^ Q * 2 ^ Q = 2 ^ (6 * P) * 2 ^ (2 * (Q - 3 * P)) := by
    rw [← pow_add, ← pow_add, show Q + Q = 6 * P + 2 * (Q - 3 * P) by omega]
  have hQp : (0 : ℝ) ≤ 2 ^ Q := by positivity
  calc Real.sqrt X * 2 ^ Q = Real.sqrt (X * (2 ^ Q * 2 ^ Q)) := by rw [Real.sqrt_mul hX, Real.sqrt_mul_self hQp]
    _ ≤ Real.sqrt ((a * 2 ^ (2 * (Q - 3 * P)) : ℕ) : ℝ) := by
        apply Real.sqrt_le_sqrt
        rw [e, ← mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ ((ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : ℕ) : ℝ) := SI.sqrt_le_ceilSqrt _

theorem lsum_range0 (f : ℕ → ℝ) (n : ℕ) : ((List.range' 0 n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-! ### the symmetric half -/

theorem sym_half (M : ℕ → ℕ → ℝ) : ∀ m : ℕ, (∀ r < m, ∀ s < m, M r s = M s r) →
    ((List.range' 0 m).map fun s => ((List.range' 0 (m - s)).map fun i0 =>
      ((if i0 = 0 then 1 else 2 : ℕ) : ℝ) * M (s + i0) s ^ 2).sum).sum =
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, M r s ^ 2 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hsym
    have ih' := ih (fun r hr s hs => hsym r (by omega) s (by omega))
    -- split the new row m of every column s < m and the new column m
    have hsplit : ∀ s ∈ List.range' 0 m, ((List.range' 0 (m + 1 - s)).map fun i0 =>
        ((if i0 = 0 then 1 else 2 : ℕ) : ℝ) * M (s + i0) s ^ 2).sum =
        ((List.range' 0 (m - s)).map fun i0 => ((if i0 = 0 then 1 else 2 : ℕ) : ℝ) * M (s + i0) s ^ 2).sum +
          2 * M m s ^ 2 := by
      intro s hs
      rw [List.mem_range'_1] at hs
      have e1 : m + 1 - s = (m - s) + 1 := by omega
      rw [e1, List.range'_1_concat, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
      rw [if_neg (by omega), show s + (m - s) = m by omega]
      norm_num
    rw [List.range'_1_concat, List.map_append, List.sum_append, List.map_congr_left hsplit, List.sum_map_add, ih',
      Finset.sum_range_succ, Finset.sum_range_succ]
    have e2 : ((List.range' 0 (m + 1 - m)).map fun i0 => ((if i0 = 0 then 1 else 2 : ℕ) : ℝ) * M (m + i0) m ^ 2).sum =
        M m m ^ 2 := by
      rw [Nat.add_sub_cancel_left]
      simp
    simp only [Nat.zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e2]
    rw [Finset.sum_congr rfl (fun r hr => Finset.sum_range_succ (fun s => M r s ^ 2) m), Finset.sum_add_distrib]
    have hs : ∑ r ∈ Finset.range m, M r m ^ 2 = ∑ s ∈ Finset.range m, M m s ^ 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [hsym r (by omega) m (by omega)]
    rw [hs, List.sum_map_mul_left, lsum_range0]
    ring

end G2S4a.Cert
