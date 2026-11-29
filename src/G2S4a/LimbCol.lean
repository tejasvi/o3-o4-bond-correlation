/-
G2S4a.LimbCol (generic; requested by main for reuse: core 5c's lam5Frob and the small-J cores' pointMinMax share this code).
The dense column loop of the symmetric half and its exact limb sums. For a column s, every pair (e1, e2) of an entry e1 of row s
of the transposed order-0 factor A1^T (hub g = ix1 e1) and an entry e2 of row g of A2^T (state r = ix2 e2 ≥ s) adds, for each
listed order pair (j, k) = JK q, the limb product of a2_j(e2) a1_k(e1) to the block (q, r - s) of za (acc7: positive or negative
limb slots by the sign XOR, radius slot ca r + r (ca + r)). Result: the block's center sum C and radius sum R satisfy
|S 2^{2p} - C| ≤ R for the real column entry S = Σ_{pairs with row s + i0} a2_j(e2) a1_k(e1), and [fdiv(C - R), cdiv(C + R)] at
scale 2^p encloses S 2^p. Generic over the order list JK and its length nq (the cores use 3 pairs, orders 0-1, or 6 pairs,
orders 0-2), the scale p and the limb data (functions of the order and the entry, instantiated by each core's FacM fields).
-/
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace G2S4a.LimbCol

/-! ### Arrays -/

theorem setb_get' (A : Array ℕ) (k v j : ℕ) : (A.set! k v)[j]! = if k = j ∧ j < A.size then v else A[j]! := by
  by_cases hj : j < A.size
  · rw [Array.set!_eq_setIfInBounds, getElem!_pos (A.setIfInBounds k v) j (by rw [Array.size_setIfInBounds]; exact hj),
      getElem!_pos A j hj, Array.getElem_setIfInBounds hj]
    by_cases hk : k = j
    · rw [if_pos hk, if_pos ⟨hk, hj⟩]
    · rw [if_neg hk, if_neg (fun h => hk h.1)]
  · rw [if_neg (fun h => hj h.2), getElem!_neg _ j (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hj),
      getElem!_neg _ j hj]

theorem size_setb (A : Array ℕ) (k v : ℕ) : (A.set! k v).size = A.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem replicate_get (n j : ℕ) : (Array.replicate n (0 : ℕ))[j]! = 0 := by
  by_cases h : j < n
  · rw [getElem!_pos _ j (by simp only [Array.size_replicate]; exact h), Array.getElem_replicate]
  · rw [getElem!_neg _ j (by simp only [Array.size_replicate]; exact h)]
    rfl

/-! ### acc7 (the cores' text) -/

/-- add the limbs (q2, q1, q0) to the positive (neg = false) or negative slots of the block b, and R to its slot 6 -/
def acc7g (A : Array ℕ) (b : ℕ) (q2 q1 q0 : ℕ) (neg : Bool) (R : ℕ) : Array ℕ :=
  if neg then
    let A := A.set! (b + 3) (A[b + 3]! + q2)
    let A := A.set! (b + 4) (A[b + 4]! + q1)
    let A := A.set! (b + 5) (A[b + 5]! + q0)
    A.set! (b + 6) (A[b + 6]! + R)
  else
    let A := A.set! b (A[b]! + q2)
    let A := A.set! (b + 1) (A[b + 1]! + q1)
    let A := A.set! (b + 2) (A[b + 2]! + q0)
    A.set! (b + 6) (A[b + 6]! + R)

theorem size_acc7g (A : Array ℕ) (b q2 q1 q0 : ℕ) (neg : Bool) (R : ℕ) : (acc7g A b q2 q1 q0 neg R).size = A.size := by
  unfold acc7g
  cases neg <;> simp only [size_setb, Bool.false_eq_true, if_false, if_true]

/-- positions outside the block b are untouched -/
theorem acc7g_get_out (A : Array ℕ) (b q2 q1 q0 : ℕ) (neg : Bool) (R j : ℕ) (hout : j < b ∨ b + 6 < j) :
    (acc7g A b q2 q1 q0 neg R)[j]! = A[j]! := by
  have hb : ¬(b = j ∧ j < A.size) := fun h => by omega
  have h1 : ¬(b + 1 = j ∧ j < A.size) := fun h => by omega
  have h2 : ¬(b + 2 = j ∧ j < A.size) := fun h => by omega
  have h3 : ¬(b + 3 = j ∧ j < A.size) := fun h => by omega
  have h4 : ¬(b + 4 = j ∧ j < A.size) := fun h => by omega
  have h5 : ¬(b + 5 = j ∧ j < A.size) := fun h => by omega
  have h6 : ¬(b + 6 = j ∧ j < A.size) := fun h => by omega
  unfold acc7g
  cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, setb_get', size_setb, hb, h1, h2, h3, h4, h5, h6]

/-- the signed center sum of the block b (positive minus negative limb slots) -/
def Cv (A : Array ℕ) (b : ℕ) : ℤ :=
  ((A[b]! * 2 ^ 52 + A[b + 1]! * 2 ^ 26 + A[b + 2]! : ℕ) : ℤ) - ((A[b + 3]! * 2 ^ 52 + A[b + 4]! * 2 ^ 26 + A[b + 5]! : ℕ) : ℤ)

/-- the radius sum of the block b -/
def Rv (A : Array ℕ) (b : ℕ) : ℤ := (A[b + 6]! : ℤ)

theorem acc7g_same (A : Array ℕ) (b q2 q1 q0 : ℕ) (neg : Bool) (R : ℕ) (hb : b + 6 < A.size) :
    Cv (acc7g A b q2 q1 q0 neg R) b = Cv A b + (if neg = true then -1 else 1) * ((q2 * 2 ^ 52 + q1 * 2 ^ 26 + q0 : ℕ) : ℤ) ∧
      Rv (acc7g A b q2 q1 q0 neg R) b = Rv A b + (R : ℤ) := by
  have h0 : b < A.size := by omega
  have h1 : b + 1 < A.size := by omega
  have h2 : b + 2 < A.size := by omega
  have h3 : b + 3 < A.size := by omega
  have h4 : b + 4 < A.size := by omega
  have h5 : b + 5 < A.size := by omega
  unfold Cv Rv acc7g
  cases neg <;> simp [setb_get', size_setb, h0, h1, h2, h3, h4, h5, hb] <;> push_cast <;> ring

theorem acc7g_other (A : Array ℕ) (b q2 q1 q0 : ℕ) (neg : Bool) (R b' : ℕ) (hd : b' + 6 < b ∨ b + 6 < b') :
    Cv (acc7g A b q2 q1 q0 neg R) b' = Cv A b' ∧ Rv (acc7g A b q2 q1 q0 neg R) b' = Rv A b' := by
  unfold Cv Rv
  rw [acc7g_get_out A b q2 q1 q0 neg R b' (by omega), acc7g_get_out A b q2 q1 q0 neg R (b' + 1) (by omega),
    acc7g_get_out A b q2 q1 q0 neg R (b' + 2) (by omega), acc7g_get_out A b q2 q1 q0 neg R (b' + 3) (by omega),
    acc7g_get_out A b q2 q1 q0 neg R (b' + 4) (by omega), acc7g_get_out A b q2 q1 q0 neg R (b' + 5) (by omega),
    acc7g_get_out A b q2 q1 q0 neg R (b' + 6) (by omega)]
  exact ⟨rfl, rfl⟩

/-! ### Limb data and the column loop -/

/-- the limb data of a family of factors: entry e of order o -/
structure LFam where
  c1 : ℕ → ℕ → ℕ
  c0 : ℕ → ℕ → ℕ
  neg : ℕ → ℕ → Bool
  ca : ℕ → ℕ → ℕ
  r : ℕ → ℕ → ℕ

/-- the signed center of entry e of order o -/
def LFam.cen (F : LFam) (o e : ℕ) : ℤ := if F.neg o e then -(F.ca o e : ℤ) else (F.ca o e : ℤ)

/-- the limb form encloses x at entry e of order o, scale 2^p (each core's FacM.MemM at one entry) -/
def LFam.Mem (p : ℕ) (F : LFam) (o e : ℕ) (x : ℝ) : Prop :=
  F.ca o e = F.c1 o e * 2 ^ 26 + F.c0 o e ∧ |x * 2 ^ p - (F.cen o e : ℝ)| ≤ (F.r o e : ℝ)

/-- one order pair q of the pair (e1, e2): acc7 at the block (q, i0) -/
def qStep (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (len i0 e1 e2 : ℕ) (za : Array ℕ) (q : ℕ) : Array ℕ :=
  acc7g za ((q * len + i0) * 7)
    (F2.c1 (JK[q]!).1 e2 * F1.c1 (JK[q]!).2 e1)
    (F2.c1 (JK[q]!).1 e2 * F1.c0 (JK[q]!).2 e1 + F2.c0 (JK[q]!).1 e2 * F1.c1 (JK[q]!).2 e1)
    (F2.c0 (JK[q]!).1 e2 * F1.c0 (JK[q]!).2 e1)
    (F2.neg (JK[q]!).1 e2 != F1.neg (JK[q]!).2 e1)
    (F2.ca (JK[q]!).1 e2 * F1.r (JK[q]!).2 e1 + F2.r (JK[q]!).1 e2 * (F1.ca (JK[q]!).2 e1 + F1.r (JK[q]!).2 e1))

/-- the entries of row i of a CSR pattern -/
def ents (ip : Array ℕ) (i : ℕ) : List ℕ := List.range' ip[i]! (ip[i + 1]! - ip[i]!)

/-- the body of the inner (A2^T) loop -/
def e2Body (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (ix2 : Array ℕ) (nq m s e1 : ℕ) (za : Array ℕ) (e2 : ℕ) : Array ℕ :=
  if s ≤ ix2[e2]! then (List.range' 0 nq).foldl (qStep F1 F2 JK (m - s) (ix2[e2]! - s) e1 e2) za else za

/-- the body of the outer (A1^T) loop -/
def e1Body (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (ip2 ix1 ix2 : Array ℕ) (nq m s : ℕ) (za : Array ℕ) (e1 : ℕ) : Array ℕ :=
  (ents ip2 ix1[e1]!).foldl (e2Body F1 F2 JK ix2 nq m s e1) za

/-- the za array of column s (nq order pairs, m rows) -/
def zaCol (F1 F2 : LFam) (ip1 ix1 ip2 ix2 : Array ℕ) (JK : Array (ℕ × ℕ)) (nq m s : ℕ) : Array ℕ :=
  (ents ip1 s).foldl (e1Body F1 F2 JK ip2 ix1 ix2 nq m s) (Array.replicate (nq * (m - s) * 7) 0)

/-- the exact signed center product of the pair (e1, e2) for the order pair q -/
def cenP (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (q e1 e2 : ℕ) : ℤ := F2.cen (JK[q]!).1 e2 * F1.cen (JK[q]!).2 e1

/-- the radius of the pair (e1, e2) for the order pair q -/
def radP (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (q e1 e2 : ℕ) : ℤ :=
  ((F2.ca (JK[q]!).1 e2 * F1.r (JK[q]!).2 e1 + F2.r (JK[q]!).1 e2 * (F1.ca (JK[q]!).2 e1 + F1.r (JK[q]!).2 e1) : ℕ) : ℤ)

/-- Σ over the pairs of column s with row r of f e1 e2 -/
def colSumZ (ip1 ix1 ip2 ix2 : Array ℕ) (s r : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ((ents ip1 s).map fun e1 => ((ents ip2 ix1[e1]!).map fun e2 => if ix2[e2]! = r then f e1 e2 else 0).sum).sum

def colSum (ip1 ix1 ip2 ix2 : Array ℕ) (s r : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ((ents ip1 s).map fun e1 => ((ents ip2 ix1[e1]!).map fun e2 => if ix2[e2]! = r then f e1 e2 else 0).sum).sum

/-! ### The accumulation -/

theorem limb_prod_eq (c1 c0 x1 x0 : ℕ) :
    c1 * x1 * 2 ^ 52 + (c1 * x0 + c0 * x1) * 2 ^ 26 + c0 * x0 = (c1 * 2 ^ 26 + c0) * (x1 * 2 ^ 26 + x0) := by ring

theorem cen_prod (F1 F2 : LFam) (o1 o2 e1 e2 : ℕ) :
    F2.cen o2 e2 * F1.cen o1 e1 = (if (F2.neg o2 e2 != F1.neg o1 e1) = true then -1 else 1) *
      ((F2.ca o2 e2 : ℤ) * (F1.ca o1 e1 : ℤ)) := by
  unfold LFam.cen
  cases F2.neg o2 e2 <;> cases F1.neg o1 e1 <;> simp <;> ring

/-- the blocks of distinct (q, i0) are 7 apart -/
theorem blocks_apart {len q i0 q' i0' : ℕ} (hi : i0 < len) (hi' : i0' < len) (hne : ¬(q = q' ∧ i0 = i0')) :
    (q * len + i0) * 7 + 6 < (q' * len + i0') * 7 ∨ (q' * len + i0') * 7 + 6 < (q * len + i0) * 7 := by
  have hne' : q * len + i0 ≠ q' * len + i0' := by
    intro h
    apply hne
    have h1 : (q * len + i0) / len = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
    have h2 : (q' * len + i0') / len = q' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi', Nat.zero_add]
    have hq : q = q' := by rw [← h1, ← h2, h]
    subst hq
    exact ⟨rfl, by omega⟩
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · left; omega
  · right; omega

theorem block_lt {len nq q i0 : ℕ} (hq : q < nq) (hi : i0 < len) : (q * len + i0) * 7 + 6 < nq * len * 7 := by
  have : q * len + i0 + 1 ≤ nq * len := by
    have : (q + 1) * len ≤ nq * len := Nat.mul_le_mul_right len (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  omega

/-- the order-pair loop of one pair (e1, e2) adds the pair's product to the block (q, i0s) of every listed q -/
theorem qFold_spec (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (nq len i0s e1 e2 : ℕ) (hi0s : i0s < len)
    (hca1 : ∀ q < nq, F1.ca (JK[q]!).2 e1 = F1.c1 (JK[q]!).2 e1 * 2 ^ 26 + F1.c0 (JK[q]!).2 e1)
    (hca2 : ∀ q < nq, F2.ca (JK[q]!).1 e2 = F2.c1 (JK[q]!).1 e2 * 2 ^ 26 + F2.c0 (JK[q]!).1 e2) :
    ∀ (Lq : List ℕ) (za : Array ℕ), (∀ q ∈ Lq, q < nq) → za.size = nq * len * 7 →
      (Lq.foldl (qStep F1 F2 JK len i0s e1 e2) za).size = nq * len * 7 ∧
      ∀ q < nq, ∀ i0 < len,
        Cv (Lq.foldl (qStep F1 F2 JK len i0s e1 e2) za) ((q * len + i0) * 7) = Cv za ((q * len + i0) * 7) +
          (Lq.map fun q' => if q' = q ∧ i0s = i0 then cenP F1 F2 JK q' e1 e2 else 0).sum ∧
        Rv (Lq.foldl (qStep F1 F2 JK len i0s e1 e2) za) ((q * len + i0) * 7) = Rv za ((q * len + i0) * 7) +
          (Lq.map fun q' => if q' = q ∧ i0s = i0 then radP F1 F2 JK q' e1 e2 else 0).sum := by
  intro Lq
  induction Lq with
  | nil =>
    intro za _ hsz
    refine ⟨hsz, fun q _ i0 _ => ?_⟩
    simp
  | cons q' Lq ih =>
    intro za hLq hsz
    have hq' : q' < nq := hLq q' (List.mem_cons_self ..)
    have hsz1 : (qStep F1 F2 JK len i0s e1 e2 za q').size = nq * len * 7 := by
      unfold qStep; rw [size_acc7g, hsz]
    obtain ⟨ih1, ih2⟩ := ih (qStep F1 F2 JK len i0s e1 e2 za q') (fun q hq => hLq q (List.mem_cons_of_mem _ hq)) hsz1
    rw [List.foldl_cons]
    refine ⟨ih1, fun q hq i0 hi0 => ?_⟩
    obtain ⟨c1, r1⟩ := ih2 q hq i0 hi0
    rw [c1, r1]
    simp only [List.map_cons, List.sum_cons]
    by_cases hm : q' = q ∧ i0s = i0
    · obtain ⟨rfl, rfl⟩ := hm
      have hb : (q' * len + i0s) * 7 + 6 < za.size := by rw [hsz]; exact block_lt hq' hi0s
      have hC : Cv (qStep F1 F2 JK len i0s e1 e2 za q') ((q' * len + i0s) * 7) =
          Cv za ((q' * len + i0s) * 7) + cenP F1 F2 JK q' e1 e2 := by
        unfold qStep
        rw [(acc7g_same za _ _ _ _ _ _ hb).1]
        unfold cenP
        rw [cen_prod F1 F2, limb_prod_eq, ← hca2 q' hq', ← hca1 q' hq']
        push_cast
        ring
      have hR : Rv (qStep F1 F2 JK len i0s e1 e2 za q') ((q' * len + i0s) * 7) =
          Rv za ((q' * len + i0s) * 7) + radP F1 F2 JK q' e1 e2 := by
        unfold qStep
        rw [(acc7g_same za _ _ _ _ _ _ hb).2]
        rfl
      rw [hC, hR, if_pos (And.intro rfl rfl), if_pos (And.intro rfl rfl)]
      constructor <;> ring
    · have hd := blocks_apart hi0 hi0s (fun h => hm ⟨h.1.symm, h.2.symm⟩)
      have hO := acc7g_other za ((q' * len + i0s) * 7) (F2.c1 (JK[q']!).1 e2 * F1.c1 (JK[q']!).2 e1)
        (F2.c1 (JK[q']!).1 e2 * F1.c0 (JK[q']!).2 e1 + F2.c0 (JK[q']!).1 e2 * F1.c1 (JK[q']!).2 e1)
        (F2.c0 (JK[q']!).1 e2 * F1.c0 (JK[q']!).2 e1) (F2.neg (JK[q']!).1 e2 != F1.neg (JK[q']!).2 e1)
        (F2.ca (JK[q']!).1 e2 * F1.r (JK[q']!).2 e1 + F2.r (JK[q']!).1 e2 * (F1.ca (JK[q']!).2 e1 + F1.r (JK[q']!).2 e1))
        ((q * len + i0) * 7) hd
      have e1' : Cv (qStep F1 F2 JK len i0s e1 e2 za q') ((q * len + i0) * 7) = Cv za ((q * len + i0) * 7) := hO.1
      have e2' : Rv (qStep F1 F2 JK len i0s e1 e2 za q') ((q * len + i0) * 7) = Rv za ((q * len + i0) * 7) := hO.2
      rw [e1', e2', if_neg hm, if_neg hm]
      constructor <;> ring

theorem sum_range_ind (nq q : ℕ) (hq : q < nq) (c : Prop) [Decidable c] (f : ℕ → ℤ) :
    ((List.range' 0 nq).map fun q' => if q' = q ∧ c then f q' else 0).sum = if c then f q else 0 := by
  induction nq with
  | zero => omega
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, Nat.zero_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hqn : q = n
    · subst hqn
      have hz : ((List.range' 0 q).map fun q' => if q' = q ∧ c then f q' else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map, List.mem_range'_1] at hx
        obtain ⟨q', hq', rfl⟩ := hx
        exact if_neg (show ¬(q' = q ∧ c) from fun h => by omega)
      rw [hz, zero_add]
      by_cases hc : c
      · rw [if_pos (show q = q ∧ c from ⟨rfl, hc⟩), if_pos hc]
      · rw [if_neg (show ¬(q = q ∧ c) from fun h => hc h.2), if_neg hc]
    · have h1 := ih (by omega)
      rw [h1, if_neg (show ¬(n = q ∧ c) from fun h => hqn h.1.symm), add_zero]

/-- the pair loop of one hub row: for every block, the center and radius sums of the pairs with row s + i0 -/
theorem e2Fold_spec (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (ix2 : Array ℕ) (nq m s e1 : ℕ)
    (hca1 : ∀ q < nq, F1.ca (JK[q]!).2 e1 = F1.c1 (JK[q]!).2 e1 * 2 ^ 26 + F1.c0 (JK[q]!).2 e1) :
    ∀ (L2 : List ℕ) (za : Array ℕ),
      (∀ e2 ∈ L2, ix2[e2]! < m ∧ ∀ q < nq, F2.ca (JK[q]!).1 e2 = F2.c1 (JK[q]!).1 e2 * 2 ^ 26 + F2.c0 (JK[q]!).1 e2) →
      za.size = nq * (m - s) * 7 →
      (L2.foldl (e2Body F1 F2 JK ix2 nq m s e1) za).size = nq * (m - s) * 7 ∧ ∀ q < nq, ∀ i0 < m - s,
        Cv (L2.foldl (e2Body F1 F2 JK ix2 nq m s e1) za) ((q * (m - s) + i0) * 7) = Cv za ((q * (m - s) + i0) * 7) +
          (L2.map fun e2 => if ix2[e2]! = s + i0 then cenP F1 F2 JK q e1 e2 else 0).sum ∧
        Rv (L2.foldl (e2Body F1 F2 JK ix2 nq m s e1) za) ((q * (m - s) + i0) * 7) = Rv za ((q * (m - s) + i0) * 7) +
          (L2.map fun e2 => if ix2[e2]! = s + i0 then radP F1 F2 JK q e1 e2 else 0).sum := by
  intro L2
  induction L2 with
  | nil =>
    intro za _ hsz
    refine ⟨hsz, fun q _ i0 _ => ?_⟩
    simp
  | cons e2 L2 ih =>
    intro za hL hsz
    obtain ⟨hr, hca2⟩ := hL e2 (List.mem_cons_self ..)
    have hL' : ∀ e ∈ L2, ix2[e]! < m ∧ ∀ q < nq, F2.ca (JK[q]!).1 e = F2.c1 (JK[q]!).1 e * 2 ^ 26 + F2.c0 (JK[q]!).1 e :=
      fun e he => hL e (List.mem_cons_of_mem _ he)
    rw [List.foldl_cons]
    by_cases hsr : s ≤ ix2[e2]!
    · have hb : e2Body F1 F2 JK ix2 nq m s e1 za e2 =
          (List.range' 0 nq).foldl (qStep F1 F2 JK (m - s) (ix2[e2]! - s) e1 e2) za := by
        unfold e2Body; rw [if_pos hsr]
      obtain ⟨q1, q2⟩ := qFold_spec F1 F2 JK nq (m - s) (ix2[e2]! - s) e1 e2 (by omega) hca1 hca2 (List.range' 0 nq) za
        (fun q hq => by rw [List.mem_range'_1] at hq; omega) hsz
      rw [← hb] at q1 q2
      obtain ⟨i1, i2⟩ := ih _ hL' q1
      refine ⟨i1, fun q hq i0 hi0 => ?_⟩
      obtain ⟨c1, r1⟩ := i2 q hq i0 hi0
      obtain ⟨c2, r2⟩ := q2 q hq i0 hi0
      rw [c1, r1, c2, r2, sum_range_ind nq q hq _ _, sum_range_ind nq q hq _ _]
      simp only [List.map_cons, List.sum_cons]
      have ec : (ix2[e2]! - s = i0) ↔ (ix2[e2]! = s + i0) := by omega
      by_cases he : ix2[e2]! = s + i0
      · rw [if_pos (ec.mpr he), if_pos he, if_pos (ec.mpr he), if_pos he]
        constructor <;> ring
      · rw [if_neg (fun h => he (ec.mp h)), if_neg he, if_neg (fun h => he (ec.mp h)), if_neg he]
        constructor <;> ring
    · have hb : e2Body F1 F2 JK ix2 nq m s e1 za e2 = za := by
        unfold e2Body; rw [if_neg hsr]
      rw [hb]
      obtain ⟨i1, i2⟩ := ih _ hL' hsz
      refine ⟨i1, fun q hq i0 hi0 => ?_⟩
      obtain ⟨c1, r1⟩ := i2 q hq i0 hi0
      rw [c1, r1]
      simp only [List.map_cons, List.sum_cons]
      have he : ¬ix2[e2]! = s + i0 := by omega
      rw [if_neg he, if_neg he]
      constructor <;> ring

theorem e1Fold_spec (F1 F2 : LFam) (JK : Array (ℕ × ℕ)) (ip2 ix1 ix2 : Array ℕ) (nq m s : ℕ) :
    ∀ (L1 : List ℕ) (za : Array ℕ),
      (∀ e1 ∈ L1, (∀ q < nq, F1.ca (JK[q]!).2 e1 = F1.c1 (JK[q]!).2 e1 * 2 ^ 26 + F1.c0 (JK[q]!).2 e1) ∧
        ∀ e2 ∈ ents ip2 ix1[e1]!, ix2[e2]! < m ∧
          ∀ q < nq, F2.ca (JK[q]!).1 e2 = F2.c1 (JK[q]!).1 e2 * 2 ^ 26 + F2.c0 (JK[q]!).1 e2) →
      za.size = nq * (m - s) * 7 →
      (L1.foldl (e1Body F1 F2 JK ip2 ix1 ix2 nq m s) za).size = nq * (m - s) * 7 ∧ ∀ q < nq, ∀ i0 < m - s,
        Cv (L1.foldl (e1Body F1 F2 JK ip2 ix1 ix2 nq m s) za) ((q * (m - s) + i0) * 7) = Cv za ((q * (m - s) + i0) * 7) +
          (L1.map fun e1 => ((ents ip2 ix1[e1]!).map fun e2 =>
            if ix2[e2]! = s + i0 then cenP F1 F2 JK q e1 e2 else 0).sum).sum ∧
        Rv (L1.foldl (e1Body F1 F2 JK ip2 ix1 ix2 nq m s) za) ((q * (m - s) + i0) * 7) = Rv za ((q * (m - s) + i0) * 7) +
          (L1.map fun e1 => ((ents ip2 ix1[e1]!).map fun e2 =>
            if ix2[e2]! = s + i0 then radP F1 F2 JK q e1 e2 else 0).sum).sum := by
  intro L1
  induction L1 with
  | nil =>
    intro za _ hsz
    refine ⟨hsz, fun q _ i0 _ => ?_⟩
    simp
  | cons e1 L1 ih =>
    intro za hL hsz
    obtain ⟨hca1, h2⟩ := hL e1 (List.mem_cons_self ..)
    rw [List.foldl_cons]
    obtain ⟨j1, j2⟩ := e2Fold_spec F1 F2 JK ix2 nq m s e1 hca1 (ents ip2 ix1[e1]!) za h2 hsz
    have hb : e1Body F1 F2 JK ip2 ix1 ix2 nq m s za e1 = (ents ip2 ix1[e1]!).foldl (e2Body F1 F2 JK ix2 nq m s e1) za := rfl
    rw [← hb] at j1 j2
    obtain ⟨i1, i2⟩ := ih _ (fun e he => hL e (List.mem_cons_of_mem _ he)) j1
    refine ⟨i1, fun q hq i0 hi0 => ?_⟩
    obtain ⟨c1, r1⟩ := i2 q hq i0 hi0
    obtain ⟨c2, r2⟩ := j2 q hq i0 hi0
    rw [c1, r1, c2, r2]
    simp only [List.map_cons, List.sum_cons]
    constructor <;> ring

/-- ★ the exact limb sums of column s: the block (q, i0) of zaCol holds Σ (center products) and Σ (radii) over the pairs with
row s + i0 -/
theorem zaCol_sums (F1 F2 : LFam) (ip1 ix1 ip2 ix2 : Array ℕ) (JK : Array (ℕ × ℕ)) (nq m s : ℕ)
    (hL : ∀ e1 ∈ ents ip1 s, (∀ q < nq, F1.ca (JK[q]!).2 e1 = F1.c1 (JK[q]!).2 e1 * 2 ^ 26 + F1.c0 (JK[q]!).2 e1) ∧
      ∀ e2 ∈ ents ip2 ix1[e1]!, ix2[e2]! < m ∧
        ∀ q < nq, F2.ca (JK[q]!).1 e2 = F2.c1 (JK[q]!).1 e2 * 2 ^ 26 + F2.c0 (JK[q]!).1 e2)
    (q : ℕ) (hq : q < nq) (i0 : ℕ) (hi0 : i0 < m - s) :
    Cv (zaCol F1 F2 ip1 ix1 ip2 ix2 JK nq m s) ((q * (m - s) + i0) * 7) =
        colSumZ ip1 ix1 ip2 ix2 s (s + i0) (cenP F1 F2 JK q) ∧
      Rv (zaCol F1 F2 ip1 ix1 ip2 ix2 JK nq m s) ((q * (m - s) + i0) * 7) =
        colSumZ ip1 ix1 ip2 ix2 s (s + i0) (radP F1 F2 JK q) := by
  obtain ⟨_, h2⟩ := e1Fold_spec F1 F2 JK ip2 ix1 ix2 nq m s (ents ip1 s) (Array.replicate (nq * (m - s) * 7) 0) hL
    (Array.size_replicate ..)
  obtain ⟨c1, r1⟩ := h2 q hq i0 hi0
  have hc0 : Cv (Array.replicate (nq * (m - s) * 7) 0) ((q * (m - s) + i0) * 7) = 0 := by
    unfold Cv; simp only [replicate_get]; simp
  have hr0 : Rv (Array.replicate (nq * (m - s) * 7) 0) ((q * (m - s) + i0) * 7) = 0 := by
    unfold Rv; simp only [replicate_get]; simp
  unfold zaCol colSumZ
  rw [c1, r1, hc0, hr0, zero_add, zero_add]
  exact ⟨rfl, rfl⟩

/-! ### The real enclosure -/

theorem pair_near {x y X Y : ℝ} {cx cy rx ry : ℝ} (hx : |x - X| ≤ rx) (hy : |y - Y| ≤ ry) (hX : |X| = cx)
    (hY : |Y| = cy) : |x * y - X * Y| ≤ cx * ry + rx * (cy + ry) := by
  have e : x * y - X * Y = X * (y - Y) + (x - X) * y := by ring
  have hy' : |y| ≤ cy + ry := by
    have := abs_sub_abs_le_abs_sub y Y
    rw [hY] at this
    linarith
  rw [e]
  calc |X * (y - Y) + (x - X) * y| ≤ |X * (y - Y)| + |(x - X) * y| := abs_add_le _ _
    _ = |X| * |y - Y| + |x - X| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ cx * ry + rx * (cy + ry) := by
      rw [hX]
      have hrx : 0 ≤ rx := le_trans (abs_nonneg _) hx
      have hcx : 0 ≤ cx := by rw [← hX]; exact abs_nonneg _
      exact add_le_add (mul_le_mul_of_nonneg_left hy hcx) (mul_le_mul hx hy' (abs_nonneg _) hrx)

theorem list_sum_near {E : List ℕ} {f g h : ℕ → ℝ} (hb : ∀ e ∈ E, |f e - g e| ≤ h e) :
    |(E.map f).sum - (E.map g).sum| ≤ (E.map h).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hb e (List.mem_cons_self ..)
    have h2 := ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))
    calc |f e + (E.map f).sum - (g e + (E.map g).sum)| = |(f e - g e) + ((E.map f).sum - (E.map g).sum)| := by
          congr 1; ring
      _ ≤ |f e - g e| + |(E.map f).sum - (E.map g).sum| := abs_add_le _ _
      _ ≤ h e + (E.map h).sum := add_le_add h1 h2

theorem cast_sum_map (E : List ℕ) (f : ℕ → ℤ) : (((E.map f).sum : ℤ) : ℝ) = (E.map (fun e => (f e : ℝ))).sum := by
  induction E with
  | nil => simp
  | cons e E ih => simp [ih]

theorem two_pow_two_mul (p : ℕ) : (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ p := by rw [two_mul, pow_add]

/-- ★ the column sum of the products is within the radius sum of the center sum (scale 2^{2p}) -/
theorem colSum_near (p : ℕ) (F1 F2 : LFam) (ip1 ix1 ip2 ix2 : Array ℕ) (JK : Array (ℕ × ℕ)) (s r q : ℕ)
    (a1 a2 : ℕ → ℕ → ℝ)
    (hM : ∀ e1 ∈ ents ip1 s, F1.Mem p (JK[q]!).2 e1 (a1 (JK[q]!).2 e1) ∧
      ∀ e2 ∈ ents ip2 ix1[e1]!, F2.Mem p (JK[q]!).1 e2 (a2 (JK[q]!).1 e2)) :
    |colSum ip1 ix1 ip2 ix2 s r (fun e1 e2 => a2 (JK[q]!).1 e2 * a1 (JK[q]!).2 e1) * 2 ^ (2 * p) -
        (colSumZ ip1 ix1 ip2 ix2 s r (cenP F1 F2 JK q) : ℝ)| ≤ (colSumZ ip1 ix1 ip2 ix2 s r (radP F1 F2 JK q) : ℝ) := by
  unfold colSum colSumZ
  rw [cast_sum_map, cast_sum_map, ← List.sum_map_mul_right]
  apply list_sum_near
  intro e1 he1
  obtain ⟨hm1, hm2⟩ := hM e1 he1
  simp only [cast_sum_map, ← List.sum_map_mul_right]
  apply list_sum_near
  intro e2 he2
  have hm2' := hm2 e2 he2
  split_ifs with hr
  · have hX : |((F2.cen (JK[q]!).1 e2 : ℤ) : ℝ)| = ((F2.ca (JK[q]!).1 e2 : ℕ) : ℝ) := by
      unfold LFam.cen; split_ifs <;> simp
    have hY : |((F1.cen (JK[q]!).2 e1 : ℤ) : ℝ)| = ((F1.ca (JK[q]!).2 e1 : ℕ) : ℝ) := by
      unfold LFam.cen; split_ifs <;> simp
    have hb := pair_near hm2'.2 hm1.2 hX hY
    unfold cenP radP
    push_cast
    have e : a2 (JK[q]!).1 e2 * a1 (JK[q]!).2 e1 * 2 ^ (2 * p) =
        (a2 (JK[q]!).1 e2 * 2 ^ p) * (a1 (JK[q]!).2 e1 * 2 ^ p) := by rw [two_pow_two_mul]; ring
    rw [e]
    exact hb
  · simp

/-- outward rounding to scale 2^p -/
def fdivP (p : ℕ) (x : ℤ) : ℤ := x / ((2 ^ p : ℕ) : ℤ)
def cdivP (p : ℕ) (x : ℤ) : ℤ := -((-x) / ((2 ^ p : ℕ) : ℤ))

theorem fdivP_le (p : ℕ) (x : ℤ) : ((fdivP p x : ℤ) : ℝ) ≤ (x : ℝ) / 2 ^ p := by
  unfold fdivP
  have hd : (0 : ℤ) < ((2 ^ p : ℕ) : ℤ) := by positivity
  have h := Int.ediv_mul_le x (ne_of_gt hd)
  have hd' : (0 : ℝ) < 2 ^ p := by positivity
  rw [le_div_iff₀ hd']
  have h' : (((x / ((2 ^ p : ℕ) : ℤ)) * ((2 ^ p : ℕ) : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

theorem le_cdivP (p : ℕ) (x : ℤ) : (x : ℝ) / 2 ^ p ≤ ((cdivP p x : ℤ) : ℝ) := by
  have h := fdivP_le p (-x)
  unfold fdivP at h
  unfold cdivP
  push_cast at h ⊢
  have e : (-(x : ℝ)) / 2 ^ p = -((x : ℝ) / 2 ^ p) := by ring
  linarith

/-- ★ the column entry interval [fdiv(C - R), cdiv(C + R)] encloses S 2^p when |S 2^{2p} - C| ≤ R -/
theorem round_encl (p : ℕ) (S : ℝ) (C R : ℤ) (h : |S * 2 ^ (2 * p) - (C : ℝ)| ≤ (R : ℝ)) :
    ((fdivP p (C - R) : ℤ) : ℝ) ≤ S * 2 ^ p ∧ S * 2 ^ p ≤ ((cdivP p (C + R) : ℤ) : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have e : S * 2 ^ (2 * p) = (S * 2 ^ p) * 2 ^ p := by rw [two_pow_two_mul]; ring
  rw [e] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · refine le_trans (fdivP_le p (C - R)) ?_
    rw [div_le_iff₀ hp]
    push_cast
    linarith
  · refine le_trans ?_ (le_cdivP p (C + R))
    rw [le_div_iff₀ hp]
    push_cast
    linarith

/-- ★★ the column of order pair q: [fdiv(C - R), cdiv(C + R)] of the za block (q, i0) encloses the real column entry at row
s + i0 at scale 2^p -/
theorem zaCol_encl (p : ℕ) (F1 F2 : LFam) (ip1 ix1 ip2 ix2 : Array ℕ) (JK : Array (ℕ × ℕ)) (nq m s : ℕ)
    (a1 a2 : ℕ → ℕ → ℝ)
    (hM : ∀ q < nq, ∀ e1 ∈ ents ip1 s, F1.Mem p (JK[q]!).2 e1 (a1 (JK[q]!).2 e1) ∧
      ∀ e2 ∈ ents ip2 ix1[e1]!, F2.Mem p (JK[q]!).1 e2 (a2 (JK[q]!).1 e2) ∧ ix2[e2]! < m)
    (q : ℕ) (hq : q < nq) (i0 : ℕ) (hi0 : i0 < m - s) :
    ((fdivP p (Cv (zaCol F1 F2 ip1 ix1 ip2 ix2 JK nq m s) ((q * (m - s) + i0) * 7) -
        Rv (zaCol F1 F2 ip1 ix1 ip2 ix2 JK nq m s) ((q * (m - s) + i0) * 7)) : ℤ) : ℝ) ≤
        colSum ip1 ix1 ip2 ix2 s (s + i0) (fun e1 e2 => a2 (JK[q]!).1 e2 * a1 (JK[q]!).2 e1) * 2 ^ p ∧
      colSum ip1 ix1 ip2 ix2 s (s + i0) (fun e1 e2 => a2 (JK[q]!).1 e2 * a1 (JK[q]!).2 e1) * 2 ^ p ≤
        ((cdivP p (Cv (zaCol F1 F2 ip1 ix1 ip2 ix2 JK nq m s) ((q * (m - s) + i0) * 7) +
          Rv (zaCol F1 F2 ip1 ix1 ip2 ix2 JK nq m s) ((q * (m - s) + i0) * 7)) : ℤ) : ℝ) := by
  have hL : ∀ e1 ∈ ents ip1 s, (∀ q < nq, F1.ca (JK[q]!).2 e1 = F1.c1 (JK[q]!).2 e1 * 2 ^ 26 + F1.c0 (JK[q]!).2 e1) ∧
      ∀ e2 ∈ ents ip2 ix1[e1]!, ix2[e2]! < m ∧
        ∀ q < nq, F2.ca (JK[q]!).1 e2 = F2.c1 (JK[q]!).1 e2 * 2 ^ 26 + F2.c0 (JK[q]!).1 e2 :=
    fun e1 he1 => ⟨fun q' hq' => (hM q' hq' e1 he1).1.1, fun e2 he2 =>
      ⟨((hM q hq e1 he1).2 e2 he2).2, fun q' hq' => ((hM q' hq' e1 he1).2 e2 he2).1.1⟩⟩
  obtain ⟨hC, hR⟩ := zaCol_sums F1 F2 ip1 ix1 ip2 ix2 JK nq m s hL q hq i0 hi0
  rw [hC, hR]
  exact round_encl p _ _ _ (colSum_near p F1 F2 ip1 ix1 ip2 ix2 JK s (s + i0) q a1 a2
    (fun e1 he1 => ⟨(hM q hq e1 he1).1, fun e2 he2 => ((hM q hq e1 he1).2 e2 he2).1⟩))

end G2S4a.LimbCol
