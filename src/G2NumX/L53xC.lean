/-
G2NumX.L53xC (kernel-only; L5.3 at N = 3, part C): array prefixes, the enclosure predicates (EnZ: an integer
interval at scale 2^n; EnL: the mid-radius limbs at a position), the cache invariant CI (every cached 6j enclosure encloses the
signed 6j of its key), the enclosure of coef3 (outward interval product, sign, outward rounding to scale 2^P), the limb form
of a pushed coefficient, the g table entries, g3R = gFac, and the exact zeros of the coefficients (parity and triangle).
-/
import G2NumX.L53xB

set_option autoImplicit false

namespace G2Num.L53x

open G2Num.StripS (TupS admB)
open G2Num.StripS3 (StructL3 imul coef3)

/-! ### Array prefixes -/

def PrefA {α : Type} [Inhabited α] (A B : Array α) : Prop := A.size ≤ B.size ∧ ∀ i < A.size, B[i]! = A[i]!

theorem prefA_refl {α : Type} [Inhabited α] (A : Array α) : PrefA A A := ⟨le_refl _, fun _ _ => rfl⟩

theorem prefA_trans {α : Type} [Inhabited α] {A B C : Array α} (h1 : PrefA A B) (h2 : PrefA B C) : PrefA A C :=
  ⟨h1.1.trans h2.1, fun i hi => by rw [h2.2 i (lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem pushA_lt {α : Type} [Inhabited α] (A : Array α) (x : α) (i : ℕ) (hi : i < A.size) : (A.push x)[i]! = A[i]! := by
  rw [getElem!_pos (A.push x) i (by simp only [Array.size_push]; omega), getElem!_pos A i hi, Array.getElem_push_lt hi]

theorem pushA_eq {α : Type} [Inhabited α] (A : Array α) (x : α) : (A.push x)[A.size]! = x := by
  rw [getElem!_pos (A.push x) A.size (by simp only [Array.size_push]; omega), Array.getElem_push_eq]

theorem prefA_push {α : Type} [Inhabited α] (A : Array α) (x : α) : PrefA A (A.push x) :=
  ⟨by simp only [Array.size_push]; omega, fun i hi => pushA_lt A x i hi⟩

theorem prefA_push_at {α : Type} [Inhabited α] {A B : Array α} {x : α} (h : PrefA (A.push x) B) : B[A.size]! = x := by
  rw [h.2 A.size (by simp only [Array.size_push]; omega), pushA_eq]

/-! ### Enclosures -/

/-- the integer interval v encloses x at scale 2^n -/
def EnZ (v : ℤ × ℤ) (x : ℝ) (n : ℕ) : Prop := (v.1 : ℝ) ≤ x * 2 ^ n ∧ x * 2 ^ n ≤ (v.2 : ℝ)

/-- the signed 6j of a canonical key -/
noncomputable def Vk3 (k : ℕ) : ℝ :=
  G2Num.SixJ.sixjInt (G2Num.SixJ.decodeKey k).1 (G2Num.SixJ.decodeKey k).2.1 (G2Num.SixJ.decodeKey k).2.2.1
    (G2Num.SixJ.decodeKey k).2.2.2.1 (G2Num.SixJ.decodeKey k).2.2.2.2.1 (G2Num.SixJ.decodeKey k).2.2.2.2.2

theorem Vk3_canonKey (a b c d e f : ℕ) (h : a < 128 ∧ b < 128 ∧ c < 128 ∧ d < 128 ∧ e < 128 ∧ f < 128) :
    Vk3 (G2Num.SixJ.canonKey a b c d e f) = G2Num.SixJ.sixjInt a b c d e f :=
  G2Num.SixJ.sixjInt_decodeKey a b c d e f h

/-- the cache invariant -/
def CI (cm : CM) : Prop := ∀ k v, cm.get? k = some v → EnZ v (Vk3 k) 52

theorem ci_empty : CI (∅ : CM) := by
  intro k v h
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty] at h
  exact absurd h (by simp)

theorem ci_insert {cm : CM} (h : CI cm) (k : ℕ) (v : ℤ × ℤ) (hv : EnZ v (Vk3 k) 52) : CI (cm.insert k v) := by
  intro k' v' h'
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h'
  simp only [beq_iff_eq] at h'
  split_ifs at h' with hk
  · subst hk
    rw [← Option.some.inj h']
    exact hv
  · exact h k' v' (by rw [Std.HashMap.get?_eq_getElem?]; exact h')

/-- the limb center at position j -/
def cenL (k1 k0 : Array ℕ) (kn : Array Bool) (j : ℕ) : ℤ :=
  if kn[j]! then -((k1[j]! * 2 ^ 26 + k0[j]! : ℕ) : ℤ) else ((k1[j]! * 2 ^ 26 + k0[j]! : ℕ) : ℤ)

/-- the limbs at position j enclose x at scale 2^P -/
def EnL (P : ℕ) (k1 k0 kr : Array ℕ) (kn : Array Bool) (j : ℕ) (x : ℝ) : Prop :=
  |x * 2 ^ P - (cenL k1 k0 kn j : ℝ)| ≤ (kr[j]! : ℝ)

/-- the four limb arrays extend -/
def PrefK (k1 k0 kr : Array ℕ) (kn : Array Bool) (k1' k0' kr' : Array ℕ) (kn' : Array Bool) : Prop :=
  PrefA k1 k1' ∧ PrefA k0 k0' ∧ PrefA kr kr' ∧ PrefA kn kn'

theorem prefK_refl (k1 k0 kr : Array ℕ) (kn : Array Bool) : PrefK k1 k0 kr kn k1 k0 kr kn :=
  ⟨prefA_refl _, prefA_refl _, prefA_refl _, prefA_refl _⟩

theorem prefK_trans {k1 k0 kr : Array ℕ} {kn : Array Bool} {k1' k0' kr' : Array ℕ} {kn' : Array Bool}
    {k1'' k0'' kr'' : Array ℕ} {kn'' : Array Bool} (h1 : PrefK k1 k0 kr kn k1' k0' kr' kn')
    (h2 : PrefK k1' k0' kr' kn' k1'' k0'' kr'' kn'') : PrefK k1 k0 kr kn k1'' k0'' kr'' kn'' :=
  ⟨prefA_trans h1.1 h2.1, prefA_trans h1.2.1 h2.2.1, prefA_trans h1.2.2.1 h2.2.2.1, prefA_trans h1.2.2.2 h2.2.2.2⟩

theorem enL_pref {P : ℕ} {k1 k0 kr : Array ℕ} {kn : Array Bool} {k1' k0' kr' : Array ℕ} {kn' : Array Bool}
    (h : PrefK k1 k0 kr kn k1' k0' kr' kn') {j : ℕ} (h1 : j < k1.size) (h0 : j < k0.size) (hr : j < kr.size)
    (hn : j < kn.size) {x : ℝ} (hx : EnL P k1 k0 kr kn j x) : EnL P k1' k0' kr' kn' j x := by
  unfold EnL cenL at hx ⊢
  rw [h.1.2 j h1, h.2.1.2 j h0, h.2.2.1.2 j hr, h.2.2.2.2 j hn]
  exact hx

/-! ### The coefficient enclosure -/

theorem mul_between (A1 A2 X Y : ℝ) (h1 : A1 ≤ X) (h2 : X ≤ A2) :
    min (A1 * Y) (A2 * Y) ≤ X * Y ∧ X * Y ≤ max (A1 * Y) (A2 * Y) := by
  rcases le_total 0 Y with hY | hY
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 hY), le_max_of_le_right (mul_le_mul_of_nonneg_right h2 hY)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 hY), le_max_of_le_left (mul_le_mul_of_nonpos_right h1 hY)⟩

theorem imul_encl (a b : ℤ × ℤ) (X Y : ℝ) (ha1 : (a.1 : ℝ) ≤ X) (ha2 : X ≤ a.2) (hb1 : (b.1 : ℝ) ≤ Y)
    (hb2 : Y ≤ b.2) : ((imul a b).1 : ℝ) ≤ X * Y ∧ X * Y ≤ ((imul a b).2 : ℝ) := by
  unfold imul
  simp only [Int.cast_min, Int.cast_max, Int.cast_mul]
  obtain ⟨h1, h2⟩ := mul_between _ _ X Y ha1 ha2
  obtain ⟨h3, h4⟩ := mul_between _ _ Y (a.1 : ℝ) hb1 hb2
  obtain ⟨h5, h6⟩ := mul_between _ _ Y (a.2 : ℝ) hb1 hb2
  rw [mul_comm (b.1 : ℝ), mul_comm (b.2 : ℝ), mul_comm Y] at h3 h4 h5 h6
  exact ⟨(min_le_min h3 h5).trans h1, h2.trans (max_le_max h4 h6)⟩

/-- outward rounding to scale 2^P of an enclosure at scale 2^156 -/
theorem div_encl (A B : ℤ) (V : ℝ) (P : ℕ) (hP : P ≤ 156) (hA : (A : ℝ) ≤ V * 2 ^ 156) (hB : V * 2 ^ 156 ≤ (B : ℝ)) :
    ((A / ((2 ^ (156 - P) : ℕ) : ℤ) : ℤ) : ℝ) ≤ V * 2 ^ P ∧
      V * 2 ^ P ≤ ((-((-B) / ((2 ^ (156 - P) : ℕ) : ℤ)) : ℤ) : ℝ) := by
  have hd0 : ((2 ^ (156 - P) : ℕ) : ℤ) ≠ 0 := by positivity
  have hdR : ((((2 ^ (156 - P) : ℕ) : ℤ)) : ℝ) = 2 ^ (156 - P) := by push_cast; ring
  have hdpos : (0 : ℝ) < 2 ^ (156 - P) := by positivity
  have h156 : (2 : ℝ) ^ 156 = 2 ^ P * 2 ^ (156 - P) := by rw [← pow_add]; congr 1; omega
  rw [h156, ← mul_assoc] at hA hB
  constructor
  · have e : ((A / ((2 ^ (156 - P) : ℕ) : ℤ) : ℤ) : ℝ) * ((((2 ^ (156 - P) : ℕ) : ℤ)) : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast Int.ediv_mul_le A hd0
    rw [hdR] at e
    have : ((A / ((2 ^ (156 - P) : ℕ) : ℤ) : ℤ) : ℝ) * 2 ^ (156 - P) ≤ V * 2 ^ P * 2 ^ (156 - P) := e.trans hA
    exact le_of_mul_le_mul_right this hdpos
  · have e : (((-B) / ((2 ^ (156 - P) : ℕ) : ℤ) : ℤ) : ℝ) * ((((2 ^ (156 - P) : ℕ) : ℤ)) : ℝ) ≤ ((-B : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (-B) hd0
    rw [hdR, Int.cast_neg] at e
    rw [Int.cast_neg]
    have : V * 2 ^ P * 2 ^ (156 - P) ≤ (-(((-B) / ((2 ^ (156 - P) : ℕ) : ℤ) : ℤ) : ℝ)) * 2 ^ (156 - P) := by
      rw [neg_mul]; linarith
    exact le_of_mul_le_mul_right this hdpos

/-- ★ coef3 encloses sign * x1 * x2 * x3 at scale 2^P when its inputs enclose x1, x2, x3 at scale 2^52 -/
theorem coef3_encl (neg : Bool) (g1 g2 s : ℤ × ℤ) (x1 x2 x3 : ℝ) (P : ℕ) (hP : P ≤ 156)
    (h1 : EnZ g1 x1 52) (h2 : EnZ g2 x2 52) (h3 : EnZ s x3 52) :
    EnZ (coef3 neg g1 g2 s P 52) ((if neg = true then -1 else 1) * x1 * x2 * x3) P := by
  have hA := imul_encl g1 g2 (x1 * 2 ^ 52) (x2 * 2 ^ 52) h1.1 h1.2 h2.1 h2.2
  have hB := imul_encl (imul g1 g2) s (x1 * 2 ^ 52 * (x2 * 2 ^ 52)) (x3 * 2 ^ 52) hA.1 hA.2 h3.1 h3.2
  have e156 : x1 * 2 ^ 52 * (x2 * 2 ^ 52) * (x3 * 2 ^ 52) = x1 * x2 * x3 * 2 ^ 156 := by ring
  rw [e156] at hB
  have e3 : 3 * 52 - P = 156 - P := by norm_num
  unfold coef3 EnZ
  dsimp only
  rw [e3]
  cases neg
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, one_mul]
    exact div_encl _ _ _ P hP hB.1 hB.2
  · rw [if_pos rfl, if_pos rfl]
    dsimp only
    have k1 : (((-(imul (imul g1 g2) s).2 : ℤ)) : ℝ) ≤ (-1 * x1 * x2 * x3) * 2 ^ 156 := by
      rw [Int.cast_neg]; linarith [hB.2]
    have k2 : (-1 * x1 * x2 * x3) * 2 ^ 156 ≤ (((-(imul (imul g1 g2) s).1 : ℤ)) : ℝ) := by
      rw [Int.cast_neg]; linarith [hB.1]
    exact div_encl _ _ _ P hP k1 k2

/-- the mid-radius limb form of a pushed enclosure -/
theorem enL_push (P : ℕ) (k1 k0 kr : Array ℕ) (kn : Array Bool) (cf : ℤ × ℤ) (x : ℝ) (h : EnZ cf x P)
    (h0 : k0.size = k1.size) (hr : kr.size = k1.size) (hn : kn.size = k1.size) :
    EnL P (k1.push (((cf.1 + cf.2) / 2).natAbs / 67108864)) (k0.push (((cf.1 + cf.2) / 2).natAbs % 67108864))
      (kr.push (cf.2 - (cf.1 + cf.2) / 2).toNat) (kn.push (decide ((cf.1 + cf.2) / 2 < 0))) k1.size x := by
  obtain ⟨lo, hi⟩ := cf
  unfold EnZ at h
  dsimp only at h ⊢
  unfold EnL cenL
  have e0 : (k0.push (((lo + hi) / 2).natAbs % 67108864))[k1.size]! = ((lo + hi) / 2).natAbs % 67108864 := by
    rw [← h0]; exact pushA_eq _ _
  have er : (kr.push (hi - (lo + hi) / 2).toNat)[k1.size]! = (hi - (lo + hi) / 2).toNat := by
    rw [← hr]; exact pushA_eq _ _
  have en : (kn.push (decide ((lo + hi) / 2 < 0)))[k1.size]! = decide ((lo + hi) / 2 < 0) := by
    rw [← hn]; exact pushA_eq _ _
  rw [pushA_eq, e0, er, en]
  have hab : ((lo + hi) / 2).natAbs / 67108864 * 2 ^ 26 + ((lo + hi) / 2).natAbs % 67108864 = ((lo + hi) / 2).natAbs := by
    have e : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    rw [e]
    exact Nat.div_add_mod' _ _
  rw [hab]
  have hcen : ((if decide ((lo + hi) / 2 < 0) = true then -(((lo + hi) / 2).natAbs : ℤ) else (((lo + hi) / 2).natAbs : ℤ)) :
      ℤ) = (lo + hi) / 2 := by
    by_cases hneg : (lo + hi) / 2 < 0
    · rw [if_pos (decide_eq_true hneg), Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]
    · rw [if_neg (by simpa using hneg), Int.natAbs_of_nonneg (by omega)]
  rw [hcen]
  have hle : lo ≤ hi := by exact_mod_cast h.1.trans h.2
  have e1 := Int.ediv_mul_le (lo + hi) (two_ne_zero)
  have e2 := Int.lt_ediv_add_one_mul_self (lo + hi) (two_pos)
  have hc1 : lo ≤ (lo + hi) / 2 := by omega
  have hc2 : (lo + hi) / 2 ≤ hi := by omega
  have hc3 : (lo + hi) / 2 - lo ≤ hi - (lo + hi) / 2 := by omega
  have hnn : 0 ≤ hi - (lo + hi) / 2 := by omega
  have hkr : ((hi - (lo + hi) / 2).toNat : ℝ) = ((hi - (lo + hi) / 2 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hkr, abs_le]
  have r1 : ((lo : ℤ) : ℝ) ≤ (((lo + hi) / 2 : ℤ) : ℝ) := by exact_mod_cast hc1
  have r3 : ((((lo + hi) / 2 - lo : ℤ)) : ℝ) ≤ ((hi - (lo + hi) / 2 : ℤ) : ℝ) := by exact_mod_cast hc3
  push_cast at r3 ⊢
  constructor <;> linarith [h.1, h.2]

/-- a dropped coefficient (enclosure [0, 0]) is an exact zero -/
theorem eq_zero_of_encl00 (cf : ℤ × ℤ) (x : ℝ) (P : ℕ) (h : EnZ cf x P) (hk : ¬((cf.1 != 0 || cf.2 != 0) = true)) :
    x = 0 := by
  have h1 : cf.1 = 0 := by
    by_contra hc
    exact hk (by simp [hc])
  have h2 : cf.2 = 0 := by
    by_contra hc
    exact hk (by simp [hc])
  unfold EnZ at h
  rw [h1, h2, Int.cast_zero] at h
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have : x * 2 ^ P = 0 := le_antisymm h.2 h.1
  rcases mul_eq_zero.mp this with hx | hx
  · exact hx
  · exact absurd hx hp.ne'

/-! ### The g table -/

theorem lget_app_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : ℕ) (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  rw [getElem!_pos (l1 ++ l2) i (by rw [List.length_append]; omega), getElem!_pos l1 i h, List.getElem_append_left h]

theorem lget_app_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : ℕ) (h1 : l1.length ≤ i)
    (h2 : i < l1.length + l2.length) : (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  rw [getElem!_pos (l1 ++ l2) i (by rw [List.length_append]; omega), getElem!_pos l2 (i - l1.length) (by omega),
    List.getElem_append_right h1]

theorem length_flatMap_unif {α : Type} (g : ℕ → List α) (m : ℕ) (hg : ∀ x, (g x).length = m) (n : ℕ) :
    ((List.range' 0 n).flatMap g).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hg]
    ring

theorem get_flatMap_unif {α : Type} [Inhabited α] (g : ℕ → List α) (m : ℕ) (hg : ∀ x, (g x).length = m) (n : ℕ)
    (x j : ℕ) (hx : x < n) (hj : j < m) : ((List.range' 0 n).flatMap g)[x * m + j]! = (g x)[j]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range'_1_concat, List.flatMap_append]
    have hlen := length_flatMap_unif g m hg n
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx' | hx'
    · have hlt : x * m + j < ((List.range' 0 n).flatMap g).length := by
        rw [hlen]
        calc x * m + j < x * m + m := by omega
          _ = (x + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hx'
      rw [lget_app_left _ _ _ hlt, ih hx']
    · subst hx'
      rw [lget_app_right ((List.range' 0 x).flatMap g) (g x) (x * m + j) (by rw [hlen]; omega)
        (by rw [hlen, hg]; omega), hlen, Nat.add_sub_cancel_left]

theorem foldl_append_toArray {α : Type} (f : ℕ → List α) (l : List ℕ) (acc : Array α) :
    l.foldl (fun acc y => acc ++ (f y).toArray) acc = acc ++ (l.flatMap f).toArray := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons]
    apply Array.ext'
    simp

theorem gtFold_list (L : ℕ) : gtFold L =
    ((List.range' 0 (2 * L + 1)).flatMap fun x => (List.range' 0 (2 * L + 1)).flatMap fun y =>
      (List.range' 0 (2 * L + 1)).map fun z => G2Num.SixJ.gFacP (G2Num.SixJ.factTable (16 * L + 2)) 52 x y z).toArray := by
  unfold gtFold
  simp only [List.foldl_push_eq_append, foldl_append_toArray]
  simp

theorem arr_get_toArray {α : Type} [Inhabited α] (l : List α) (i : ℕ) : l.toArray[i]! = l[i]! := by
  by_cases h : i < l.length
  · rw [getElem!_pos l.toArray i (by simpa using h), getElem!_pos l i h, List.getElem_toArray]
  · rw [getElem!_neg l.toArray i (by simpa using h), getElem!_neg l i h]

/-- the entry (x, y, z) of a cube of side n pushed in lexicographic order -/
theorem cube_get {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → ℕ → ℕ → α) (x y z : ℕ) (hx : x < n) (hy : y < n)
    (hz : z < n) : (((List.range' 0 n).flatMap fun x => (List.range' 0 n).flatMap fun y =>
      (List.range' 0 n).map fun z => f x y z).toArray)[(x * n + y) * n + z]! = f x y z := by
  rw [arr_get_toArray]
  have hlen1 : ∀ x' y', ((List.range' 0 n).map fun z => f x' y' z).length = n := by intro x' y'; simp
  have hlen2 : ∀ x', ((List.range' 0 n).flatMap fun y => (List.range' 0 n).map fun z => f x' y z).length = n * n :=
    fun x' => length_flatMap_unif _ n (hlen1 x') n
  have hidx : (x * n + y) * n + z = x * (n * n) + (y * n + z) := by ring
  have hlt : y * n + z < n * n := by
    calc y * n + z < y * n + n := by omega
      _ = (y + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hy
  rw [hidx, get_flatMap_unif _ (n * n) hlen2 n x _ hx hlt, get_flatMap_unif _ n (hlen1 x) n y z hy hz]
  rw [getElem!_pos ((List.range' 0 n).map fun z => f x y z) z (by simp; omega), List.getElem_map, List.getElem_range']
  simp

/-- ★ the g table entry at (x, y, z), all ≤ 2L -/
theorem gtFold_get (L x y z : ℕ) (hx : x ≤ 2 * L) (hy : y ≤ 2 * L) (hz : z ≤ 2 * L) :
    (gtFold L)[(x * (2 * L + 1) + y) * (2 * L + 1) + z]! = G2Num.SixJ.gFacP (G2Num.SixJ.factTable (16 * L + 2)) 52 x y z := by
  rw [gtFold_list]
  exact cube_get (2 * L + 1) (fun x y z => G2Num.SixJ.gFacP (G2Num.SixJ.factTable (16 * L + 2)) 52 x y z) x y z
    (by omega) (by omega) (by omega)

/-! ### g3R = gFac and the exact zeros -/

theorem g3R_eq (x y z : ℕ) : G2Num.L5.g3R x y z = G2Num.SixJ.gFac x y z := by
  unfold G2Num.L5.g3R G2Num.Link.three0R G2Num.SixJ.gFac
  have hc : (((2 * x + 1) * (2 * y + 1) * (2 * z + 1) : ℚ) : ℝ) = (2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1) := by
    push_cast; ring
  have hA : (0 : ℝ) ≤ (2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1) := by positivity
  rw [hc, Real.sqrt_mul hA ((G2Num.SixJ.three0Sq x y z : ℚ) : ℝ)]
  ring

theorem g3R_zero (x y z : ℕ) (h : ¬((x + y + z) % 2 = 0 ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y)) :
    G2Num.L5.g3R x y z = 0 := by
  unfold G2Num.L5.g3R G2Num.Link.three0R G2Num.SixJ.three0Sq
  rw [if_neg h]
  simp

theorem g3R_zero_xzy (x y z : ℕ) (h : ¬admB x z y = true) : G2Num.L5.g3R x y z = 0 := by
  apply g3R_zero
  rw [G2S4a.L53.admB_iff_triad] at h
  unfold G2Num.SixJ.triad at h
  omega

theorem g3R_zero_zxy (x y z : ℕ) (h : ¬admB z x y = true) : G2Num.L5.g3R x y z = 0 := by
  apply g3R_zero
  rw [G2S4a.L53.admB_iff_triad] at h
  unfold G2Num.SixJ.triad at h
  omega

theorem sixjInt_zero4 (j1 j2 j3 j4 j5 j6 : ℕ) (h : ¬(j4 ≤ j5 + j3 ∧ j5 ≤ j4 + j3 ∧ j3 ≤ j4 + j5)) :
    G2Num.SixJ.sixjInt j1 j2 j3 j4 j5 j6 = 0 := by
  unfold G2Num.SixJ.sixjInt
  rw [if_neg]
  rintro ⟨_, _, _, h4⟩
  unfold G2Num.SixJ.triad at h4
  omega

/-- the A2 coefficient vanishes at a hub (a, b2, c2) that is not admissible, for an admissible state (a1, b1, c2) -/
theorem coefA2_zero (a1 b1 c2 a b2 p : ℕ) (hs : admB a1 b1 c2 = true) (hh : ¬admB a b2 c2 = true) :
    G2Num.L5.g3R a1 p a * G2Num.L5.g3R b1 p b2 * G2Num.Link.sixjR a1 b1 c2 b2 a p = 0 := by
  rw [G2S4a.L53.admB_iff_triad] at hs hh
  unfold G2Num.SixJ.triad at hs hh
  by_cases ht : b2 ≤ a + c2 ∧ a ≤ b2 + c2 ∧ c2 ≤ b2 + a
  · by_cases h1 : (a1 + p + a) % 2 = 0
    · rw [g3R_zero b1 p b2 (by omega)]
      ring
    · rw [g3R_zero a1 p a (by omega)]
      ring
  · unfold G2Num.Link.sixjR
    rw [sixjInt_zero4 _ _ _ _ _ _ (by omega)]
    ring

theorem sgn_eq (n : ℕ) : (if (n % 2 == 1) = true then (-1 : ℝ) else 1) = (-1) ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, if_neg]
    rw [Nat.even_iff] at he
    simp [he]
  · rw [ho.neg_one_pow, if_pos]
    rw [Nat.odd_iff] at ho
    simp [ho]

end G2Num.L53x
