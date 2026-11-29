/- generated from G2Num.IVecSoundS4c (8ee16e5c..., unchanged up to the renames S4c -> S3c of the core module, the
namespace and the module names; 6 renames). Its own header follows. -/
/- generated from G2Num.IVecSoundS4 (e64fe524..., unchanged up to the namespace and, in TMExtra, the margin steps) -/
/- generated from G2Num.IVecSound5b (de8d90db..., unchanged): namespace G2Num.PilotS3c, import chain S4 -/
/-
G2Num.IVecSoundS3c (kernel-only; L4.3 for the small-J core, G2Num.PilotSmallJ3c unchanged): interval vectors at scale 2^P.
IVec.Mem v n x: v has n entries and encloses x : ℕ → ℝ on the indices < n. Soundness of zipI, IVec.add / sub / smulN / divN /
perm / absMax / zero / ofPoint, dmul, svP, tballP, bscale, mdot (exact inner product, at scale 2^Q), normUpQ (upper bound of
the Euclidean norm, at scale 2^Q), toPlo / toPhi / ivecOfSI. The loops are unfolded to List.foldl / List.map over List.range'
(simp lemma lists from simp?, probes G2Num.ProbeLoop3 / ProbeLoop4).
-/
import G2Num.TMExtraS3c

namespace G2Num.PilotS3c

open Finset

/-- v has n entries and encloses x on the indices < n, at scale 2^P -/
def IVec.Mem (v : IVec) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  v.lo.size = n ∧ v.hi.size = n ∧ ∀ i < n, (v.lo[i]! : ℝ) ≤ x i * 2 ^ P ∧ x i * 2 ^ P ≤ (v.hi[i]! : ℝ)

theorem P_le_Q : P ≤ Q := by norm_num [P, Q]
theorem twoP_le_Q : 2 * P ≤ Q := by norm_num [P, Q]

theorem SP_pos : (0 : ℤ) < SP := by unfold SP; positivity

theorem SP_cast : ((SP : ℤ) : ℝ) = (2 : ℝ) ^ P := by
  unfold SP
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem SQP_pos : (0 : ℤ) < SQP := by unfold SQP; positivity

theorem SQP_cast : ((SQP : ℤ) : ℝ) = (2 : ℝ) ^ (Q - P) := by
  unfold SQP
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem SQP_toNat_cast : ((SQP.toNat : ℕ) : ℝ) = 2 ^ (Q - P) := by
  have h0 : (0 : ℤ) ≤ SQP := le_of_lt SQP_pos
  have : ((SQP.toNat : ℕ) : ℤ) = SQP := Int.toNat_of_nonneg h0
  have e : ((SQP.toNat : ℕ) : ℝ) = ((SQP : ℤ) : ℝ) := by exact_mod_cast this
  rw [e, SQP_cast]

theorem SQ2P_cast : ((SQ2P : ℤ) : ℝ) = (2 : ℝ) ^ (Q - 2 * P) := by
  unfold SQ2P
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem pow_QP : (2 : ℝ) ^ (Q - P) * 2 ^ P = 2 ^ Q := by
  first
  | (rw [← pow_add]; done)
  | (rw [← pow_add]; congr 1; done)
  | (rw [← pow_add]; congr 1; have := P_le_Q; omega)

theorem pow_Q2P : (2 : ℝ) ^ (Q - 2 * P) * (2 ^ P * 2 ^ P) = 2 ^ Q := by
  first
  | (rw [← pow_add, ← pow_add]; done)
  | (rw [← pow_add, ← pow_add]; congr 1; done)
  | (rw [← pow_add, ← pow_add]; congr 1; have := twoP_le_Q; omega)

theorem fdP_le (p : ℤ) : ((fdP p : ℤ) : ℝ) ≤ (p : ℝ) / 2 ^ P := by
  have h := fdiv_le p SP SP_pos
  rw [SP_cast] at h
  exact h

theorem le_cdP (p : ℤ) : (p : ℝ) / 2 ^ P ≤ ((cdP p : ℤ) : ℝ) := by
  have h := le_cdiv p SP SP_pos
  rw [SP_cast] at h
  exact h

/-! ### arrays built by the loops -/

theorem getElem!_map_range' {α : Type} [Inhabited α] (F : ℕ → α) {n i : ℕ} (hi : i < n) :
    (List.map F (List.range' 0 n)).toArray[i]! = F i := by
  simp [hi]

theorem size_map_range' {α : Type} (F : ℕ → α) (n : ℕ) : (List.map F (List.range' 0 n)).toArray.size = n := by
  simp

theorem getElem!_amap {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) {i : ℕ} (hi : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  simp [hi]

theorem foldl_pair {α β : Type} (F : ℕ → α) (G : ℕ → β) (l : List ℕ) (A : Array α) (B : Array β) :
    List.foldl (fun b a => (b.1.push (F a), b.2.push (G a))) (A, B) l =
      (List.foldl (fun b a => b.push (F a)) A l, List.foldl (fun b a => b.push (G a)) B l) := by
  induction l generalizing A B with
  | nil => rfl
  | cons x xs ih => exact ih (A.push (F x)) (B.push (G x))

theorem list_sum_range' (g : ℕ → ℝ) (n : ℕ) : ((List.range' 0 n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    first
    | (rw [List.range'_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp)
    | (rw [← List.range_eq_range', List.range_succ, List.map_append, List.sum_append, List.range_eq_range', ih,
        Finset.sum_range_succ]; simp)

theorem zipI_spec (f : ℤ → ℤ → ℤ) (a b : Array ℤ) :
    zipI f a b = (List.map (fun i => f a[i]! b[i]!) (List.range' 0 a.size)).toArray := by
  simp only [zipI, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    tsub_zero, add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, List.foldl_push_eq_append,
    List.append_toArray, List.nil_append, bind_pure] <;> rfl

theorem zipI_size (f : ℤ → ℤ → ℤ) (a b : Array ℤ) : (zipI f a b).size = a.size := by
  rw [zipI_spec]; exact size_map_range' _ _

theorem zipI_get (f : ℤ → ℤ → ℤ) (a b : Array ℤ) {i : ℕ} (hi : i < a.size) : (zipI f a b)[i]! = f a[i]! b[i]! := by
  rw [zipI_spec]; exact getElem!_map_range' (fun i => f a[i]! b[i]!) hi

/-! ### corner products -/

theorem corners_P {a1 a2 b1 b2 : ℤ} {u v : ℝ} (hu1 : (a1 : ℝ) ≤ u * 2 ^ P) (hu2 : u * 2 ^ P ≤ a2)
    (hv1 : (b1 : ℝ) ≤ v * 2 ^ P) (hv2 : v * 2 ^ P ≤ b2) :
    ((fdP (min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2))) : ℤ) : ℝ) ≤ u * v * 2 ^ P ∧
    u * v * 2 ^ P ≤ ((cdP (max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2))) : ℤ) : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have key : u * v * 2 ^ P = (u * 2 ^ P) * (v * 2 ^ P) / 2 ^ P := by field_simp
  obtain ⟨c1, c2⟩ := mul_mem_corners hu1 hu2 hv1 hv2
  refine ⟨?_, ?_⟩
  · calc ((fdP (min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2))) : ℤ) : ℝ)
        ≤ ((min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) : ℤ) : ℝ) / 2 ^ P := fdP_le _
      _ = min (min ((a1 : ℝ) * b1) ((a1 : ℝ) * b2)) (min ((a2 : ℝ) * b1) ((a2 : ℝ) * b2)) / 2 ^ P := by
        simp only [Int.cast_min, Int.cast_mul]
      _ ≤ (u * 2 ^ P) * (v * 2 ^ P) / 2 ^ P := by gcongr
      _ = u * v * 2 ^ P := key.symm
  · calc u * v * 2 ^ P = (u * 2 ^ P) * (v * 2 ^ P) / 2 ^ P := key
      _ ≤ max (max ((a1 : ℝ) * b1) ((a1 : ℝ) * b2)) (max ((a2 : ℝ) * b1) ((a2 : ℝ) * b2)) / 2 ^ P := by gcongr
      _ = ((max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) : ℤ) : ℝ) / 2 ^ P := by
        simp only [Int.cast_max, Int.cast_mul]
      _ ≤ _ := le_cdP _

theorem corners_QP {a1 a2 b1 b2 : ℤ} {u v : ℝ} (hu1 : (a1 : ℝ) ≤ u * 2 ^ Q) (hu2 : u * 2 ^ Q ≤ a2)
    (hv1 : (b1 : ℝ) ≤ v * 2 ^ P) (hv2 : v * 2 ^ P ≤ b2) :
    ((fdQ (min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2))) : ℤ) : ℝ) ≤ u * v * 2 ^ P ∧
    u * v * 2 ^ P ≤ ((cdQ (max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2))) : ℤ) : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have key : u * v * 2 ^ P = (u * 2 ^ Q) * (v * 2 ^ P) / 2 ^ Q := by field_simp
  obtain ⟨c1, c2⟩ := mul_mem_corners hu1 hu2 hv1 hv2
  refine ⟨?_, ?_⟩
  · calc ((fdQ (min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2))) : ℤ) : ℝ)
        ≤ ((min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) : ℤ) : ℝ) / 2 ^ Q := fdQ_le _
      _ = min (min ((a1 : ℝ) * b1) ((a1 : ℝ) * b2)) (min ((a2 : ℝ) * b1) ((a2 : ℝ) * b2)) / 2 ^ Q := by
        simp only [Int.cast_min, Int.cast_mul]
      _ ≤ (u * 2 ^ Q) * (v * 2 ^ P) / 2 ^ Q := by gcongr
      _ = u * v * 2 ^ P := key.symm
  · calc u * v * 2 ^ P = (u * 2 ^ Q) * (v * 2 ^ P) / 2 ^ Q := key
      _ ≤ max (max ((a1 : ℝ) * b1) ((a1 : ℝ) * b2)) (max ((a2 : ℝ) * b1) ((a2 : ℝ) * b2)) / 2 ^ Q := by gcongr
      _ = ((max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) : ℤ) : ℝ) / 2 ^ Q := by
        simp only [Int.cast_max, Int.cast_mul]
      _ ≤ _ := le_cdQ _

theorem point_QP {a b1 b2 : ℤ} {u v : ℝ} (hu : u * 2 ^ Q = a) (hv1 : (b1 : ℝ) ≤ v * 2 ^ P) (hv2 : v * 2 ^ P ≤ b2) :
    ((fdQ (min (a * b1) (a * b2)) : ℤ) : ℝ) ≤ u * v * 2 ^ P ∧ u * v * 2 ^ P ≤ ((cdQ (max (a * b1) (a * b2)) : ℤ) : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have key : u * v * 2 ^ P = (a : ℝ) * (v * 2 ^ P) / 2 ^ Q := by rw [← hu]; field_simp
  obtain ⟨c1, c2⟩ := between_mul (a : ℝ) hv1 hv2
  refine ⟨?_, ?_⟩
  · calc ((fdQ (min (a * b1) (a * b2)) : ℤ) : ℝ) ≤ ((min (a * b1) (a * b2) : ℤ) : ℝ) / 2 ^ Q := fdQ_le _
      _ = min ((a : ℝ) * b1) ((a : ℝ) * b2) / 2 ^ Q := by simp only [Int.cast_min, Int.cast_mul]
      _ ≤ (a : ℝ) * (v * 2 ^ P) / 2 ^ Q := by gcongr
      _ = u * v * 2 ^ P := key.symm
  · calc u * v * 2 ^ P = (a : ℝ) * (v * 2 ^ P) / 2 ^ Q := key
      _ ≤ max ((a : ℝ) * b1) ((a : ℝ) * b2) / 2 ^ Q := by gcongr
      _ = ((max (a * b1) (a * b2) : ℤ) : ℝ) / 2 ^ Q := by simp only [Int.cast_max, Int.cast_mul]
      _ ≤ _ := le_cdQ _

/-! ### elementwise operations -/

namespace IVec

theorem mem_add {a b : IVec} {n : ℕ} {x y : ℕ → ℝ} (ha : a.Mem n x) (hb : b.Mem n y) :
    (IVec.add a b).Mem n (fun i => x i + y i) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (zipI (· + ·) a.lo b.lo).size = n
    rw [zipI_size, ha1]
  · show (zipI (· + ·) a.hi b.hi).size = n
    rw [zipI_size, ha2]
  · have e1 : (zipI (· + ·) a.lo b.lo)[i]! = a.lo[i]! + b.lo[i]! := zipI_get _ _ _ (by rw [ha1]; exact hi)
    have e2 : (zipI (· + ·) a.hi b.hi)[i]! = a.hi[i]! + b.hi[i]! := zipI_get _ _ _ (by rw [ha2]; exact hi)
    show ((zipI (· + ·) a.lo b.lo)[i]! : ℝ) ≤ (x i + y i) * 2 ^ P ∧
      (x i + y i) * 2 ^ P ≤ ((zipI (· + ·) a.hi b.hi)[i]! : ℝ)
    rw [e1, e2]
    obtain ⟨l1, r1⟩ := ha3 i hi
    obtain ⟨l2, r2⟩ := hb3 i hi
    push_cast
    constructor <;> linarith

theorem mem_sub {a b : IVec} {n : ℕ} {x y : ℕ → ℝ} (ha : a.Mem n x) (hb : b.Mem n y) :
    (IVec.sub a b).Mem n (fun i => x i - y i) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (zipI (· - ·) a.lo b.hi).size = n
    rw [zipI_size, ha1]
  · show (zipI (· - ·) a.hi b.lo).size = n
    rw [zipI_size, ha2]
  · have e1 : (zipI (· - ·) a.lo b.hi)[i]! = a.lo[i]! - b.hi[i]! := zipI_get _ _ _ (by rw [ha1]; exact hi)
    have e2 : (zipI (· - ·) a.hi b.lo)[i]! = a.hi[i]! - b.lo[i]! := zipI_get _ _ _ (by rw [ha2]; exact hi)
    show ((zipI (· - ·) a.lo b.hi)[i]! : ℝ) ≤ (x i - y i) * 2 ^ P ∧
      (x i - y i) * 2 ^ P ≤ ((zipI (· - ·) a.hi b.lo)[i]! : ℝ)
    rw [e1, e2]
    obtain ⟨l1, r1⟩ := ha3 i hi
    obtain ⟨l2, r2⟩ := hb3 i hi
    push_cast
    constructor <;> linarith

theorem mem_smulN (m : ℕ) {a : IVec} {n : ℕ} {x : ℕ → ℝ} (ha : a.Mem n x) :
    (IVec.smulN m a).Mem n (fun i => (m : ℝ) * x i) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (a.lo.map (· * (m : ℤ))).size = n
    simp [ha1]
  · show (a.hi.map (· * (m : ℤ))).size = n
    simp [ha2]
  · have e1 : (a.lo.map (· * (m : ℤ)))[i]! = a.lo[i]! * (m : ℤ) := getElem!_amap _ _ (by rw [ha1]; exact hi)
    have e2 : (a.hi.map (· * (m : ℤ)))[i]! = a.hi[i]! * (m : ℤ) := getElem!_amap _ _ (by rw [ha2]; exact hi)
    show ((a.lo.map (· * (m : ℤ)))[i]! : ℝ) ≤ (m : ℝ) * x i * 2 ^ P ∧
      (m : ℝ) * x i * 2 ^ P ≤ ((a.hi.map (· * (m : ℤ)))[i]! : ℝ)
    rw [e1, e2]
    obtain ⟨l1, r1⟩ := ha3 i hi
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have k1 := mul_le_mul_of_nonneg_left l1 hm
    have k2 := mul_le_mul_of_nonneg_left r1 hm
    push_cast
    constructor <;> linarith

theorem mem_divN (m : ℕ) (hm : 0 < m) {a : IVec} {n : ℕ} {x : ℕ → ℝ} (ha : a.Mem n x) :
    (IVec.divN m a).Mem n (fun i => x i / m) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (a.lo.map (fun x => fdiv x m)).size = n
    simp [ha1]
  · show (a.hi.map (fun x => cdiv x m)).size = n
    simp [ha2]
  · have e1 : (a.lo.map (fun x => fdiv x m))[i]! = fdiv a.lo[i]! m := getElem!_amap _ _ (by rw [ha1]; exact hi)
    have e2 : (a.hi.map (fun x => cdiv x m))[i]! = cdiv a.hi[i]! m := getElem!_amap _ _ (by rw [ha2]; exact hi)
    show ((a.lo.map (fun x => fdiv x m))[i]! : ℝ) ≤ x i / m * 2 ^ P ∧
      x i / m * 2 ^ P ≤ ((a.hi.map (fun x => cdiv x m))[i]! : ℝ)
    rw [e1, e2]
    obtain ⟨l1, r1⟩ := ha3 i hi
    have f1 := fdiv_le a.lo[i]! m hmz
    have f2 := le_cdiv a.hi[i]! m hmz
    push_cast at f1 f2
    have e : x i / m * 2 ^ P = x i * 2 ^ P / m := by ring
    rw [e]
    exact ⟨le_trans f1 (div_le_div_of_nonneg_right l1 hmr.le), le_trans (div_le_div_of_nonneg_right r1 hmr.le) f2⟩

theorem mem_perm {a : IVec} {n : ℕ} {x : ℕ → ℝ} (ha : a.Mem n x) (p : Array ℕ) (hp : ∀ i < p.size, p[i]! < n) :
    (IVec.perm a p).Mem p.size (fun i => x p[i]!) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (p.map (fun j => a.lo[j]!)).size = p.size
    simp
  · show (p.map (fun j => a.hi[j]!)).size = p.size
    simp
  · have e1 : (p.map (fun j => a.lo[j]!))[i]! = a.lo[p[i]!]! := getElem!_amap _ _ hi
    have e2 : (p.map (fun j => a.hi[j]!))[i]! = a.hi[p[i]!]! := getElem!_amap _ _ hi
    show (((p.map (fun j => a.lo[j]!))[i]! : ℤ) : ℝ) ≤ x p[i]! * 2 ^ P ∧
      x p[i]! * 2 ^ P ≤ (((p.map (fun j => a.hi[j]!))[i]! : ℤ) : ℝ)
    rw [e1, e2]
    exact ha3 _ (hp i hi)

theorem absMax_size (a : IVec) : (IVec.absMax a).size = a.lo.size := zipI_size _ _ _

theorem absMax_get {a : IVec} {i : ℕ} (hi : i < a.lo.size) :
    (IVec.absMax a)[i]! = ((max (a.lo[i]!).natAbs (a.hi[i]!).natAbs : ℕ) : ℤ) :=
  zipI_get _ _ _ hi

theorem mem_absMax {a : IVec} {n : ℕ} {x : ℕ → ℝ} (ha : a.Mem n x) {i : ℕ} (hi : i < n) :
    |x i| * 2 ^ P ≤ ((IVec.absMax a)[i]! : ℝ) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  rw [absMax_get (by rw [ha1]; exact hi)]
  obtain ⟨l1, r1⟩ := ha3 i hi
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have e : |x i| * 2 ^ P = |x i * 2 ^ P| := by rw [abs_mul, abs_of_pos hP]
  rw [e]
  push_cast
  exact abs_le_max_abs_abs l1 r1

theorem mem_zero (m : ℕ) : (IVec.zero m).Mem m (fun _ => 0) := by
  refine ⟨by simp [IVec.zero], by simp [IVec.zero], fun i hi => ?_⟩
  simp [IVec.zero, hi]

theorem mem_ofPoint (a : Array ℤ) : (IVec.ofPoint a).Mem a.size (fun i => (a[i]! : ℝ) / 2 ^ P) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  refine ⟨rfl, rfl, fun i _ => ?_⟩
  show (a[i]! : ℝ) ≤ (a[i]! : ℝ) / 2 ^ P * 2 ^ P ∧ (a[i]! : ℝ) / 2 ^ P * 2 ^ P ≤ (a[i]! : ℝ)
  rw [div_mul_cancel₀ _ hP.ne']
  exact ⟨le_refl _, le_refl _⟩

end IVec

/-! ### dmul, svP, bscale -/

def dmulLo (d x : IVec) (i : ℕ) : ℤ :=
  fdP (min (min (d.lo[i]! * x.lo[i]!) (d.lo[i]! * x.hi[i]!)) (min (d.hi[i]! * x.lo[i]!) (d.hi[i]! * x.hi[i]!)))
def dmulHi (d x : IVec) (i : ℕ) : ℤ :=
  cdP (max (max (d.lo[i]! * x.lo[i]!) (d.lo[i]! * x.hi[i]!)) (max (d.hi[i]! * x.lo[i]!) (d.hi[i]! * x.hi[i]!)))

theorem dmul_spec (d x : IVec) :
    dmul d x = ⟨(List.map (dmulLo d x) (List.range' 0 x.size)).toArray,
      (List.map (dmulHi d x) (List.range' 0 x.size)).toArray⟩ := by
  simp only [dmul, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    tsub_zero, add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rw [foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

theorem mem_dmul {d x : IVec} {n : ℕ} {δ ξ : ℕ → ℝ} (hd : d.Mem n δ) (hx : x.Mem n ξ) :
    (dmul d x).Mem n (fun i => δ i * ξ i) := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  obtain ⟨hx1, hx2, hx3⟩ := hx
  rw [dmul_spec]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (List.map (dmulLo d x) (List.range' 0 x.lo.size)).toArray.size = n
    rw [size_map_range', hx1]
  · show (List.map (dmulHi d x) (List.range' 0 x.lo.size)).toArray.size = n
    rw [size_map_range', hx1]
  · have hi' : i < x.lo.size := by rw [hx1]; exact hi
    show ((List.map (dmulLo d x) (List.range' 0 x.lo.size)).toArray[i]! : ℝ) ≤ δ i * ξ i * 2 ^ P ∧
      δ i * ξ i * 2 ^ P ≤ ((List.map (dmulHi d x) (List.range' 0 x.lo.size)).toArray[i]! : ℝ)
    rw [getElem!_map_range' _ hi', getElem!_map_range' _ hi']
    obtain ⟨l1, r1⟩ := hd3 i hi
    obtain ⟨l2, r2⟩ := hx3 i hi
    exact corners_P l1 r1 l2 r2

def svPLo (x : IVec) (s : ℤ × ℤ) (i : ℕ) : ℤ :=
  fdP (min (min (x.lo[i]! * s.1) (x.lo[i]! * s.2)) (min (x.hi[i]! * s.1) (x.hi[i]! * s.2)))
def svPHi (x : IVec) (s : ℤ × ℤ) (i : ℕ) : ℤ :=
  cdP (max (max (x.lo[i]! * s.1) (x.lo[i]! * s.2)) (max (x.hi[i]! * s.1) (x.hi[i]! * s.2)))

theorem svP_spec (x : IVec) (s : ℤ × ℤ) :
    svP x s = ⟨(List.map (svPLo x s) (List.range' 0 x.size)).toArray,
      (List.map (svPHi x s) (List.range' 0 x.size)).toArray⟩ := by
  simp only [svP, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    tsub_zero, add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rw [foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

theorem mem_svP {x : IVec} {n : ℕ} {ξ : ℕ → ℝ} (hx : x.Mem n ξ) {s : ℤ × ℤ} {σ : ℝ} (hs1 : (s.1 : ℝ) ≤ σ * 2 ^ P)
    (hs2 : σ * 2 ^ P ≤ s.2) : (svP x s).Mem n (fun i => ξ i * σ) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  rw [svP_spec]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (List.map (svPLo x s) (List.range' 0 x.lo.size)).toArray.size = n
    rw [size_map_range', hx1]
  · show (List.map (svPHi x s) (List.range' 0 x.lo.size)).toArray.size = n
    rw [size_map_range', hx1]
  · have hi' : i < x.lo.size := by rw [hx1]; exact hi
    show ((List.map (svPLo x s) (List.range' 0 x.lo.size)).toArray[i]! : ℝ) ≤ ξ i * σ * 2 ^ P ∧
      ξ i * σ * 2 ^ P ≤ ((List.map (svPHi x s) (List.range' 0 x.lo.size)).toArray[i]! : ℝ)
    rw [getElem!_map_range' _ hi', getElem!_map_range' _ hi']
    obtain ⟨l2, r2⟩ := hx3 i hi
    exact corners_P l2 r2 hs1 hs2

def bscPtLo (s : SI) (x : IVec) (i : ℕ) : ℤ := fdQ (min (s.lo * x.lo[i]!) (s.lo * x.hi[i]!))
def bscPtHi (s : SI) (x : IVec) (i : ℕ) : ℤ := cdQ (max (s.lo * x.lo[i]!) (s.lo * x.hi[i]!))
def bscLo (s : SI) (x : IVec) (i : ℕ) : ℤ :=
  fdQ (min (min (s.lo * x.lo[i]!) (s.lo * x.hi[i]!)) (min (s.hi * x.lo[i]!) (s.hi * x.hi[i]!)))
def bscHi (s : SI) (x : IVec) (i : ℕ) : ℤ :=
  cdQ (max (max (s.lo * x.lo[i]!) (s.lo * x.hi[i]!)) (max (s.hi * x.lo[i]!) (s.hi * x.hi[i]!)))

theorem bscale_spec_pt (s : SI) (x : IVec) (h : s.lo = s.hi) :
    bscale s x = ⟨(List.map (bscPtLo s x) (List.range' 0 x.size)).toArray,
      (List.map (bscPtHi s x) (List.range' 0 x.size)).toArray⟩ := by
  simp only [bscale, Id.run, beq_iff_eq, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure]
  rw [if_pos h, foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

theorem bscale_spec_gen (s : SI) (x : IVec) (h : ¬ s.lo = s.hi) :
    bscale s x = ⟨(List.map (bscLo s x) (List.range' 0 x.size)).toArray,
      (List.map (bscHi s x) (List.range' 0 x.size)).toArray⟩ := by
  simp only [bscale, Id.run, beq_iff_eq, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure]
  rw [if_neg h, foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

theorem mem_bscale {s : SI} {σ : ℝ} (hs : s.Mem σ) {x : IVec} {n : ℕ} {ξ : ℕ → ℝ} (hx : x.Mem n ξ) :
    (bscale s x).Mem n (fun i => σ * ξ i) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  by_cases h : s.lo = s.hi
  · rw [bscale_spec_pt s x h]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · show (List.map (bscPtLo s x) (List.range' 0 x.lo.size)).toArray.size = n
      rw [size_map_range', hx1]
    · show (List.map (bscPtHi s x) (List.range' 0 x.lo.size)).toArray.size = n
      rw [size_map_range', hx1]
    · have hi' : i < x.lo.size := by rw [hx1]; exact hi
      show ((List.map (bscPtLo s x) (List.range' 0 x.lo.size)).toArray[i]! : ℝ) ≤ σ * ξ i * 2 ^ P ∧
        σ * ξ i * 2 ^ P ≤ ((List.map (bscPtHi s x) (List.range' 0 x.lo.size)).toArray[i]! : ℝ)
      rw [getElem!_map_range' _ hi', getElem!_map_range' _ hi']
      obtain ⟨l2, r2⟩ := hx3 i hi
      have hσ : σ * 2 ^ Q = s.lo := by
        have h2 := hs.2
        rw [← h] at h2
        exact le_antisymm h2 hs.1
      exact point_QP hσ l2 r2
  · rw [bscale_spec_gen s x h]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · show (List.map (bscLo s x) (List.range' 0 x.lo.size)).toArray.size = n
      rw [size_map_range', hx1]
    · show (List.map (bscHi s x) (List.range' 0 x.lo.size)).toArray.size = n
      rw [size_map_range', hx1]
    · have hi' : i < x.lo.size := by rw [hx1]; exact hi
      show ((List.map (bscLo s x) (List.range' 0 x.lo.size)).toArray[i]! : ℝ) ≤ σ * ξ i * 2 ^ P ∧
        σ * ξ i * 2 ^ P ≤ ((List.map (bscHi s x) (List.range' 0 x.lo.size)).toArray[i]! : ℝ)
      rw [getElem!_map_range' _ hi', getElem!_map_range' _ hi']
      obtain ⟨l2, r2⟩ := hx3 i hi
      exact corners_QP hs.1 hs.2 l2 r2

/-! ### tballP -/

theorem mem_tballP {x : IVec} {n : ℕ} {ξ : ℕ → ℝ} (hx : x.Mem n ξ) {h : ℤ} {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    (tballP h x).Mem n (fun i => ξ i * t) := by
  have hx' := hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hsz : (IVec.absMax x).size = n := by rw [IVec.absMax_size, hx1]
  have hrs : ((IVec.absMax x).map (fun v => cdQ (v * h))).size = n := by simp [hsz]
  refine ⟨?_, hrs, fun i hi => ?_⟩
  · show (((IVec.absMax x).map (fun v => cdQ (v * h))).map (fun v => -v)).size = n
    simp [hsz]
  · have e1 : ((IVec.absMax x).map (fun v => cdQ (v * h)))[i]! = cdQ ((IVec.absMax x)[i]! * h) :=
      getElem!_amap _ _ (by rw [hsz]; exact hi)
    have e2 : (((IVec.absMax x).map (fun v => cdQ (v * h))).map (fun v => -v))[i]! =
        -(((IVec.absMax x).map (fun v => cdQ (v * h)))[i]!) := getElem!_amap _ _ (by rw [hrs]; exact hi)
    show ((((IVec.absMax x).map (fun v => cdQ (v * h))).map (fun v => -v))[i]! : ℝ) ≤ ξ i * t * 2 ^ P ∧
      ξ i * t * 2 ^ P ≤ (((IVec.absMax x).map (fun v => cdQ (v * h)))[i]! : ℝ)
    rw [e2, e1]
    have hA := IVec.mem_absMax hx' hi
    have hQ : (0 : ℝ) < 2 ^ Q := by positivity
    have hP : (0 : ℝ) < 2 ^ P := by positivity
    have hc := le_cdQ ((IVec.absMax x)[i]! * h)
    have key : |ξ i * t * 2 ^ P| ≤ ((cdQ ((IVec.absMax x)[i]! * h) : ℤ) : ℝ) := by
      calc |ξ i * t * 2 ^ P| = (|ξ i| * 2 ^ P) * (|t| * 2 ^ Q) / 2 ^ Q := by
            rw [abs_mul, abs_mul, abs_of_pos hP, eq_div_iff hQ.ne']; ring
        _ ≤ ((IVec.absMax x)[i]! : ℝ) * (h : ℝ) / 2 ^ Q :=
            div_le_div_of_nonneg_right (mul_le_mul hA ht (by positivity) (le_trans (by positivity) hA)) hQ.le
        _ = (((IVec.absMax x)[i]! * h : ℤ) : ℝ) / 2 ^ Q := by rw [Int.cast_mul]
        _ ≤ _ := hc
    obtain ⟨k1, k2⟩ := abs_le.mp key
    push_cast
    exact ⟨k1, k2⟩

/-! ### mdot: exact inner product -/

def mdotStep (u v : IVec) (i : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if u.lo[i]! == u.hi[i]! && v.lo[i]! == v.hi[i]! then (s.1 + u.lo[i]! * v.lo[i]!, s.2 + u.lo[i]! * v.lo[i]!)
  else (s.1 + min (min (u.lo[i]! * v.lo[i]!) (u.lo[i]! * v.hi[i]!)) (min (u.hi[i]! * v.lo[i]!) (u.hi[i]! * v.hi[i]!)),
    s.2 + max (max (u.lo[i]! * v.lo[i]!) (u.lo[i]! * v.hi[i]!)) (max (u.hi[i]! * v.lo[i]!) (u.hi[i]! * v.hi[i]!)))

theorem ite_yield {σ : Type} (c : Prop) [Decidable c] (a b : σ) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep σ)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem mdot_spec (u v : IVec) :
    mdot u v = ⟨(List.foldl (fun s i => mdotStep u v i s) (0, 0) (List.range' 0 u.size)).1 * SQ2P,
      (List.foldl (fun s i => mdotStep u v i s) (0, 0) (List.range' 0 u.size)).2 * SQ2P⟩ := by
  simp only [mdot, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, bind_pure_comp, ite_yield, List.forIn_pure_yield_eq_foldl, map_pure] <;> rfl

theorem mdot_fold {u v : IVec} {n : ℕ} {x y : ℕ → ℝ} (hu : u.Mem n x) (hv : v.Mem n y) :
    ∀ (l : List ℕ) (s : ℤ × ℤ), (∀ i ∈ l, i < n) →
      ((List.foldl (fun s i => mdotStep u v i s) s l).1 : ℝ) ≤
          s.1 + (l.map (fun i => x i * y i * (2 ^ P * 2 ^ P))).sum ∧
        (s.2 : ℝ) + (l.map (fun i => x i * y i * (2 ^ P * 2 ^ P))).sum ≤
          ((List.foldl (fun s i => mdotStep u v i s) s l).2 : ℝ) := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  intro l
  induction l with
  | nil => intro s _; simp
  | cons i l ih =>
    intro s hl
    have hi : i < n := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < n := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨A1, A2⟩ := ih (mdotStep u v i s) hl'
    have hstep : ((mdotStep u v i s).1 : ℝ) ≤ s.1 + x i * y i * (2 ^ P * 2 ^ P) ∧
        (s.2 : ℝ) + x i * y i * (2 ^ P * 2 ^ P) ≤ (mdotStep u v i s).2 := by
      obtain ⟨l1, r1⟩ := hu3 i hi
      obtain ⟨l2, r2⟩ := hv3 i hi
      have e : x i * y i * (2 ^ P * 2 ^ P) = (x i * 2 ^ P) * (y i * 2 ^ P) := by ring
      unfold mdotStep
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨c1, c2⟩ := hc
        have ex : x i * 2 ^ P = u.lo[i]! := le_antisymm (by rw [c1]; exact r1) l1
        have ey : y i * 2 ^ P = v.lo[i]! := le_antisymm (by rw [c2]; exact r2) l2
        rw [e, ex, ey]
        push_cast
        constructor <;> linarith
      · obtain ⟨k1, k2⟩ := mul_mem_corners l1 r1 l2 r2
        rw [e]
        push_cast
        constructor <;> linarith
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    constructor <;> linarith [A1, A2, hstep.1, hstep.2]

theorem mem_mdot {u v : IVec} {n : ℕ} {x y : ℕ → ℝ} (hu : u.Mem n x) (hv : v.Mem n y) :
    (mdot u v).Mem (∑ i ∈ Finset.range n, x i * y i) := by
  have hu1 : u.size = n := hu.1
  obtain ⟨A1, A2⟩ := mdot_fold hu hv (List.range' 0 n) (0, 0) (fun i hi => by simp at hi; omega)
  have hsum : (List.map (fun i => x i * y i * (2 ^ P * 2 ^ P)) (List.range' 0 n)).sum =
      (∑ i ∈ Finset.range n, x i * y i) * (2 ^ P * 2 ^ P) := by
    rw [list_sum_range', Finset.sum_mul]
  rw [hsum] at A1 A2
  simp only [Int.cast_zero, zero_add] at A1 A2
  have hc : (0 : ℝ) ≤ 2 ^ (Q - 2 * P) := by positivity
  rw [mdot_spec, hu1]
  refine ⟨?_, ?_⟩
  · dsimp only
    push_cast
    rw [SQ2P_cast]
    calc _ ≤ (∑ i ∈ Finset.range n, x i * y i) * (2 ^ P * 2 ^ P) * 2 ^ (Q - 2 * P) := mul_le_mul_of_nonneg_right A1 hc
      _ = (∑ i ∈ Finset.range n, x i * y i) * 2 ^ Q := by rw [← pow_Q2P]; ring
  · dsimp only
    push_cast
    rw [SQ2P_cast]
    calc (∑ i ∈ Finset.range n, x i * y i) * 2 ^ Q
        = (∑ i ∈ Finset.range n, x i * y i) * (2 ^ P * 2 ^ P) * 2 ^ (Q - 2 * P) := by rw [← pow_Q2P]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right A2 hc

/-! ### normUpQ -/

theorem normUpQ_eq (a : IVec) :
    normUpQ a = (ceilSqrt (List.foldl (fun acc v => acc + v.toNat * v.toNat) 0
      (List.map (fun i => ((max (a.lo[i]!).natAbs (a.hi[i]!).natAbs : ℕ) : ℤ)) (List.range' 0 a.lo.size)) *
      (SQP.toNat * SQP.toNat)) : ℤ) := by
  unfold normUpQ IVec.absMax
  rw [zipI_spec]
  first
  | (simp only [List.foldl_toArray]; done)
  | (simp only [List.foldl_toArray'] <;> rfl)
  | (simp only [Array.foldl_toList, List.toList_toArray] <;> rfl)

theorem fold_sq_ge {n : ℕ} {x : ℕ → ℝ} {m : ℕ → ℕ} (hm : ∀ i < n, |x i| * 2 ^ P ≤ (m i : ℝ)) :
    ∀ (l : List ℕ) (c : ℕ), (∀ i ∈ l, i < n) →
      (c : ℝ) + (l.map (fun i => x i ^ 2 * (2 ^ P * 2 ^ P))).sum ≤
        ((List.foldl (fun acc v => acc + v.toNat * v.toNat) c (l.map (fun i => ((m i : ℕ) : ℤ))) : ℕ) : ℝ) := by
  intro l
  induction l with
  | nil => intro c _; simp
  | cons i l ih =>
    intro c hl
    have hi : i < n := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < n := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have h1 := ih (c + m i * m i) hl'
    have h2 := hm i hi
    have h0 : 0 ≤ |x i| * 2 ^ P := by positivity
    have h4 : (|x i| * 2 ^ P) * (|x i| * 2 ^ P) ≤ (m i : ℝ) * (m i : ℝ) := mul_le_mul h2 h2 h0 (le_trans h0 h2)
    have e : (|x i| * 2 ^ P) * (|x i| * 2 ^ P) = x i ^ 2 * (2 ^ P * 2 ^ P) := by
      have h5 := abs_mul_abs_self (x i)
      calc (|x i| * 2 ^ P) * (|x i| * 2 ^ P) = (|x i| * |x i|) * (2 ^ P * 2 ^ P) := by ring
        _ = x i ^ 2 * (2 ^ P * 2 ^ P) := by rw [h5]; ring
    simp only [List.map_cons, List.foldl_cons, List.sum_cons, Int.toNat_natCast]
    push_cast at h1 ⊢
    linarith

theorem normUpQ_ge {a : IVec} {n : ℕ} {x : ℕ → ℝ} (ha : a.Mem n x) :
    Real.sqrt (∑ i ∈ Finset.range n, x i ^ 2) * 2 ^ Q ≤ (normUpQ a : ℝ) := by
  have hm : ∀ i < n, |x i| * 2 ^ P ≤ ((max (a.lo[i]!).natAbs (a.hi[i]!).natAbs : ℕ) : ℝ) := by
    intro i hi
    have h := IVec.mem_absMax ha hi
    rw [IVec.absMax_get (by rw [ha.1]; exact hi)] at h
    exact_mod_cast h
  have hF := fold_sq_ge hm (List.range' 0 n) 0 (fun i hi => by simp at hi; omega)
  have hSum : (List.map (fun i => x i ^ 2 * (2 ^ P * 2 ^ P)) (List.range' 0 n)).sum =
      (∑ i ∈ Finset.range n, x i ^ 2) * (2 ^ P * 2 ^ P) := by
    rw [list_sum_range', Finset.sum_mul]
  rw [hSum, Nat.cast_zero, zero_add] at hF
  rw [normUpQ_eq, ha.1]
  set S := List.foldl (fun acc v => acc + v.toNat * v.toNat) 0
    (List.map (fun i => ((max (a.lo[i]!).natAbs (a.hi[i]!).natAbs : ℕ) : ℤ)) (List.range' 0 n)) with hS
  have hX : 0 ≤ ∑ i ∈ Finset.range n, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hQ : (0 : ℝ) ≤ 2 ^ Q := by positivity
  have step1 : Real.sqrt (∑ i ∈ Finset.range n, x i ^ 2) * 2 ^ Q =
      Real.sqrt ((∑ i ∈ Finset.range n, x i ^ 2) * (2 ^ Q * 2 ^ Q)) := by
    rw [Real.sqrt_mul hX, Real.sqrt_mul_self hQ]
  have step2 : (∑ i ∈ Finset.range n, x i ^ 2) * (2 ^ Q * 2 ^ Q) ≤ ((S * (SQP.toNat * SQP.toNat) : ℕ) : ℝ) := by
    push_cast
    rw [SQP_toNat_cast]
    have e : (2 : ℝ) ^ Q * 2 ^ Q = (2 ^ P * 2 ^ P) * (2 ^ (Q - P) * 2 ^ (Q - P)) := by
      rw [← pow_QP]; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF (by positivity)
  calc Real.sqrt (∑ i ∈ Finset.range n, x i ^ 2) * 2 ^ Q
      = Real.sqrt ((∑ i ∈ Finset.range n, x i ^ 2) * (2 ^ Q * 2 ^ Q)) := step1
    _ ≤ Real.sqrt ((S * (SQP.toNat * SQP.toNat) : ℕ) : ℝ) := Real.sqrt_le_sqrt step2
    _ ≤ ((ceilSqrt (S * (SQP.toNat * SQP.toNat)) : ℕ) : ℝ) := SI.sqrt_le_ceilSqrt _
    _ = (((ceilSqrt (S * (SQP.toNat * SQP.toNat)) : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm

/-! ### P-scale rounding of Q-scale intervals -/

theorem mem_toPlo {a : SI} {x : ℝ} (ha : a.Mem x) : ((toPlo a : ℤ) : ℝ) ≤ x * 2 ^ P := by
  have h := fdiv_le a.lo SQP SQP_pos
  rw [SQP_cast] at h
  have hc : (0 : ℝ) < 2 ^ (Q - P) := by positivity
  calc ((toPlo a : ℤ) : ℝ) ≤ (a.lo : ℝ) / 2 ^ (Q - P) := h
    _ ≤ x * 2 ^ Q / 2 ^ (Q - P) := div_le_div_of_nonneg_right ha.1 hc.le
    _ = x * 2 ^ P := by rw [← pow_QP, eq_comm, eq_div_iff hc.ne']; ring

theorem mem_toPhi {a : SI} {x : ℝ} (ha : a.Mem x) : x * 2 ^ P ≤ ((toPhi a : ℤ) : ℝ) := by
  have h := le_cdiv a.hi SQP SQP_pos
  rw [SQP_cast] at h
  have hc : (0 : ℝ) < 2 ^ (Q - P) := by positivity
  calc x * 2 ^ P = x * 2 ^ Q / 2 ^ (Q - P) := by rw [← pow_QP, eq_div_iff hc.ne']; ring
    _ ≤ (a.hi : ℝ) / 2 ^ (Q - P) := div_le_div_of_nonneg_right ha.2 hc.le
    _ ≤ ((toPhi a : ℤ) : ℝ) := h

theorem mem_ivecOfSI {xs : Array SI} {x : ℕ → ℝ} (hx : ∀ i < xs.size, (xs[i]!).Mem (x i)) :
    (ivecOfSI xs).Mem xs.size x := by
  refine ⟨by simp [ivecOfSI], by simp [ivecOfSI], fun i hi => ?_⟩
  have e1 : (xs.map toPlo)[i]! = toPlo xs[i]! := getElem!_amap _ _ hi
  have e2 : (xs.map toPhi)[i]! = toPhi xs[i]! := getElem!_amap _ _ hi
  show ((xs.map toPlo)[i]! : ℝ) ≤ x i * 2 ^ P ∧ x i * 2 ^ P ≤ ((xs.map toPhi)[i]! : ℝ)
  rw [e1, e2]
  exact ⟨mem_toPlo (hx i hi), mem_toPhi (hx i hi)⟩

end G2Num.PilotS3c
