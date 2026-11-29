/-
G2NumX.L53xE (kernel-only; L5.3 at N = 3, part E): the A1 and A2 factors of buildStruct3V L Lv P (L ≤ 63,
Lv ≤ 2L, P ≤ 156) meet the row invariant RI: A1 over the admissible hubs (a, b2, c2) in lexicographic order from the empty
state, A2 over the states from the arrays left by A1. The g-table entries and the fresh 6j values carry the enclosures of
gFacP_spec and sixjIntP_spec (factorial table 16L + 2; every evaluated 6j has label sum ≤ 8L), the cached ones the cache
invariant.
-/
import G2NumX.L53xD
import G2Num.SixJ2
import G2S4a.L53i

set_option autoImplicit false

noncomputable section

namespace G2Num.L53x

open G2Num.StripS (TupS admB)
open G2Num.StripS3 (StructL3 imul coef3)

/-! ### Label enclosures -/

theorem gt_encl (L x y z : ℕ) (hx : x ≤ 2 * L) (hy : y ≤ 2 * L) (hz : z ≤ 2 * L) :
    EnZ (gtFold L)[(x * (2 * L + 1) + y) * (2 * L + 1) + z]! (G2Num.SixJ.gFac x y z) 52 := by
  rw [gtFold_get L x y z hx hy hz]
  exact G2Num.SixJ.gFacP_spec (16 * L + 2) 52 x y z (by omega)

theorem sx_encl (L j1 j2 j3 j4 j5 j6 : ℕ) (hL : L ≤ 63) (h1 : j1 ≤ 2 * L) (h2 : j2 ≤ 2 * L) (h3 : j3 ≤ 2 * L)
    (h4 : j4 ≤ 2 * L) (h5 : j5 ≤ 2 * L) (h6 : j6 ≤ 2 * L) (hs : j1 + j2 + j3 + j4 + j5 + j6 ≤ 8 * L) :
    EnZ (G2Num.SixJ.sixjIntP (G2Num.SixJ.factTable (16 * L + 2)) 52 j1 j2 j3 j4 j5 j6)
      (Vk3 (G2Num.SixJ.canonKey j1 j2 j3 j4 j5 j6)) 52 := by
  rw [Vk3_canonKey j1 j2 j3 j4 j5 j6 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
  exact G2Num.SixJ.sixjIntP_spec (16 * L + 2) 52 j1 j2 j3 j4 j5 j6 (by omega)

def xsL (Lv : ℕ) : List ℕ := List.range' 0 (Lv + 1)

theorem xsL_le {Lv : ℕ} : ∀ x ∈ xsL Lv, x ≤ Lv := by
  intro x hx
  unfold xsL at hx
  rw [List.mem_range'_1] at hx
  omega

/-! ### A1: rows = admissible hubs (a, b2, c2), entries = states (a, b, c) -/

def cond1 (b2 c2 : ℕ) (pr : ℕ × ℕ) (q : ℕ) : Bool := admB b2 pr.1 q && admB pr.2 c2 q

def c1 (a b2 c2 : ℕ) (pr : ℕ × ℕ) : ℕ → ℝ :=
  cG ((a + pr.2 + c2) % 2 == 1) (fun q => G2Num.SixJ.gFac b2 q pr.1) (fun q => G2Num.SixJ.gFac c2 q pr.2)
    (fun q => G2Num.SixJ.canonKey b2 c2 a pr.2 pr.1 q)

def col1 (L : ℕ) (sidx : Array ℕ) (a : ℕ) (pr : ℕ × ℕ) : ℕ := sidx[(a * (L + 1) + pr.1) * (L + 1) + pr.2]!

/-- the A1 row value of the hub x (generic form) -/
def R1g (L Lv : ℕ) (sidx : Array ℕ) (x : ℕ × ℕ × ℕ) (w y : ℕ → ℝ) : ℝ :=
  ((G2S4a.L53.pairsL L).map fun pr => if admB x.1 pr.1 pr.2 = true then
    TvG (xsL Lv) (cond1 x.2.1 x.2.2 pr) (c1 x.1 x.2.1 x.2.2 pr) w * y (col1 L sidx x.1 pr) else 0).sum

theorem entFold1_eq (L Lv P : ℕ) (gt : Array (ℤ × ℤ)) (sidx : Array ℕ) (a b2 c2 : ℕ) :
    entFold1 L Lv P gt sidx a b2 c2 = fun s => (G2S4a.L53.pairsL L).foldl (fun s pr =>
      entStepG (admB a pr.1 pr.2) (col1 L sidx a pr) (tupFold1 L Lv P gt a b2 c2 pr.1 pr.2) s) s := by
  funext s
  simp only [entFold1, G2S4a.L53.pairsL, List.foldl_flatMap, List.foldl_map, col1]

abbrev RI1s (L Lv P : ℕ) (k10 k00 kr0 : Array ℕ) (kn0 : Array Bool) (H : List (ℕ × ℕ × ℕ)) (s : St9) : Prop :=
  RIs P 0 (G2S4a.L53.admTriples L).length Lv (R1g L Lv (G2S4a.L53.stLoop L).1) k10 k00 kr0 kn0 H s

theorem a1_row {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) {a b2 c2 : ℕ} (ha : a ≤ L)
    (hb2 : b2 ≤ 2 * L) (hc2 : c2 ≤ L) (hadm : admB a b2 c2 = true) {k10 k00 kr0 : Array ℕ} {kn0 : Array Bool}
    {H : List (ℕ × ℕ × ℕ)} {s : St9} (HR : RI1s L Lv P k10 k00 kr0 kn0 H s) :
    RI1s L Lv P k10 k00 kr0 kn0 (H ++ [(a, b2, c2)]) (rowStep1 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1 a b2 c2 s) := by
  unfold rowStep1
  rw [if_pos hadm, entFold1_eq]
  refine rowStep_spec HR (a, b2, c2) (G2S4a.L53.pairsL L) (fun pr => admB a pr.1 pr.2)
    (col1 L (G2S4a.L53.stLoop L).1 a) (xsL Lv) (cond1 b2 c2) (c1 a b2 c2)
    (fun pr => tupFold1 L Lv P (gtFold L) a b2 c2 pr.1 pr.2) xsL_le ?_ (fun w y => rfl)
  intro pr hpr
  have hb : pr.1 ≤ L ∧ pr.2 ≤ L := by
    unfold G2S4a.L53.pairsL at hpr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at hpr
    obtain ⟨t, ⟨_, ht⟩, h, ⟨_, hh⟩, rfl⟩ := hpr
    exact ⟨by omega, by omega⟩
  refine ⟨fun hpa => G2S4a.L53.sidx_lt L a pr.1 pr.2 ha hb.1 hb.2 hpa, fun _ => ?_⟩
  exact tupFold_TS 0 hP ((a + pr.2 + c2) % 2 == 1)
    (fun q => (gtFold L)[(b2 * (2 * L + 1) + q) * (2 * L + 1) + pr.1]!)
    (fun q => (gtFold L)[(c2 * (2 * L + 1) + q) * (2 * L + 1) + pr.2]!) (cond1 b2 c2 pr)
    (fun q => G2Num.SixJ.canonKey b2 c2 a pr.2 pr.1 q)
    (fun q => G2Num.SixJ.sixjIntP (G2Num.SixJ.factTable (16 * L + 2)) 52 b2 c2 a pr.2 pr.1 q)
    (fun q => G2Num.SixJ.gFac b2 q pr.1) (fun q => G2Num.SixJ.gFac c2 q pr.2) (xsL Lv)
    (fun q hq _ => ⟨gt_encl L b2 q pr.1 hb2 (by have := xsL_le q hq; omega) (by omega),
      gt_encl L c2 q pr.2 (by omega) (by have := xsL_le q hq; omega) (by omega)⟩)
    (fun q hq _ => sx_encl L b2 c2 a pr.2 pr.1 q hL hb2 (by omega) (by omega) (by omega) (by omega)
      (by have := xsL_le q hq; omega) (by have := xsL_le q hq; omega))

theorem a1_foldC2 {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) {k10 k00 kr0 : Array ℕ}
    {kn0 : Array Bool} (a b2 : ℕ) (ha : a ≤ L) (hb2 : b2 ≤ 2 * L) :
    ∀ (lc : List ℕ), (∀ c2 ∈ lc, c2 ≤ L) → ∀ (H : List (ℕ × ℕ × ℕ)) (s : St9), RI1s L Lv P k10 k00 kr0 kn0 H s →
      RI1s L Lv P k10 k00 kr0 kn0 (H ++ (lc.filter fun c2 => admB a b2 c2).map fun c2 => (a, b2, c2))
        (lc.foldl (fun s c2 => rowStep1 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1 a b2 c2 s) s)
  | [], _, H, s, HR => by simpa using HR
  | c2 :: lc, hl, H, s, HR => by
    rw [List.foldl_cons, List.filter_cons]
    have hc2 : c2 ≤ L := hl c2 (List.mem_cons_self ..)
    have hl' : ∀ c ∈ lc, c ≤ L := fun c h => hl c (List.mem_cons_of_mem _ h)
    by_cases hadm : admB a b2 c2 = true
    · rw [if_pos hadm, List.map_cons, ← List.singleton_append, ← List.append_assoc]
      exact a1_foldC2 hL hLv hP a b2 ha hb2 lc hl' _ _ (a1_row hL hLv hP ha hb2 hc2 hadm HR)
    · have e : rowStep1 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1 a b2 c2 s = s := by
        unfold rowStep1
        rw [if_neg hadm]
      rw [if_neg hadm, e]
      exact a1_foldC2 hL hLv hP a b2 ha hb2 lc hl' H s HR

theorem a1_foldB2 {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) {k10 k00 kr0 : Array ℕ}
    {kn0 : Array Bool} (a : ℕ) (ha : a ≤ L) (lc : List ℕ) (hlc : ∀ c2 ∈ lc, c2 ≤ L) :
    ∀ (lb : List ℕ), (∀ b2 ∈ lb, b2 ≤ 2 * L) → ∀ (H : List (ℕ × ℕ × ℕ)) (s : St9), RI1s L Lv P k10 k00 kr0 kn0 H s →
      RI1s L Lv P k10 k00 kr0 kn0 (H ++ lb.flatMap fun b2 => (lc.filter fun c2 => admB a b2 c2).map fun c2 => (a, b2, c2))
        (lb.foldl (fun s b2 => lc.foldl (fun s c2 => rowStep1 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1 a b2 c2 s) s) s)
  | [], _, H, s, HR => by simpa using HR
  | b2 :: lb, hl, H, s, HR => by
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact a1_foldB2 hL hLv hP a ha lc hlc lb (fun b h => hl b (List.mem_cons_of_mem _ h)) _ _
      (a1_foldC2 hL hLv hP a b2 ha (hl b2 (List.mem_cons_self ..)) lc hlc H s HR)

theorem a1_foldA {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) {k10 k00 kr0 : Array ℕ}
    {kn0 : Array Bool} (lb lc : List ℕ) (hlb : ∀ b2 ∈ lb, b2 ≤ 2 * L) (hlc : ∀ c2 ∈ lc, c2 ≤ L) :
    ∀ (la : List ℕ), (∀ a ∈ la, a ≤ L) → ∀ (H : List (ℕ × ℕ × ℕ)) (s : St9), RI1s L Lv P k10 k00 kr0 kn0 H s →
      RI1s L Lv P k10 k00 kr0 kn0 (H ++ la.flatMap fun a => lb.flatMap fun b2 =>
          (lc.filter fun c2 => admB a b2 c2).map fun c2 => (a, b2, c2))
        (la.foldl (fun s a => lb.foldl (fun s b2 =>
          lc.foldl (fun s c2 => rowStep1 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1 a b2 c2 s) s) s) s)
  | [], _, H, s, HR => by simpa using HR
  | a :: la, hl, H, s, HR => by
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact a1_foldA hL hLv hP lb lc hlb hlc la (fun b h => hl b (List.mem_cons_of_mem _ h)) _ _
      (a1_foldB2 hL hLv hP a (hl a (List.mem_cons_self ..)) lc hlc lb hlb H s HR)

theorem range'_le (n : ℕ) : ∀ x ∈ List.range' 0 (n + 1), x ≤ n := by
  intro x hx
  rw [List.mem_range'_1] at hx
  omega

/-- ★ the A1 factor: rows = the admissible hubs, from the empty state -/
theorem a1_spec {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) :
    RI1s L Lv P #[] #[] #[] #[] (G2S4a.L53.admHubs L) (a1Fold3 L Lv P (gtFold L) (G2S4a.L53.stLoop L).1) := by
  have H0 : RI1s L Lv P #[] #[] #[] #[] [] (∅, #[], #[], #[], #[], #[0], #[], #[0], #[]) := by
    unfold RI1s RIs
    dsimp only
    refine ⟨ci_empty, prefK_refl _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => absurd hr (by simp), rfl,
      fun r hr => ?_, rfl, fun e he => absurd he (by simp), rfl, fun e he => ?_, fun e he => absurd he (by simp),
      fun j hj => absurd hj (by simp), fun _ => 0, fun j hj => absurd hj (by simp), fun r hr => absurd hr (by simp)⟩
    · have : r = 0 := by simp at hr; omega
      subst this
      decide
    · have : e = 0 := by simp at he; omega
      subst this
      decide
  have H1 := a1_foldA hL hLv hP (List.range' 0 (2 * L + 1)) (List.range' 0 (L + 1)) (range'_le (2 * L))
    (range'_le L) (List.range' 0 (L + 1)) (range'_le L) [] _ H0
  rw [List.nil_append] at H1
  exact H1

/-! ### A2: rows = states s = (a1, b1, c2), entries = hubs (a, b2, c2) -/

def cond2 (a1 b1 : ℕ) (pr : ℕ × ℕ) (p : ℕ) : Bool := admB a1 pr.1 p && admB pr.2 b1 p

def c2f (a1 b1 c2 : ℕ) (pr : ℕ × ℕ) : ℕ → ℝ :=
  cG ((pr.1 + b1) % 2 == 1) (fun p => G2Num.SixJ.gFac a1 p pr.1) (fun p => G2Num.SixJ.gFac b1 p pr.2)
    (fun p => G2Num.SixJ.canonKey a1 b1 c2 pr.2 pr.1 p)

def col2 (L : ℕ) (hidx : Array ℕ) (c2 : ℕ) (pr : ℕ × ℕ) : ℕ := hidx[(pr.1 * (2 * L + 1) + pr.2) * (L + 1) + c2]!

/-- the A2 row value of the state st (generic form) -/
def R2g (L Lv : ℕ) (ts hs bs hidx : Array ℕ) (st : ℕ) (w z : ℕ → ℝ) : ℝ :=
  ((G2S4a.L53.pairs2L L).map fun pr => if admB pr.1 pr.2 bs[st]! = true then
    TvG (xsL Lv) (cond2 ts[st]! hs[st]! pr) (c2f ts[st]! hs[st]! bs[st]! pr) w * z (col2 L hidx bs[st]! pr) else 0).sum

theorem entFold2_eq (L Lv P : ℕ) (gt : Array (ℤ × ℤ)) (hidx : Array ℕ) (a1 b1 c2 : ℕ) :
    entFold2 L Lv P gt hidx a1 b1 c2 = fun s => (G2S4a.L53.pairs2L L).foldl (fun s pr =>
      entStepG (admB pr.1 pr.2 c2) (col2 L hidx c2 pr) (tupFold2 L Lv P gt a1 b1 c2 pr.1 pr.2) s) s := by
  funext s
  simp only [entFold2, G2S4a.L53.pairs2L, List.foldl_flatMap, List.foldl_map, col2]

abbrev RI2s (L Lv P off : ℕ) (k10 k00 kr0 : Array ℕ) (kn0 : Array Bool) (H : List ℕ) (s : St9) : Prop :=
  RIs P off (G2S4a.L53.admHubs L).length Lv
    (R2g L Lv (G2S4a.L53.stLoop L).2.1 (G2S4a.L53.stLoop L).2.2.1 (G2S4a.L53.stLoop L).2.2.2 (G2S4a.L53.hubLoop L).1)
    k10 k00 kr0 kn0 H s

theorem a2_row {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) {off : ℕ} (st : ℕ)
    {k10 k00 kr0 : Array ℕ} {kn0 : Array Bool} {H : List ℕ} {s : St9} (HR : RI2s L Lv P off k10 k00 kr0 kn0 H s) :
    RI2s L Lv P off k10 k00 kr0 kn0 (H ++ [st])
      (rowStepG (entFold2 L Lv P (gtFold L) (G2S4a.L53.hubLoop L).1 (G2S4a.L53.stLoop L).2.1[st]!
        (G2S4a.L53.stLoop L).2.2.1[st]! (G2S4a.L53.stLoop L).2.2.2[st]!) s) := by
  obtain ⟨ht, hh, hb⟩ := G2S4a.L53.st_bounds L st
  rw [entFold2_eq]
  refine rowStep_spec HR st (G2S4a.L53.pairs2L L) (fun pr => admB pr.1 pr.2 (G2S4a.L53.stLoop L).2.2.2[st]!)
    (col2 L (G2S4a.L53.hubLoop L).1 (G2S4a.L53.stLoop L).2.2.2[st]!) (xsL Lv)
    (cond2 (G2S4a.L53.stLoop L).2.1[st]! (G2S4a.L53.stLoop L).2.2.1[st]!)
    (c2f (G2S4a.L53.stLoop L).2.1[st]! (G2S4a.L53.stLoop L).2.2.1[st]! (G2S4a.L53.stLoop L).2.2.2[st]!)
    (fun pr => tupFold2 L Lv P (gtFold L) (G2S4a.L53.stLoop L).2.1[st]! (G2S4a.L53.stLoop L).2.2.1[st]!
      (G2S4a.L53.stLoop L).2.2.2[st]! pr.1 pr.2) xsL_le ?_ (fun w y => rfl)
  intro pr hpr
  have hb2 : pr.1 ≤ L ∧ pr.2 ≤ 2 * L := by
    unfold G2S4a.L53.pairs2L at hpr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at hpr
    obtain ⟨t, ⟨_, ht⟩, h, ⟨_, hh⟩, rfl⟩ := hpr
    exact ⟨by omega, by omega⟩
  refine ⟨fun hpa => G2S4a.L53.hidx_lt L pr.1 pr.2 _ hb2.1 hb2.2 hb hpa, fun _ => ?_⟩
  exact tupFold_TS off hP ((pr.1 + (G2S4a.L53.stLoop L).2.2.1[st]!) % 2 == 1)
    (fun p => (gtFold L)[((G2S4a.L53.stLoop L).2.1[st]! * (2 * L + 1) + p) * (2 * L + 1) + pr.1]!)
    (fun p => (gtFold L)[((G2S4a.L53.stLoop L).2.2.1[st]! * (2 * L + 1) + p) * (2 * L + 1) + pr.2]!)
    (cond2 (G2S4a.L53.stLoop L).2.1[st]! (G2S4a.L53.stLoop L).2.2.1[st]! pr)
    (fun p => G2Num.SixJ.canonKey (G2S4a.L53.stLoop L).2.1[st]! (G2S4a.L53.stLoop L).2.2.1[st]!
      (G2S4a.L53.stLoop L).2.2.2[st]! pr.2 pr.1 p)
    (fun p => G2Num.SixJ.sixjIntP (G2Num.SixJ.factTable (16 * L + 2)) 52 (G2S4a.L53.stLoop L).2.1[st]!
      (G2S4a.L53.stLoop L).2.2.1[st]! (G2S4a.L53.stLoop L).2.2.2[st]! pr.2 pr.1 p)
    (fun p => G2Num.SixJ.gFac (G2S4a.L53.stLoop L).2.1[st]! p pr.1)
    (fun p => G2Num.SixJ.gFac (G2S4a.L53.stLoop L).2.2.1[st]! p pr.2) (xsL Lv)
    (fun p hp _ => ⟨gt_encl L _ p pr.1 (by omega) (by have := xsL_le p hp; omega) (by omega),
      gt_encl L _ p pr.2 (by omega) (by have := xsL_le p hp; omega) hb2.2⟩)
    (fun p hp _ => sx_encl L _ _ _ pr.2 pr.1 p hL (by omega) (by omega) (by omega) hb2.2 (by omega)
      (by have := xsL_le p hp; omega) (by have := xsL_le p hp; omega))

theorem a2_fold {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) {off : ℕ} {k10 k00 kr0 : Array ℕ}
    {kn0 : Array Bool} :
    ∀ (lst H : List ℕ) (s : St9), RI2s L Lv P off k10 k00 kr0 kn0 H s →
      RI2s L Lv P off k10 k00 kr0 kn0 (H ++ lst) (lst.foldl (fun s st =>
        rowStepG (entFold2 L Lv P (gtFold L) (G2S4a.L53.hubLoop L).1 (G2S4a.L53.stLoop L).2.1[st]!
          (G2S4a.L53.stLoop L).2.2.1[st]! (G2S4a.L53.stLoop L).2.2.2[st]!) s) s)
  | [], H, s, HR => by simpa using HR
  | st :: lst, H, s, HR => by
    rw [List.foldl_cons]
    have H2 := a2_fold hL hLv hP lst (H ++ [st]) _ (a2_row hL hLv hP st HR)
    rwa [List.append_assoc, List.singleton_append] at H2

/-- ★ the A2 factor: rows = the states, from the cache and limb arrays (n1 limbs) left by A1 -/
theorem a2_spec {L Lv P : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) (cm : CM) (k1 k0 kr : Array ℕ)
    (kn : Array Bool) (n1 : ℕ) (hci : CI cm) (h1 : k1.size = n1) (h0 : k0.size = n1) (hr : kr.size = n1)
    (hn : kn.size = n1) :
    RI2s L Lv P n1 k1 k0 kr kn (List.range' 0 (G2S4a.L53.stLoop L).2.1.size)
      (a2Fold3 L Lv P (gtFold L) (G2S4a.L53.stLoop L).2.1 (G2S4a.L53.stLoop L).2.2.1 (G2S4a.L53.stLoop L).2.2.2
        (G2S4a.L53.hubLoop L).1 cm k1 k0 kr kn) := by
  have H0 : RI2s L Lv P n1 k1 k0 kr kn [] (cm, k1, k0, kr, kn, #[0], #[], #[0], #[]) := by
    unfold RI2s RIs
    dsimp only
    refine ⟨hci, prefK_refl _ _ _ _, by simpa using h1, by simpa using h0, by simpa using hr, by simpa using hn, rfl, rfl,
      fun r hr => absurd hr (by simp), rfl, fun r hr => ?_, rfl, fun e he => absurd he (by simp), rfl, fun e he => ?_,
      fun e he => absurd he (by simp), fun j hj => absurd hj (by simp), fun _ => 0, fun j hj => absurd hj (by simp),
      fun r hr => absurd hr (by simp)⟩
    · have : r = 0 := by simp at hr; omega
      subst this
      decide
    · have : e = 0 := by simp at he; omega
      subst this
      decide
  have H1 := a2_fold hL hLv hP (List.range' 0 (G2S4a.L53.stLoop L).2.1.size) [] _ H0
  rw [List.nil_append] at H1
  exact H1

end G2Num.L53x
