/-
G2NumX.L53xD (kernel-only; L5.3 at N = 3, part D): the generic invariants of the three loop levels, shared by A1
and A2. TI (label fold of an entry): the new tuples carry labels of the done list, their limbs enclose the exact coefficients
c(label), and their weighted sum is the dense label sum TvG. EI (entry fold of a row): finished entries keep their values
and the class values K extend the row-start ones. RI (row fold): row r has the value Rv of its key for all weights and inputs.
-/
import G2NumX.L53xC

set_option autoImplicit false

noncomputable section

namespace G2Num.L53x

open G2Num.StripS (TupS admB)
open G2Num.StripS3 (StructL3 imul coef3)

/-- the exact coefficient of label x: sign * G1 x * G2 x * (the signed 6j of key x) -/
def cG (neg : Bool) (G1 G2 : ℕ → ℝ) (key : ℕ → ℕ) (x : ℕ) : ℝ :=
  (if neg = true then -1 else 1) * G1 x * G2 x * Vk3 (key x)

/-- the dense label sum of an entry -/
def TvG (xs : List ℕ) (cond : ℕ → Bool) (c : ℕ → ℝ) (w : ℕ → ℝ) : ℝ :=
  (xs.map fun x => if cond x = true then c x * w x else 0).sum

/-- the value of entry e: Σ over its tuples j of K j * w (label j) -/
def entV (q l : Array ℕ) (K w : ℕ → ℝ) (e : ℕ) : ℝ :=
  ((List.range' q[e]! (q[e + 1]! - q[e]!)).map fun j => K j * w l[j]!).sum

/-- the value of row r -/
def rowV (p i q l : Array ℕ) (K w y : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((List.range' p[r]! (p[r + 1]! - p[r]!)).map fun e => entV q l K w e * y i[e]!).sum

theorem entV_ext {q l q' l' : Array ℕ} {K K' : ℕ → ℝ} (hq : PrefA q q') (hl : PrefA l l')
    (hK : ∀ j < l.size, K' j = K j) {e : ℕ} (he : e + 1 < q.size) (hql : q[e + 1]! ≤ l.size) (w : ℕ → ℝ) :
    entV q' l' K' w e = entV q l K w e := by
  unfold entV
  rw [hq.2 e (by omega), hq.2 (e + 1) he]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range'_1] at hj
  rw [hK j (by omega), hl.2 j (by omega)]

theorem rowV_ext {p i q l p' i' q' l' : Array ℕ} {K K' : ℕ → ℝ} (hp : PrefA p p') (hi : PrefA i i') (hq : PrefA q q')
    (hl : PrefA l l') (hK : ∀ j < l.size, K' j = K j) (hszq : q.size = i.size + 1) (hqle : ∀ e < q.size, q[e]! ≤ l.size)
    (hple : ∀ r < p.size, p[r]! ≤ i.size) {r : ℕ} (hr : r + 1 < p.size) (w y : ℕ → ℝ) :
    rowV p' i' q' l' K' w y r = rowV p i q l K w y r := by
  unfold rowV
  rw [hp.2 r (by omega), hp.2 (r + 1) hr]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [List.mem_range'_1] at he
  have h1 := hple (r + 1) hr
  rw [entV_ext hq hl hK (by omega) (hqle (e + 1) (by omega)) w, hi.2 e (by omega)]

/-! ### The label fold -/

structure TI (P off : ℕ) (cond : ℕ → Bool) (c : ℕ → ℝ) (k10 k00 kr0 : Array ℕ) (kn0 : Array Bool) (l0 : Array ℕ)
    (xs : List ℕ) (cm : CM) (k1 k0 kr : Array ℕ) (kn : Array Bool) (l : Array ℕ) (cnt : ℕ) : Prop where
  ci : CI cm
  pk : PrefK k10 k00 kr0 kn0 k1 k0 kr kn
  pl : PrefA l0 l
  szl : l.size = l0.size + cnt
  sz1 : k1.size = off + l.size
  sz0 : k0.size = off + l.size
  szr : kr.size = off + l.size
  szn : kn.size = off + l.size
  lab : ∀ j, l0.size ≤ j → j < l.size → l[j]! ∈ xs
  enl : ∀ j, l0.size ≤ j → j < l.size → EnL P k1 k0 kr kn (off + j) (c l[j]!)
  sum : ∀ w : ℕ → ℝ, ((List.range' l0.size cnt).map fun j => c l[j]! * w l[j]!).sum = TvG xs cond c w

def TIs (P off : ℕ) (cond : ℕ → Bool) (c : ℕ → ℝ) (s0 : St7) (xs : List ℕ) (s : St7) : Prop :=
  TI P off cond c s0.2.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 xs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    s.2.2.2.2.2.1 s.2.2.2.2.2.2

theorem ti_push {P off : ℕ} {cond : ℕ → Bool} {c : ℕ → ℝ} {k10 k00 kr0 : Array ℕ} {kn0 : Array Bool} {l0 : Array ℕ}
    {xs : List ℕ} {cm : CM} {k1 k0 kr : Array ℕ} {kn : Array Bool} {l : Array ℕ} {cnt : ℕ}
    (H : TI P off cond c k10 k00 kr0 kn0 l0 xs cm k1 k0 kr kn l cnt) (cm' : CM) (hci : CI cm') (x : ℕ)
    (hx : cond x = true) (cf : ℤ × ℤ) (hcf : EnZ cf (c x) P) :
    TI P off cond c k10 k00 kr0 kn0 l0 (xs ++ [x]) cm' (k1.push (((cf.1 + cf.2) / 2).natAbs / 67108864))
      (k0.push (((cf.1 + cf.2) / 2).natAbs % 67108864)) (kr.push (cf.2 - (cf.1 + cf.2) / 2).toNat)
      (kn.push (decide ((cf.1 + cf.2) / 2 < 0))) (l.push x) (cnt + 1) := by
  have hpk : PrefK k1 k0 kr kn (k1.push (((cf.1 + cf.2) / 2).natAbs / 67108864))
      (k0.push (((cf.1 + cf.2) / 2).natAbs % 67108864)) (kr.push (cf.2 - (cf.1 + cf.2) / 2).toNat)
      (kn.push (decide ((cf.1 + cf.2) / 2 < 0))) :=
    ⟨prefA_push _ _, prefA_push _ _, prefA_push _ _, prefA_push _ _⟩
  have h01 : k0.size = k1.size := by rw [H.sz0, H.sz1]
  have hr1 : kr.size = k1.size := by rw [H.szr, H.sz1]
  have hn1 : kn.size = k1.size := by rw [H.szn, H.sz1]
  refine ⟨hci, prefK_trans H.pk hpk, prefA_trans H.pl (prefA_push l x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_push, H.szl]; omega
  · rw [Array.size_push, Array.size_push, H.sz1]; omega
  · rw [Array.size_push, Array.size_push, H.sz0]; omega
  · rw [Array.size_push, Array.size_push, H.szr]; omega
  · rw [Array.size_push, Array.size_push, H.szn]; omega
  · intro j hj1 hj2
    rw [Array.size_push] at hj2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj | rfl
    · rw [pushA_lt l x j hj]
      exact List.mem_append_left _ (H.lab j hj1 hj)
    · rw [pushA_eq]
      exact List.mem_append_right _ (List.mem_singleton_self x)
  · intro j hj1 hj2
    rw [Array.size_push] at hj2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj | rfl
    · rw [pushA_lt l x j hj]
      exact enL_pref hpk (by rw [H.sz1]; omega) (by rw [H.sz0]; omega) (by rw [H.szr]; omega) (by rw [H.szn]; omega)
        (H.enl j hj1 hj)
    · rw [pushA_eq, ← H.sz1]
      exact enL_push P k1 k0 kr kn cf (c x) hcf h01 hr1 hn1
  · intro w
    have e1 : ((List.range' l0.size cnt).map fun j => c (l.push x)[j]! * w (l.push x)[j]!) =
        (List.range' l0.size cnt).map fun j => c l[j]! * w l[j]! := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range'_1] at hj
      rw [pushA_lt l x j (by rw [H.szl]; omega)]
    rw [List.range'_1_concat, List.map_append, List.sum_append, e1, H.sum w, ← H.szl]
    unfold TvG
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pushA_eq, if_pos hx]

theorem ti_skip {P off : ℕ} {cond : ℕ → Bool} {c : ℕ → ℝ} {k10 k00 kr0 : Array ℕ} {kn0 : Array Bool} {l0 : Array ℕ}
    {xs : List ℕ} {cm : CM} {k1 k0 kr : Array ℕ} {kn : Array Bool} {l : Array ℕ} {cnt : ℕ}
    (H : TI P off cond c k10 k00 kr0 kn0 l0 xs cm k1 k0 kr kn l cnt) (cm' : CM) (hci : CI cm') (x : ℕ)
    (hz : cond x = true → c x = 0) : TI P off cond c k10 k00 kr0 kn0 l0 (xs ++ [x]) cm' k1 k0 kr kn l cnt := by
  refine ⟨hci, H.pk, H.pl, H.szl, H.sz1, H.sz0, H.szr, H.szn, fun j hj1 hj2 => List.mem_append_left _ (H.lab j hj1 hj2),
    H.enl, ?_⟩
  intro w
  rw [H.sum w]
  unfold TvG
  rw [List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases hc : cond x = true
  · rw [if_pos hc, hz hc, zero_mul, add_zero]
  · rw [if_neg hc, add_zero]

theorem tupStepG_skip (neg : Bool) (g1 g2 : ℕ → ℤ × ℤ) (cond : ℕ → Bool) (key : ℕ → ℕ) (sx : ℕ → ℤ × ℤ) (P : ℕ)
    (s : St7) (x : ℕ) (h : ¬cond x = true) : tupStepG neg g1 g2 cond key sx P s x = s := by
  unfold tupStepG
  rw [if_neg h]

theorem tupStepG_hit (neg : Bool) (g1 g2 : ℕ → ℤ × ℤ) (cond : ℕ → Bool) (key : ℕ → ℕ) (sx : ℕ → ℤ × ℤ) (P : ℕ)
    (s : St7) (x : ℕ) (h : cond x = true) (v : ℤ × ℤ) (hk : s.1.get? (key x) = some v) :
    tupStepG neg g1 g2 cond key sx P s x =
      if ((coef3 neg (g1 x) (g2 x) v P 52).1 != 0 || (coef3 neg (g1 x) (g2 x) v P 52).2 != 0) = true then
        pushT s x (coef3 neg (g1 x) (g2 x) v P 52)
      else s := by
  unfold tupStepG
  rw [if_pos h, hk]
  rfl

theorem tupStepG_miss (neg : Bool) (g1 g2 : ℕ → ℤ × ℤ) (cond : ℕ → Bool) (key : ℕ → ℕ) (sx : ℕ → ℤ × ℤ) (P : ℕ)
    (s : St7) (x : ℕ) (h : cond x = true) (hk : s.1.get? (key x) = none) :
    tupStepG neg g1 g2 cond key sx P s x =
      if ((coef3 neg (g1 x) (g2 x) (sx x) P 52).1 != 0 || (coef3 neg (g1 x) (g2 x) (sx x) P 52).2 != 0) = true then
        pushT (s.1.insert (key x) (sx x), s.2) x (coef3 neg (g1 x) (g2 x) (sx x) P 52)
      else (s.1.insert (key x) (sx x), s.2) := by
  unfold tupStepG
  rw [if_pos h, hk]
  rfl

theorem tupStep_spec {P off : ℕ} (hP : P ≤ 156) {neg : Bool} {g1 g2 : ℕ → ℤ × ℤ} {cond : ℕ → Bool} {key : ℕ → ℕ}
    {sx : ℕ → ℤ × ℤ} {G1 G2 : ℕ → ℝ} {s0 : St7} {xs : List ℕ} {s : St7}
    (H : TIs P off cond (cG neg G1 G2 key) s0 xs s) (x : ℕ)
    (hg : cond x = true → EnZ (g1 x) (G1 x) 52 ∧ EnZ (g2 x) (G2 x) 52)
    (hsx : cond x = true → EnZ (sx x) (Vk3 (key x)) 52) :
    TIs P off cond (cG neg G1 G2 key) s0 (xs ++ [x]) (tupStepG neg g1 g2 cond key sx P s x) := by
  obtain ⟨cm, k1, k0, kr, kn, l, cnt⟩ := s
  have HH : TI P off cond (cG neg G1 G2 key) s0.2.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 xs cm k1 k0 kr kn l
    cnt := H
  by_cases hc : cond x = true
  · obtain ⟨hg1, hg2⟩ := hg hc
    rcases hk : cm.get? (key x) with _ | v
    · rw [tupStepG_miss neg g1 g2 cond key sx P (cm, k1, k0, kr, kn, l, cnt) x hc hk]
      have hci : CI (cm.insert (key x) (sx x)) := ci_insert HH.ci _ _ (hsx hc)
      have hcf := coef3_encl neg (g1 x) (g2 x) (sx x) (G1 x) (G2 x) (Vk3 (key x)) P hP hg1 hg2 (hsx hc)
      split_ifs with hkeep
      · exact ti_push HH _ hci x hc _ hcf
      · exact ti_skip HH _ hci x (fun _ => eq_zero_of_encl00 _ _ _ hcf hkeep)
    · rw [tupStepG_hit neg g1 g2 cond key sx P (cm, k1, k0, kr, kn, l, cnt) x hc v hk]
      have hcf := coef3_encl neg (g1 x) (g2 x) v (G1 x) (G2 x) (Vk3 (key x)) P hP hg1 hg2 (HH.ci _ _ hk)
      split_ifs with hkeep
      · exact ti_push HH cm HH.ci x hc _ hcf
      · exact ti_skip HH cm HH.ci x (fun _ => eq_zero_of_encl00 _ _ _ hcf hkeep)
  · rw [tupStepG_skip neg g1 g2 cond key sx P (cm, k1, k0, kr, kn, l, cnt) x hc]
    exact ti_skip HH cm HH.ci x (fun h => absurd h hc)

theorem tupFold_spec {P off : ℕ} (hP : P ≤ 156) {neg : Bool} {g1 g2 : ℕ → ℤ × ℤ} {cond : ℕ → Bool} {key : ℕ → ℕ}
    {sx : ℕ → ℤ × ℤ} {G1 G2 : ℕ → ℝ} {s0 : St7} :
    ∀ (ys xs : List ℕ) (s : St7), (∀ x ∈ ys, cond x = true → EnZ (g1 x) (G1 x) 52 ∧ EnZ (g2 x) (G2 x) 52) →
      (∀ x ∈ ys, cond x = true → EnZ (sx x) (Vk3 (key x)) 52) →
      TIs P off cond (cG neg G1 G2 key) s0 xs s →
      TIs P off cond (cG neg G1 G2 key) s0 (xs ++ ys) (ys.foldl (tupStepG neg g1 g2 cond key sx P) s)
  | [], xs, s, _, _, H => by rw [List.append_nil, List.foldl_nil]; exact H
  | y :: ys, xs, s, hg, hsx, H => by
    rw [List.foldl_cons]
    have H1 := tupStep_spec hP H y (hg y (List.mem_cons_self ..)) (hsx y (List.mem_cons_self ..))
    have H2 := tupFold_spec hP ys (xs ++ [y]) _ (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsx x (List.mem_cons_of_mem _ hx)) H1
    rwa [List.append_assoc, List.singleton_append] at H2

/-- the label fold tf of an entry meets TI from every start with cnt = 0 -/
def TS (P off : ℕ) (cond : ℕ → Bool) (c : ℕ → ℝ) (xs : List ℕ) (tf : St7 → St7) : Prop :=
  ∀ (cm : CM) (k1 k0 kr : Array ℕ) (kn : Array Bool) (l : Array ℕ), CI cm → k1.size = off + l.size →
    k0.size = off + l.size → kr.size = off + l.size → kn.size = off + l.size →
    TIs P off cond c (cm, k1, k0, kr, kn, l, 0) xs (tf (cm, k1, k0, kr, kn, l, 0))

theorem tupFold_TS {P : ℕ} (off : ℕ) (hP : P ≤ 156) (neg : Bool) (g1 g2 : ℕ → ℤ × ℤ) (cond : ℕ → Bool)
    (key : ℕ → ℕ) (sx : ℕ → ℤ × ℤ) (G1 G2 : ℕ → ℝ) (xs : List ℕ)
    (hg : ∀ x ∈ xs, cond x = true → EnZ (g1 x) (G1 x) 52 ∧ EnZ (g2 x) (G2 x) 52)
    (hsx : ∀ x ∈ xs, cond x = true → EnZ (sx x) (Vk3 (key x)) 52) :
    TS P off cond (cG neg G1 G2 key) xs (fun s => xs.foldl (tupStepG neg g1 g2 cond key sx P) s) := by
  intro cm k1 k0 kr kn l hci h1 h0 hr hn
  have H0 : TIs P off cond (cG neg G1 G2 key) (cm, k1, k0, kr, kn, l, 0) [] (cm, k1, k0, kr, kn, l, 0) := by
    unfold TIs
    dsimp only
    refine ⟨hci, prefK_refl _ _ _ _, prefA_refl _, rfl, h1, h0, hr, hn, fun j hj1 hj2 => absurd hj2 (by omega),
      fun j hj1 hj2 => absurd hj2 (by omega), ?_⟩
    intro w
    simp [TvG]
  have := tupFold_spec hP xs [] _ hg hsx H0
  rwa [List.nil_append] at this

/-! ### The entry fold of a row -/

structure EI {α : Type} (P off nC Lv : ℕ) (adm : α → Bool) (col : α → ℕ) (xs : List ℕ) (condP : α → ℕ → Bool)
    (cP : α → ℕ → ℝ) (k10 k00 kr0 : Array ℕ) (kn0 : Array Bool) (i0 q0 l0 : Array ℕ) (K0 : ℕ → ℝ) (ps : List α)
    (cm : CM) (k1 k0 kr : Array ℕ) (kn : Array Bool) (i q l : Array ℕ) : Prop where
  ci : CI cm
  pk : PrefK k10 k00 kr0 kn0 k1 k0 kr kn
  pi : PrefA i0 i
  pq : PrefA q0 q
  pl : PrefA l0 l
  sz1 : k1.size = off + l.size
  sz0 : k0.size = off + l.size
  szr : kr.size = off + l.size
  szn : kn.size = off + l.size
  szq : q.size = i.size + 1
  qmono : ∀ e < i.size, q[e]! ≤ q[e + 1]!
  qlast : q[i.size]! = l.size
  qle : ∀ e < q.size, q[e]! ≤ l.size
  ind : ∀ e < i.size, i[e]! < nC
  lab : ∀ j < l.size, l[j]! ≤ Lv
  sem : ∃ K : ℕ → ℝ, (∀ j < l0.size, K j = K0 j) ∧ (∀ j < l.size, EnL P k1 k0 kr kn (off + j) (K j)) ∧
    ∀ w y : ℕ → ℝ, ((List.range' i0.size (i.size - i0.size)).map fun e => entV q l K w e * y i[e]!).sum =
      (ps.map fun pr => if adm pr = true then TvG xs (condP pr) (cP pr) w * y (col pr) else 0).sum

def EIs {α : Type} (P off nC Lv : ℕ) (adm : α → Bool) (col : α → ℕ) (xs : List ℕ) (condP : α → ℕ → Bool)
    (cP : α → ℕ → ℝ) (s0 : St8) (K0 : ℕ → ℝ) (ps : List α) (s : St8) : Prop :=
  EI P off nC Lv adm col xs condP cP s0.2.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1
    s0.2.2.2.2.2.2.2 K0 ps s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2

theorem entStepG_neg (adm : Bool) (col : ℕ) (tf : St7 → St7) (s : St8) (h : ¬adm = true) :
    entStepG adm col tf s = s := by
  unfold entStepG
  rw [if_neg h]

theorem entStepG_pos (col : ℕ) (tf : St7 → St7) (s : St8) (r : St7)
    (hr : tf (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.2, 0) = r) (hc : r.2.2.2.2.2.2 > 0) :
    entStepG true col tf s = (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, s.2.2.2.2.2.1.push col,
      s.2.2.2.2.2.2.1.push r.2.2.2.2.2.1.size, r.2.2.2.2.2.1) := by
  unfold entStepG
  rw [if_pos rfl]
  dsimp only
  rw [hr, if_pos hc]

theorem entStepG_zero (col : ℕ) (tf : St7 → St7) (s : St8) (r : St7)
    (hr : tf (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.2, 0) = r) (hc : ¬r.2.2.2.2.2.2 > 0) :
    entStepG true col tf s = (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
      r.2.2.2.2.2.1) := by
  unfold entStepG
  rw [if_pos rfl]
  dsimp only
  rw [hr, if_neg hc]

theorem entStep_spec {α : Type} {P off nC Lv : ℕ} {adm : α → Bool} {col : α → ℕ} {xs : List ℕ}
    {condP : α → ℕ → Bool} {cP : α → ℕ → ℝ} {s0 : St8} {K0 : ℕ → ℝ} {ps : List α} {s : St8}
    (H : EIs P off nC Lv adm col xs condP cP s0 K0 ps s) (pr : α) (tf : St7 → St7)
    (hxs : ∀ x ∈ xs, x ≤ Lv) (hcol : adm pr = true → col pr < nC)
    (hTS : adm pr = true → TS P off (condP pr) (cP pr) xs tf) :
    EIs P off nC Lv adm col xs condP cP s0 K0 (ps ++ [pr]) (entStepG (adm pr) (col pr) tf s) := by
  obtain ⟨cm, k1, k0, kr, kn, i, q, l⟩ := s
  have HH : EI P off nC Lv adm col xs condP cP s0.2.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1
    s0.2.2.2.2.2.2.2 K0 ps cm k1 k0 kr kn i q l := H
  obtain ⟨K, hK0, hKe, hKs⟩ := HH.sem
  by_cases ha : adm pr = true
  · have HT := hTS ha cm k1 k0 kr kn l HH.ci HH.sz1 HH.sz0 HH.szr HH.szn
    rcases hr : tf (cm, k1, k0, kr, kn, l, 0) with ⟨cm', k1', k0', kr', kn', l', cnt'⟩
    rw [hr] at HT
    have T : TI P off (condP pr) (cP pr) k1 k0 kr kn l xs cm' k1' k0' kr' kn' l' cnt' := HT
    have hll : l.size ≤ l'.size := T.pl.1
    have hKl : ∀ j < l.size, EnL P k1' k0' kr' kn' (off + j) (K j) := fun j hj =>
      enL_pref T.pk (by rw [HH.sz1]; omega) (by rw [HH.sz0]; omega) (by rw [HH.szr]; omega) (by rw [HH.szn]; omega)
        (hKe j hj)
    rw [ha]
    by_cases hpos : cnt' > 0
    · rw [entStepG_pos (col pr) tf (cm, k1, k0, kr, kn, i, q, l) _ hr hpos]
      unfold EIs
      dsimp only
      refine ⟨T.ci, prefK_trans HH.pk T.pk, prefA_trans HH.pi (prefA_push i _), prefA_trans HH.pq (prefA_push q _),
        prefA_trans HH.pl T.pl, T.sz1, T.sz0, T.szr, T.szn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Array.size_push, HH.szq]
      · intro e he
        rw [Array.size_push] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he' | rfl
        · rw [pushA_lt q _ e (by rw [HH.szq]; omega), pushA_lt q _ (e + 1) (by rw [HH.szq]; omega)]
          exact HH.qmono e he'
        · have e2 : (q.push l'.size)[i.size + 1]! = l'.size := by rw [← HH.szq]; exact pushA_eq _ _
          rw [pushA_lt q _ i.size (by rw [HH.szq]; omega), HH.qlast, e2]
          exact hll
      · rw [Array.size_push, ← HH.szq, pushA_eq]
      · intro e he
        rw [Array.size_push] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he' | rfl
        · rw [pushA_lt q _ e he']
          exact (HH.qle e he').trans hll
        · rw [pushA_eq]
      · intro e he
        rw [Array.size_push] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he' | rfl
        · rw [pushA_lt i _ e he']
          exact HH.ind e he'
        · rw [pushA_eq]
          exact hcol ha
      · intro j hj
        by_cases hjl : j < l.size
        · rw [T.pl.2 j hjl]
          exact HH.lab j hjl
        · exact hxs _ (T.lab j (by omega) hj)
      · refine ⟨fun j => if j < l.size then K j else cP pr l'[j]!, ?_, ?_, ?_⟩
        · intro j hj
          have hj' : j < l.size := lt_of_lt_of_le hj HH.pl.1
          simp only [if_pos hj']
          exact hK0 j hj
        · intro j hj
          by_cases hjl : j < l.size
          · simp only [if_pos hjl]
            exact hKl j hjl
          · simp only [if_neg hjl]
            exact T.enl j (by omega) hj
        · intro w y
          rw [Array.size_push, G2S4a.L53.sum_range'_succ _ _ _ HH.pi.1, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_pos ha]
          congr 1
          · rw [← hKs w y]
            congr 1
            apply List.map_congr_left
            intro e he
            rw [List.mem_range'_1] at he
            rw [entV_ext (prefA_push q _) T.pl (fun j hj => if_pos hj) (by rw [HH.szq]; omega)
              (HH.qle (e + 1) (by rw [HH.szq]; omega)) w, pushA_lt i _ e (by omega)]
          · rw [pushA_eq]
            congr 1
            unfold entV
            have e1 : (q.push l'.size)[i.size]! = l.size := by
              rw [pushA_lt q _ i.size (by rw [HH.szq]; omega), HH.qlast]
            have e2 : (q.push l'.size)[i.size + 1]! = l'.size := by rw [← HH.szq]; exact pushA_eq _ _
            have e3 : l'.size - l.size = cnt' := by rw [T.szl]; omega
            rw [e1, e2, e3, ← T.sum w]
            congr 1
            apply List.map_congr_left
            intro j hj
            rw [List.mem_range'_1] at hj
            simp only [if_neg (show ¬j < l.size by omega)]
    · rw [entStepG_zero (col pr) tf (cm, k1, k0, kr, kn, i, q, l) _ hr hpos]
      unfold EIs
      dsimp only
      have hc0 : cnt' = 0 := by omega
      have hl' : l'.size = l.size := by rw [T.szl, hc0, Nat.add_zero]
      refine ⟨T.ci, prefK_trans HH.pk T.pk, HH.pi, HH.pq, prefA_trans HH.pl T.pl, T.sz1, T.sz0, T.szr, T.szn, HH.szq,
        HH.qmono, by rw [hl']; exact HH.qlast, fun e he => by rw [hl']; exact HH.qle e he, HH.ind, ?_, ?_⟩
      · intro j hj
        rw [hl'] at hj
        rw [T.pl.2 j hj]
        exact HH.lab j hj
      · refine ⟨K, hK0, fun j hj => hKl j (by rw [hl'] at hj; exact hj), ?_⟩
        intro w y
        have hT0 : TvG xs (condP pr) (cP pr) w = 0 := by rw [← T.sum w, hc0]; simp
        rw [List.map_append, List.sum_append, ← hKs w y]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_pos ha, hT0, zero_mul]
        congr 1
        apply List.map_congr_left
        intro e he
        rw [List.mem_range'_1] at he
        rw [entV_ext (prefA_refl q) T.pl (fun j _ => rfl) (by rw [HH.szq]; omega)
          (HH.qle (e + 1) (by rw [HH.szq]; omega)) w]
  · rw [entStepG_neg (adm pr) (col pr) tf _ ha]
    unfold EIs
    dsimp only
    refine ⟨HH.ci, HH.pk, HH.pi, HH.pq, HH.pl, HH.sz1, HH.sz0, HH.szr, HH.szn, HH.szq, HH.qmono, HH.qlast, HH.qle,
      HH.ind, HH.lab, K, hK0, hKe, ?_⟩
    intro w y
    rw [hKs w y, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_neg ha]

theorem entFold_spec {α : Type} {P off nC Lv : ℕ} {adm : α → Bool} {col : α → ℕ} {xs : List ℕ}
    {condP : α → ℕ → Bool} {cP : α → ℕ → ℝ} (tfP : α → St7 → St7) {s0 : St8} {K0 : ℕ → ℝ}
    (hxs : ∀ x ∈ xs, x ≤ Lv) :
    ∀ (prs ps : List α) (s : St8),
      (∀ pr ∈ prs, (adm pr = true → col pr < nC) ∧ (adm pr = true → TS P off (condP pr) (cP pr) xs (tfP pr))) →
      EIs P off nC Lv adm col xs condP cP s0 K0 ps s →
      EIs P off nC Lv adm col xs condP cP s0 K0 (ps ++ prs)
        (prs.foldl (fun s pr => entStepG (adm pr) (col pr) (tfP pr) s) s)
  | [], ps, s, _, H => by rw [List.append_nil, List.foldl_nil]; exact H
  | pr :: prs, ps, s, hpr, H => by
    rw [List.foldl_cons]
    have H1 := entStep_spec H pr (tfP pr) hxs (hpr pr (List.mem_cons_self ..)).1 (hpr pr (List.mem_cons_self ..)).2
    have H2 := entFold_spec tfP hxs prs (ps ++ [pr]) _ (fun pr' h' => hpr pr' (List.mem_cons_of_mem _ h')) H1
    rwa [List.append_assoc, List.singleton_append] at H2

/-! ### The row fold -/

structure RI {β : Type} [Inhabited β] (P off nC Lv : ℕ) (Rv : β → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (k10 k00 kr0 : Array ℕ)
    (kn0 : Array Bool) (H : List β) (cm : CM) (k1 k0 kr : Array ℕ) (kn : Array Bool) (p i q l : Array ℕ) : Prop where
  ci : CI cm
  pk : PrefK k10 k00 kr0 kn0 k1 k0 kr kn
  sz1 : k1.size = off + l.size
  sz0 : k0.size = off + l.size
  szr : kr.size = off + l.size
  szn : kn.size = off + l.size
  szp : p.size = H.length + 1
  p0 : p[0]! = 0
  pmono : ∀ r < H.length, p[r]! ≤ p[r + 1]!
  plast : p[H.length]! = i.size
  ple : ∀ r < p.size, p[r]! ≤ i.size
  szq : q.size = i.size + 1
  qmono : ∀ e < i.size, q[e]! ≤ q[e + 1]!
  qlast : q[i.size]! = l.size
  qle : ∀ e < q.size, q[e]! ≤ l.size
  ind : ∀ e < i.size, i[e]! < nC
  lab : ∀ j < l.size, l[j]! ≤ Lv
  sem : ∃ K : ℕ → ℝ, (∀ j < l.size, EnL P k1 k0 kr kn (off + j) (K j)) ∧
    ∀ r < H.length, ∀ w y : ℕ → ℝ, rowV p i q l K w y r = Rv H[r]! w y

def RIs {β : Type} [Inhabited β] (P off nC Lv : ℕ) (Rv : β → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (k10 k00 kr0 : Array ℕ)
    (kn0 : Array Bool) (H : List β) (s : St9) : Prop :=
  RI P off nC Lv Rv k10 k00 kr0 kn0 H s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1
    s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2

theorem rowStep_spec {α β : Type} [Inhabited β] {P off nC Lv : ℕ} {Rv : β → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    {k10 k00 kr0 : Array ℕ} {kn0 : Array Bool} {H : List β} {s : St9}
    (HR : RIs P off nC Lv Rv k10 k00 kr0 kn0 H s) (hk : β) (prs : List α) (adm : α → Bool) (col : α → ℕ)
    (xs : List ℕ) (condP : α → ℕ → Bool) (cP : α → ℕ → ℝ) (tfP : α → St7 → St7) (hxs : ∀ x ∈ xs, x ≤ Lv)
    (hpr : ∀ pr ∈ prs, (adm pr = true → col pr < nC) ∧ (adm pr = true → TS P off (condP pr) (cP pr) xs (tfP pr)))
    (hRv : ∀ w y : ℕ → ℝ, Rv hk w y =
      (prs.map fun pr => if adm pr = true then TvG xs (condP pr) (cP pr) w * y (col pr) else 0).sum) :
    RIs P off nC Lv Rv k10 k00 kr0 kn0 (H ++ [hk])
      (rowStepG (fun s8 => prs.foldl (fun s pr => entStepG (adm pr) (col pr) (tfP pr) s) s8) s) := by
  obtain ⟨cm, k1, k0, kr, kn, p, i, q, l⟩ := s
  have HH : RI P off nC Lv Rv k10 k00 kr0 kn0 H cm k1 k0 kr kn p i q l := HR
  obtain ⟨K, hKe, hKs⟩ := HH.sem
  have E0 : EIs P off nC Lv adm col xs condP cP (cm, k1, k0, kr, kn, i, q, l) K [] (cm, k1, k0, kr, kn, i, q, l) := by
    unfold EIs
    dsimp only
    refine ⟨HH.ci, prefK_refl _ _ _ _, prefA_refl _, prefA_refl _, prefA_refl _, HH.sz1, HH.sz0, HH.szr, HH.szn,
      HH.szq, HH.qmono, HH.qlast, HH.qle, HH.ind, HH.lab, K, fun _ _ => rfl, hKe, ?_⟩
    intro w y
    simp
  have E1 := entFold_spec tfP hxs prs [] _ hpr E0
  rw [List.nil_append] at E1
  unfold rowStepG
  dsimp only
  generalize prs.foldl (fun s pr => entStepG (adm pr) (col pr) (tfP pr) s) (cm, k1, k0, kr, kn, i, q, l) = r at E1 ⊢
  obtain ⟨cm', k1', k0', kr', kn', i', q', l'⟩ := r
  have E : EI P off nC Lv adm col xs condP cP k1 k0 kr kn i q l K prs cm' k1' k0' kr' kn' i' q' l' := E1
  obtain ⟨K', hK'0, hK'e, hK's⟩ := E.sem
  unfold RIs
  dsimp only
  have hii : i.size ≤ i'.size := E.pi.1
  refine ⟨E.ci, prefK_trans HH.pk E.pk, E.sz1, E.sz0, E.szr, E.szn, ?_, ?_, ?_, ?_, ?_, E.szq, E.qmono, E.qlast, E.qle,
    E.ind, E.lab, K', hK'e, ?_⟩
  · simp only [Array.size_push, HH.szp, List.length_append, List.length_singleton]
  · rw [pushA_lt p _ 0 (by rw [HH.szp]; omega)]
    exact HH.p0
  · intro r hr
    rw [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
    · rw [pushA_lt p _ r (by rw [HH.szp]; omega), pushA_lt p _ (r + 1) (by rw [HH.szp]; omega)]
      exact HH.pmono r hr'
    · have e2 : (p.push i'.size)[H.length + 1]! = i'.size := by rw [← HH.szp]; exact pushA_eq _ _
      rw [pushA_lt p _ H.length (by rw [HH.szp]; omega), HH.plast, e2]
      exact hii
  · rw [List.length_append, List.length_singleton, ← HH.szp, pushA_eq]
  · intro r hr
    rw [Array.size_push] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
    · rw [pushA_lt p _ r hr']
      exact (HH.ple r hr').trans hii
    · rw [pushA_eq]
  · intro r hr w y
    rw [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
    · rw [G2S4a.L53.lget_append_lt H hk r hr', ← hKs r hr' w y]
      exact rowV_ext (prefA_push p _) E.pi E.pq E.pl hK'0 HH.szq HH.qle HH.ple (by rw [HH.szp]; omega) w y
    · rw [G2S4a.L53.lget_append_eq, hRv w y, ← hK's w y]
      unfold rowV
      have e1 : (p.push i'.size)[H.length]! = i.size := by
        rw [pushA_lt p _ H.length (by rw [HH.szp]; omega), HH.plast]
      have e2 : (p.push i'.size)[H.length + 1]! = i'.size := by rw [← HH.szp]; exact pushA_eq _ _
      rw [e1, e2]

end G2Num.L53x
