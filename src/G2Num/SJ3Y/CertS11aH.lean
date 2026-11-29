/- patched from CertS11aH.lean f99347a5 with (0 replacements) -/
/- generated from G2Num.SJ4.CertS11aH 97ff0f5c (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS11a.lean dc3c6161 -/
/- patched from CertS11a.lean adeadf5a with (6 replacements) -/
/- generated (mode s8b2sj4b) from CertS11a.lean 15770566 -/
/-
G2NumX.CertS11a (kernel-only): infrastructure for stage 11 of cert_of_verdict, core 5c, model 4.
- verdict_inner: the verdict's checks inside its matches (ok2/ok3/ok4, wF0, wpp, wsame > 0, m0 ≤ 1, negc = 0, the (C6) result) at the
  iterates, class data and deep fold of the statement;
- cover: every edge type and distance has its class in the final data (findCOf finds it), from clsOf, data0Of (mapM), data1Of
  and dataFOf (which keep typ and pos);
- pairLoop_rec: the pair loop's aggregates bound every ordered pair of classes (wF0 ≤ F0, wpp ≤ pp on opposite pairs, wsame ≤
  base on same-side pairs, m ≤ m0);
- mLoop_exit: a (C5) m-loop that stops before its bound stops at a dominance index (base > 0, umul q55 ra^m + umul AA rb^m < base).
-/
import G2Num.SJ3Y.CertS14H
import G2SJ.MirW4H3Y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### the inner checks of the verdict -/

theorem verdict_inner {iv : IvData} (hv : verdictOfB iv = true) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (h0 : data0Of iv s = some data0) {etav av amv : Int}
    (hd : deepFoldOf iv s data0 = some (etav, av, amv)) :
    ok2Of (ctxOf iv) (dataFOf iv s data0 etav av amv) = true ∧ ok3Of iv (ctxOf iv) (dataFOf iv s data0 etav av amv) = true ∧
      ok4Of (ctxOf iv) (dataFOf iv s data0 etav av amv) = true ∧
      0 < (pairLoopOf iv s (dataFOf iv s data0 etav av amv)).1 ∧
      0 < (pairLoopOf iv s (dataFOf iv s data0 etav av amv)).2.1 ∧
      0 < (pairLoopOf iv s (dataFOf iv s data0 etav av amv)).2.2.1 ∧
      (pairLoopOf iv s (dataFOf iv s data0 etav av amv)).2.2.2.1 ≤ 1 ∧
      negcOf iv s data0 = 0 ∧
      ∃ c6ok : Bool, c6Of iv s data0 (dataFOf iv s data0 etav av amv) etav av amv
          (pairLoopOf iv s (dataFOf iv s data0 etav av amv)).2.2.2.2 = some c6ok ∧
        ((pairLoopOf iv s (dataFOf iv s data0 etav av amv)).2.2.2.1 = 0 ∨ c6ok = true) := by
  unfold verdictOfB at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := hv
  split at hm
  · exact absurd hm Bool.false_ne_true
  · rename_i s' hs'
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    split at hm
    · exact absurd hm Bool.false_ne_true
    · rename_i d0 h0'
      obtain rfl : d0 = data0 := Option.some.inj (h0'.symm.trans h0)
      simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · rename_i e a am hd'
        have hd2 := hd'.symm.trans hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd2
        obtain ⟨rfl, rfl, rfl⟩ := hd2
        simp only [Bool.and_eq_true] at hm
        obtain ⟨_, hm⟩ := hm
        split at hm
        · exact absurd hm Bool.false_ne_true
        · rename_i c6ok hc6
          simp only [Bool.and_eq_true] at hm
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsg⟩, hpp⟩, hF0⟩, hsm⟩, hc⟩, hng⟩, _⟩, hm1⟩, _⟩ := hm
          rw [decide_eq_true_eq] at hpp hF0 hsm hm1
          rw [beq_iff_eq] at hng
          obtain ⟨h2, h3, h4⟩ := signsOk_parts iv _ hsg
          refine ⟨h2, h3, h4, hF0, hpp, hsm, hm1, hng, c6ok, hc6, ?_⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at hc
          exact hc

/-! ### every edge type and distance has its class -/

theorem list_mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | x :: l, l', h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        simp [hx, hl] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨b, List.mem_cons_self, hx⟩
        · obtain ⟨b', hb', hfb⟩ := list_mapM_mem hl a ha'
          exact ⟨b', List.mem_cons_of_mem _ hb', hfb⟩

theorem array_mapM_mem {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β} (h : xs.mapM f = some ys) :
    ∀ a ∈ xs, ∃ b ∈ ys, f a = some b := by
  rw [Array.mapM_eq_mapM_toList] at h
  intro a ha
  cases hl : xs.toList.mapM f with
  | none => simp [hl] at h
  | some l' =>
    rw [hl] at h
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨b, hb, hfb⟩ := list_mapM_mem hl a (Array.mem_def.mp ha)
    exact ⟨b, List.mem_toArray.mpr hb, hfb⟩

theorem classDataOf_typ {iv : IvData} {s : ItSt} {cl : ℕ × ℕ × VT × VT} {x : CData}
    (h : classDataOf iv s cl = some x) : x.typ = cl.1 ∧ x.pos = cl.2.1 := by
  obtain ⟨typ, pos, L1, LE⟩ := cl
  unfold classDataOf classDataS at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩



theorem clsOf_mem (iv : IvData) (s : ItSt) (ty : EType) (i : ℕ) :
    ∃ cl ∈ clsOf iv s, cl.1 = typOf ty ∧ cl.2.1 = posOf iv ty i := by
  unfold clsOf clsS
  have hII : (s0Of iv).II = iv.II := rfl
  have hpos : posOf iv ty i ≤ iv.II + 1 := min_le_right _ _
  rw [hII]
  cases ty with
  | t =>
    refine ⟨(0, posOf iv .t i, s.1[posOf iv .t i]!, vdm (ctxOf iv) (rtOf iv)[0]! s.1[posOf iv .t i]!), ?_, rfl, rfl⟩
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact Or.inl ⟨0, by omega, posOf iv .t i, ⟨by omega, by omega⟩, rfl⟩
  | h =>
    refine ⟨(1, posOf iv .h i, s.1[posOf iv .h i]!, vdm (ctxOf iv) (rtOf iv)[1]! s.1[posOf iv .h i]!), ?_, rfl, rfl⟩
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact Or.inl ⟨1, by omega, posOf iv .h i, ⟨by omega, by omega⟩, rfl⟩
  | bb =>
    refine ⟨(2, posOf iv .bb i, s.1[posOf iv .bb i]!, vdm (ctxOf iv) (rtOf iv)[2]! s.1[posOf iv .bb i]!), ?_, rfl, rfl⟩
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact Or.inl ⟨2, by omega, posOf iv .bb i, ⟨by omega, by omega⟩, rfl⟩
  | a =>
    have h1 : 1 ≤ posOf iv .a i := by
      unfold posOf pos; simp only [EType.isHor, Bool.false_eq_true, if_false]; omega
    refine ⟨(3, posOf iv .a i, s.1[posOf iv .a i]!, vsmul (ctxOf iv) s.2.1[posOf iv .a i]! ((s.2.2.2[posOf iv .a i - 1]!)[1]!)),
      ?_, rfl, rfl⟩
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact Or.inr ⟨((3 : ℕ), (1 : ℕ)), by simp, posOf iv .a i, ⟨h1, by omega⟩, rfl⟩
  | b =>
    have h1 : 1 ≤ posOf iv .b i := by
      unfold posOf pos; simp only [EType.isHor, Bool.false_eq_true, if_false]; omega
    refine ⟨(4, posOf iv .b i, s.1[posOf iv .b i]!, vsmul (ctxOf iv) s.2.1[posOf iv .b i]! ((s.2.2.2[posOf iv .b i - 1]!)[2]!)),
      ?_, rfl, rfl⟩
    simp only [List.mem_toArray, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact Or.inr ⟨((4 : ℕ), (2 : ℕ)), by simp, posOf iv .b i, ⟨h1, by omega⟩, rfl⟩

theorem dataF_of_data0 {iv : IvData} {s : ItSt} {data0 : Array CData} {etav av amv : Int} {x : CData}
    (hx : x ∈ data0) : ∃ y ∈ dataFOf iv s data0 etav av amv, y.typ = x.typ ∧ y.pos = x.pos := by
  unfold dataFOf dataFS
  exact ⟨_, Array.mem_map.mpr ⟨_, Array.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl, rfl⟩

theorem findC_spec {data : Array CData} {typ pos : ℕ} (h : ∃ y ∈ data, y.typ = typ ∧ y.pos = pos) :
    findCOf data typ pos ∈ data ∧ (findCOf data typ pos).typ = typ ∧ (findCOf data typ pos).pos = pos := by
  obtain ⟨y, hy, ht, hp⟩ := h
  have hsome : (data.find? (fun d => d.typ == typ && d.pos == pos)).isSome := by
    rw [Array.find?_isSome]; exact ⟨y, hy, by simp [ht, hp]⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
  have hzp := Array.find?_some hz
  have hzm := Array.mem_of_find?_eq_some hz
  unfold findCOf
  rw [hz]
  simp only [Option.getD_some]
  simp only [Bool.and_eq_true, beq_iff_eq] at hzp
  exact ⟨hzm, hzp.1, hzp.2⟩

/-- **coverage**: the class of every edge type and distance is in the final data -/
theorem cover {iv : IvData} {s : ItSt} {data0 : Array CData} (h0 : data0Of iv s = some data0) (etav av amv : Int)
    (ty : EType) (i : ℕ) :
    findCOf (dataFOf iv s data0 etav av amv) (typOf ty) (posOf iv ty i) ∈ dataFOf iv s data0 etav av amv ∧
      (findCOf (dataFOf iv s data0 etav av amv) (typOf ty) (posOf iv ty i)).typ = typOf ty ∧
      (findCOf (dataFOf iv s data0 etav av amv) (typOf ty) (posOf iv ty i)).pos = posOf iv ty i := by
  apply findC_spec
  obtain ⟨cl, hcl, h1, h2⟩ := clsOf_mem iv s ty i
  obtain ⟨x, hx, hfx⟩ := array_mapM_mem h0 cl hcl
  obtain ⟨hxt, hxp⟩ := classDataOf_typ hfx
  obtain ⟨y, hy, hyt, hyp⟩ := dataF_of_data0 (iv := iv) (s := s) (etav := etav) (av := av) (amv := amv) hx
  exact ⟨y, hy, by rw [hyt, hxt, h1], by rw [hyp, hxp, h2]⟩

/-! ### the pair loop -/

abbrev PAcc := Int × Int × Int × ℕ × Array (ℕ × ℕ × ℕ)

/-- b comes after a: the minima did not grow, the maximum did not shrink -/
def accLe (a b : PAcc) : Prop := b.1 ≤ a.1 ∧ b.2.1 ≤ a.2.1 ∧ b.2.2.1 ≤ a.2.2.1 ∧ a.2.2.2.1 ≤ b.2.2.2.1

theorem accLe_refl (a : PAcc) : accLe a a := ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩

theorem accLe_trans (a b c : PAcc) (h1 : accLe a b) (h2 : accLe b c) : accLe a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- the pair pr is recorded in the aggregates a -/
def recd (pr : PairRes) (a : PAcc) : Prop :=
  (pr.opp = true → a.1 ≤ pr.F0 ∧ a.2.1 ≤ pr.pp) ∧ (pr.opp = false → a.2.2.1 ≤ pr.base) ∧ pr.m ≤ a.2.2.2.1

theorem recd_mono {pr : PairRes} {a b : PAcc} (h : recd pr a) (hab : accLe a b) : recd pr b :=
  ⟨fun ho => ⟨hab.1.trans (h.1 ho).1, hab.2.1.trans (h.1 ho).2⟩, fun ho => hab.2.2.1.trans (h.2.1 ho),
    h.2.2.trans hab.2.2.2⟩

theorem foldl_mono {α β : Type} (f : α → β → α) (R : α → α → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hf : ∀ a b, R a (f a b)) :
    ∀ (l : List β) (a : α), R a (l.foldl f a)
  | [], a => hrefl a
  | b :: l, a => htrans _ _ _ (hf a b) (foldl_mono f R hrefl htrans hf l (f a b))

theorem foldl_mem {α β : Type} (f : α → β → α) (R : α → α → Prop) (P : β → α → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hf : ∀ a b, R a (f a b)) (hP : ∀ a b, P b (f a b))
    (hPR : ∀ b a a', P b a → R a a' → P b a') :
    ∀ (l : List β) (a : α), ∀ b ∈ l, P b (l.foldl f a)
  | [], _, b, hb => absurd hb List.not_mem_nil
  | c :: l, a, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hPR _ _ _ (hP a b) (foldl_mono f R hrefl htrans hf l (f a b))
    · exact foldl_mem f R P hrefl htrans hf hP hPR l (f a c) b hb'

/-- **the pair loop records every ordered pair of classes** -/
theorem pairLoop_rec (iv : IvData) (s : ItSt) (data : Array CData) {iX iY : ℕ} (hX : iX < data.size)
    (hY : iY < data.size) : recd (pairOf iv s data data[iX]! data[iY]!) (pairLoopOf iv s data) := by
  have hstep : ∀ (jX : ℕ) (a : PAcc) (jY : ℕ),
      accLe a (let pr := pairOf iv s data data[jX]! data[jY]!
        let (wF0, wpp, wsame, m0, need) := a
        let wF0 := if pr.opp then min wF0 pr.F0 else wF0
        let wpp := if pr.opp then min wpp pr.pp else wpp
        let wsame := if pr.opp then wsame else min wsame pr.base
        (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (jX, jY, if pr.base > 0 then pr.m else 99) else need)) ∧
      recd (pairOf iv s data data[jX]! data[jY]!) (let pr := pairOf iv s data data[jX]! data[jY]!
        let (wF0, wpp, wsame, m0, need) := a
        let wF0 := if pr.opp then min wF0 pr.F0 else wF0
        let wpp := if pr.opp then min wpp pr.pp else wpp
        let wsame := if pr.opp then wsame else min wsame pr.base
        (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (jX, jY, if pr.base > 0 then pr.m else 99) else need)) := by
    intro jX a jY
    obtain ⟨w1, w2, w3, w4, w5⟩ := a
    cases ho : (pairOf iv s data data[jX]! data[jY]!).opp
    · simp only [ho, Bool.false_eq_true, if_false, accLe, recd]
      exact ⟨⟨le_refl _, le_refl _, min_le_left _ _, le_max_left _ _⟩, fun h => absurd h (by simp),
        fun _ => min_le_right _ _, le_max_right _ _⟩
    · simp only [ho, if_true, accLe, recd]
      exact ⟨⟨min_le_left _ _, min_le_left _ _, le_refl _, le_max_left _ _⟩,
        fun _ => ⟨min_le_right _ _, min_le_right _ _⟩, fun h => absurd h (by simp), le_max_right _ _⟩
  unfold pairLoopOf
  refine foldl_mem _ accLe (fun jX a => ∀ jY < data.size, recd (pairOf iv s data data[jX]! data[jY]!) a)
    accLe_refl accLe_trans ?_ ?_ ?_ _ _ iX (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩) iY hY
  · intro a jX
    exact foldl_mono _ accLe accLe_refl accLe_trans (fun a jY => (hstep jX a jY).1) _ _
  · intro a jX jY hjY
    exact foldl_mem _ accLe (fun jY a => recd (pairOf iv s data data[jX]! data[jY]!) a) accLe_refl accLe_trans
      (fun a jY => (hstep jX a jY).1) (fun a jY => (hstep jX a jY).2) (fun _ _ _ h hR => recd_mono h hR) _ _ jY
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
  · intro jX a a' hP hR jY hjY
    exact recd_mono (hP jY hjY) hR

/-! ### the m-loop of (C5) -/

/-- the powers the m-loop computes: a, umul a r, umul (umul a r) r, ... -/
def upow (a r : ℤ) : ℕ → ℤ
  | 0 => a
  | k + 1 => umul (upow a r k) r

theorem upow_shift (a r : ℤ) : ∀ k, upow (umul a r) r k = upow a r (k + 1)
  | 0 => rfl
  | k + 1 => by
    show umul (upow (umul a r) r k) r = umul (upow a r (k + 1)) r
    rw [upow_shift a r k]

theorem mLoop_exit (base q55 AA ra rb : ℤ) : ∀ (n : ℕ) (pa pb : ℤ) (m : ℕ),
    mLoopC base q55 AA ra rb n pa pb m < m + n →
    ∃ k, mLoopC base q55 AA ra rb n pa pb m = m + k ∧ 0 < base ∧
      umul q55 (upow pa ra k) + umul AA (upow pb rb k) < base
  | 0, pa, pb, m, h => by
    rw [mLoopC] at h; omega
  | n + 1, pa, pb, m, h => by
    rw [mLoopC] at h ⊢
    split at h
    · rename_i hc
      rw [if_pos hc]
      obtain ⟨k, hk, hb, hlt⟩ := mLoop_exit base q55 AA ra rb n (umul pa ra) (umul pb rb) (m + 1) (by omega)
      refine ⟨k + 1, by rw [hk]; omega, hb, ?_⟩
      rw [← upow_shift, ← upow_shift]
      exact hlt
    · rename_i hc
      rw [if_neg hc]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hc
      exact ⟨0, rfl, hc.1, hc.2⟩

end G2Num.CertSJ3Y.P14
