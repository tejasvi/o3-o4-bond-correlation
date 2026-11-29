/-
G2S4a.L53Vd (kernel-only; L5.3 for the small-J N = 4 structure, part d;. The label-loop invariants of
L53d with the label bound Lv ≤ 2L in place of 2L (TIc, TIs, tic_*, gg_push and the class-map lemmas are L53d's, generic in
the bound). Text from L53d by.
-/
import G2S4a.L53Vc

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS G2Num.SixJ

/-! ### The A2 label loop -/

theorem tupStep2_specV {L Lv P tp hp bbp bb g : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L)
    (hbb : bb ≤ L) (hg : g ≤ 2 * L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} {xs : List ℕ} {s : St6}
    (H : TIs P Lv (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 xs s) (x : ℕ) (hx : x ≤ Lv) :
    TIs P Lv (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 (xs ++ [x])
      (tupStep2 L P tp hp bbp bb g s x) := by
  obtain ⟨cm, clo, chi, l, cs, cnt⟩ := s
  have hkey : Vk (canonKey tp hp bbp x bb g) = sixjSq tp hp bbp x bb g :=
    Vk_canonKey _ _ _ _ _ _ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hv := sixjSqP_eq L P tp hp bbp x bb g (by omega)
  rw [← hkey] at hv
  have hV : G2Num.Link.sixjSqR tp hp bbp x bb g = (Vk (canonKey tp hp bbp x bb g) : ℝ) := by
    unfold G2Num.Link.sixjSqR
    rw [hkey]
  have hV0 : ⌈Vk (canonKey tp hp bbp x bb g) * 2 ^ P⌉₊ = 0 → G2Num.Link.sixjSqR tp hp bbp x bb g = 0 := fun h0 => by
    rw [hV, Vk_eq_zero_of_ceil h0, Rat.cast_zero]
  have hc : TIc P Lv (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 xs cm clo chi l cs cnt := H
  have hM : MapInv P cm clo chi := hc.map
  unfold tupStep2 TIs
  dsimp only
  by_cases hadm : (admB x hp g && admB x bb bbp) = true
  · rw [if_pos hadm, Std.HashMap.get?_eq_getElem?]
    rcases hk : cm[canonKey tp hp bbp x bb g]? with _ | ci
    · simp only [Option.elim, hv]
      have hpush : (chi.push ⌈Vk (canonKey tp hp bbp x bb g) * 2 ^ P⌉₊)[clo.size]! =
          ⌈Vk (canonKey tp hp bbp x bb g) * 2 ^ P⌉₊ := by
        rw [hM.1]
        exact push_get_eq chi _
      rw [hpush]
      have hI := tic_insert hc (canonKey tp hp bbp x bb g) hk
      by_cases hpos : ⌈Vk (canonKey tp hp bbp x bb g) * 2 ^ P⌉₊ > 0
      · rw [if_pos hpos]
        exact tic_push hI _ x clo.size (by rw [insert_get, if_pos rfl]) hV hx
      · rw [if_neg hpos]
        exact tic_zero hI x (hV0 (by omega))
    · simp only [Option.elim]
      rw [(hM.2.1 _ ci hk).2.2]
      by_cases hpos : ⌈Vk (canonKey tp hp bbp x bb g) * 2 ^ P⌉₊ > 0
      · rw [if_pos hpos]
        exact tic_push hc _ x ci hk hV hx
      · rw [if_neg hpos]
        exact tic_zero hc x (hV0 (by omega))
  · rw [if_neg hadm]
    exact tic_zero hc x (by unfold G2Num.Link.sixjSqR; rw [sixjSq_zero_filter _ _ _ _ _ _ hadm, Rat.cast_zero])

theorem tupFold2_listV {L Lv P tp hp bbp bb g : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L)
    (hbb : bb ≤ L) (hg : g ≤ 2 * L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} (ys : List ℕ) :
    ∀ (xs : List ℕ) (s : St6), (∀ x ∈ ys, x ≤ Lv) →
      TIs P Lv (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 xs s →
      TIs P Lv (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 (xs ++ ys)
        (ys.foldl (tupStep2 L P tp hp bbp bb g) s) := by
  induction ys with
  | nil =>
    intro xs s _ H
    rw [List.append_nil, List.foldl_nil]
    exact H
  | cons y ys ih =>
    intro xs s hy H
    rw [List.foldl_cons]
    have H1 := tupStep2_specV hL hLv htp hhp hbbp hbb hg H y (hy y (List.mem_cons_self ..))
    have H2 := ih (xs ++ [y]) _ (fun a ha => hy a (List.mem_cons_of_mem _ ha)) H1
    rw [List.append_assoc, List.singleton_append] at H2
    exact H2

/-! ### The A1 label loop (with the multiplicity array) -/

structure TI1V (L Lv P bb g tp t h : ℕ) (cm0 : Std.HashMap ℕ ℕ) (l0 cs0 gg0 : Array ℕ) (xs : List ℕ) (s : St7) : Prop where
  core : TIc P Lv (fun a => G2Num.Link.sixjSqR bb g tp a t h) cm0 l0 cs0 xs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    s.2.2.2.2.2.2
  pg : Pref gg0 s.2.2.2.2.2.1
  szg : s.2.2.2.2.2.1.size = s.2.2.2.1.size
  gm : ∀ j, l0.size ≤ j → j < s.2.2.2.1.size → s.2.2.2.2.2.1[j]! = g + 1

theorem tupStep1_specV {L Lv P bb g tp t h : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) (ht : t ≤ L)
    (hh : h ≤ L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 gg0 : Array ℕ} {xs : List ℕ} {s : St7}
    (H : TI1V L Lv P bb g tp t h cm0 l0 cs0 gg0 xs s) (a : ℕ) (ha : a ≤ Lv) :
    TI1V L Lv P bb g tp t h cm0 l0 cs0 gg0 (xs ++ [a]) (tupStep1 L P bb g tp t h s a) := by
  obtain ⟨cm, clo, chi, l, cs, gg, cnt⟩ := s
  have hkey : Vk (canonKey bb g tp a t h) = sixjSq bb g tp a t h :=
    Vk_canonKey _ _ _ _ _ _ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hv := sixjSqP_eq L P bb g tp a t h (by omega)
  rw [← hkey] at hv
  have hV : G2Num.Link.sixjSqR bb g tp a t h = (Vk (canonKey bb g tp a t h) : ℝ) := by
    unfold G2Num.Link.sixjSqR
    rw [hkey]
  have hV0 : ⌈Vk (canonKey bb g tp a t h) * 2 ^ P⌉₊ = 0 → G2Num.Link.sixjSqR bb g tp a t h = 0 := fun h0 => by
    rw [hV, Vk_eq_zero_of_ceil h0, Rat.cast_zero]
  have hc : TIc P Lv (fun a => G2Num.Link.sixjSqR bb g tp a t h) cm0 l0 cs0 xs cm clo chi l cs cnt := H.core
  have hpg : Pref gg0 gg := H.pg
  have hszg : gg.size = l.size := H.szg
  have hgm : ∀ j, l0.size ≤ j → j < l.size → gg[j]! = g + 1 := H.gm
  have hM : MapInv P cm clo chi := hc.map
  unfold tupStep1
  dsimp only
  by_cases hadm : (admB a g h && admB a t tp) = true
  · rw [if_pos hadm, Std.HashMap.get?_eq_getElem?]
    rcases hk : cm[canonKey bb g tp a t h]? with _ | ci
    · simp only [Option.elim, hv]
      have hpush : (chi.push ⌈Vk (canonKey bb g tp a t h) * 2 ^ P⌉₊)[clo.size]! =
          ⌈Vk (canonKey bb g tp a t h) * 2 ^ P⌉₊ := by
        rw [hM.1]
        exact push_get_eq chi _
      rw [hpush]
      have hI := tic_insert hc (canonKey bb g tp a t h) hk
      by_cases hpos : ⌈Vk (canonKey bb g tp a t h) * 2 ^ P⌉₊ > 0
      · rw [if_pos hpos]
        have gp := gg_push a hpg hszg hgm
        exact ⟨tic_push hI _ a clo.size (by rw [insert_get, if_pos rfl]) hV ha, gp.1, gp.2.1, gp.2.2⟩
      · rw [if_neg hpos]
        exact ⟨tic_zero hI a (hV0 (by omega)), hpg, hszg, hgm⟩
    · simp only [Option.elim]
      rw [(hM.2.1 _ ci hk).2.2]
      by_cases hpos : ⌈Vk (canonKey bb g tp a t h) * 2 ^ P⌉₊ > 0
      · rw [if_pos hpos]
        have gp := gg_push a hpg hszg hgm
        exact ⟨tic_push hc _ a ci hk hV ha, gp.1, gp.2.1, gp.2.2⟩
      · rw [if_neg hpos]
        exact ⟨tic_zero hc a (hV0 (by omega)), hpg, hszg, hgm⟩
  · rw [if_neg hadm]
    exact ⟨tic_zero hc a (by unfold G2Num.Link.sixjSqR; rw [sixjSq_zero_filter _ _ _ _ _ _ hadm, Rat.cast_zero]),
      hpg, hszg, hgm⟩

theorem tupFold1_listV {L Lv P bb g tp t h : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) (ht : t ≤ L)
    (hh : h ≤ L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 gg0 : Array ℕ} (ys : List ℕ) :
    ∀ (xs : List ℕ) (s : St7), (∀ a ∈ ys, a ≤ Lv) → TI1V L Lv P bb g tp t h cm0 l0 cs0 gg0 xs s →
      TI1V L Lv P bb g tp t h cm0 l0 cs0 gg0 (xs ++ ys) (ys.foldl (tupStep1 L P bb g tp t h) s) := by
  induction ys with
  | nil =>
    intro xs s _ H
    rw [List.append_nil, List.foldl_nil]
    exact H
  | cons y ys ih =>
    intro xs s hy H
    rw [List.foldl_cons]
    have H1 := tupStep1_specV hL hLv hbb hg htp ht hh H y (hy y (List.mem_cons_self ..))
    have H2 := ih (xs ++ [y]) _ (fun a ha => hy a (List.mem_cons_of_mem _ ha)) H1
    rw [List.append_assoc, List.singleton_append] at H2
    exact H2

theorem labels_leV (Lv : ℕ) : ∀ a ∈ List.range' 0 (Lv + 1), a ≤ Lv := by
  intro a ha
  rw [List.mem_range'_1] at ha
  omega

end G2S4a.L53
