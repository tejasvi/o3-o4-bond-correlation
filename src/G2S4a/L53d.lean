/-
G2S4a.L53d (post-freeze; L5.3 for the authors, part d;. Array prefixes; the class map invariant (keys ↦ fresh,
injective indices; the class arrays hold the floor and ceiling of V(key) 2^P, V(key) = sixjSq (decodeKey key)); the label loops
of A1 (tupStep1) and A2 (tupStep2): one invariant, preserved step by step. Skipped labels carry exact zeros.
-/
import G2S4a.L53c

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS G2Num.SixJ

/-! ### Array prefixes -/

def Pref (A B : Array ℕ) : Prop := A.size ≤ B.size ∧ ∀ i < A.size, B[i]! = A[i]!

theorem pref_refl (A : Array ℕ) : Pref A A := ⟨le_refl _, fun _ _ => rfl⟩

theorem pref_trans {A B C : Array ℕ} (h1 : Pref A B) (h2 : Pref B C) : Pref A C :=
  ⟨h1.1.trans h2.1, fun i hi => by rw [h2.2 i (lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem push_get_lt (A : Array ℕ) (x i : ℕ) (hi : i < A.size) : (A.push x)[i]! = A[i]! := by
  rw [getElem!_pos (A.push x) i (by simp only [Array.size_push]; omega), getElem!_pos A i hi, Array.getElem_push_lt hi]

theorem push_get_eq (A : Array ℕ) (x : ℕ) : (A.push x)[A.size]! = x := by
  rw [getElem!_pos (A.push x) A.size (by simp only [Array.size_push]; omega), Array.getElem_push_eq]

theorem pref_push (A : Array ℕ) (x : ℕ) : Pref A (A.push x) :=
  ⟨by simp only [Array.size_push]; omega, fun i hi => push_get_lt A x i hi⟩

theorem pref_push_at {A B : Array ℕ} {x : ℕ} (h : Pref (A.push x) B) : B[A.size]! = x := by
  rw [h.2 A.size (by simp only [Array.size_push]; omega), push_get_eq]

/-! ### The 6j values of the keys -/

/-- the exact 6j² of a canonical key -/
def Vk (k : ℕ) : ℚ :=
  sixjSq (decodeKey k).1 (decodeKey k).2.1 (decodeKey k).2.2.1 (decodeKey k).2.2.2.1 (decodeKey k).2.2.2.2.1
    (decodeKey k).2.2.2.2.2

theorem Vk_canonKey (a b c d e f : ℕ) (h : a < 128 ∧ b < 128 ∧ c < 128 ∧ d < 128 ∧ e < 128 ∧ f < 128) :
    Vk (canonKey a b c d e f) = sixjSq a b c d e f :=
  sixjSq_decodeKey a b c d e f h

theorem Vk_nonneg (k : ℕ) : 0 ≤ Vk k := sixjSq_nonneg _ _ _ _ _ _

theorem sixjSqP_eq (L P a b c d e f : ℕ) (hm : a + b + c + d + e + f + 2 ≤ 8 * L + 2) :
    sixjSqP (factTable (8 * L + 2)) P a b c d e f =
      (⌊sixjSq a b c d e f * 2 ^ P⌋₊, ⌈sixjSq a b c d e f * 2 ^ P⌉₊) := by
  obtain ⟨h1, h2⟩ := sixjSqP_spec (8 * L + 2) P a b c d e f hm
  exact Prod.ext h1 h2

theorem Vk_eq_zero_of_ceil {k P : ℕ} (h : ⌈Vk k * 2 ^ P⌉₊ = 0) : Vk k = 0 := by
  have h1 := Nat.ceil_eq_zero.mp h
  have h3 : (0 : ℚ) < 2 ^ P := by positivity
  rcases (Vk_nonneg k).lt_or_eq with hlt | heq
  · have := mul_pos hlt h3
    linarith
  · exact heq.symm

theorem admB_iff_triad (a b c : ℕ) : admB a b c = true ↔ triad a b c := by
  unfold admB triad
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split <;> omega

/-- labels failing the two label triads of {a b c; d e f} give the exact zero -/
theorem sixjSq_zero_filter (a b c d e f : ℕ) (h : ¬(admB d b f && admB d e c) = true) : sixjSq a b c d e f = 0 := by
  unfold sixjSq
  rw [if_neg]
  rintro ⟨_, _, h3, h4⟩
  exact h (by rw [Bool.and_eq_true, admB_iff_triad, admB_iff_triad]; exact ⟨h3, h4⟩)

theorem sixjSq_zero_abc (a b c d e f : ℕ) (h : ¬admB a b c = true) : sixjSq a b c d e f = 0 := by
  unfold sixjSq
  rw [if_neg]
  rintro ⟨h1, _, _, _⟩
  exact h ((admB_iff_triad a b c).mpr h1)

/-! ### The class map -/

def MapInv (P : ℕ) (cm : Std.HashMap ℕ ℕ) (clo chi : Array ℕ) : Prop :=
  clo.size = chi.size ∧
  (∀ k c : ℕ, cm[k]? = some c → c < clo.size ∧ clo[c]! = ⌊Vk k * 2 ^ P⌋₊ ∧ chi[c]! = ⌈Vk k * 2 ^ P⌉₊) ∧
  (∀ k1 k2 c : ℕ, cm[k1]? = some c → cm[k2]? = some c → k1 = k2) ∧
  (∀ c < clo.size, ∃ k : ℕ, cm[k]? = some c)

def Ext (m m' : Std.HashMap ℕ ℕ) : Prop := ∀ k c : ℕ, m[k]? = some c → m'[k]? = some c

def Compat (κ : ℕ → ℝ) (m : Std.HashMap ℕ ℕ) : Prop := ∀ k c : ℕ, m[k]? = some c → κ c = (Vk k : ℝ)

theorem ext_refl (m : Std.HashMap ℕ ℕ) : Ext m m := fun _ _ h => h

theorem ext_trans {m1 m2 m3 : Std.HashMap ℕ ℕ} (h1 : Ext m1 m2) (h2 : Ext m2 m3) : Ext m1 m3 :=
  fun k c h => h2 k c (h1 k c h)

theorem compat_of_ext {κ : ℕ → ℝ} {m m' : Std.HashMap ℕ ℕ} (h : Compat κ m') (he : Ext m m') : Compat κ m :=
  fun k c hk => h k c (he k c hk)

theorem mapInv_empty (P : ℕ) : MapInv P ∅ #[] #[] := by
  refine ⟨rfl, fun k c h => ?_, fun k1 k2 c h1 _ => ?_, fun c hc => ?_⟩
  · rw [Std.HashMap.getElem?_empty] at h
    exact absurd h (by simp)
  · rw [Std.HashMap.getElem?_empty] at h1
    exact absurd h1 (by simp)
  · exact absurd hc (by simp)

theorem insert_get (m : Std.HashMap ℕ ℕ) (k v a : ℕ) : (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.HashMap.getElem?_insert]
  simp only [beq_iff_eq]

/-- inserting a new key with the fresh index clo.size, pushing its floor and ceiling -/
theorem mapInv_insert {P : ℕ} {cm : Std.HashMap ℕ ℕ} {clo chi : Array ℕ} (hM : MapInv P cm clo chi) (key : ℕ)
    (hk : cm[key]? = none) :
    MapInv P (cm.insert key clo.size) (clo.push ⌊Vk key * 2 ^ P⌋₊) (chi.push ⌈Vk key * 2 ^ P⌉₊) ∧
      Ext cm (cm.insert key clo.size) := by
  obtain ⟨hs, hv, hinj, hsurj⟩ := hM
  have hext : Ext cm (cm.insert key clo.size) := by
    intro k c h
    rw [insert_get]
    by_cases hkk : key = k
    · subst hkk
      rw [hk] at h
      exact absurd h (by simp)
    · rw [if_neg hkk]
      exact h
  refine ⟨⟨by simp only [Array.size_push, hs], fun k c h => ?_, fun k1 k2 c h1 h2 => ?_, fun c hc => ?_⟩, hext⟩
  · rw [insert_get] at h
    by_cases hkk : key = k
    · subst hkk
      rw [if_pos rfl] at h
      cases h
      refine ⟨by simp only [Array.size_push]; omega, push_get_eq clo _, ?_⟩
      rw [hs]
      exact push_get_eq chi _
    · rw [if_neg hkk] at h
      obtain ⟨h1, h2, h3⟩ := hv k c h
      refine ⟨by simp only [Array.size_push]; omega, ?_, ?_⟩
      · rw [push_get_lt clo _ c h1, h2]
      · rw [push_get_lt chi _ c (hs ▸ h1), h3]
  · rw [insert_get] at h1 h2
    by_cases hk1 : key = k1
    · by_cases hk2 : key = k2
      · rw [← hk1, ← hk2]
      · rw [if_pos hk1] at h1
        rw [if_neg hk2] at h2
        cases h1
        have := (hv k2 _ h2).1
        omega
    · by_cases hk2 : key = k2
      · rw [if_neg hk1] at h1
        rw [if_pos hk2] at h2
        cases h2
        have := (hv k1 _ h1).1
        omega
      · rw [if_neg hk1] at h1
        rw [if_neg hk2] at h2
        exact hinj k1 k2 c h1 h2
  · simp only [Array.size_push] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
    · obtain ⟨k, hk'⟩ := hsurj c hlt
      exact ⟨k, hext k c hk'⟩
    · exact ⟨key, by rw [insert_get, if_pos rfl, heq]⟩

theorem clo_mono {P : ℕ} {cm cm' : Std.HashMap ℕ ℕ} {clo chi clo' chi' : Array ℕ} (h : MapInv P cm clo chi)
    (h' : MapInv P cm' clo' chi') (he : Ext cm cm') {c : ℕ} (hc : c < clo.size) : c < clo'.size := by
  obtain ⟨k, hk⟩ := h.2.2.2 c hc
  exact (h'.2.1 k c (he k c hk)).1

/-! ### Segment sums -/

theorem sum_range'_succ (f : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    ((List.range' lo (hi + 1 - lo)).map f).sum = ((List.range' lo (hi - lo)).map f).sum + f hi := by
  have e : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [e, List.range'_1_concat, Nat.add_sub_cancel' h, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- Σ_{lo ≤ j < hi} κ(c_j) w(l_j) -/
def segSum (l cs : Array ℕ) (κ w : ℕ → ℝ) (lo hi : ℕ) : ℝ := ((List.range' lo (hi - lo)).map fun j => κ cs[j]! * w l[j]!).sum

theorem segSum_succ (l cs : Array ℕ) (κ w : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    segSum l cs κ w lo (hi + 1) = segSum l cs κ w lo hi + κ cs[hi]! * w l[hi]! :=
  sum_range'_succ (fun j => κ cs[j]! * w l[j]!) lo hi h

theorem segSum_self (l cs : Array ℕ) (κ w : ℕ → ℝ) (lo : ℕ) : segSum l cs κ w lo lo = 0 := by
  simp only [segSum, Nat.sub_self, List.range'_zero, List.map_nil, List.sum_nil]

/-! ### The core label-loop invariant (both factors) -/

/-- the label loop from (cm0, l0, c0) to (cm, clo, chi, l, c, cnt) over the labels xs, label values V -/
structure TIc (P Lv : ℕ) (V : ℕ → ℝ) (cm0 : Std.HashMap ℕ ℕ) (l0 cs0 : Array ℕ) (xs : List ℕ)
    (cm : Std.HashMap ℕ ℕ) (clo chi l cs : Array ℕ) (cnt : ℕ) : Prop where
  map : MapInv P cm clo chi
  ext : Ext cm0 cm
  pl : Pref l0 l
  pc : Pref cs0 cs
  szc : cs.size = l.size
  hcnt : l.size = l0.size + cnt
  lab : ∀ j < l.size, l[j]! ≤ Lv
  cls : ∀ j < l.size, cs[j]! < clo.size
  sem : ∀ (l' cs' : Array ℕ) (κ w : ℕ → ℝ), Pref l l' → Pref cs cs' → Compat κ cm →
    segSum l' cs' κ w l0.size l.size = (xs.map fun a => V a * w a).sum

theorem tic_start (P Lv : ℕ) (V : ℕ → ℝ) {cm : Std.HashMap ℕ ℕ} {clo chi l cs : Array ℕ} (hM : MapInv P cm clo chi)
    (hszc : cs.size = l.size) (hlab : ∀ j < l.size, l[j]! ≤ Lv) (hcls : ∀ j < l.size, cs[j]! < clo.size) :
    TIc P Lv V cm l cs [] cm clo chi l cs 0 :=
  ⟨hM, ext_refl cm, pref_refl l, pref_refl cs, hszc, rfl, hlab, hcls, fun l' cs' κ w _ _ _ => by
    rw [segSum_self]; rfl⟩

theorem tic_zero {P Lv : ℕ} {V : ℕ → ℝ} {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} {xs : List ℕ}
    {cm : Std.HashMap ℕ ℕ} {clo chi l cs : Array ℕ} {cnt : ℕ} (H : TIc P Lv V cm0 l0 cs0 xs cm clo chi l cs cnt) (a : ℕ)
    (hV : V a = 0) : TIc P Lv V cm0 l0 cs0 (xs ++ [a]) cm clo chi l cs cnt :=
  ⟨H.map, H.ext, H.pl, H.pc, H.szc, H.hcnt, H.lab, H.cls, fun l' cs' κ w h1 h2 h3 => by
    rw [H.sem l' cs' κ w h1 h2 h3, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hV, zero_mul, add_zero]⟩

theorem tic_insert {P Lv : ℕ} {V : ℕ → ℝ} {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} {xs : List ℕ}
    {cm : Std.HashMap ℕ ℕ} {clo chi l cs : Array ℕ} {cnt : ℕ} (H : TIc P Lv V cm0 l0 cs0 xs cm clo chi l cs cnt) (key : ℕ)
    (hk : cm[key]? = none) :
    TIc P Lv V cm0 l0 cs0 xs (cm.insert key clo.size) (clo.push ⌊Vk key * 2 ^ P⌋₊) (chi.push ⌈Vk key * 2 ^ P⌉₊) l cs cnt := by
  obtain ⟨hM, hE⟩ := mapInv_insert H.map key hk
  refine ⟨hM, ext_trans H.ext hE, H.pl, H.pc, H.szc, H.hcnt, H.lab, fun j hj => ?_, fun l' cs' κ w h1 h2 h3 =>
    H.sem l' cs' κ w h1 h2 (compat_of_ext h3 hE)⟩
  have := H.cls j hj
  simp only [Array.size_push]
  omega

theorem tic_push {P Lv : ℕ} {V : ℕ → ℝ} {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} {xs : List ℕ}
    {cm : Std.HashMap ℕ ℕ} {clo chi l cs : Array ℕ} {cnt : ℕ} (H : TIc P Lv V cm0 l0 cs0 xs cm clo chi l cs cnt)
    (key a ci : ℕ) (hk : cm[key]? = some ci) (hV : V a = (Vk key : ℝ)) (ha : a ≤ Lv) :
    TIc P Lv V cm0 l0 cs0 (xs ++ [a]) cm clo chi (l.push a) (cs.push ci) (cnt + 1) := by
  have hci : ci < clo.size := (H.map.2.1 key ci hk).1
  have hszc := H.szc
  have hcnt := H.hcnt
  have hle : l0.size ≤ l.size := by omega
  refine ⟨H.map, H.ext, pref_trans H.pl (pref_push l a), pref_trans H.pc (pref_push cs ci),
    by simp only [Array.size_push, hszc], by simp only [Array.size_push]; omega, fun j hj => ?_, fun j hj => ?_,
    fun l' cs' κ w h1 h2 h3 => ?_⟩
  · simp only [Array.size_push] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [push_get_lt l a j hj]
      exact H.lab j hj
    · rw [push_get_eq]
      exact ha
  · simp only [Array.size_push] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [push_get_lt cs ci j (hszc ▸ hj)]
      exact H.cls j hj
    · rw [← hszc, push_get_eq]
      exact hci
  · have e1 : (l.push a).size = l.size + 1 := Array.size_push ..
    have hl' : l'[l.size]! = a := pref_push_at h1
    have hc' : cs'[l.size]! = ci := by
      rw [← hszc]
      exact pref_push_at h2
    rw [e1, segSum_succ _ _ _ _ _ _ hle,
      H.sem l' cs' κ w (pref_trans (pref_push l a) h1) (pref_trans (pref_push cs ci) h2) h3, List.map_append,
      List.sum_append, hl', hc', h3 key ci hk]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hV]

/-! ### The A2 label loop -/

def TIs (P Lv : ℕ) (V : ℕ → ℝ) (cm0 : Std.HashMap ℕ ℕ) (l0 cs0 : Array ℕ) (xs : List ℕ) (s : St6) : Prop :=
  TIc P Lv V cm0 l0 cs0 xs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

theorem tupStep2_spec {L P tp hp bbp bb g : ℕ} (hL : L ≤ 63) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L)
    (hbb : bb ≤ L) (hg : g ≤ 2 * L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} {xs : List ℕ} {s : St6}
    (H : TIs P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 xs s) (x : ℕ) (hx : x ≤ 2 * L) :
    TIs P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 (xs ++ [x])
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
  have hc : TIc P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 xs cm clo chi l cs cnt := H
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

theorem tupFold2_list {L P tp hp bbp bb g : ℕ} (hL : L ≤ 63) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L)
    (hbb : bb ≤ L) (hg : g ≤ 2 * L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 : Array ℕ} (ys : List ℕ) :
    ∀ (xs : List ℕ) (s : St6), (∀ x ∈ ys, x ≤ 2 * L) →
      TIs P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 xs s →
      TIs P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm0 l0 cs0 (xs ++ ys)
        (ys.foldl (tupStep2 L P tp hp bbp bb g) s) := by
  induction ys with
  | nil =>
    intro xs s _ H
    rw [List.append_nil, List.foldl_nil]
    exact H
  | cons y ys ih =>
    intro xs s hy H
    rw [List.foldl_cons]
    have H1 := tupStep2_spec hL htp hhp hbbp hbb hg H y (hy y (List.mem_cons_self ..))
    have H2 := ih (xs ++ [y]) _ (fun a ha => hy a (List.mem_cons_of_mem _ ha)) H1
    rw [List.append_assoc, List.singleton_append] at H2
    exact H2

/-! ### The A1 label loop (with the multiplicity array) -/

structure TI1 (L P bb g tp t h : ℕ) (cm0 : Std.HashMap ℕ ℕ) (l0 cs0 gg0 : Array ℕ) (xs : List ℕ) (s : St7) : Prop where
  core : TIc P (2 * L) (fun a => G2Num.Link.sixjSqR bb g tp a t h) cm0 l0 cs0 xs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    s.2.2.2.2.2.2
  pg : Pref gg0 s.2.2.2.2.2.1
  szg : s.2.2.2.2.2.1.size = s.2.2.2.1.size
  gm : ∀ j, l0.size ≤ j → j < s.2.2.2.1.size → s.2.2.2.2.2.1[j]! = g + 1

theorem gg_push {l0 gg0 l gg : Array ℕ} {g : ℕ} (a : ℕ) (hpg : Pref gg0 gg) (hsz : gg.size = l.size)
    (hgm : ∀ j, l0.size ≤ j → j < l.size → gg[j]! = g + 1) :
    Pref gg0 (gg.push (g + 1)) ∧ (gg.push (g + 1)).size = (l.push a).size ∧
      ∀ j, l0.size ≤ j → j < (l.push a).size → (gg.push (g + 1))[j]! = g + 1 := by
  refine ⟨pref_trans hpg (pref_push gg _), by simp only [Array.size_push, hsz], fun j hj1 hj2 => ?_⟩
  simp only [Array.size_push] at hj2
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj | rfl
  · rw [push_get_lt gg _ j (hsz ▸ hj)]
    exact hgm j hj1 hj
  · rw [← hsz, push_get_eq]

theorem tupStep1_spec {L P bb g tp t h : ℕ} (hL : L ≤ 63) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) (ht : t ≤ L)
    (hh : h ≤ L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 gg0 : Array ℕ} {xs : List ℕ} {s : St7}
    (H : TI1 L P bb g tp t h cm0 l0 cs0 gg0 xs s) (a : ℕ) (ha : a ≤ 2 * L) :
    TI1 L P bb g tp t h cm0 l0 cs0 gg0 (xs ++ [a]) (tupStep1 L P bb g tp t h s a) := by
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
  have hc : TIc P (2 * L) (fun a => G2Num.Link.sixjSqR bb g tp a t h) cm0 l0 cs0 xs cm clo chi l cs cnt := H.core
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

theorem tupFold1_list {L P bb g tp t h : ℕ} (hL : L ≤ 63) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) (ht : t ≤ L)
    (hh : h ≤ L) {cm0 : Std.HashMap ℕ ℕ} {l0 cs0 gg0 : Array ℕ} (ys : List ℕ) :
    ∀ (xs : List ℕ) (s : St7), (∀ a ∈ ys, a ≤ 2 * L) → TI1 L P bb g tp t h cm0 l0 cs0 gg0 xs s →
      TI1 L P bb g tp t h cm0 l0 cs0 gg0 (xs ++ ys) (ys.foldl (tupStep1 L P bb g tp t h) s) := by
  induction ys with
  | nil =>
    intro xs s _ H
    rw [List.append_nil, List.foldl_nil]
    exact H
  | cons y ys ih =>
    intro xs s hy H
    rw [List.foldl_cons]
    have H1 := tupStep1_spec hL hbb hg htp ht hh H y (hy y (List.mem_cons_self ..))
    have H2 := ih (xs ++ [y]) _ (fun a ha => hy a (List.mem_cons_of_mem _ ha)) H1
    rw [List.append_assoc, List.singleton_append] at H2
    exact H2

theorem labels_le (L : ℕ) : ∀ a ∈ List.range' 0 (2 * L + 1), a ≤ 2 * L := by
  intro a ha
  rw [List.mem_range'_1] at ha
  omega

end G2S4a.L53
