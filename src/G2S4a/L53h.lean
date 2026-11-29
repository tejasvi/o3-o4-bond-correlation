/-
G2S4a.L53h (post-freeze; L5.3 for the authors, part h;. Ingredients of the final assembly: the class function
κ (Classical.choose on the final class map), the limb form of structOf (its loop as a fold), the mid-radius enclosure, the
generic links from facAct and ClassEncl to the invariants, and the dense identity (the composed dense rows equal the replay
inner sums, summed over the admissible triples).
-/
import G2S4a.L53g

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS
open G2Num.PilotF5c (Tup tupEnts tupG tupC clsCen structOf B26 csrRow rowEnts tupOf P)

/-! ### The class function -/

open Classical in
/-- κ(c) := V(the key mapped to c), 0 off the map -/
noncomputable def kapF (cm : Std.HashMap ℕ ℕ) (c : ℕ) : ℝ :=
  if h : ∃ k : ℕ, cm[k]? = some c then (Vk (Classical.choose h) : ℝ) else 0

theorem compat_kapF {P : ℕ} {cm : Std.HashMap ℕ ℕ} {clo chi : Array ℕ} (hM : MapInv P cm clo chi) :
    Compat (kapF cm) cm := by
  intro k c hk
  have hex : ∃ k : ℕ, cm[k]? = some c := ⟨k, hk⟩
  unfold kapF
  rw [dif_pos hex, hM.2.2.1 _ _ _ (Classical.choose_spec hex) hk]

/-- the class arrays enclose κ: clo(c) ≤ κ(c) 2^P ≤ chi(c) -/
theorem kapF_encl {P : ℕ} {cm : Std.HashMap ℕ ℕ} {clo chi : Array ℕ} (hM : MapInv P cm clo chi) (c : ℕ)
    (hc : c < clo.size) : ((clo[c]! : ℕ) : ℝ) ≤ kapF cm c * 2 ^ P ∧ kapF cm c * 2 ^ P ≤ ((chi[c]! : ℕ) : ℝ) := by
  obtain ⟨k, hk⟩ := hM.2.2.2 c hc
  obtain ⟨_, h1, h2⟩ := hM.2.1 k c hk
  rw [compat_kapF hM k c hk, h1, h2]
  have hq : (0 : ℚ) ≤ Vk k * 2 ^ P := by
    have := Vk_nonneg k
    positivity
  have f1 : ((⌊Vk k * 2 ^ P⌋₊ : ℕ) : ℚ) ≤ Vk k * 2 ^ P := Nat.floor_le hq
  have f2 : Vk k * 2 ^ P ≤ ((⌈Vk k * 2 ^ P⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  constructor
  · exact_mod_cast f1
  · exact_mod_cast f2

/-! ### structOf -/

/-- one step of the limb loop of structOf -/
def soStep (lo hi : Array ℕ) (s : Array ℕ × Array ℕ × Array ℕ) (i : ℕ) : Array ℕ × Array ℕ × Array ℕ :=
  (s.1.push ((lo[i]! + hi[i]!) / 2 / B26), s.2.1.push ((lo[i]! + hi[i]!) / 2 % B26),
    s.2.2.push (hi[i]! - (lo[i]! + hi[i]!) / 2))

theorem structOf_eq (SL : StructL) : structOf SL =
    ⟨tupOf SL.t1, tupOf SL.t2, ((List.range' 0 SL.clsLo.size).foldl (soStep SL.clsLo SL.clsHi) (#[], #[], #[])).1,
      ((List.range' 0 SL.clsLo.size).foldl (soStep SL.clsLo SL.clsHi) (#[], #[], #[])).2.1,
      ((List.range' 0 SL.clsLo.size).foldl (soStep SL.clsLo SL.clsHi) (#[], #[], #[])).2.2,
      Array.replicate SL.clsLo.size false, 0, 0⟩ := by
  simp only [structOf, soStep, Std.Legacy.Range.forIn_eq_forIn_range', range_size, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run, Prod.mk.eta]
  rfl

theorem so_fold (lo hi : Array ℕ) (m : ℕ) :
    ((List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[])).1.size = m ∧
    ((List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[])).2.1.size = m ∧
    ((List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[])).2.2.size = m ∧
    ∀ c < m, ((List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[])).1[c]! = (lo[c]! + hi[c]!) / 2 / B26 ∧
      ((List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[])).2.1[c]! = (lo[c]! + hi[c]!) / 2 % B26 ∧
      ((List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[])).2.2[c]! = hi[c]! - (lo[c]! + hi[c]!) / 2 := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl, fun c hc => absurd hc (by omega)⟩
  | succ m ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    generalize (List.range' 0 m).foldl (soStep lo hi) (#[], #[], #[]) = r at ih ⊢
    obtain ⟨A, B, C⟩ := r
    obtain ⟨hA, hB, hC, hv⟩ := ih
    dsimp only at hA hB hC hv
    unfold soStep
    dsimp only
    refine ⟨by rw [Array.size_push, hA], by rw [Array.size_push, hB], by rw [Array.size_push, hC], fun c hc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · rw [push_get_lt A _ c (by omega), push_get_lt B _ c (by omega), push_get_lt C _ c (by omega)]
      exact hv c hc
    · refine ⟨?_, ?_, ?_⟩
      · rw [← hA, push_get_eq]
      · rw [← hB, push_get_eq]
      · rw [← hC, push_get_eq]

/-- the limb center and radius of class c of structOf -/
theorem structOf_cls (SL : StructL) (c : ℕ) (hc : c < SL.clsLo.size) :
    clsCen (structOf SL) c = (((SL.clsLo[c]! + SL.clsHi[c]!) / 2 : ℕ) : ℤ) ∧
      (structOf SL).kr[c]! = SL.clsHi[c]! - (SL.clsLo[c]! + SL.clsHi[c]!) / 2 := by
  obtain ⟨_, _, _, hv⟩ := so_fold SL.clsLo SL.clsHi SL.clsLo.size
  obtain ⟨h1, h0, hr⟩ := hv c hc
  rw [structOf_eq]
  unfold clsCen
  dsimp only
  have hkn : (Array.replicate SL.clsLo.size false)[c]! = false := by
    rw [getElem!_pos _ c (by simp only [Array.size_replicate]; exact hc), Array.getElem_replicate]
  rw [hkn, h1, h0, hr, Nat.div_add_mod']
  exact ⟨rfl, rfl⟩

/-- the mid-radius limb form encloses every point of [lo, hi] -/
theorem encl_mid (lo hi : ℕ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    |x - ((((lo + hi) / 2 : ℕ) : ℤ) : ℝ)| ≤ ((hi - (lo + hi) / 2 : ℕ) : ℝ) := by
  have hle : lo ≤ hi := by exact_mod_cast h1.trans h2
  have ha1 : 2 * ((lo + hi) / 2) ≤ lo + hi := by omega
  have ha2 : (lo + hi) / 2 ≤ hi := by omega
  have c1 : (2 : ℝ) * (((lo + hi) / 2 : ℕ) : ℝ) ≤ (lo : ℝ) + hi := by exact_mod_cast ha1
  rw [Int.cast_natCast, Nat.cast_sub ha2, abs_le]
  constructor <;> linarith

/-! ### Links from the statement's objects to the invariants -/

theorem tupEnts_lt {T : Tup} {nl : ℕ} (hszq : T.tptr.size = T.indices.size + 1) (hqle : ∀ e < T.tptr.size, T.tptr[e]! ≤ nl)
    (hqmono : ∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!) {e : ℕ} (he : e < T.indices.size) {q : ℕ}
    (hq : q ∈ tupEnts T e) : q < nl := by
  unfold tupEnts at hq
  rw [List.mem_range'_1] at hq
  have h1 := hqle (e + 1) (by omega)
  have h2 := hqmono e he
  omega

theorem facAct_congr (T : Tup) (κ w y : ℕ → ℝ) (r : ℕ) (F : ℕ → ℝ)
    (hF : ∀ e ∈ rowEnts T.indptr r,
      ((tupEnts T e).map fun q => (tupG T q : ℝ) * κ (tupC T 0 q) * w T.lab[q]!).sum = F e) :
    G2Num.L5.facAct T 0 κ w y r = csrRow T.indptr T.indices F y r := by
  unfold G2Num.L5.facAct csrRow
  congr 1
  apply List.map_congr_left
  intro e he
  dsimp only
  rw [hF e he]

theorem rowEnts_lt {p : Array ℕ} {n r : ℕ} (hple : ∀ r' < p.size, p[r']! ≤ n) (hr : r + 1 < p.size) {e : ℕ}
    (he : e ∈ rowEnts p r) : e < n := by
  unfold rowEnts at he
  rw [List.mem_range'_1] at he
  have := hple (r + 1) hr
  omega

theorem classEncl_of (T : Tup) (SL : StructL) (κ : ℕ → ℝ)
    (hcls : ∀ e < T.indices.size, ∀ q ∈ tupEnts T e, tupC T 0 q < SL.clsLo.size)
    (henc : ∀ c < SL.clsLo.size, ((SL.clsLo[c]! : ℕ) : ℝ) ≤ κ c * 2 ^ P ∧ κ c * 2 ^ P ≤ ((SL.clsHi[c]! : ℕ) : ℝ)) :
    G2Num.L5.ClassEncl T (structOf SL) 0 κ := by
  intro e he q hq
  have hc := hcls e he q hq
  obtain ⟨h1, h2⟩ := structOf_cls SL _ hc
  obtain ⟨e1, e2⟩ := henc _ hc
  rw [h1, h2]
  exact encl_mid _ _ _ e1 e2

/-! ### The dense identity -/

theorem T1v_zero (L bb g tp t h : ℕ) (wA : ℕ → ℝ) (hadm : ¬admB bb g tp = true) : T1v L bb g tp t h wA = 0 := by
  unfold T1v
  have e : ((List.range' 0 (2 * L + 1)).map fun a => G2Num.Link.sixjSqR bb g tp a t h * wA a) =
      (List.range' 0 (2 * L + 1)).map fun _ => (0 : ℝ) := by
    apply List.map_congr_left
    intro a _
    unfold G2Num.Link.sixjSqR
    rw [sixjSq_zero_abc _ _ _ _ _ _ hadm, Rat.cast_zero, zero_mul]
  rw [e]
  simp

theorem R1_zero (L : ℕ) (sidx : Array ℕ) (bb g tp : ℕ) (wA y : ℕ → ℝ) (hadm : ¬admB bb g tp = true) :
    R1 L sidx (bb, g, tp) wA y = 0 := by
  unfold R1
  have e : (pairsL L).map (eT1 L sidx (bb, g, tp) wA y) = (pairsL L).map fun _ => (0 : ℝ) := by
    apply List.map_congr_left
    intro th _
    unfold eT1
    dsimp only
    rw [T1v_zero L bb g tp th.1 th.2 wA hadm, zero_mul, ite_self]
  rw [e]
  simp

theorem prodT (L tp hp bbp bb g t h : ℕ) (wA wB : ℕ → ℝ) :
    T2v L tp hp bbp bb g wB * T1v L bb g tp t h wA =
      ∑ a ∈ Finset.range (2 * L + 1), ∑ b ∈ Finset.range (2 * L + 1),
        (G2Num.Link.sixjSqR tp hp bbp b bb g * wB b) * (G2Num.Link.sixjSqR bb g tp a t h * ((g : ℝ) + 1) * wA a) := by
  unfold T2v T1v
  rw [list_sum_range', list_sum_range', Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem sum_swap4 (n m : ℕ) (X : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ bb ∈ Finset.range n, ∑ g ∈ Finset.range m, ∑ t ∈ Finset.range n, ∑ h ∈ Finset.range n, X bb g t h =
      ∑ t ∈ Finset.range n, ∑ h ∈ Finset.range n, ∑ bb ∈ Finset.range n, ∑ g ∈ Finset.range m, X bb g t h := by
  calc ∑ bb ∈ Finset.range n, ∑ g ∈ Finset.range m, ∑ t ∈ Finset.range n, ∑ h ∈ Finset.range n, X bb g t h
      = ∑ bb ∈ Finset.range n, ∑ t ∈ Finset.range n, ∑ g ∈ Finset.range m, ∑ h ∈ Finset.range n, X bb g t h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ bb ∈ Finset.range n, ∑ t ∈ Finset.range n, ∑ h ∈ Finset.range n, ∑ g ∈ Finset.range m, X bb g t h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t ∈ Finset.range n, ∑ bb ∈ Finset.range n, ∑ h ∈ Finset.range n, ∑ g ∈ Finset.range m, X bb g t h :=
        Finset.sum_comm
    _ = ∑ t ∈ Finset.range n, ∑ h ∈ Finset.range n, ∑ bb ∈ Finset.range n, ∑ g ∈ Finset.range m, X bb g t h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- the replay inner kernel at the input state x = (t, h, bb), for the output state (tp, hp, bbp) -/
def Gk (L tp hp bbp : ℕ) (wA wB : ℕ → ℝ) (x : ℕ × ℕ × ℕ) : ℝ :=
  ∑ g ∈ Finset.range (2 * L + 1), ∑ a ∈ Finset.range (2 * L + 1), ∑ b ∈ Finset.range (2 * L + 1),
    (G2Num.Link.sixjSqR tp hp bbp b x.2.2 g * wB b) * (G2Num.Link.sixjSqR x.2.2 g tp a x.1 x.2.1 * ((g : ℝ) + 1) * wA a)

/-- ★ the dense identity: the composed dense rows are the replay inner sums over the admissible triples -/
theorem dense_eq (L tp hp bbp : ℕ) (sidx : Array ℕ)
    (hsidx : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true →
      sidx[(t * (L + 1) + h) * (L + 1) + b]! = (admTriples L).idxOf (t, h, b))
    (wA wB y : ℕ → ℝ) :
    ((pairs2L L).map fun bg => T2v L tp hp bbp bg.1 bg.2 wB * R1 L sidx (bg.1, bg.2, tp) wA y).sum =
      ((admTriples L).map fun x => Gk L tp hp bbp wA wB x * y ((admTriples L).idxOf x)).sum := by
  have hL : ((pairs2L L).map fun bg => T2v L tp hp bbp bg.1 bg.2 wB * R1 L sidx (bg.1, bg.2, tp) wA y).sum =
      ∑ bb ∈ Finset.range (L + 1), ∑ g ∈ Finset.range (2 * L + 1), ∑ t ∈ Finset.range (L + 1),
        ∑ h ∈ Finset.range (L + 1), (if admB t h bb = true then
          T2v L tp hp bbp bb g wB * (T1v L bb g tp t h wA * y sidx[(t * (L + 1) + h) * (L + 1) + bb]!) else 0) := by
    unfold pairs2L R1 pairsL eT1
    simp only [sum_flatMap, List.map_map, Function.comp_def, list_sum_range', Finset.mul_sum, mul_ite, mul_zero]
  have hR : ((admTriples L).map fun x => Gk L tp hp bbp wA wB x * y ((admTriples L).idxOf x)).sum =
      ∑ t ∈ Finset.range (L + 1), ∑ h ∈ Finset.range (L + 1), ∑ bb ∈ Finset.range (L + 1),
        (if admB t h bb = true then Gk L tp hp bbp wA wB (t, h, bb) * y ((admTriples L).idxOf (t, h, bb)) else 0) := by
    unfold admTriples
    simp only [sum_flatMap, List.map_map, Function.comp_def, sum_filter, list_sum_range']
  rw [hL, hR, sum_swap4]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro bb hbb
  rw [Finset.mem_range] at ht hh hbb
  by_cases hadm : admB t h bb = true
  · simp only [if_pos hadm]
    rw [hsidx t h bb (by omega) (by omega) (by omega) hadm]
    unfold Gk
    dsimp only
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [← mul_assoc, prodT L tp hp bbp bb g t h wA wB]
  · simp only [if_neg hadm, Finset.sum_const_zero]

end G2S4a.L53
