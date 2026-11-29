/-
G2S4a.L53g (post-freeze; L5.3 for the authors, part g;. The A2 factor: the entry loop of a state row (hubs
(bb, g, tp)) and the row loop over the states, from the class map left by A1. Row s of A2 is the state (ts s, hs s, bs s), with
value R2 = Σ_{bb,g} [adm(bb,g,tp)] Σ_b {tp hp bbp; b bb g}² wB(b) z(hidx(bb, g, tp)).
-/
import G2S4a.L53f

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS

/-- the real value of entry e of a tuple factor with unit multiplicities -/
def entSum2 (q l cs : Array ℕ) (κ w : ℕ → ℝ) (e : ℕ) : ℝ :=
  ((List.range' q[e]! (q[e + 1]! - q[e]!)).map fun j => κ cs[j]! * w l[j]!).sum

/-- the dense A2 entry value: Σ_b {tp hp bbp; b bb g}² wB(b) -/
def T2v (L tp hp bbp bb g : ℕ) (wB : ℕ → ℝ) : ℝ :=
  ((List.range' 0 (2 * L + 1)).map fun b => G2Num.Link.sixjSqR tp hp bbp b bb g * wB b).sum

/-- the A2 entry term of the hub pair bg in the row of the state st -/
def eT2 (L : ℕ) (hidx : Array ℕ) (st : ℕ × ℕ × ℕ) (wB z : ℕ → ℝ) (bg : ℕ × ℕ) : ℝ :=
  if admB bg.1 bg.2 st.1 = true then
    T2v L st.1 st.2.1 st.2.2 bg.1 bg.2 wB * z hidx[(bg.1 * (2 * L + 1) + bg.2) * (L + 1) + st.1]!
  else 0

def pairs2L (L : ℕ) : List (ℕ × ℕ) :=
  (List.range' 0 (L + 1)).flatMap fun bb => (List.range' 0 (2 * L + 1)).map fun g => (bb, g)

/-- the dense A2 row of the state st -/
def R2 (L : ℕ) (hidx : Array ℕ) (st : ℕ × ℕ × ℕ) (wB z : ℕ → ℝ) : ℝ := ((pairs2L L).map (eT2 L hidx st wB z)).sum

/-! ### The entry loop of a state row -/

structure EI2 (L P tp hp bbp nH : ℕ) (hidx : Array ℕ) (cm0 : Std.HashMap ℕ ℕ) (i0 q0 l0 cs0 : Array ℕ)
    (ps : List (ℕ × ℕ)) (cm : Std.HashMap ℕ ℕ) (clo chi i q l cs : Array ℕ) : Prop where
  map : MapInv P cm clo chi
  ext : Ext cm0 cm
  pi : Pref i0 i
  pq : Pref q0 q
  pl : Pref l0 l
  pc : Pref cs0 cs
  szq : q.size = i.size + 1
  szc : cs.size = l.size
  qle : ∀ e < q.size, q[e]! ≤ l.size
  qmono : ∀ e < i.size, q[e]! ≤ q[e + 1]!
  qlast : q[i.size]! = l.size
  ind : ∀ e < i.size, i[e]! < nH
  lab : ∀ j < l.size, l[j]! ≤ 2 * L
  cls : ∀ j < l.size, cs[j]! < clo.size
  sem : ∀ (i' q' l' cs' : Array ℕ) (κ wB z : ℕ → ℝ), Pref i i' → Pref q q' → Pref l l' → Pref cs cs' → Compat κ cm →
    ((List.range' i0.size (i.size - i0.size)).map fun e => entSum2 q' l' cs' κ wB e * z i'[e]!).sum =
      (ps.map (eT2 L hidx (tp, hp, bbp) wB z)).sum

def EI2s (L P tp hp bbp nH : ℕ) (hidx : Array ℕ) (s0 : St7b) (ps : List (ℕ × ℕ)) (s : St7b) : Prop :=
  EI2 L P tp hp bbp nH hidx s0.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2 ps
    s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2

theorem entStep2_spec {L P tp hp bbp nH : ℕ} (hL : L ≤ 63) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L)
    {hidx : Array ℕ}
    (hH : ∀ bb g, bb ≤ L → g ≤ 2 * L → admB bb g tp = true → hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    {s0 : St7b} {ps : List (ℕ × ℕ)} {s : St7b} (H : EI2s L P tp hp bbp nH hidx s0 ps s) (bb g : ℕ) (hbb : bb ≤ L)
    (hg : g ≤ 2 * L) : EI2s L P tp hp bbp nH hidx s0 (ps ++ [(bb, g)]) (entStep2 L P tp hp bbp bb hidx s g) := by
  obtain ⟨cm, clo, chi, i, q, l, cs⟩ := s
  have HH : EI2 L P tp hp bbp nH hidx s0.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2 ps
    cm clo chi i q l cs := H
  have hszq := HH.szq
  have hqlast := HH.qlast
  have hi0 : s0.2.2.2.1.size ≤ i.size := HH.pi.1
  by_cases hadm : admB bb g tp = true
  · have H0 : TIs P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm l cs [] (cm, clo, chi, l, cs, 0) :=
      tic_start P (2 * L) _ HH.map HH.szc HH.lab HH.cls
    have HT := tupFold2_list hL htp hhp hbbp hbb hg (List.range' 0 (2 * L + 1)) [] _ (labels_le L) H0
    rw [List.nil_append] at HT
    unfold entStep2 tupFold2
    rw [if_pos hadm]
    dsimp only
    generalize (List.range' 0 (2 * L + 1)).foldl (tupStep2 L P tp hp bbp bb g) (cm, clo, chi, l, cs, 0) = r at HT ⊢
    obtain ⟨cm1, clo1, chi1, l1, cs1, cnt1⟩ := r
    have hc : TIc P (2 * L) (fun x => G2Num.Link.sixjSqR tp hp bbp x bb g) cm l cs (List.range' 0 (2 * L + 1))
      cm1 clo1 chi1 l1 cs1 cnt1 := HT
    have hcnt := hc.hcnt
    have hll1 : l.size ≤ l1.size := hc.pl.1
    by_cases hpos : cnt1 > 0
    · rw [if_pos hpos]
      unfold EI2s
      dsimp only
      refine ⟨hc.map, ext_trans HH.ext hc.ext, pref_trans HH.pi (pref_push i _), pref_trans HH.pq (pref_push q _),
        pref_trans HH.pl hc.pl, pref_trans HH.pc hc.pc, by simp only [Array.size_push, hszq], hc.szc, ?_, ?_, ?_, ?_,
        hc.lab, hc.cls, ?_⟩
      · intro e he
        simp only [Array.size_push] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · rw [push_get_lt q _ e he]
          exact le_trans (HH.qle e he) hll1
        · rw [push_get_eq]
      · intro e he
        simp only [Array.size_push] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · rw [push_get_lt q _ e (by omega), push_get_lt q _ (e + 1) (by omega)]
          exact HH.qmono e he
        · rw [push_get_lt q _ i.size (by omega), hqlast, ← hszq, push_get_eq]
          exact hll1
      · rw [Array.size_push, ← hszq, push_get_eq]
      · intro e he
        simp only [Array.size_push] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · rw [push_get_lt i _ e he]
          exact HH.ind e he
        · rw [push_get_eq]
          exact hH bb g hbb hg hadm
      · intro i' q' l' cs' κ wB z hi' hq' hl' hc' h3
        have e1 : (i.push (hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]!)).size = i.size + 1 := Array.size_push ..
        have hv : i'[i.size]! = hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! := pref_push_at hi'
        have hq1 : q'[i.size]! = l.size := by
          rw [hq'.2 i.size (by simp only [Array.size_push]; omega), push_get_lt q _ i.size (by omega), hqlast]
        have hq2 : q'[i.size + 1]! = l1.size := by
          rw [← hszq]
          exact pref_push_at hq'
        have hseg : entSum2 q' l' cs' κ wB i.size = segSum l' cs' κ wB l.size l1.size := by
          unfold entSum2 segSum
          rw [hq1, hq2]
        rw [e1, sum_range'_succ _ _ _ hi0,
          HH.sem i' q' l' cs' κ wB z (pref_trans (pref_push i _) hi') (pref_trans (pref_push q _) hq')
            (pref_trans hc.pl hl') (pref_trans hc.pc hc') (compat_of_ext h3 hc.ext),
          List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hseg, hv, hc.sem l' cs' κ wB hl' hc' h3]
        unfold eT2 T2v
        dsimp only
        rw [if_pos hadm]
    · rw [if_neg hpos]
      have hl1 : l1.size = l.size := by omega
      unfold EI2s
      dsimp only
      refine ⟨hc.map, ext_trans HH.ext hc.ext, HH.pi, HH.pq, pref_trans HH.pl hc.pl, pref_trans HH.pc hc.pc, hszq,
        hc.szc, fun e he => ?_, HH.qmono, by rw [hqlast, hl1], HH.ind, hc.lab, hc.cls, ?_⟩
      · rw [hl1]
        exact HH.qle e he
      · intro i' q' l' cs' κ wB z hi' hq' hl' hc' h3
        rw [HH.sem i' q' l' cs' κ wB z hi' hq' (pref_trans hc.pl hl') (pref_trans hc.pc hc')
          (compat_of_ext h3 hc.ext), List.map_append, List.sum_append]
        have hz := hc.sem l1 cs1 κ wB (pref_refl _) (pref_refl _) h3
        rw [hl1, segSum_self] at hz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        unfold eT2 T2v
        dsimp only
        rw [if_pos hadm, ← hz]
        ring
  · unfold entStep2
    rw [if_neg hadm]
    unfold EI2s
    dsimp only
    refine ⟨HH.map, HH.ext, HH.pi, HH.pq, HH.pl, HH.pc, HH.szq, HH.szc, HH.qle, HH.qmono, HH.qlast, HH.ind, HH.lab,
      HH.cls, fun i' q' l' cs' κ wB z hi' hq' hl' hc' h3 => ?_⟩
    rw [HH.sem i' q' l' cs' κ wB z hi' hq' hl' hc' h3, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold eT2
    dsimp only
    rw [if_neg hadm, add_zero]

theorem entFoldG2 {L P tp hp bbp nH : ℕ} (hL : L ≤ 63) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L) {hidx : Array ℕ}
    (hH : ∀ bb g, bb ≤ L → g ≤ 2 * L → admB bb g tp = true → hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    {s0 : St7b} (bb : ℕ) (hbb : bb ≤ L) (lg : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (s : St7b), (∀ g ∈ lg, g ≤ 2 * L) → EI2s L P tp hp bbp nH hidx s0 ps s →
      EI2s L P tp hp bbp nH hidx s0 (ps ++ lg.map fun g => (bb, g)) (lg.foldl (entStep2 L P tp hp bbp bb hidx) s) := by
  induction lg with
  | nil =>
    intro ps s _ H
    rw [List.map_nil, List.append_nil, List.foldl_nil]
    exact H
  | cons g lg ih =>
    intro ps s hl H
    rw [List.foldl_cons, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    exact ih _ _ (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
      (entStep2_spec hL htp hhp hbbp hH H bb g hbb (hl g (List.mem_cons_self ..)))

theorem entFoldB2 {L P tp hp bbp nH : ℕ} (hL : L ≤ 63) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L) {hidx : Array ℕ}
    (hH : ∀ bb g, bb ≤ L → g ≤ 2 * L → admB bb g tp = true → hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    {s0 : St7b} (lb : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (s : St7b), (∀ bb ∈ lb, bb ≤ L) → EI2s L P tp hp bbp nH hidx s0 ps s →
      EI2s L P tp hp bbp nH hidx s0 (ps ++ lb.flatMap fun bb => (List.range' 0 (2 * L + 1)).map fun g => (bb, g))
        (lb.foldl (fun b bb => (List.range' 0 (2 * L + 1)).foldl (entStep2 L P tp hp bbp bb hidx) b) s) := by
  induction lb with
  | nil =>
    intro ps s _ H
    rw [List.flatMap_nil, List.append_nil, List.foldl_nil]
    exact H
  | cons bb lb ih =>
    intro ps s hl H
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih _ _ (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))
      (entFoldG2 hL htp hhp hbbp hH bb (hl bb (List.mem_cons_self ..)) _ ps s
        (fun g hg => by rw [List.mem_range'_1] at hg; omega) H)

theorem entFold2_spec {L P tp hp bbp nH : ℕ} (hL : L ≤ 63) (htp : tp ≤ L) (hhp : hp ≤ L) (hbbp : bbp ≤ L)
    {hidx : Array ℕ}
    (hH : ∀ bb g, bb ≤ L → g ≤ 2 * L → admB bb g tp = true → hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    (s : St7b) (H : EI2s L P tp hp bbp nH hidx s [] s) :
    EI2s L P tp hp bbp nH hidx s (pairs2L L) (entFold2 L P tp hp bbp hidx s) := by
  unfold entFold2 pairs2L
  have h1 := entFoldB2 hL htp hhp hbbp hH (List.range' 0 (L + 1)) [] s
    (fun bb hb => by rw [List.mem_range'_1] at hb; omega) H
  rw [List.nil_append] at h1
  exact h1

/-! ### The row loop over the states -/

structure RI2 (L P nH : ℕ) (ts hs bs hidx : Array ℕ) (cm0 : Std.HashMap ℕ ℕ) (k : ℕ) (cm : Std.HashMap ℕ ℕ)
    (clo chi p i q l cs : Array ℕ) : Prop where
  map : MapInv P cm clo chi
  ext : Ext cm0 cm
  szp : p.size = k + 1
  p0 : p[0]! = 0
  ple : ∀ r < p.size, p[r]! ≤ i.size
  pmono : ∀ r < k, p[r]! ≤ p[r + 1]!
  plast : p[k]! = i.size
  szq : q.size = i.size + 1
  szc : cs.size = l.size
  qle : ∀ e < q.size, q[e]! ≤ l.size
  qmono : ∀ e < i.size, q[e]! ≤ q[e + 1]!
  qlast : q[i.size]! = l.size
  ind : ∀ e < i.size, i[e]! < nH
  lab : ∀ j < l.size, l[j]! ≤ 2 * L
  cls : ∀ j < l.size, cs[j]! < clo.size
  sem : ∀ (p' i' q' l' cs' : Array ℕ) (κ wB z : ℕ → ℝ), Pref p p' → Pref i i' → Pref q q' → Pref l l' →
    Pref cs cs' → Compat κ cm → ∀ r < k,
      G2Num.PilotF5c.csrRow p' i' (entSum2 q' l' cs' κ wB) z r = R2 L hidx (ts[r]!, hs[r]!, bs[r]!) wB z

def RI2s (L P nH : ℕ) (ts hs bs hidx : Array ℕ) (cm0 : Std.HashMap ℕ ℕ) (k : ℕ) (s : St8) : Prop :=
  RI2 L P nH ts hs bs hidx cm0 k s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2

theorem rowStep2_spec {L P nH : ℕ} (hL : L ≤ 63) {ts hs bs hidx : Array ℕ} {cm0 : Std.HashMap ℕ ℕ}
    (hH : ∀ bb g tp, bb ≤ L → g ≤ 2 * L → tp ≤ L → admB bb g tp = true →
      hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    {k : ℕ} {s : St8} (HR : RI2s L P nH ts hs bs hidx cm0 k s) (htk : ts[k]! ≤ L) (hhk : hs[k]! ≤ L) (hbk : bs[k]! ≤ L) :
    RI2s L P nH ts hs bs hidx cm0 (k + 1) (rowStep2 L P ts hs bs hidx s k) := by
  obtain ⟨cm, clo, chi, p, i, q, l, cs⟩ := s
  have HH : RI2 L P nH ts hs bs hidx cm0 k cm clo chi p i q l cs := HR
  have hH' : ∀ bb g, bb ≤ L → g ≤ 2 * L → admB bb g ts[k]! = true →
      hidx[(bb * (2 * L + 1) + g) * (L + 1) + ts[k]!]! < nH := fun bb g hb hg ha => hH bb g ts[k]! hb hg htk ha
  have H0 : EI2s L P ts[k]! hs[k]! bs[k]! nH hidx (cm, clo, chi, i, q, l, cs) [] (cm, clo, chi, i, q, l, cs) := by
    unfold EI2s
    dsimp only
    exact ⟨HH.map, ext_refl cm, pref_refl i, pref_refl q, pref_refl l, pref_refl cs, HH.szq, HH.szc, HH.qle, HH.qmono,
      HH.qlast, HH.ind, HH.lab, HH.cls, fun i' q' l' cs' κ wB z _ _ _ _ _ => by
        simp only [Nat.sub_self, List.range'_zero, List.map_nil, List.sum_nil]⟩
  have HE := entFold2_spec hL htk hhk hbk hH' _ H0
  unfold rowStep2
  dsimp only
  generalize entFold2 L P ts[k]! hs[k]! bs[k]! hidx (cm, clo, chi, i, q, l, cs) = r at HE ⊢
  obtain ⟨cm1, clo1, chi1, i1, q1, l1, cs1⟩ := r
  have HE' : EI2 L P ts[k]! hs[k]! bs[k]! nH hidx cm i q l cs (pairs2L L) cm1 clo1 chi1 i1 q1 l1 cs1 := HE
  have hszp := HH.szp
  have hplast := HH.plast
  have hii1 : i.size ≤ i1.size := HE'.pi.1
  unfold RI2s
  dsimp only
  refine ⟨HE'.map, ext_trans HH.ext HE'.ext, by simp only [Array.size_push, hszp], ?_, ?_, ?_, ?_, HE'.szq, HE'.szc,
    HE'.qle, HE'.qmono, HE'.qlast, HE'.ind, HE'.lab, HE'.cls, ?_⟩
  · rw [push_get_lt p _ 0 (by omega)]
    exact HH.p0
  · intro r hr
    simp only [Array.size_push] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [push_get_lt p _ r hr]
      exact le_trans (HH.ple r hr) hii1
    · rw [push_get_eq]
  · intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [push_get_lt p _ r (by omega), push_get_lt p _ (r + 1) (by omega)]
      exact HH.pmono r hr
    · rw [push_get_lt p _ r (by omega), hplast, ← hszp, push_get_eq]
      exact hii1
  · rw [← hszp, push_get_eq]
  · intro p' i' q' l' cs' κ wB z hp' hi' hq' hl' hc' h3 r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · exact HH.sem p' i' q' l' cs' κ wB z (pref_trans (pref_push p _) hp') (pref_trans HE'.pi hi')
        (pref_trans HE'.pq hq') (pref_trans HE'.pl hl') (pref_trans HE'.pc hc') (compat_of_ext h3 HE'.ext) r hr
    · have hp1 : p'[r]! = i.size := by
        rw [hp'.2 r (by simp only [Array.size_push]; omega), push_get_lt p _ r (by omega), hplast]
      have hp2 : p'[r + 1]! = i1.size := by
        rw [← hszp]
        exact pref_push_at hp'
      unfold G2Num.PilotF5c.csrRow G2Num.PilotF5c.rowEnts
      rw [hp1, hp2]
      exact HE'.sem i' q' l' cs' κ wB z hi' hq' hl' hc' h3

theorem rowFold2 {L P nH : ℕ} (hL : L ≤ 63) {ts hs bs hidx : Array ℕ} {cm0 : Std.HashMap ℕ ℕ}
    (hH : ∀ bb g tp, bb ≤ L → g ≤ 2 * L → tp ≤ L → admB bb g tp = true →
      hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    (hst : ∀ r : ℕ, ts[r]! ≤ L ∧ hs[r]! ≤ L ∧ bs[r]! ≤ L) (m : ℕ) :
    ∀ (k : ℕ) (s : St8), RI2s L P nH ts hs bs hidx cm0 k s →
      RI2s L P nH ts hs bs hidx cm0 (k + m) ((List.range' k m).foldl (rowStep2 L P ts hs bs hidx) s) := by
  induction m with
  | zero =>
    intro k s H
    exact H
  | succ m ih =>
    intro k s H
    rw [List.range'_succ, List.foldl_cons]
    have H1 := rowStep2_spec hL hH H (hst k).1 (hst k).2.1 (hst k).2.2
    have H2 := ih (k + 1) _ H1
    rw [show k + 1 + m = k + (m + 1) by omega] at H2
    exact H2

/-- ★ the A2 factor: rows = the states, with the dense row values R2 -/
theorem a2Fold_spec {L P nH : ℕ} (hL : L ≤ 63) {ts hs bs hidx : Array ℕ} {cm : Std.HashMap ℕ ℕ} {clo0 chi0 : Array ℕ}
    (hM : MapInv P cm clo0 chi0)
    (hH : ∀ bb g tp, bb ≤ L → g ≤ 2 * L → tp ≤ L → admB bb g tp = true →
      hidx[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < nH)
    (hst : ∀ r : ℕ, ts[r]! ≤ L ∧ hs[r]! ≤ L ∧ bs[r]! ≤ L) :
    RI2s L P nH ts hs bs hidx cm ts.size (a2Fold L P ts hs bs hidx cm clo0 chi0) := by
  have h0 : RI2s L P nH ts hs bs hidx cm 0 (cm, clo0, chi0, #[0], #[], #[0], #[], #[]) := by
    unfold RI2s
    dsimp only
    refine ⟨hM, ext_refl cm, rfl, rfl, fun r hr => ?_, fun r hr => absurd hr (by simp), rfl, rfl, rfl,
      fun e he => ?_, fun e he => absurd he (by simp), rfl, fun e he => absurd he (by simp),
      fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp),
      fun p' i' q' l' cs' κ wB z _ _ _ _ _ _ r hr => absurd hr (by simp)⟩
    · have hr0 : r = 0 := by
        simp only [List.size_toArray, List.length_cons, List.length_nil] at hr
        omega
      subst hr0
      decide
    · have he0 : e = 0 := by
        simp only [List.size_toArray, List.length_cons, List.length_nil] at he
        omega
      subst he0
      decide
  unfold a2Fold
  have h1 := rowFold2 hL hH hst ts.size 0 _ h0
  rw [Nat.zero_add] at h1
  exact h1

end G2S4a.L53
