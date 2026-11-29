/-
G2S4a.L53f (post-freeze; L5.3 for the authors, part f;. The A1 factor: the entry loop of a hub row (states
(t, h, bb)) and the row loop over the hubs. Invariants quantify over every later extension of the arrays and every class
function κ compatible with the class map, so finished rows keep their values. Row r of A1 is the r-th admissible hub x, with
value R1 x = Σ_{t,h} [adm(t,h,bb)] (g + 1) Σ_a {bb g tp; a t h}² wA(a) y(sidx(t, h, bb)).
-/
import G2S4a.L53e

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS

/-- the real value of entry e of a tuple factor with multiplicity array gg -/
def entSum1 (q l cs gg : Array ℕ) (κ w : ℕ → ℝ) (e : ℕ) : ℝ :=
  ((List.range' q[e]! (q[e + 1]! - q[e]!)).map fun j => ((gg[j]! : ℕ) : ℝ) * κ cs[j]! * w l[j]!).sum

/-- the dense A1 entry value: (g + 1) Σ_a {bb g tp; a t h}² wA(a) -/
def T1v (L bb g tp t h : ℕ) (wA : ℕ → ℝ) : ℝ :=
  (g + 1 : ℝ) * ((List.range' 0 (2 * L + 1)).map fun a => G2Num.Link.sixjSqR bb g tp a t h * wA a).sum

/-- the A1 entry term of the state pair th in the row of the hub x -/
def eT1 (L : ℕ) (sidx : Array ℕ) (x : ℕ × ℕ × ℕ) (wA y : ℕ → ℝ) (th : ℕ × ℕ) : ℝ :=
  if admB th.1 th.2 x.1 = true then T1v L x.1 x.2.1 x.2.2 th.1 th.2 wA * y sidx[(th.1 * (L + 1) + th.2) * (L + 1) + x.1]!
  else 0

def pairsL (L : ℕ) : List (ℕ × ℕ) := (List.range' 0 (L + 1)).flatMap fun t => (List.range' 0 (L + 1)).map fun h => (t, h)

/-- the dense A1 row of the hub x -/
def R1 (L : ℕ) (sidx : Array ℕ) (x : ℕ × ℕ × ℕ) (wA y : ℕ → ℝ) : ℝ := ((pairsL L).map (eT1 L sidx x wA y)).sum

/-! ### The entry loop of a hub row -/

structure EI1 (L P bb g tp nS : ℕ) (sidx : Array ℕ) (cm0 : Std.HashMap ℕ ℕ) (i0 q0 l0 cs0 gg0 : Array ℕ)
    (ps : List (ℕ × ℕ)) (cm : Std.HashMap ℕ ℕ) (clo chi i q l cs gg : Array ℕ) : Prop where
  map : MapInv P cm clo chi
  ext : Ext cm0 cm
  pi : Pref i0 i
  pq : Pref q0 q
  pl : Pref l0 l
  pc : Pref cs0 cs
  pg : Pref gg0 gg
  szq : q.size = i.size + 1
  szc : cs.size = l.size
  szg : gg.size = l.size
  qle : ∀ e < q.size, q[e]! ≤ l.size
  qmono : ∀ e < i.size, q[e]! ≤ q[e + 1]!
  qlast : q[i.size]! = l.size
  ind : ∀ e < i.size, i[e]! < nS
  lab : ∀ j < l.size, l[j]! ≤ 2 * L
  cls : ∀ j < l.size, cs[j]! < clo.size
  sem : ∀ (i' q' l' cs' gg' : Array ℕ) (κ wA y : ℕ → ℝ), Pref i i' → Pref q q' → Pref l l' → Pref cs cs' →
    Pref gg gg' → Compat κ cm →
    ((List.range' i0.size (i.size - i0.size)).map fun e => entSum1 q' l' cs' gg' κ wA e * y i'[e]!).sum =
      (ps.map (eT1 L sidx (bb, g, tp) wA y)).sum

def EI1s (L P bb g tp nS : ℕ) (sidx : Array ℕ) (s0 : St8) (ps : List (ℕ × ℕ)) (s : St8) : Prop :=
  EI1 L P bb g tp nS sidx s0.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1 s0.2.2.2.2.2.2.2 ps
    s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2

theorem entStep1_spec {L P bb g tp nS : ℕ} (hL : L ≤ 63) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L)
    {sidx : Array ℕ} (hS : ∀ t h, t ≤ L → h ≤ L → admB t h bb = true → sidx[(t * (L + 1) + h) * (L + 1) + bb]! < nS)
    {s0 : St8} {ps : List (ℕ × ℕ)} {s : St8} (H : EI1s L P bb g tp nS sidx s0 ps s) (t h : ℕ) (ht : t ≤ L)
    (hh : h ≤ L) : EI1s L P bb g tp nS sidx s0 (ps ++ [(t, h)]) (entStep1 L P bb g tp t sidx s h) := by
  obtain ⟨cm, clo, chi, i, q, l, cs, gg⟩ := s
  have HH : EI1 L P bb g tp nS sidx s0.1 s0.2.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 s0.2.2.2.2.2.2.1 s0.2.2.2.2.2.2.2 ps
    cm clo chi i q l cs gg := H
  have hszq := HH.szq
  have hqlast := HH.qlast
  have hi0 : s0.2.2.2.1.size ≤ i.size := HH.pi.1
  by_cases hadm : admB t h bb = true
  · have H0 : TI1 L P bb g tp t h cm l cs gg [] (cm, clo, chi, l, cs, gg, 0) :=
      ⟨tic_start P (2 * L) _ HH.map HH.szc HH.lab HH.cls, pref_refl gg, HH.szg, fun j _ h2 => by dsimp only at h2; omega⟩
    have HT := tupFold1_list hL hbb hg htp ht hh (List.range' 0 (2 * L + 1)) [] _ (labels_le L) H0
    rw [List.nil_append] at HT
    unfold entStep1 tupFold1
    rw [if_pos hadm]
    dsimp only
    generalize (List.range' 0 (2 * L + 1)).foldl (tupStep1 L P bb g tp t h) (cm, clo, chi, l, cs, gg, 0) = r at HT ⊢
    obtain ⟨cm1, clo1, chi1, l1, cs1, gg1, cnt1⟩ := r
    have hc : TIc P (2 * L) (fun a => G2Num.Link.sixjSqR bb g tp a t h) cm l cs (List.range' 0 (2 * L + 1))
      cm1 clo1 chi1 l1 cs1 cnt1 := HT.core
    have hpg1 : Pref gg gg1 := HT.pg
    have hszg1 : gg1.size = l1.size := HT.szg
    have hgm1 : ∀ j, l.size ≤ j → j < l1.size → gg1[j]! = g + 1 := HT.gm
    have hcnt := hc.hcnt
    have hll1 : l.size ≤ l1.size := hc.pl.1
    by_cases hpos : cnt1 > 0
    · rw [if_pos hpos]
      unfold EI1s
      dsimp only
      refine ⟨hc.map, ext_trans HH.ext hc.ext, pref_trans HH.pi (pref_push i _), pref_trans HH.pq (pref_push q _),
        pref_trans HH.pl hc.pl, pref_trans HH.pc hc.pc, pref_trans HH.pg hpg1,
        by simp only [Array.size_push, hszq], hc.szc, hszg1, ?_, ?_, ?_, ?_, hc.lab, hc.cls, ?_⟩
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
          exact hS t h ht hh hadm
      · intro i' q' l' cs' gg' κ wA y hi' hq' hl' hc' hg' h3
        have e1 : (i.push (sidx[(t * (L + 1) + h) * (L + 1) + bb]!)).size = i.size + 1 := Array.size_push ..
        have hv : i'[i.size]! = sidx[(t * (L + 1) + h) * (L + 1) + bb]! := pref_push_at hi'
        have hq1 : q'[i.size]! = l.size := by
          rw [hq'.2 i.size (by simp only [Array.size_push]; omega), push_get_lt q _ i.size (by omega), hqlast]
        have hq2 : q'[i.size + 1]! = l1.size := by
          rw [← hszq]
          exact pref_push_at hq'
        have hseg : entSum1 q' l' cs' gg' κ wA i.size = (g + 1 : ℝ) * segSum l' cs' κ wA l.size l1.size := by
          unfold entSum1 segSum
          rw [hq1, hq2, ← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range'_1] at hj
          rw [hg'.2 j (by omega), hgm1 j (by omega) (by omega)]
          push_cast
          ring
        rw [e1, sum_range'_succ _ _ _ hi0,
          HH.sem i' q' l' cs' gg' κ wA y (pref_trans (pref_push i _) hi') (pref_trans (pref_push q _) hq')
            (pref_trans hc.pl hl') (pref_trans hc.pc hc') (pref_trans hpg1 hg') (compat_of_ext h3 hc.ext),
          List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hseg, hv, hc.sem l' cs' κ wA hl' hc' h3]
        unfold eT1 T1v
        dsimp only
        rw [if_pos hadm]
    · rw [if_neg hpos]
      have hl1 : l1.size = l.size := by omega
      unfold EI1s
      dsimp only
      refine ⟨hc.map, ext_trans HH.ext hc.ext, HH.pi, HH.pq, pref_trans HH.pl hc.pl, pref_trans HH.pc hc.pc,
        pref_trans HH.pg hpg1, hszq, hc.szc, hszg1, fun e he => ?_, HH.qmono, by rw [hqlast, hl1], HH.ind, hc.lab,
        hc.cls, ?_⟩
      · rw [hl1]
        exact HH.qle e he
      · intro i' q' l' cs' gg' κ wA y hi' hq' hl' hc' hg' h3
        rw [HH.sem i' q' l' cs' gg' κ wA y hi' hq' (pref_trans hc.pl hl') (pref_trans hc.pc hc') (pref_trans hpg1 hg')
          (compat_of_ext h3 hc.ext), List.map_append, List.sum_append]
        have hz := hc.sem l1 cs1 κ wA (pref_refl _) (pref_refl _) h3
        rw [hl1, segSum_self] at hz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        unfold eT1 T1v
        dsimp only
        rw [if_pos hadm, ← hz]
        ring
  · unfold entStep1
    rw [if_neg hadm]
    unfold EI1s
    dsimp only
    refine ⟨HH.map, HH.ext, HH.pi, HH.pq, HH.pl, HH.pc, HH.pg, HH.szq, HH.szc, HH.szg, HH.qle, HH.qmono, HH.qlast,
      HH.ind, HH.lab, HH.cls, fun i' q' l' cs' gg' κ wA y hi' hq' hl' hc' hg' h3 => ?_⟩
    rw [HH.sem i' q' l' cs' gg' κ wA y hi' hq' hl' hc' hg' h3, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold eT1
    dsimp only
    rw [if_neg hadm, add_zero]

theorem entFoldH1 {L P bb g tp nS : ℕ} (hL : L ≤ 63) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) {sidx : Array ℕ}
    (hS : ∀ t h, t ≤ L → h ≤ L → admB t h bb = true → sidx[(t * (L + 1) + h) * (L + 1) + bb]! < nS) {s0 : St8}
    (t : ℕ) (ht : t ≤ L) (lh : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (s : St8), (∀ h ∈ lh, h ≤ L) → EI1s L P bb g tp nS sidx s0 ps s →
      EI1s L P bb g tp nS sidx s0 (ps ++ lh.map fun h => (t, h)) (lh.foldl (entStep1 L P bb g tp t sidx) s) := by
  induction lh with
  | nil =>
    intro ps s _ H
    rw [List.map_nil, List.append_nil, List.foldl_nil]
    exact H
  | cons h lh ih =>
    intro ps s hl H
    rw [List.foldl_cons, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    exact ih _ _ (fun h' hh' => hl h' (List.mem_cons_of_mem _ hh'))
      (entStep1_spec hL hbb hg htp hS H t h ht (hl h (List.mem_cons_self ..)))

theorem entFoldT1 {L P bb g tp nS : ℕ} (hL : L ≤ 63) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) {sidx : Array ℕ}
    (hS : ∀ t h, t ≤ L → h ≤ L → admB t h bb = true → sidx[(t * (L + 1) + h) * (L + 1) + bb]! < nS) {s0 : St8}
    (lt : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (s : St8), (∀ t ∈ lt, t ≤ L) → EI1s L P bb g tp nS sidx s0 ps s →
      EI1s L P bb g tp nS sidx s0 (ps ++ lt.flatMap fun t => (List.range' 0 (L + 1)).map fun h => (t, h))
        (lt.foldl (fun b t => (List.range' 0 (L + 1)).foldl (entStep1 L P bb g tp t sidx) b) s) := by
  induction lt with
  | nil =>
    intro ps s _ H
    rw [List.flatMap_nil, List.append_nil, List.foldl_nil]
    exact H
  | cons t lt ih =>
    intro ps s hl H
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih _ _ (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))
      (entFoldH1 hL hbb hg htp hS t (hl t (List.mem_cons_self ..)) _ ps s
        (fun h hh => by rw [List.mem_range'_1] at hh; omega) H)

theorem entFold1_spec {L P bb g tp nS : ℕ} (hL : L ≤ 63) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (htp : tp ≤ L) {sidx : Array ℕ}
    (hS : ∀ t h, t ≤ L → h ≤ L → admB t h bb = true → sidx[(t * (L + 1) + h) * (L + 1) + bb]! < nS) (s : St8)
    (H : EI1s L P bb g tp nS sidx s [] s) : EI1s L P bb g tp nS sidx s (pairsL L) (entFold1 L P bb g tp sidx s) := by
  unfold entFold1 pairsL
  have h1 := entFoldT1 hL hbb hg htp hS (List.range' 0 (L + 1)) [] s
    (fun t ht => by rw [List.mem_range'_1] at ht; omega) H
  rw [List.nil_append] at h1
  exact h1

/-! ### The row loop over the hubs -/

structure RI1 (L P nS : ℕ) (sidx : Array ℕ) (H : List (ℕ × ℕ × ℕ)) (cm : Std.HashMap ℕ ℕ)
    (clo chi p i q l cs gg : Array ℕ) : Prop where
  map : MapInv P cm clo chi
  szp : p.size = H.length + 1
  p0 : p[0]! = 0
  ple : ∀ r < p.size, p[r]! ≤ i.size
  pmono : ∀ r < H.length, p[r]! ≤ p[r + 1]!
  plast : p[H.length]! = i.size
  szq : q.size = i.size + 1
  szc : cs.size = l.size
  szg : gg.size = l.size
  qle : ∀ e < q.size, q[e]! ≤ l.size
  qmono : ∀ e < i.size, q[e]! ≤ q[e + 1]!
  qlast : q[i.size]! = l.size
  ind : ∀ e < i.size, i[e]! < nS
  lab : ∀ j < l.size, l[j]! ≤ 2 * L
  cls : ∀ j < l.size, cs[j]! < clo.size
  sem : ∀ (p' i' q' l' cs' gg' : Array ℕ) (κ wA y : ℕ → ℝ), Pref p p' → Pref i i' → Pref q q' → Pref l l' →
    Pref cs cs' → Pref gg gg' → Compat κ cm → ∀ r < H.length,
      G2Num.PilotF5c.csrRow p' i' (entSum1 q' l' cs' gg' κ wA) y r = R1 L sidx H[r]! wA y

def RI1s (L P nS : ℕ) (sidx : Array ℕ) (H : List (ℕ × ℕ × ℕ)) (s : St9) : Prop :=
  RI1 L P nS sidx H s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1
    s.2.2.2.2.2.2.2.2

theorem rowStep1_adm {L P nS : ℕ} (hL : L ≤ 63) {sidx : Array ℕ}
    (hS : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true → sidx[(t * (L + 1) + h) * (L + 1) + b]! < nS)
    {H : List (ℕ × ℕ × ℕ)} {s : St9} (HR : RI1s L P nS sidx H s) (bb g tp : ℕ) (hbb : bb ≤ L) (hg : g ≤ 2 * L)
    (htp : tp ≤ L) (hadm : admB bb g tp = true) :
    RI1s L P nS sidx (H ++ [(bb, g, tp)]) (rowStep1 L P bb g sidx s tp) := by
  obtain ⟨cm, clo, chi, p, i, q, l, cs, gg⟩ := s
  have HH : RI1 L P nS sidx H cm clo chi p i q l cs gg := HR
  have hS' : ∀ t h, t ≤ L → h ≤ L → admB t h bb = true → sidx[(t * (L + 1) + h) * (L + 1) + bb]! < nS :=
    fun t h ht hh ha => hS t h bb ht hh hbb ha
  have H0 : EI1s L P bb g tp nS sidx (cm, clo, chi, i, q, l, cs, gg) [] (cm, clo, chi, i, q, l, cs, gg) := by
    unfold EI1s
    dsimp only
    exact ⟨HH.map, ext_refl cm, pref_refl i, pref_refl q, pref_refl l, pref_refl cs, pref_refl gg, HH.szq, HH.szc,
      HH.szg, HH.qle, HH.qmono, HH.qlast, HH.ind, HH.lab, HH.cls, fun i' q' l' cs' gg' κ wA y _ _ _ _ _ _ => by
        simp only [Nat.sub_self, List.range'_zero, List.map_nil, List.sum_nil]⟩
  have HE := entFold1_spec hL hbb hg htp hS' _ H0
  unfold rowStep1
  rw [if_pos hadm]
  dsimp only
  generalize entFold1 L P bb g tp sidx (cm, clo, chi, i, q, l, cs, gg) = r at HE ⊢
  obtain ⟨cm1, clo1, chi1, i1, q1, l1, cs1, gg1⟩ := r
  have HE' : EI1 L P bb g tp nS sidx cm i q l cs gg (pairsL L) cm1 clo1 chi1 i1 q1 l1 cs1 gg1 := HE
  have hszp := HH.szp
  have hplast := HH.plast
  have hii1 : i.size ≤ i1.size := HE'.pi.1
  unfold RI1s
  dsimp only
  refine ⟨HE'.map, by simp only [Array.size_push, List.length_append, List.length_singleton, hszp], ?_, ?_, ?_, ?_,
    HE'.szq, HE'.szc, HE'.szg, HE'.qle, HE'.qmono, HE'.qlast, HE'.ind, HE'.lab, HE'.cls, ?_⟩
  · rw [push_get_lt p _ 0 (by omega)]
    exact HH.p0
  · intro r hr
    simp only [Array.size_push] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [push_get_lt p _ r hr]
      exact le_trans (HH.ple r hr) hii1
    · rw [push_get_eq]
  · intro r hr
    rw [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [push_get_lt p _ r (by omega), push_get_lt p _ (r + 1) (by omega)]
      exact HH.pmono r hr
    · rw [push_get_lt p _ H.length (by omega), hplast, ← hszp, push_get_eq]
      exact hii1
  · rw [List.length_append, List.length_singleton, ← hszp, push_get_eq]
  · intro p' i' q' l' cs' gg' κ wA y hp' hi' hq' hl' hc' hg' h3 r hr
    rw [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [lget_append_lt H _ r hr]
      exact HH.sem p' i' q' l' cs' gg' κ wA y (pref_trans (pref_push p _) hp') (pref_trans HE'.pi hi')
        (pref_trans HE'.pq hq') (pref_trans HE'.pl hl') (pref_trans HE'.pc hc') (pref_trans HE'.pg hg')
        (compat_of_ext h3 HE'.ext) r hr
    · rw [lget_append_eq]
      have hp1 : p'[H.length]! = i.size := by
        rw [hp'.2 H.length (by simp only [Array.size_push]; omega), push_get_lt p _ H.length (by omega), hplast]
      have hp2 : p'[H.length + 1]! = i1.size := by
        rw [← hszp]
        exact pref_push_at hp'
      unfold G2Num.PilotF5c.csrRow G2Num.PilotF5c.rowEnts
      rw [hp1, hp2]
      exact HE'.sem i' q' l' cs' gg' κ wA y hi' hq' hl' hc' hg' h3

theorem rowFoldTP1 {L P nS : ℕ} (hL : L ≤ 63) {sidx : Array ℕ}
    (hS : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true → sidx[(t * (L + 1) + h) * (L + 1) + b]! < nS)
    (bb g : ℕ) (hbb : bb ≤ L) (hg : g ≤ 2 * L) (ltp : List ℕ) :
    ∀ (H : List (ℕ × ℕ × ℕ)) (s : St9), (∀ tp ∈ ltp, tp ≤ L) → RI1s L P nS sidx H s →
      RI1s L P nS sidx (H ++ (ltp.filter fun tp => admB bb g tp).map fun tp => (bb, g, tp))
        (ltp.foldl (rowStep1 L P bb g sidx) s) := by
  induction ltp with
  | nil =>
    intro H s _ HR
    rw [List.filter_nil, List.map_nil, List.append_nil, List.foldl_nil]
    exact HR
  | cons tp ltp ih =>
    intro H s hl HR
    have hl' : ∀ tp ∈ ltp, tp ≤ L := fun tp' h' => hl tp' (List.mem_cons_of_mem _ h')
    rw [List.foldl_cons, List.filter_cons]
    by_cases hadm : admB bb g tp = true
    · rw [if_pos hadm, List.map_cons, ← List.singleton_append, ← List.append_assoc]
      exact ih _ _ hl' (rowStep1_adm hL hS HR bb g tp hbb hg (hl tp (List.mem_cons_self ..)) hadm)
    · have e : rowStep1 L P bb g sidx s tp = s := by
        unfold rowStep1
        rw [if_neg hadm]
      rw [e, if_neg hadm]
      exact ih _ _ hl' HR

theorem rowFoldG1 {L P nS : ℕ} (hL : L ≤ 63) {sidx : Array ℕ}
    (hS : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true → sidx[(t * (L + 1) + h) * (L + 1) + b]! < nS)
    (bb : ℕ) (hbb : bb ≤ L) (lg : List ℕ) :
    ∀ (H : List (ℕ × ℕ × ℕ)) (s : St9), (∀ g ∈ lg, g ≤ 2 * L) → RI1s L P nS sidx H s →
      RI1s L P nS sidx (H ++ lg.flatMap fun g => ((List.range' 0 (L + 1)).filter fun tp => admB bb g tp).map
        fun tp => (bb, g, tp)) (lg.foldl (fun b g => (List.range' 0 (L + 1)).foldl (rowStep1 L P bb g sidx) b) s) := by
  induction lg with
  | nil =>
    intro H s _ HR
    rw [List.flatMap_nil, List.append_nil, List.foldl_nil]
    exact HR
  | cons g lg ih =>
    intro H s hl HR
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih _ _ (fun g' h' => hl g' (List.mem_cons_of_mem _ h'))
      (rowFoldTP1 hL hS bb g hbb (hl g (List.mem_cons_self ..)) _ H s
        (fun tp htp => by rw [List.mem_range'_1] at htp; omega) HR)

theorem rowFoldBB1 {L P nS : ℕ} (hL : L ≤ 63) {sidx : Array ℕ}
    (hS : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true → sidx[(t * (L + 1) + h) * (L + 1) + b]! < nS)
    (lb : List ℕ) :
    ∀ (H : List (ℕ × ℕ × ℕ)) (s : St9), (∀ bb ∈ lb, bb ≤ L) → RI1s L P nS sidx H s →
      RI1s L P nS sidx (H ++ lb.flatMap fun bb => (List.range' 0 (2 * L + 1)).flatMap fun g =>
        ((List.range' 0 (L + 1)).filter fun tp => admB bb g tp).map fun tp => (bb, g, tp))
        (lb.foldl (fun b bb => (List.range' 0 (2 * L + 1)).foldl (fun b g =>
          (List.range' 0 (L + 1)).foldl (rowStep1 L P bb g sidx) b) b) s) := by
  induction lb with
  | nil =>
    intro H s _ HR
    rw [List.flatMap_nil, List.append_nil, List.foldl_nil]
    exact HR
  | cons bb lb ih =>
    intro H s hl HR
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih _ _ (fun b' h' => hl b' (List.mem_cons_of_mem _ h'))
      (rowFoldG1 hL hS bb (hl bb (List.mem_cons_self ..)) _ H s
        (fun g hg => by rw [List.mem_range'_1] at hg; omega) HR)

/-- ★ the A1 factor: rows = the admissible hubs, with the dense row values R1 -/
theorem a1Fold_spec {L P nS : ℕ} (hL : L ≤ 63) {sidx : Array ℕ}
    (hS : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true → sidx[(t * (L + 1) + h) * (L + 1) + b]! < nS) :
    RI1s L P nS sidx (admHubs L) (a1Fold L P sidx) := by
  have h0 : RI1s L P nS sidx [] (∅, #[], #[], #[0], #[], #[0], #[], #[], #[]) := by
    unfold RI1s
    dsimp only
    refine ⟨mapInv_empty P, rfl, rfl, fun r hr => ?_, fun r hr => absurd hr (by simp), rfl, rfl, rfl, rfl,
      fun e he => ?_, fun e he => absurd he (by simp), rfl, fun e he => absurd he (by simp),
      fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp),
      fun p' i' q' l' cs' gg' κ wA y _ _ _ _ _ _ _ r hr => absurd hr (by simp)⟩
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
  unfold a1Fold
  have h1 := rowFoldBB1 hL hS (List.range' 0 (L + 1)) [] _ (fun bb hb => by rw [List.mem_range'_1] at hb; omega) h0
  rw [List.nil_append] at h1
  exact h1

end G2S4a.L53
