/- generated from G2SJ.S0cM cfe8fc42 -/
/-
G2SJ.S0cM (kernel-only, the small-J core c, N = 3): the factor facts of S0c (the dense columns of stage 2) in the
transported S0 world (namespace G2Num.CertSJ3N.M): the interval factors (Fac) of the point family, before their limb form, enclose
the factor data at t = 0 (as ptA1_mem/ptA2_mem without the last step mem_toFacM), they are well formed (TupWF of L5.3),
and the transposes of two factors with the same CSR pattern have the same pattern (transposeF reads only the pattern for indptr
and indices).
-/
import G2Num.SJ3N.L5S0r3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertS3c

theorem opfam_A1 (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : ℕ) (Dr Dl : Array IVec) (f k : ℕ)
    (hf : f < 2) (hk : k ≤ ord) :
    ((buildOp S swap fams ord Dr Dl).A1[f]!)[k]! =
      assembleF S.t1 S S.off1 ((wsOf fams f k).map toPlo) ((wsOf fams f k).map toPhi) := by
  unfold buildOp
  dsimp only
  rw [map01 _ f hf, get_range_map _ (by omega)]
  rfl

theorem opfam_A2 (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : ℕ) (Dr Dl : Array IVec) (f k : ℕ)
    (hf : f < 2) (hk : k ≤ ord) :
    ((buildOp S swap fams ord Dr Dl).A2[f]!)[k]! =
      assembleF S.t2 S S.off2 ((wsOf fams f k).map toPlo) ((wsOf fams f k).map toPhi) := by
  unfold buildOp
  dsimp only
  rw [map01 _ f hf, get_range_map _ (by omega)]
  rfl

/-- the interval factors of A1 enclose the factor data at t = 0 (ptA1_mem before mem_toFacM) -/
theorem ptA1F_mem (iv : IvData) (hC : HypC3 iv) (κc : ℕ → ℝ) (hL : L53At3 iv κc) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A1[f]!)[k]!).Mem (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0 f k) := by
  have hmod : iv.model = 3 := hC.1
  obtain ⟨hwf1, _, hce1, _⟩ := hL
  rw [PTOf_eq, buildPT_eq, opfam_A1 _ _ _ _ _ _ f k hf hk]
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hfs : (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsPT; simp
  unfold aRe3
  refine mem_assembleF (w := fun l =>
    iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else
      wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) 0) hce1 ?_ ?_
  · intro l hl
    have hl' : l < (wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k).size := by simpa using hl
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsPT_mem3 iv hC f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  · intro e he q hq
    have := hwf1.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

/-- the interval factors of A2 enclose the factor data at t = 0 (ptA2_mem before mem_toFacM) -/
theorem ptA2F_mem (iv : IvData) (hC : HypC3 iv) (κc : ℕ → ℝ) (hL : L53At3 iv κc) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A2[f]!)[k]!).Mem (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0 f k) := by
  have hmod : iv.model = 3 := hC.1
  obtain ⟨_, hwf2, _, hce2⟩ := hL
  rw [PTOf_eq, buildPT_eq, opfam_A2 _ _ _ _ _ _ f k hf hk]
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m3 iv hmod]; rfl
  have hfs : (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsPT; simp
  unfold aRe3
  refine mem_assembleF (w := fun l =>
    iteratedDeriv k (if f = 0 then wPl3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l else
      wIn3 (G2Num.LinkS3c.J0S3 iv) (cR iv) (kapR iv) l) 0) hce2 ?_ ?_
  · intro l hl
    have hl' : l < (wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k).size := by simpa using hl
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsPT_mem3 iv hC f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  · intro e he q hq
    have := hwf2.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

theorem ptA1F_shape (iv : IvData) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A1[f]!)[k]!).nr = (SOf iv).t1.nr ∧ (((PTOf iv).A1[f]!)[k]!).indptr = (SOf iv).t1.indptr ∧
      (((PTOf iv).A1[f]!)[k]!).indices = (SOf iv).t1.indices := by
  rw [PTOf_eq, buildPT_eq, opfam_A1 _ _ _ _ _ _ f k hf hk, assembleF_spec]
  exact ⟨rfl, rfl, rfl⟩

theorem ptA2F_shape (iv : IvData) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A2[f]!)[k]!).nr = (SOf iv).t2.nr ∧ (((PTOf iv).A2[f]!)[k]!).indptr = (SOf iv).t2.indptr ∧
      (((PTOf iv).A2[f]!)[k]!).indices = (SOf iv).t2.indices := by
  rw [PTOf_eq, buildPT_eq, opfam_A2 _ _ _ _ _ _ f k hf hk, assembleF_spec]
  exact ⟨rfl, rfl, rfl⟩

/-- a well-formed tuple factor gives a well-formed CSR factor -/
theorem wf_of_tupWF {F : Fac} {T : Tup} {nr nc Lv : ℕ} (hT : TupWF T nr nc Lv) (h1 : F.nr = T.nr)
    (h2 : F.indptr = T.indptr) (h3 : F.indices = T.indices) : F.WF nc := by
  obtain ⟨hnr, hsz, h0, hmono, hend, hcol, _, _⟩ := hT
  have e1 : F.nr = nr := h1.trans hnr
  refine ⟨by rw [h2, e1]; exact hsz, by rw [h2]; exact h0, fun r hr => by rw [h2]; exact hmono r (e1 ▸ hr),
    by rw [h2, h3, e1]; exact hend, fun e he => by rw [h3] at he ⊢; exact hcol e he⟩

/-! ### the pattern of a transpose -/

theorem trStep_pat (F F' : Fac) (hi : F.indices = F'.indices) (r : ℕ) (b b' : TrSt) (h1 : b.1 = b'.1) (h2 : b.2.1 = b'.2.1)
    (e : ℕ) : (trStep F r b e).1 = (trStep F' r b' e).1 ∧ (trStep F r b e).2.1 = (trStep F' r b' e).2.1 := by
  unfold trStep
  rw [hi, h1, h2]
  exact ⟨rfl, rfl⟩

theorem foldl_trStep_pat (F F' : Fac) (hi : F.indices = F'.indices) (r : ℕ) :
    ∀ (L : List ℕ) (b b' : TrSt), b.1 = b'.1 → b.2.1 = b'.2.1 →
      (L.foldl (trStep F r) b).1 = (L.foldl (trStep F' r) b').1 ∧
        (L.foldl (trStep F r) b).2.1 = (L.foldl (trStep F' r) b').2.1 := by
  intro L
  induction L with
  | nil => intro b b' h1 h2; exact ⟨h1, h2⟩
  | cons e L ih =>
    intro b b' h1 h2
    obtain ⟨g1, g2⟩ := trStep_pat F F' hi r b b' h1 h2 e
    exact ih _ _ g1 g2

theorem foldl_trRow_pat (F F' : Fac) (hp : F.indptr = F'.indptr) (hi : F.indices = F'.indices) :
    ∀ (L : List ℕ) (b b' : TrSt), b.1 = b'.1 → b.2.1 = b'.2.1 →
      (L.foldl (trRow F) b).1 = (L.foldl (trRow F') b').1 ∧ (L.foldl (trRow F) b).2.1 = (L.foldl (trRow F') b').2.1 := by
  intro L
  induction L with
  | nil => intro b b' h1 h2; exact ⟨h1, h2⟩
  | cons r L ih =>
    intro b b' h1 h2
    simp only [List.foldl_cons]
    have hr := foldl_trStep_pat F F' hi r (rowEnts F.indptr r) b b' h1 h2
    have e : rowEnts F.indptr r = rowEnts F'.indptr r := by rw [hp]
    apply ih
    · show ((rowEnts F.indptr r).foldl (trStep F r) b).1 = ((rowEnts F'.indptr r).foldl (trStep F' r) b').1
      rw [← e]; exact hr.1
    · show ((rowEnts F.indptr r).foldl (trStep F r) b).2.1 = ((rowEnts F'.indptr r).foldl (trStep F' r) b').2.1
      rw [← e]; exact hr.2

theorem trCnt_pat (F F' : Fac) (hi : F.indices = F'.indices) (nc : ℕ) : trCnt F nc = trCnt F' nc := by
  unfold trCnt cntStep
  rw [hi]

/-- two factors with the same CSR pattern have transposes with the same CSR pattern -/
theorem transposeF_pat (F F' : Fac) (hn : F.nr = F'.nr) (hp : F.indptr = F'.indptr) (hi : F.indices = F'.indices) (nc : ℕ) :
    (transposeF F nc).indptr = (transposeF F' nc).indptr ∧ (transposeF F nc).indices = (transposeF F' nc).indices ∧
      (transposeF F nc).nr = (transposeF F' nc).nr := by
  rw [transposeF_spec, transposeF_spec]
  refine ⟨trCnt_pat F F' hi nc, ?_, rfl⟩
  show (trFin F nc).2.1 = (trFin F' nc).2.1
  unfold trFin trInit
  rw [hn]
  exact (foldl_trRow_pat F F' hp hi (List.range' 0 F'.nr) _ _ (by rw [trCnt_pat F F' hi nc]) (by rw [hi])).2

end G2Num.CertSJ3N.M
