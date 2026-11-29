/- patched from L5S0b.lean 5d176907 with (2 replacements) -/
/- generated (mode m2s4c) from L5S0b.lean 0436dbd3 -/
/-
G2Num.SJ4.L5S0b (kernel-only; S0.1 part 2, core 5c, model 4): the tuple factors of the point family (opfam_A1M / A2M: buildOp's factors are
toFacM ∘ assembleF of the weight families), the weight enclosures (wsPT_mem: wfam_holds with the Bessel data at J0, deriv_holds at t = 0),
the factor enclosures (ptA1_mem, ptA2_mem: mem_assembleF, mem_toFacM), the CSR facts from TupWF, and the assembly:
ptEncl2_of_labels : (∀ L, StLabels L) → stmt_S0_ptEncl2 and ptEncl2_of_enum : stmt_stRep_isEnum → stmt_S0_ptEncl2 (
enumeration gives the state labels).
-/
import G2Num.SJ4.L5S0a

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-! ### the factors of buildOp -/

/-- the weight array of flag f and order k -/
def wsOf (fams : Array (Array SI × Array SI)) (f k : ℕ) : Array SI := fams.map (fun pr => (if f == 0 then pr.1 else pr.2)[k]!)

theorem get01 (f : ℕ) (hf : f < 2) : (#[0, 1] : Array ℕ)[f]! = f := by
  interval_cases f <;> rfl

theorem map01 {β : Type} [Inhabited β] (G : ℕ → β) (f : ℕ) (hf : f < 2) : ((#[0, 1] : Array ℕ).map G)[f]! = G f := by
  rw [getElem!_amap G _ (by simp; omega), get01 f hf]

theorem opfam_A1M (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : ℕ) (Dr Dl : Array IVec) (f k : ℕ)
    (hf : f < 2) (hk : k ≤ ord) :
    ((buildOp S swap fams ord Dr Dl).A1M[f]!)[k]! =
      toFacM (assembleF S.t1 S S.off1 ((wsOf fams f k).map toPlo) ((wsOf fams f k).map toPhi)) := by
  unfold buildOp
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), map01 _ f hf]
  rw [getElem!_amap _ _ (by simp; omega), get_range_map _ (by omega)]
  rfl

theorem opfam_A2M (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : ℕ) (Dr Dl : Array IVec) (f k : ℕ)
    (hf : f < 2) (hk : k ≤ ord) :
    ((buildOp S swap fams ord Dr Dl).A2M[f]!)[k]! =
      toFacM (assembleF S.t2 S S.off2 ((wsOf fams f k).map toPlo) ((wsOf fams f k).map toPhi)) := by
  unfold buildOp
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), map01 _ f hf]
  rw [getElem!_amap _ _ (by simp; omega), get_range_map _ (by omega)]
  rfl

/-- the weight families of buildPT -/
def famsPT (cf : Cfg) (B0 : BTab) (kap : SI) : Array (Array SI × Array SI) :=
  (Array.range (cf.LV + 1)).map (fun l => wfam B0.W[l]! B0.r[l]! B0.r1[l]! B0.r2[l]! B0.r3[l]! (kap.divN 5))

theorem buildPT_eq (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) :
    buildPT cf S st B0 kap linv swap = buildOp S swap (famsPT cf B0 kap) 2 (buildPT cf S st B0 kap linv swap).Dr
      (buildPT cf S st B0 kap linv swap).Dl := rfl

theorem PTOf_eq (iv : IvData) :
    PTOf iv = buildPT (cfOf iv) (SOf iv) (stOf iv) (B0sOf iv) (kapOf iv) SI.one (swpOf iv) := rfl

/-! ### the weight enclosures at t = 0 -/

theorem wPl_zero (J0 c κ : ℝ) (l : ℕ) : wPl J0 c κ l 0 = W4 J0 l * c := by
  unfold wPl; simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]; ring

theorem wsPT_mem (iv : IvData) (hC : HypC iv) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) (l : ℕ) (hl : l ≤ (cfOf iv).LV) :
    ((wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k)[l]!).Mem
      (iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) 0) := by
  have H := hyp4_of_hypC iv hC
  have hJ0 := J0F_pos iv hC
  have hB := G2Num.L5S.bessel_J0S_holds iv (cfOf iv) H l hl
  have hW : ((B0sOf iv).W[l]!).Mem (W4 (G2Num.Link5c.J0S iv) l * cR iv) := by
    rw [B0sOf_W iv l hl]
    exact SI.mem_mul hB.2.1 (SI.mem_pt iv.cwQ)
  have hr3 := bessel_J0_r3 iv (cfOf iv) H l hl
  have hs : ((kapOf iv).divN 5).Mem (kapR iv / 5) := by
    have h := SI.mem_divN 5 (by norm_num) (SI.mem_pt iv.kapQ)
    rwa [show ((5 : ℤ) : ℝ) = 5 by norm_num] at h
  have hwf := wfam_holds _ _ _ _ _ _ _ _ _ _ _ _ hW hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2 hr3 hs k (by omega)
  have hd := deriv_holds (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) 0 l k (by simpa using hJ0) (by omega)
  simp only [add_zero] at hd
  rw [wPl_zero] at hd
  have hsz : l < (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size := by unfold famsPT; simp; omega
  unfold wsOf
  rw [getElem!_amap _ _ hsz]
  unfold famsPT
  rw [get_range_map _ (by omega)]
  interval_cases f
  · simp only [beq_self_eq_true, if_true, if_pos rfl]
    rw [hd.1]
    exact hwf.1
  · simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, if_false, if_neg (show (1 : ℕ) ≠ 0 by omega)]
    rw [hd.2]
    exact hwf.2

/-! ### the factor enclosures -/

theorem ptA1_mem (iv : IvData) (hC : HypC iv) (κc : ℕ → ℝ) (hL : L53At iv κc) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A1M[f]!)[k]!).MemM (aRe iv (SOf iv).t1 (SOf iv).off1 κc 0 f k) := by
  have hmod : iv.model = 4 := hC.1
  obtain ⟨hwf1, _, hce1, _⟩ := hL
  rw [PTOf_eq, buildPT_eq, opfam_A1M _ _ _ _ _ _ f k hf hk]
  apply mem_toFacM
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m4 iv hmod]; rfl
  have hfs : (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsPT; simp
  unfold aRe
  refine mem_assembleF (w := fun l =>
    iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) 0) hce1 ?_ ?_
  · intro l hl
    have hl' : l < (wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k).size := by simpa using hl
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsPT_mem iv hC f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  · intro e he q hq
    have := hwf1.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

theorem ptA2_mem (iv : IvData) (hC : HypC iv) (κc : ℕ → ℝ) (hL : L53At iv κc) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A2M[f]!)[k]!).MemM (aRe iv (SOf iv).t2 (SOf iv).off2 κc 0 f k) := by
  have hmod : iv.model = 4 := hC.1
  obtain ⟨_, hwf2, _, hce2⟩ := hL
  rw [PTOf_eq, buildPT_eq, opfam_A2M _ _ _ _ _ _ f k hf hk]
  apply mem_toFacM
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m4 iv hmod]; rfl
  have hfs : (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)).size = (cfOf iv).LV + 1 := by unfold famsPT; simp
  unfold aRe
  refine mem_assembleF (w := fun l =>
    iteratedDeriv k (if f = 0 then wPl (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l else wIn (G2Num.Link5c.J0S iv) (cR iv) (kapR iv) l) 0) hce2 ?_ ?_
  · intro l hl
    have hl' : l < (wsOf (famsPT (cfOf iv) (B0sOf iv) (kapOf iv)) f k).size := by simpa using hl
    have hlv : l ≤ (cfOf iv).LV := by unfold wsOf at hl'; simp at hl'; omega
    rw [getElem!_amap _ _ hl', getElem!_amap _ _ hl']
    have hm := wsPT_mem iv hC f hf k hk l hlv
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  · intro e he q hq
    have := hwf2.2.2.2.2.2.2.2 e he q hq
    unfold wsOf; simp; omega

/-! ### shapes and CSR facts -/

theorem ptA1_shape (iv : IvData) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A1M[f]!)[k]!).nr = (SOf iv).t1.nr ∧ (((PTOf iv).A1M[f]!)[k]!).indptr = (SOf iv).t1.indptr ∧
      (((PTOf iv).A1M[f]!)[k]!).indices = (SOf iv).t1.indices := by
  rw [PTOf_eq, buildPT_eq, opfam_A1M _ _ _ _ _ _ f k hf hk, toFacM_spec, assembleF_spec]
  exact ⟨rfl, rfl, rfl⟩

theorem ptA2_shape (iv : IvData) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 2) :
    (((PTOf iv).A2M[f]!)[k]!).nr = (SOf iv).t2.nr ∧ (((PTOf iv).A2M[f]!)[k]!).indptr = (SOf iv).t2.indptr ∧
      (((PTOf iv).A2M[f]!)[k]!).indices = (SOf iv).t2.indices := by
  rw [PTOf_eq, buildPT_eq, opfam_A2M _ _ _ _ _ _ f k hf hk, toFacM_spec, assembleF_spec]
  exact ⟨rfl, rfl, rfl⟩

theorem indptr_mono (ip : Array ℕ) (nr : ℕ) (h : ∀ r < nr, ip[r]! ≤ ip[r + 1]!) :
    ∀ a b, a ≤ b → b ≤ nr → ip[a]! ≤ ip[b]! := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h1 | h1
    · rw [h1]
    · exact le_trans (ih (by omega) (by omega)) (h b (by omega))

theorem rows_of_wf (T : Tup) (nr nc Lv : ℕ) (hT : TupWF T nr nc Lv) :
    ∀ r < nr, ∀ e ∈ rowEnts T.indptr r, e < T.indices.size ∧ T.indices[e]! < nc := by
  obtain ⟨_, _, _, hmono, hlast, hidx, _, _⟩ := hT
  intro r hr e he
  unfold rowEnts at he
  rw [List.mem_range'_1] at he
  have h1 : T.indptr[r + 1]! ≤ T.indptr[nr]! := indptr_mono T.indptr nr hmono (r + 1) nr (by omega) le_rfl
  have h2 := hmono r hr
  have he2 : e < T.indices.size := by omega
  exact ⟨he2, hidx e he2⟩

/-! ### the diagonal arrays -/

theorem ivec_mem_of (n : ℕ) (F : ℕ → SI) (x : ℕ → ℝ) (hF : ∀ j < n, (F j).Mem (x j)) :
    (ivecOfSI ((Array.range n).map F)).Mem n x := by
  have h := mem_ivecOfSI (xs := (Array.range n).map F) (x := x) (fun j hj => by
    have hj' : j < n := by simpa using hj
    rw [get_range_map F hj']
    exact hF j hj')
  simpa using h

theorem ptD_mem (iv : IvData) (hC : HypC iv) (hlab : StLabels iv.L) (i : ℕ) (hi : i ≤ 2) :
    ((PTOf iv).Dl[i]!).Mem (nSt iv) (dRe iv 0 i) ∧ ((PTOf iv).Dr[i]!).Mem (nSt iv) (dRe iv 0 i) := by
  have hmod : iv.model = 4 := hC.1
  have hsz := stOf_size iv hmod
  have hLV : (cfOf iv).LV = iv.L := by rw [cfOf_m4 iv hmod]; rfl
  have hl : ∀ j < (stOf iv).t.size, (stOf iv).t[j]! ≤ (cfOf iv).LV ∧ (stOf iv).h[j]! ≤ (cfOf iv).LV ∧
      (stOf iv).b[j]! ≤ (cfOf iv).LV := by
    intro j hj
    rw [hsz] at hj
    obtain ⟨a, b, c⟩ := hlab j hj
    rw [stOf_t iv hmod, stOf_h iv hmod, stOf_b iv hmod, hLV]
    exact ⟨by omega, by omega, by omega⟩
  rw [PTOf_eq, buildPT_Dr, buildPT_Dl, get_range_map _ (by omega : i < 3), get_range_map _ (by omega : i < 3),
    Array.map_map, Array.map_map, ← hsz]
  constructor
  · refine ivec_mem_of _ _ _ (fun j hj => ?_)
    have := SI.mem_mul (dsPT_mem iv hC j (hl j hj) i hi) mem_one'
    rw [mul_one] at this
    exact this
  · exact ivec_mem_of _ _ _ (fun j hj => dsPT_mem iv hC j (hl j hj) i hi)

/-! ### S0.1 -/

/-- **S0.1** with the state labels as a hypothesis -/
theorem ptEncl2_of_labels (hlab : ∀ L, StLabels L) : stmt_S0_ptEncl2 := by
  intro iv hC κc hL
  refine ⟨fun i hi => ptD_mem iv hC (hlab iv.L) i hi, fun f hf k hk => ?_⟩
  obtain ⟨hn1, hp1, hi1⟩ := ptA1_shape iv f hf k (by omega)
  obtain ⟨hn2, hp2, hi2⟩ := ptA2_shape iv f hf k (by omega)
  refine ⟨ptA1_mem iv hC κc hL f hf k hk, ptA2_mem iv hC κc hL f hf k hk, ?_, ?_, ?_, ?_⟩
  · rw [hn1]; exact hL.1.1
  · rw [hn2]; exact hL.2.1.1
  · rw [hp1, hi1]; exact rows_of_wf _ _ _ _ hL.1
  · rw [hp2, hi2]; exact rows_of_wf _ _ _ _ hL.2.1

/-- **S0.1** from enumeration of the cut states -/
theorem ptEncl2_of_enum (hE : stmt_stRep_isEnum) : stmt_S0_ptEncl2 :=
  ptEncl2_of_labels (labels_of_enum hE)

end G2Num.CertSJ4.M
