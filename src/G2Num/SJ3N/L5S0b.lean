/- G2Num.SJ3N.L5S0b (generated from G2Num.L5S0b; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5S0a
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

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

def famsPT (cf : Cfg) (B0 : BTab) (kap : SI) : Array (Array SI × Array SI) :=
  (Array.range (cf.LV + 1)).map (fun l => wfam B0.W[l]! B0.r[l]! B0.r1[l]! B0.r2[l]! B0.r3[l]! (kap.divN 5))

theorem buildPT_eq (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) :
    buildPT cf S st B0 kap linv swap = buildOp S swap (famsPT cf B0 kap) 2 (buildPT cf S st B0 kap linv swap).Dr
      (buildPT cf S st B0 kap linv swap).Dl := rfl

theorem PTOf_eq (iv : IvData) :
    PTOf iv = buildPT (cfOf iv) (SOf iv) (stOf iv) (B0sOf iv) (kapOf iv) SI.one (swpOf iv) := rfl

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

theorem ivec_mem_of (n : ℕ) (F : ℕ → SI) (x : ℕ → ℝ) (hF : ∀ j < n, (F j).Mem (x j)) :
    (ivecOfSI ((Array.range n).map F)).Mem n x := by
  have h := mem_ivecOfSI (xs := (Array.range n).map F) (x := x) (fun j hj => by
    have hj' : j < n := by simpa using hj
    rw [get_range_map F hj']
    exact hF j hj')
  simpa using h

end G2Num.CertSJ3N.M
