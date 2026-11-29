/-
G2Num.DataSizeKSpec (kernel-only):
dataSizeK iv = dataSizeB iv, hence dataSizeK iv = true → G2Num.Link5c.DataSize iv. unpackI_size by the loop invariants of
G2Num.L5AK1 on the two loops of unpackI (unpackI_eq is its definition with the step functions named); buildStruct_nS from 
enumeration of the cut states (nAdm L = (admBox L).card) and the count of admBox L as a triple sum; at model 3 through 
state identity.
-/
import G2Num.DataSizeKDef
import G2Num.DataSizeLink
import G2Num.L5AK1
import G2Num.L5S0a
import G2S4a.L53a
import G2S4a.L53Va

set_option autoImplicit false

namespace G2Num.PilotF5c

/-! ### the size of unpackI -/

/-- the inner step of unpackI (one value of a chunk) -/
def unpInner (cnt w mask : Nat) (off : Int) : Nat → Array Int × Nat → Id (ForInStep (Array Int × Nat)) :=
  fun _ st => if st.1.size < cnt then pure (ForInStep.yield (st.1.push (((st.2 &&& mask : Nat) : Int) - off), st.2 >>> w))
    else pure (ForInStep.yield (st.1, st.2))

/-- the outer step of unpackI (one chunk) -/
def unpOuter (cnt w per mask : Nat) (off : Int) : Nat → Array Int → Id (ForInStep (Array Int)) :=
  fun c out => do
    let s ← forIn [:per] (out, c) (unpInner cnt w mask off)
    pure (ForInStep.yield s.1)

theorem unpackI_eq (d : PackedData) :
    unpackI d = Id.run (forIn d.chunks (Array.mkEmpty d.count) (unpOuter d.count d.width (8192 / d.width) (2 ^ d.width - 1)
      (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0))) := rfl

theorem unpInner_size (cnt w mask : Nat) (off : Int) (per : Nat) (out : Array Int) (v : Nat) (hs : out.size ≤ cnt) :
    (Id.run (forIn [:per] (out, v) (unpInner cnt w mask off))).1.size = min cnt (out.size + per) := by
  refine G2Num.L5.forIn_inv_range per (fun q (st : Array Int × Nat) => st.1.size = min cnt (out.size + q))
    (unpInner cnt w mask off) (out, v) (by show out.size = min cnt (out.size + 0); omega) (fun q _ st hst => ?_)
  unfold unpInner
  by_cases hlt : st.1.size < cnt
  · refine ⟨(st.1.push (((st.2 &&& mask : Nat) : Int) - off), st.2 >>> w), by rw [if_pos hlt], ?_⟩
    show (st.1.push (((st.2 &&& mask : Nat) : Int) - off)).size = min cnt (out.size + (q + 1))
    rw [Array.size_push]
    omega
  · refine ⟨(st.1, st.2), by rw [if_neg hlt], ?_⟩
    show st.1.size = min cnt (out.size + (q + 1))
    omega

/-- **the size of unpackI** -/
theorem unpackI_size (d : PackedData) : (unpackI d).size = sizeF d := by
  rw [unpackI_eq]
  unfold sizeF
  have h := G2Num.L5.forIn_inv_list d.chunks (fun q (out : Array Int) => out.size = min d.count (q * (8192 / d.width)))
    (unpOuter d.count d.width (8192 / d.width) (2 ^ d.width - 1) (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0))
    0 (Array.mkEmpty d.count) (Nat.zero_le _) (by simp) (fun q _ out hout => ?_)
  · rw [List.drop_zero] at h
    exact h
  · refine ⟨(Id.run (forIn [:8192 / d.width] (out, d.chunks[q]!) (unpInner d.count d.width (2 ^ d.width - 1)
      (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0)))).1, rfl, ?_⟩
    have hs : out.size ≤ d.count := by rw [hout]; exact Nat.min_le_left _ _
    show (Id.run (forIn [:8192 / d.width] (out, d.chunks[q]!) (unpInner d.count d.width (2 ^ d.width - 1)
      (if d.signed = true then ((2 ^ (d.width - 1) : Nat) : Int) else 0)))).1.size = min d.count ((q + 1) * (8192 / d.width))
    rw [unpInner_size _ _ _ _ _ out _ hs, hout, Nat.succ_mul]
    generalize q * (8192 / d.width) = x
    generalize 8192 / d.width = p
    omega

/-! ### the number of cut states -/

theorem list_range_map_sumN (x : ℕ → ℕ) (n : ℕ) : ((List.range n).map x).sum = ∑ l ∈ Finset.range n, x l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- the admissible triples with labels at most L, counted -/
theorem admBox_card (L : ℕ) : (G2S4a.admBox L).card = countAdm L := by
  have hbij : (G2S4a.admBox L).card = ((Finset.range (L + 1) ×ˢ (Finset.range (L + 1) ×ˢ Finset.range (L + 1))).filter
      (fun x => G2S4a.adm x.1 x.2.1 x.2.2)).card := by
    refine Finset.card_nbij' (fun s => (s 0, s 1, s 2)) (fun x => ![x.1, x.2.1, x.2.2]) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, G2S4a.admBox, Finset.mem_filter] at hs
      obtain ⟨hb, ha⟩ := hs
      unfold G2S4a.box at hb
      rw [Fintype.mem_piFinset] at hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb 0, hb 1, hb 2⟩, ha⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
      simp only [Finset.mem_coe, G2S4a.admBox, Finset.mem_filter]
      unfold G2S4a.box
      rw [Fintype.mem_piFinset]
      refine ⟨fun i => ?_, by simpa using hx.2⟩
      fin_cases i
      · exact hx.1.1
      · exact hx.1.2.1
      · exact hx.1.2.2
    · intro s _
      funext i
      fin_cases i <;> rfl
    · intro x _
      rfl
  rw [hbij, Finset.card_filter, Finset.sum_product]
  unfold countAdm
  rw [list_range_map_sumN]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_product, list_range_map_sumN]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [list_range_map_sumN]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : G2Num.StripS.admB t h b = true
  · rw [if_pos hab, if_pos ((G2S4a.L53.admB_iff t h b).mp hab)]
  · rw [if_neg hab, if_neg (fun ha => hab ((G2S4a.L53.admB_iff t h b).mpr ha))]

/-- the number of cut states of the N = 4 strip structure -/
theorem buildStruct_nS (L P' : ℕ) : (G2Num.StripS.buildStruct L P').nS = countAdm L := by
  have h1 : (G2Num.StripS.buildStruct L P').nS = G2Num.Link.nAdm L := by
    unfold G2Num.Link.nAdm
    rw [G2Num.Cert5c.bs_nS_ts, G2Num.Cert5c.bs_ts_P, ← G2Num.Cert5c.bs_nS_ts]
  rw [h1, ← admBox_card]
  have hE := G2S4a.L53.stmt_stRep_isEnum_holds L
  have himg : G2S4a.admBox L = Finset.univ.image (G2Num.Link.stRep L) := by
    ext s
    rw [Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨i, hi⟩ := (hE.2 s).mp hs
      exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, _, hi⟩
      exact (hE.2 s).mpr ⟨i, hi⟩
  rw [himg, Finset.card_image_of_injective _ hE.1, Finset.card_univ, Fintype.card_fin]

theorem nSOf_count (iv : IvData) : nSOf iv = countAdm iv.L := by
  unfold nSOf
  split
  · rw [(G2S4a.L53V.stmt_states3_eq_holds iv.L P).1, buildStruct_nS]
  · exact buildStruct_nS iv.L P

/-! ### the data size -/

theorem dataSizeK_eq (iv : IvData) : dataSizeK iv = dataSizeB iv := by
  unfold dataSizeK dataSizeB
  simp only [unpackI_size, nSOf_count]

/-- **the data size from the kernel-cheap check** -/
theorem dataSizeK_spec (iv : IvData) (h : dataSizeK iv = true) : G2Num.Link5c.DataSize iv :=
  dataSizeB_spec iv (by rw [← dataSizeK_eq]; exact h)

end G2Num.PilotF5c

#print axioms G2Num.PilotF5c.unpackI_size
#print axioms G2Num.PilotF5c.buildStruct_nS
#print axioms G2Num.PilotF5c.dataSizeK_spec
