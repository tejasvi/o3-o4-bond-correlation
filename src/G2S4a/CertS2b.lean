/-
G2S4a.CertS2b (post-freeze; cert stage S2, part b;. The transposed limb factors of lam5Frob: the fields of
toFacM (transposeF F nc) at position p are those of toFacM F at the original entry trInv F p (so the limb enclosures carry over,
LimbCol.LFam.Mem), trPos and trInv depend on F only through its column indices, the row sums of a transpose are the column sums
of F for any real entries (tr_rowsum, the identity part of mem_transposeF), and the pair sums of a column over the two
transposes are the Leibniz pair sums over the original factors (pair_identity). The column intervals l5z as list maps.
-/
import G2S4a.CertS2a

set_option autoImplicit false

namespace G2S4a.Cert

open G2Num.PilotF5c

/-! ### trPos and trInv depend only on the column indices -/

theorem trPos_congr {F F' : Fac} (h : F.indices = F'.indices) : trPos F = trPos F' := by
  funext e
  unfold trPos cntL cntB
  rw [h]

theorem trInv_congr {F F' : Fac} (h : F.indices = F'.indices) : trInv F = trInv F' := by
  funext p
  unfold trInv
  rw [trPos_congr h, h]

/-! ### fields of the transposed factor -/

theorem transposeF_get {F : Fac} {nc : ℕ} (hwf : F.WF nc) {p : ℕ} (hp : p < F.indices.size) :
    (transposeF F nc).dlo[p]! = F.dlo[trInv F p]! ∧ (transposeF F nc).dhi[p]! = F.dhi[trInv F p]! ∧
      (transposeF F nc).indices.size = F.indices.size := by
  obtain ⟨_, s2, _, _, _, hdat⟩ := trFin_inv hwf
  obtain ⟨he, hpe⟩ := trInv_pos F hwf.2.2.2.2 hp
  have hd := hdat _ he
  rw [hpe] at hd
  rw [transposeF_spec]
  exact ⟨hd.2.1, hd.2.2, s2⟩

theorem transposeF_pat (F : Fac) (nc : ℕ) :
    (transposeF F nc).indptr = trCnt F nc ∧ (transposeF F nc).indices = (trFin F nc).2.1 := by
  rw [transposeF_spec]
  exact ⟨rfl, rfl⟩

theorem toFacM_get (F : Fac) {e : ℕ} (he : e < F.indices.size) :
    (toFacM F).c1[e]! = (cenI F.dlo[e]! F.dhi[e]!).natAbs / B26 ∧
    (toFacM F).c0[e]! = (cenI F.dlo[e]! F.dhi[e]!).natAbs % B26 ∧
    (toFacM F).neg[e]! = decide (cenI F.dlo[e]! F.dhi[e]! < 0) ∧
    (toFacM F).ca[e]! = (cenI F.dlo[e]! F.dhi[e]!).natAbs ∧
    (toFacM F).r[e]! = (F.dhi[e]! - cenI F.dlo[e]! F.dhi[e]!).toNat := by
  have e := toFacM_spec F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> dsimp only <;> exact getElem!_map_range' _ he

theorem toFacM_pat (F : Fac) : (toFacM F).indptr = F.indptr ∧ (toFacM F).indices = F.indices ∧ (toFacM F).nr = F.nr := by
  rw [toFacM_spec]
  exact ⟨rfl, rfl, rfl⟩

/-- the limb enclosure of the untransposed factor carries over to the transposed one, entry by entry -/
theorem tr_lmem {F : Fac} {nc : ℕ} (hwf : F.WF nc) {a : ℕ → ℝ} (hM : (toFacM F).MemM a) {p : ℕ}
    (hp : p < F.indices.size) :
    (toFacM (transposeF F nc)).ca[p]! = (toFacM (transposeF F nc)).c1[p]! * 2 ^ 26 + (toFacM (transposeF F nc)).c0[p]! ∧
      |a (trInv F p) * 2 ^ P - (((if (toFacM (transposeF F nc)).neg[p]! then -((toFacM (transposeF F nc)).ca[p]! : ℤ)
        else ((toFacM (transposeF F nc)).ca[p]! : ℤ)) : ℤ) : ℝ)| ≤ ((toFacM (transposeF F nc)).r[p]! : ℝ) := by
  obtain ⟨h1, h2, hs⟩ := transposeF_get hwf hp
  obtain ⟨he, _⟩ := trInv_pos F hwf.2.2.2.2 hp
  have hpT : p < (transposeF F nc).indices.size := by rw [hs]; exact hp
  obtain ⟨t1, t0, tn, ta, tr⟩ := toFacM_get (transposeF F nc) hpT
  obtain ⟨o1, o0, on, oa, orr⟩ := toFacM_get F he
  obtain ⟨hca, hb⟩ := hM (trInv F p) (by rw [(toFacM_pat F).2.1]; exact he)
  rw [t1, t0, tn, ta, tr, h1, h2]
  refine ⟨(Nat.div_add_mod' _ _).symm, ?_⟩
  unfold FacM.cen at hb
  rw [on, oa, orr] at hb
  exact hb

/-! ### row sums of a transpose -/

/-- the identity part of mem_transposeF, for any real entries g -/
theorem tr_rowsum {F : Fac} {nc : ℕ} (hwf : F.WF nc) (g ξ : ℕ → ℝ) {j : ℕ} (hj : j < nc) :
    csrRow (trCnt F nc) (trFin F nc).2.1 (fun p => g (trInv F p)) ξ j =
      ((List.range' 0 F.nr).map (fun r =>
        ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then g e else 0)).sum * ξ r)).sum := by
  have hc := hwf.2.2.2.2
  obtain ⟨_, cv⟩ := trCnt_spec F hc
  obtain ⟨_, _, _, _, _, hdat⟩ := trFin_inv hwf
  have hIco : ∀ p ∈ Finset.Ico (cntL F j) (cntL F (j + 1)), p < F.indices.size := by
    intro p hp
    rw [Finset.mem_Ico] at hp
    have := cntL_mono F (show j + 1 ≤ nc by omega)
    rw [cntL_full F hc] at this
    omega
  have hL : csrRow (trCnt F nc) (trFin F nc).2.1 (fun p => g (trInv F p)) ξ j =
      ∑ p ∈ Finset.Ico (cntL F j) (cntL F (j + 1)), g (trInv F p) * ξ ((trFin F nc).2.1[p]!) := by
    unfold csrRow rowEnts
    rw [list_sum_range'_Ico, cv j (by omega), cv (j + 1) (by omega), Nat.add_sub_of_le (cntL_mono F (by omega))]
  have hR : ((List.range' 0 F.nr).map (fun r =>
      ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then g e else 0)).sum * ξ r)).sum =
      ∑ e ∈ (Finset.range F.indices.size).filter (fun e => F.indices[e]! = j), g e * ξ ((trFin F nc).2.1[trPos F e]!) := by
    have step1 : ∀ r ∈ List.range' 0 F.nr,
        ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then g e else 0)).sum * ξ r =
        ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = j then g e * ξ ((trFin F nc).2.1[trPos F e]!) else 0)).sum := by
      intro r hr
      rw [← List.sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro e he
      rw [mem_range'_iff] at hr
      have hrr : r < F.nr := by omega
      unfold rowEnts at he
      rw [mem_range'_iff] at he
      have hle := hwf.2.2.1 r hrr
      have he2 : e < F.indptr[r + 1]! := by omega
      have hene : e < F.indices.size := by
        have := indptr_le hwf (show r + 1 ≤ F.nr by omega) le_rfl
        rw [hwf.2.2.2.1] at this; omega
      obtain ⟨⟨hro, hro1, hro2⟩, _, _⟩ := hdat e hene
      have := row_unique hwf hrr hro he.1 he2 hro1 hro2
      rw [← this]
      split_ifs <;> simp
    rw [List.map_congr_left step1, rows_partition hwf _ F.nr le_rfl, hwf.2.2.2.1, list_sum_range'_Ico, zero_add,
      ← Finset.range_eq_Ico, Finset.sum_filter]
  have hbij : ∑ e ∈ (Finset.range F.indices.size).filter (fun e => F.indices[e]! = j),
      g e * ξ ((trFin F nc).2.1[trPos F e]!) =
      ∑ p ∈ Finset.Ico (cntL F j) (cntL F (j + 1)), g (trInv F p) * ξ ((trFin F nc).2.1[p]!) := by
    apply Finset.sum_bij' (fun e _ => trPos F e) (fun p _ => trInv F p)
    · intro e he
      rw [Finset.mem_filter, Finset.mem_range] at he
      rw [Finset.mem_Ico]
      have h1 := trPos_ge F e
      have h2 := trPos_lt F he.1
      rw [he.2] at h1 h2
      exact ⟨h1, h2⟩
    · intro p hp
      have hpn := hIco p hp
      rw [Finset.mem_Ico] at hp
      obtain ⟨he, hpe⟩ := trInv_pos F hc hpn
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨he, trPos_col F he ?_ ?_⟩
      · rw [hpe]; exact hp.1
      · rw [hpe]; exact hp.2
    · intro e he
      rw [Finset.mem_filter, Finset.mem_range] at he
      exact trInv_trPos F hc he.1
    · intro p hp
      exact (trInv_pos F hc (hIco p hp)).2
    · intro e he
      rw [Finset.mem_filter, Finset.mem_range] at he
      rw [trInv_trPos F hc he.1]
  rw [hL, hR, hbij]

/-! ### pair sums over the two transposes -/

theorem sum_ind_collapse (n r : ℕ) (hr : r < n) (Y : ℕ → ℝ) :
    ((List.range' 0 n).map fun r' => Y r' * (if r' = r then 1 else 0)).sum = Y r := by
  rw [list_sum_range' (fun r' => Y r' * (if r' = r then 1 else 0)) n]
  rw [Finset.sum_eq_single r (fun b _ hb => by rw [if_neg hb, mul_zero])
    (fun h => absurd (Finset.mem_range.mpr hr) h)]
  rw [if_pos rfl, mul_one]

theorem sum_swap_col (n : ℕ) (L : List ℕ) (c : ℕ → ℕ) (hc : ∀ e ∈ L, c e < n) (X a : ℕ → ℝ) :
    ((List.range' 0 n).map fun g => X g * (L.map fun e => if c e = g then a e else 0).sum).sum =
      (L.map fun e => a e * X (c e)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he : c e < n := hc e (List.mem_cons_self ..)
    have ih' := ih (fun e' h' => hc e' (List.mem_cons_of_mem _ h'))
    simp only [List.map_cons, List.sum_cons, mul_add, List.sum_map_add]
    have key : ((List.range' 0 n).map fun i => X i * if c e = i then a e else 0).sum = a e * X (c e) := by
      rw [list_sum_range' (fun i => X i * if c e = i then a e else 0) n, Finset.sum_eq_single (c e)
        (fun b _ hb => by rw [if_neg (fun h => hb h.symm), mul_zero])
        (fun h => absurd (Finset.mem_range.mpr he) h), if_pos rfl]
      ring
    rw [ih', key]

/-- ★ the pair sum of column s at row r over the transposed patterns is the Leibniz pair sum over the original factors -/
theorem pair_identity {F1 F2 : Fac} {nS nH : ℕ} (hw1 : F1.WF nS) (hw2 : F2.WF nH) (hn1 : F1.nr = nH) (hn2 : F2.nr = nS)
    (a1 a2 : ℕ → ℝ) {s r : ℕ} (hs : s < nS) (hr : r < nS) :
    G2S4a.LimbCol.colSum (trCnt F1 nS) (trFin F1 nS).2.1 (trCnt F2 nH) (trFin F2 nH).2.1 s r
        (fun e1 e2 => a2 (trInv F2 e2) * a1 (trInv F1 e1)) =
      ((rowEnts F2.indptr r).map (fun e' => a2 e' *
        ((rowEnts F1.indptr F2.indices[e']!).map (fun e => if F1.indices[e]! = s then a1 e else 0)).sum)).sum := by
  -- the column sum as a composition of two transposed row sums
  have hc1 : G2S4a.LimbCol.colSum (trCnt F1 nS) (trFin F1 nS).2.1 (trCnt F2 nH) (trFin F2 nH).2.1 s r
        (fun e1 e2 => a2 (trInv F2 e2) * a1 (trInv F1 e1)) =
      csrRow (trCnt F1 nS) (trFin F1 nS).2.1 (fun p => a1 (trInv F1 p))
        (fun g => csrRow (trCnt F2 nH) (trFin F2 nH).2.1 (fun p => a2 (trInv F2 p)) (fun x => if x = r then 1 else 0) g)
        s := by
    unfold G2S4a.LimbCol.colSum csrRow
    congr 1
    apply List.map_congr_left
    intro e1 _
    unfold rowEnts G2S4a.LimbCol.ents
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e2 _
    by_cases h : (trFin F2 nH).2.1[e2]! = r <;> simp [h, mul_comm]
  rw [hc1, tr_rowsum hw1 _ _ hs, hn1]
  have hinner : ∀ g ∈ List.range' 0 nH,
      ((rowEnts F1.indptr g).map (fun e => if F1.indices[e]! = s then a1 e else 0)).sum *
        csrRow (trCnt F2 nH) (trFin F2 nH).2.1 (fun p => a2 (trInv F2 p)) (fun x => if x = r then 1 else 0) g =
      ((rowEnts F1.indptr g).map (fun e => if F1.indices[e]! = s then a1 e else 0)).sum *
        ((rowEnts F2.indptr r).map (fun e' => if F2.indices[e']! = g then a2 e' else 0)).sum := by
    intro g hg
    rw [List.mem_range'_1] at hg
    rw [tr_rowsum hw2 _ _ (by omega), hn2]
    congr 1
    exact sum_ind_collapse nS r hr _
  rw [List.map_congr_left hinner]
  have hcol : ∀ e' ∈ rowEnts F2.indptr r, F2.indices[e']! < nH := by
    intro e' he'
    unfold rowEnts at he'
    rw [List.mem_range'_1] at he'
    have hrr : r < F2.nr := by omega
    have hle := hw2.2.2.1 r hrr
    have := indptr_le hw2 (show r + 1 ≤ F2.nr by omega) le_rfl
    rw [hw2.2.2.2.1] at this
    exact hw2.2.2.2.2 e' (by omega)
  exact sum_swap_col nH (rowEnts F2.indptr r) (fun e' => F2.indices[e']!) hcol
    (fun g => ((rowEnts F1.indptr g).map (fun e => if F1.indices[e]! = s then a1 e else 0)).sum) a2

/-! ### the column intervals as list maps -/

theorem l5z_spec (za : Array ℕ) (len q : ℕ) : l5z za len q =
    ⟨((List.range' 0 len).map fun i0 => fdP (G2S4a.LimbCol.Cv za ((q * len + i0) * 7) -
        G2S4a.LimbCol.Rv za ((q * len + i0) * 7))).toArray,
      ((List.range' 0 len).map fun i0 => cdP (G2S4a.LimbCol.Cv za ((q * len + i0) * 7) +
        G2S4a.LimbCol.Rv za ((q * len + i0) * 7))).toArray⟩ := by
  simp only [l5z, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rw [foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append]
  rfl

theorem fdP_eq (x : ℤ) : fdP x = G2S4a.LimbCol.fdivP P x := rfl
theorem cdP_eq (x : ℤ) : cdP x = G2S4a.LimbCol.cdivP P x := rfl

end G2S4a.Cert
