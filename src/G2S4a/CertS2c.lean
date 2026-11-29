/-
G2S4a.CertS2c (post-freeze; cert stage S2, part c;. The factors of a buildOp family (orders 0-2 share the
tuple patterns of S.t1 and S.t2; the limb forms are toFacM of the interval forms), and the column intervals of lam5Frob as
enclosures of the Leibniz pair sums: z_mem (LimbCol.zaCol_encl on the transposed limb factors, tr_lmem, pair_identity).
-/
import G2S4a.CertS2b

set_option autoImplicit false

namespace G2S4a.Cert

open G2Num.PilotF5c

/-! ### buildOp -/

theorem two_map_get (G : ℕ → ℕ → Fac) (ord k : ℕ) (hk : k ≤ ord) :
    ((#[0, 1].map (fun f => (Array.range (ord + 1)).map (fun k => G f k)))[0]!)[k]! = G 0 k := by
  have h0 : (#[0, 1].map (fun f => (Array.range (ord + 1)).map (fun k => G f k)))[0]! =
      (Array.range (ord + 1)).map (fun k => G 0 k) := by simp
  rw [h0, getElem!_amap _ _ (by simp only [Array.size_range]; omega), getElem!_pos _ k (by simp only [Array.size_range]; omega),
    Array.getElem_range]

theorem two_mapM_get (G : ℕ → ℕ → Fac) (ord k : ℕ) (hk : k ≤ ord) :
    (((#[0, 1].map (fun f => (Array.range (ord + 1)).map (fun k => G f k))).map (·.map toFacM))[0]!)[k]! =
      toFacM (G 0 k) := by
  have h0 : ((#[0, 1].map (fun f => (Array.range (ord + 1)).map (fun k => G f k))).map (·.map toFacM))[0]! =
      ((Array.range (ord + 1)).map (fun k => G 0 k)).map toFacM := by simp
  rw [h0, getElem!_amap _ _ (by simp only [Array.size_map, Array.size_range]; omega), getElem!_amap _ _
    (by simp only [Array.size_range]; omega), getElem!_pos _ k (by simp only [Array.size_range]; omega), Array.getElem_range]

theorem buildOp_fac (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : ℕ) (Dr Dl : Array IVec)
    (k : ℕ) (hk : k ≤ ord) :
    ((buildOp S swap fams ord Dr Dl).A1M[0]!)[k]! = toFacM (((buildOp S swap fams ord Dr Dl).A1[0]!)[k]!) ∧
    ((buildOp S swap fams ord Dr Dl).A2M[0]!)[k]! = toFacM (((buildOp S swap fams ord Dr Dl).A2[0]!)[k]!) ∧
    (((buildOp S swap fams ord Dr Dl).A1[0]!)[k]!).nr = S.t1.nr ∧
    (((buildOp S swap fams ord Dr Dl).A1[0]!)[k]!).indptr = S.t1.indptr ∧
    (((buildOp S swap fams ord Dr Dl).A1[0]!)[k]!).indices = S.t1.indices ∧
    (((buildOp S swap fams ord Dr Dl).A2[0]!)[k]!).nr = S.t2.nr ∧
    (((buildOp S swap fams ord Dr Dl).A2[0]!)[k]!).indptr = S.t2.indptr ∧
    (((buildOp S swap fams ord Dr Dl).A2[0]!)[k]!).indices = S.t2.indices := by
  unfold buildOp
  dsimp only
  rw [two_mapM_get _ ord k hk, two_mapM_get _ ord k hk, two_map_get _ ord k hk, two_map_get _ ord k hk,
    assembleF_spec, assembleF_spec]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- the CSR well-formedness of a factor with the pattern of a well-formed tuple factor -/
theorem wf_of_tupwf {F : Fac} {T : Tup} {nr nc Lv : ℕ} (h : G2Num.L5.TupWF T nr nc Lv) (hnr : F.nr = T.nr)
    (hp : F.indptr = T.indptr) (hi : F.indices = T.indices) : F.WF nc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hnr, h1]; exact h2
  · rw [hp]; exact h3
  · rw [hnr, h1, hp]; exact h4
  · rw [hp, hnr, h1, hi]; exact h5
  · rw [hi]; exact h6

/-! ### the transposed limb factors of lam5Frob -/

theorem l5A1_get (cf : Cfg) (PT : OpFam) (k : ℕ) (hk : k < 3) :
    (l5A1 cf PT)[k]! = toFacM (transposeF ((PT.A1[0]!)[k]!) cf.nS) := by
  unfold l5A1
  rw [getElem!_amap _ _ (by simp only [Array.size_range]; omega), getElem!_pos _ k (by simp only [Array.size_range]; omega),
    Array.getElem_range]

theorem l5A2_get (cf : Cfg) (PT : OpFam) (k : ℕ) (hk : k < 3) :
    (l5A2 cf PT)[k]! = toFacM (transposeF ((PT.A2[0]!)[k]!) cf.nH) := by
  unfold l5A2
  rw [getElem!_amap _ _ (by simp only [Array.size_range]; omega), getElem!_pos _ k (by simp only [Array.size_range]; omega),
    Array.getElem_range]

theorem l5JK_le : ∀ q < 6, (l5JK[q]!).1 ≤ 2 ∧ (l5JK[q]!).2 ≤ 2 := by
  intro q hq
  interval_cases q <;> decide

/-- the Leibniz pair sum of column s at row r: Σ_{e' ∈ row r of T2} a2(e') Σ_{e ∈ row col(e') of T1} [col e = s] a1(e) -/
def pairL (T1 T2 : Tup) (s r : ℕ) (a1 a2 : ℕ → ℝ) : ℝ :=
  ((rowEnts T2.indptr r).map (fun e' => a2 e' *
    ((rowEnts T1.indptr T2.indices[e']!).map (fun e => if T1.indices[e]! = s then a1 e else 0)).sum)).sum

/-- the shape of a point family: orders 0-2 share the patterns of T1, T2, the limb forms are toFacM of the factors -/
structure PTShape (PT : OpFam) (T1 T2 : Tup) (nS nH : ℕ) : Prop where
  m1 : ∀ k ≤ 2, (PT.A1M[0]!)[k]! = toFacM ((PT.A1[0]!)[k]!)
  m2 : ∀ k ≤ 2, (PT.A2M[0]!)[k]! = toFacM ((PT.A2[0]!)[k]!)
  p1 : ∀ k ≤ 2, ((PT.A1[0]!)[k]!).nr = T1.nr ∧ ((PT.A1[0]!)[k]!).indptr = T1.indptr ∧
    ((PT.A1[0]!)[k]!).indices = T1.indices
  p2 : ∀ k ≤ 2, ((PT.A2[0]!)[k]!).nr = T2.nr ∧ ((PT.A2[0]!)[k]!).indptr = T2.indptr ∧
    ((PT.A2[0]!)[k]!).indices = T2.indices
  w1 : G2Num.L5.TupWF T1 nH nS (2 * 0 + 0) ∨ True
  t1 : ∀ Lv, G2Num.L5.TupWF T1 nH nS Lv → True

theorem buildOp_shape (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (Dr Dl : Array IVec) (nS nH : ℕ) :
    PTShape (buildOp S swap fams 2 Dr Dl) S.t1 S.t2 nS nH :=
  ⟨fun k hk => (buildOp_fac S swap fams 2 Dr Dl k hk).1, fun k hk => (buildOp_fac S swap fams 2 Dr Dl k hk).2.1,
    fun k hk => ⟨(buildOp_fac S swap fams 2 Dr Dl k hk).2.2.1, (buildOp_fac S swap fams 2 Dr Dl k hk).2.2.2.1,
      (buildOp_fac S swap fams 2 Dr Dl k hk).2.2.2.2.1⟩,
    fun k hk => ⟨(buildOp_fac S swap fams 2 Dr Dl k hk).2.2.2.2.2.1, (buildOp_fac S swap fams 2 Dr Dl k hk).2.2.2.2.2.2.1,
      (buildOp_fac S swap fams 2 Dr Dl k hk).2.2.2.2.2.2.2⟩, Or.inr trivial, fun _ _ => trivial⟩

/-! ### the column intervals -/

theorem ents_lt {F : Fac} {nc : ℕ} (hwf : F.WF nc) {j : ℕ} (hj : j < nc) {p : ℕ}
    (hp : p ∈ G2S4a.LimbCol.ents (trCnt F nc) j) : p < F.indices.size := by
  obtain ⟨_, cv⟩ := trCnt_spec F hwf.2.2.2.2
  unfold G2S4a.LimbCol.ents at hp
  rw [List.mem_range'_1, cv j (by omega), cv (j + 1) (by omega)] at hp
  have h1 := cntL_mono F (show j + 1 ≤ nc by omega)
  rw [cntL_full F hwf.2.2.2.2] at h1
  omega

theorem trFin_row_lt {F : Fac} {nc : ℕ} (hwf : F.WF nc) {p : ℕ} (hp : p < F.indices.size) : (trFin F nc).2.1[p]! < F.nr := by
  obtain ⟨_, _, _, _, _, hdat⟩ := trFin_inv hwf
  obtain ⟨he, hpe⟩ := trInv_pos F hwf.2.2.2.2 hp
  have hd := (hdat _ he).1.1
  rw [hpe] at hd
  exact hd

/-- ★ the column intervals z q of lam5Frob enclose the Leibniz pair sums of the order pair l5JK[q] -/
theorem z_mem (cf : Cfg) (PT : OpFam) (T1 T2 : Tup) (hsh : PTShape PT T1 T2 cf.nS cf.nH)
    (hw1 : G2Num.L5.TupWF T1 cf.nH cf.nS (2 * 0) ∨ True) (hwf1 : ((PT.A1[0]!)[0]!).WF cf.nS)
    (hwf2 : ((PT.A2[0]!)[0]!).WF cf.nH) (hn1 : T1.nr = cf.nH) (hn2 : T2.nr = cf.nS)
    (a1 a2 : ℕ → ℕ → ℝ) (hM : ∀ k ≤ 2, ((PT.A1M[0]!)[k]!).MemM (a1 k) ∧ ((PT.A2M[0]!)[k]!).MemM (a2 k))
    (s : ℕ) (hs : s < cf.nS) (q : ℕ) (hq : q < 6) :
    (l5z (l5za cf PT s) (cf.nS - s) q).Mem (cf.nS - s)
      (fun i0 => pairL T1 T2 s (s + i0) (a1 (l5JK[q]!).2) (a2 (l5JK[q]!).1)) := by
  set F1 := (PT.A1[0]!)[0]! with hF1
  set F2 := (PT.A2[0]!)[0]! with hF2
  obtain ⟨p1n, p1p, p1i⟩ := hsh.p1 0 (by norm_num)
  obtain ⟨p2n, p2p, p2i⟩ := hsh.p2 0 (by norm_num)
  -- the transposed patterns of lam5Frob
  have hA10 : (l5A1 cf PT)[0]! = toFacM (transposeF F1 cf.nS) := l5A1_get cf PT 0 (by norm_num)
  have hA20 : (l5A2 cf PT)[0]! = toFacM (transposeF F2 cf.nH) := l5A2_get cf PT 0 (by norm_num)
  have ip1 : (l5A1 cf PT)[0]!.indptr = trCnt F1 cf.nS := by
    rw [hA10, (toFacM_pat _).1, (transposeF_pat _ _).1]
  have ix1 : (l5A1 cf PT)[0]!.indices = (trFin F1 cf.nS).2.1 := by
    rw [hA10, (toFacM_pat _).2.1, (transposeF_pat _ _).2]
  have ip2 : (l5A2 cf PT)[0]!.indptr = trCnt F2 cf.nH := by
    rw [hA20, (toFacM_pat _).1, (transposeF_pat _ _).1]
  have ix2 : (l5A2 cf PT)[0]!.indices = (trFin F2 cf.nH).2.1 := by
    rw [hA20, (toFacM_pat _).2.1, (transposeF_pat _ _).2]
  -- the limb enclosures of the transposed factors at the positions of the column loop
  have hF1n : F1.nr = cf.nH := by rw [p1n, hn1]
  have hF2n : F2.nr = cf.nS := by rw [p2n, hn2]
  have hencl : ∀ q' < 6, ∀ e1 ∈ G2S4a.LimbCol.ents (trCnt F1 cf.nS) s,
      (lfOf (l5A1 cf PT)).Mem P (l5JK[q']!).2 e1 ((fun k p => a1 k (trInv F1 p)) (l5JK[q']!).2 e1) ∧
      ∀ e2 ∈ G2S4a.LimbCol.ents (trCnt F2 cf.nH) (trFin F1 cf.nS).2.1[e1]!,
        (lfOf (l5A2 cf PT)).Mem P (l5JK[q']!).1 e2 ((fun j p => a2 j (trInv F2 p)) (l5JK[q']!).1 e2) ∧
        (trFin F2 cf.nH).2.1[e2]! < cf.nS := by
    intro q' hq' e1 he1
    obtain ⟨hj2, hk2⟩ := l5JK_le q' hq'
    have he1n : e1 < F1.indices.size := ents_lt hwf1 hs he1
    -- order k of A1
    obtain ⟨pkn, pkp, pki⟩ := hsh.p1 (l5JK[q']!).2 hk2
    have hiF : ((PT.A1[0]!)[(l5JK[q']!).2]!).indices = F1.indices := by rw [pki, p1i]
    have hwfk : ((PT.A1[0]!)[(l5JK[q']!).2]!).WF cf.nS := by
      obtain ⟨w1, w2, w3, w4, w5⟩ := hwf1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [pkp, pkn, ← p1p, ← p1n]; exact w1
      · rw [pkp, ← p1p]; exact w2
      · rw [pkn, ← p1n, pkp, ← p1p]; exact w3
      · rw [pkp, pkn, ← p1p, ← p1n, hiF]; exact w4
      · rw [hiF]; exact w5
    have hMk : (toFacM ((PT.A1[0]!)[(l5JK[q']!).2]!)).MemM (a1 (l5JK[q']!).2) := by
      rw [← hsh.m1 _ hk2]; exact (hM _ hk2).1
    obtain ⟨c1, c2⟩ := tr_lmem hwfk hMk (by rw [hiF]; exact he1n)
    refine ⟨?_, fun e2 he2 => ?_⟩
    · show ((l5A1 cf PT)[(l5JK[q']!).2]!).ca[e1]! = ((l5A1 cf PT)[(l5JK[q']!).2]!).c1[e1]! * 2 ^ 26 +
          ((l5A1 cf PT)[(l5JK[q']!).2]!).c0[e1]! ∧
        |a1 (l5JK[q']!).2 (trInv F1 e1) * 2 ^ P - ((if ((l5A1 cf PT)[(l5JK[q']!).2]!).neg[e1]! then
          -(((l5A1 cf PT)[(l5JK[q']!).2]!).ca[e1]! : ℤ) else (((l5A1 cf PT)[(l5JK[q']!).2]!).ca[e1]! : ℤ) : ℤ) : ℝ)| ≤
          (((l5A1 cf PT)[(l5JK[q']!).2]!).r[e1]! : ℝ)
      rw [l5A1_get cf PT _ (by omega), ← trInv_congr hiF]
      exact ⟨c1, c2⟩
    · have hg : (trFin F1 cf.nS).2.1[e1]! < cf.nH := by rw [← hF1n]; exact trFin_row_lt hwf1 he1n
      have he2n : e2 < F2.indices.size := ents_lt hwf2 hg he2
      obtain ⟨pjn, pjp, pji⟩ := hsh.p2 (l5JK[q']!).1 hj2
      have hiG : ((PT.A2[0]!)[(l5JK[q']!).1]!).indices = F2.indices := by rw [pji, p2i]
      have hwfj : ((PT.A2[0]!)[(l5JK[q']!).1]!).WF cf.nH := by
        obtain ⟨w1, w2, w3, w4, w5⟩ := hwf2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [pjp, pjn, ← p2p, ← p2n]; exact w1
        · rw [pjp, ← p2p]; exact w2
        · rw [pjn, ← p2n, pjp, ← p2p]; exact w3
        · rw [pjp, pjn, ← p2p, ← p2n, hiG]; exact w4
        · rw [hiG]; exact w5
      have hMj : (toFacM ((PT.A2[0]!)[(l5JK[q']!).1]!)).MemM (a2 (l5JK[q']!).1) := by
        rw [← hsh.m2 _ hj2]; exact (hM _ hj2).2
      obtain ⟨d1, d2⟩ := tr_lmem hwfj hMj (by rw [hiG]; exact he2n)
      refine ⟨?_, ?_⟩
      · show ((l5A2 cf PT)[(l5JK[q']!).1]!).ca[e2]! = ((l5A2 cf PT)[(l5JK[q']!).1]!).c1[e2]! * 2 ^ 26 +
            ((l5A2 cf PT)[(l5JK[q']!).1]!).c0[e2]! ∧
          |a2 (l5JK[q']!).1 (trInv F2 e2) * 2 ^ P - ((if ((l5A2 cf PT)[(l5JK[q']!).1]!).neg[e2]! then
            -(((l5A2 cf PT)[(l5JK[q']!).1]!).ca[e2]! : ℤ) else (((l5A2 cf PT)[(l5JK[q']!).1]!).ca[e2]! : ℤ) : ℤ) : ℝ)| ≤
            (((l5A2 cf PT)[(l5JK[q']!).1]!).r[e2]! : ℝ)
        rw [l5A2_get cf PT _ (by omega), ← trInv_congr hiG]
        exact ⟨d1, d2⟩
      · rw [← hF2n]; exact trFin_row_lt hwf2 he2n
  -- the enclosure of each entry
  rw [l5z_spec]
  refine ⟨size_map_range' _ _, size_map_range' _ _, fun i0 hi0 => ?_⟩
  rw [getElem!_map_range' _ hi0, getElem!_map_range' _ hi0, fdP_eq, cdP_eq]
  have hz := G2S4a.LimbCol.zaCol_encl P (lfOf (l5A1 cf PT)) (lfOf (l5A2 cf PT)) (l5A1 cf PT)[0]!.indptr
    (l5A1 cf PT)[0]!.indices (l5A2 cf PT)[0]!.indptr (l5A2 cf PT)[0]!.indices l5JK 6 cf.nS s
    (fun k p => a1 k (trInv F1 p)) (fun j p => a2 j (trInv F2 p))
    (by rw [ip1, ix1, ip2, ix2]; exact hencl) q hq i0 hi0
  have hpair := pair_identity hwf1 hwf2 hF1n hF2n (a1 (l5JK[q]!).2) (a2 (l5JK[q]!).1) hs (show s + i0 < cf.nS by omega)
  rw [ip1, ix1, ip2, ix2] at hz
  unfold l5za
  rw [ip1, ix1, ip2, ix2]
  have hcol : G2S4a.LimbCol.colSum (trCnt F1 cf.nS) (trFin F1 cf.nS).2.1 (trCnt F2 cf.nH) (trFin F2 cf.nH).2.1 s (s + i0)
      (fun e1 e2 => (fun j p => a2 j (trInv F2 p)) (l5JK[q]!).1 e2 * (fun k p => a1 k (trInv F1 p)) (l5JK[q]!).2 e1) =
      pairL T1 T2 s (s + i0) (a1 (l5JK[q]!).2) (a2 (l5JK[q]!).1) := by
    rw [show (fun e1 e2 => (fun j p => a2 j (trInv F2 p)) (l5JK[q]!).1 e2 * (fun k p => a1 k (trInv F1 p)) (l5JK[q]!).2 e1) =
      (fun e1 e2 => a2 (l5JK[q]!).1 (trInv F2 e2) * a1 (l5JK[q]!).2 (trInv F1 e1)) from rfl, hpair]
    unfold pairL
    rw [p2p, p1p, p1i, p2i]
  rw [hcol] at hz
  exact hz

end G2S4a.Cert
