/-
G2S4a.L53i (post-freeze; L5.3 for the authors, part i;. The final assembly: both tuple factors of
G2Num.StripS.buildStruct L P (L ≤ 63) are well formed, the classes of structOf enclose κ = kapF (final class map) at every
tuple, and A2(wB) A1(wA) is the replay inner sum: stmt_L53_struct. No evaluation of buildStruct, no native_decide.
-/
import G2S4a.L53h

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS
open G2Num.PilotF5c (Tup tupEnts tupG tupC clsCen structOf B26 csrRow rowEnts tupOf P)

/-! ### The state and hub index facts in the form the factors use -/

theorem sidx_lt (L : ℕ) : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true →
    (stLoop L).1[(t * (L + 1) + h) * (L + 1) + b]! < (admTriples L).length := fun t h b ht hh hb hadm =>
  (sidx_spec L t h b ((mem_admTriples L t h b).mpr ⟨ht, hh, hb, (admB_iff t h b).mp hadm⟩)).1

theorem sidx_idx (L : ℕ) : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true →
    (stLoop L).1[(t * (L + 1) + h) * (L + 1) + b]! = (admTriples L).idxOf (t, h, b) := by
  intro t h b ht hh hb hadm
  obtain ⟨h1, h2⟩ := sidx_spec L t h b ((mem_admTriples L t h b).mpr ⟨ht, hh, hb, (admB_iff t h b).mp hadm⟩)
  rw [getElem!_pos (admTriples L) _ h1] at h2
  rw [← h2, List.Nodup.idxOf_getElem (nodup_admTriples L) _ h1]

theorem hidx_lt (L : ℕ) : ∀ bb g tp, bb ≤ L → g ≤ 2 * L → tp ≤ L → admB bb g tp = true →
    (hubLoop L).1[(bb * (2 * L + 1) + g) * (L + 1) + tp]! < (admHubs L).length := fun bb g tp hbb hg htp hadm =>
  (hidx_spec L bb g tp ((mem_admHubs L bb g tp).mpr ⟨hbb, hg, htp, hadm⟩)).1

theorem st_size (L : ℕ) : (stLoop L).2.1.size = (admTriples L).length ∧ (stLoop L).2.2.1.size = (admTriples L).length ∧
    (stLoop L).2.2.2.size = (admTriples L).length := by
  obtain ⟨h1, h2, h3⟩ := stLoop_proj L
  refine ⟨?_, ?_, ?_⟩
  · rw [← Array.length_toList, h1, List.length_map]
  · rw [← Array.length_toList, h2, List.length_map]
  · rw [← Array.length_toList, h3, List.length_map]

theorem st_bounds (L r : ℕ) : (stLoop L).2.1[r]! ≤ L ∧ (stLoop L).2.2.1[r]! ≤ L ∧ (stLoop L).2.2.2[r]! ≤ L := by
  obtain ⟨s1, s2, s3⟩ := st_size L
  by_cases hr : r < (admTriples L).length
  · rw [← buildStruct_ts L 0, ← buildStruct_hs L 0, ← buildStruct_bs L 0, ts_get L 0 r hr, hs_get L 0 r hr,
      bs_get L 0 r hr]
    have hm := List.getElem_mem hr
    generalize (admTriples L)[r]'hr = x at hm ⊢
    obtain ⟨x1, x2, x3⟩ := x
    have := (mem_admTriples L x1 x2 x3).mp hm
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · rw [getElem!_neg _ r (by rw [s1]; exact hr), getElem!_neg _ r (by rw [s2]; exact hr),
      getElem!_neg _ r (by rw [s3]; exact hr)]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ### The two factors -/

theorem a1_spec (L P : ℕ) (hL : L ≤ 63) :
    RI1s L P (admTriples L).length (stLoop L).1 (admHubs L) (a1Loop L P (stLoop L).1) := by
  rw [a1Loop_eq]
  exact a1Fold_spec hL (sidx_lt L)

theorem a2_spec (L P : ℕ) (hL : L ≤ 63) :
    RI2s L P (admHubs L).length (stLoop L).2.1 (stLoop L).2.2.1 (stLoop L).2.2.2 (hubLoop L).1
      (a1Loop L P (stLoop L).1).1 (stLoop L).2.1.size (a2Of L P) := by
  have HA := a1_spec L P hL
  unfold RI1s at HA
  unfold a2Of
  rw [a2Loop_eq]
  exact a2Fold_spec hL HA.map (hidx_lt L) (st_bounds L)

theorem tup1_eq (L P : ℕ) : tupOf (buildStruct L P).t1 =
    ⟨(hubLoop L).2, (a1Loop L P (stLoop L).1).2.2.2.1, (a1Loop L P (stLoop L).1).2.2.2.2.1,
      (a1Loop L P (stLoop L).1).2.2.2.2.2.1, (a1Loop L P (stLoop L).1).2.2.2.2.2.2.1,
      (a1Loop L P (stLoop L).1).2.2.2.2.2.2.2.1, (a1Loop L P (stLoop L).1).2.2.2.2.2.2.2.2⟩ := by
  unfold tupOf
  rw [buildStruct_t1]

theorem tup2_eq (L P : ℕ) : tupOf (buildStruct L P).t2 =
    ⟨(buildStruct L P).nS, (a2Of L P).2.2.2.1, (a2Of L P).2.2.2.2.1, (a2Of L P).2.2.2.2.2.1, (a2Of L P).2.2.2.2.2.2.1,
      (a2Of L P).2.2.2.2.2.2.2, Array.replicate (a2Of L P).2.2.2.2.2.2.1.size 1⟩ := by
  unfold tupOf
  rw [t2_gmul, t2_nr, t2_indptr, t2_indices, t2_tptr, t2_lab, t2_cls]

theorem tupWF_of (T : Tup) (nr nc Lv nl : ℕ) (hnr : T.nr = nr) (hszp : T.indptr.size = nr + 1) (hp0 : T.indptr[0]! = 0)
    (hpm : ∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) (hpl : T.indptr[nr]! = T.indices.size)
    (hind : ∀ e < T.indices.size, T.indices[e]! < nc) (hszq : T.tptr.size = T.indices.size + 1)
    (hqle : ∀ e < T.tptr.size, T.tptr[e]! ≤ nl) (hqm : ∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!)
    (hlab : ∀ j < nl, T.lab[j]! ≤ Lv) : G2Num.L5.TupWF T nr nc Lv :=
  ⟨hnr, hszp, hp0, hpm, hpl, hind, hqm, fun _ he _ hq => hlab _ (tupEnts_lt hszq hqle hqm he hq)⟩

/-- the replay inner sum at an admissible input position is the replay kernel at that triple -/
theorem replay_Gk (L P i j : ℕ) (wA wB : ℕ → ℝ) (hj : j < (admTriples L).length) :
    G2Num.L5.replayInner (buildStruct L P) wA wB i j =
      Gk L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! wA wB (admTriples L)[j]! := by
  have e : (admTriples L)[j]! = ((buildStruct L P).ts[j]!, (buildStruct L P).hs[j]!, (buildStruct L P).bs[j]!) := by
    rw [ts_get L P j hj, hs_get L P j hj, bs_get L P j hj, getElem!_pos (admTriples L) j hj]
  rw [e]
  unfold G2Num.L5.replayInner Gk
  dsimp only
  rw [buildStruct_L, buildStruct_ts, buildStruct_hs, buildStruct_bs]

/-- ★ stmt_L53_struct (L5.3) -/
theorem stmt_L53_struct_holds : G2Num.L5.stmt_L53_struct := by
  intro L hL
  dsimp only
  have HA := a1_spec L P hL
  have HB := a2_spec L P hL
  unfold RI1s at HA
  unfold RI2s at HB
  have hext : Ext (a1Loop L P (stLoop L).1).1 (a2Of L P).1 := HB.ext
  have hcomp2 : Compat (kapF (a2Of L P).1) (a2Of L P).1 := compat_kapF HB.map
  have hcomp1 : Compat (kapF (a2Of L P).1) (a1Loop L P (stLoop L).1).1 := compat_of_ext hcomp2 hext
  have hpos1 : ∀ e < (a1Loop L P (stLoop L).1).2.2.2.2.1.size, ∀ q ∈ tupEnts (tupOf (buildStruct L P).t1) e,
      q < (a1Loop L P (stLoop L).1).2.2.2.2.2.2.1.size := by
    intro e he q hq
    rw [tup1_eq] at hq
    exact tupEnts_lt HA.szq HA.qle HA.qmono he hq
  have hpos2 : ∀ e < (a2Of L P).2.2.2.2.1.size, ∀ q ∈ tupEnts (tupOf (buildStruct L P).t2) e,
      q < (a2Of L P).2.2.2.2.2.2.1.size := by
    intro e he q hq
    rw [tup2_eq] at hq
    exact tupEnts_lt HB.szq HB.qle HB.qmono he hq
  have henc : ∀ c < (buildStruct L P).clsLo.size, (((buildStruct L P).clsLo[c]! : ℕ) : ℝ) ≤ kapF (a2Of L P).1 c * 2 ^ P ∧
      kapF (a2Of L P).1 c * 2 ^ P ≤ (((buildStruct L P).clsHi[c]! : ℕ) : ℝ) := by
    rw [buildStruct_clsLo, buildStruct_clsHi]
    exact kapF_encl HB.map
  -- the A1 factor at every hub row
  have hz : ∀ (wA y : ℕ → ℝ), ∀ r < (admHubs L).length,
      G2Num.L5.facAct (tupOf (buildStruct L P).t1) 0 (kapF (a2Of L P).1) wA y r = R1 L (stLoop L).1 (admHubs L)[r]! wA y := by
    intro wA y r hr
    rw [tup1_eq, facAct_congr _ _ _ _ r (entSum1 (a1Loop L P (stLoop L).1).2.2.2.2.2.1
      (a1Loop L P (stLoop L).1).2.2.2.2.2.2.1 (a1Loop L P (stLoop L).1).2.2.2.2.2.2.2.1
      (a1Loop L P (stLoop L).1).2.2.2.2.2.2.2.2 (kapF (a2Of L P).1) wA)]
    · exact HA.sem _ _ _ _ _ _ _ wA y (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _)
        (pref_refl _) hcomp1 r hr
    · intro e he
      have he' : e < (a1Loop L P (stLoop L).1).2.2.2.2.1.size :=
        rowEnts_lt HA.ple (by rw [HA.szp]; omega) he
      unfold entSum1 tupEnts
      dsimp only
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' : j < (a1Loop L P (stLoop L).1).2.2.2.2.2.2.1.size := by
        rw [List.mem_range'_1] at hj
        have h1 := HA.qle (e + 1) (by rw [HA.szq]; omega)
        have h2 := HA.qmono e he'
        omega
      unfold tupG tupC
      dsimp only
      have hg1 : (a1Loop L P (stLoop L).1).2.2.2.2.2.2.2.2.size > 0 := by rw [HA.szg]; omega
      have hc1 : (a1Loop L P (stLoop L).1).2.2.2.2.2.2.2.1.size > 0 := by rw [HA.szc]; omega
      rw [if_pos hg1, if_pos hc1]
  refine ⟨buildStruct_L L P, ?_, ?_, kapF (a2Of L P).1, ?_, ?_, ?_⟩
  · -- TupWF of A1
    rw [tup1_eq, nH_eq, nS_eq]
    exact tupWF_of _ _ _ _ _ (hubLoop_hi L).2.1 HA.szp HA.p0 HA.pmono HA.plast HA.ind HA.szq HA.qle HA.qmono HA.lab
  · -- TupWF of A2
    rw [tup2_eq, buildStruct_nS, nH_eq]
    exact tupWF_of _ _ _ _ _ rfl HB.szp HB.p0 HB.pmono HB.plast HB.ind HB.szq HB.qle HB.qmono HB.lab
  · -- the classes enclose κ on A1
    refine classEncl_of _ _ _ (fun e he q hq => ?_) henc
    have he' : e < (a1Loop L P (stLoop L).1).2.2.2.2.1.size := by
      rw [tup1_eq] at he
      exact he
    have hq' := hpos1 e he' q hq
    rw [tup1_eq]
    unfold tupC
    dsimp only
    rw [if_pos (by rw [HA.szc]; omega), buildStruct_clsLo]
    exact clo_mono HA.map HB.map hext (HA.cls q hq')
  · -- the classes enclose κ on A2
    refine classEncl_of _ _ _ (fun e he q hq => ?_) henc
    have he' : e < (a2Of L P).2.2.2.2.1.size := by
      rw [tup2_eq] at he
      exact he
    have hq' := hpos2 e he' q hq
    rw [tup2_eq]
    unfold tupC
    dsimp only
    rw [if_pos (by rw [HB.szc]; omega), buildStruct_clsLo]
    exact HB.cls q hq'
  · -- A2(wB) A1(wA) = the replay inner sum
    intro wA wB y i hi
    have hi' : i < (stLoop L).2.1.size := by
      rw [← buildStruct_nS L P]
      exact hi
    obtain ⟨btp, bhp, bbbp⟩ := st_bounds L i
    have hstep2 : G2Num.L5.facAct (tupOf (buildStruct L P).t2) 0 (kapF (a2Of L P).1) wB
        (G2Num.L5.facAct (tupOf (buildStruct L P).t1) 0 (kapF (a2Of L P).1) wA y) i =
        R2 L (hubLoop L).1 ((stLoop L).2.1[i]!, (stLoop L).2.2.1[i]!, (stLoop L).2.2.2[i]!) wB
          (G2Num.L5.facAct (tupOf (buildStruct L P).t1) 0 (kapF (a2Of L P).1) wA y) := by
      rw [tup2_eq, facAct_congr _ _ _ _ i (entSum2 (a2Of L P).2.2.2.2.2.1 (a2Of L P).2.2.2.2.2.2.1
        (a2Of L P).2.2.2.2.2.2.2 (kapF (a2Of L P).1) wB)]
      · rw [← tup2_eq]
        exact HB.sem _ _ _ _ _ _ wB _ (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _) hcomp2 i hi'
      · intro e he
        have he' : e < (a2Of L P).2.2.2.2.1.size := rowEnts_lt HB.ple (by rw [HB.szp]; omega) he
        unfold entSum2 tupEnts
        dsimp only
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj' : j < (a2Of L P).2.2.2.2.2.2.1.size := by
          rw [List.mem_range'_1] at hj
          have h1 := HB.qle (e + 1) (by rw [HB.szq]; omega)
          have h2 := HB.qmono e he'
          omega
        unfold tupG tupC
        dsimp only
        have hc2 : (a2Of L P).2.2.2.2.2.2.2.size > 0 := by rw [HB.szc]; omega
        have hg2 : (Array.replicate (a2Of L P).2.2.2.2.2.2.1.size 1).size > 0 := by
          rw [Array.size_replicate]; omega
        rw [if_pos hc2, if_pos hg2, getElem!_pos _ j (by rw [Array.size_replicate]; exact hj'),
          Array.getElem_replicate, Nat.cast_one, one_mul]
    have hR2 : R2 L (hubLoop L).1 ((stLoop L).2.1[i]!, (stLoop L).2.2.1[i]!, (stLoop L).2.2.2[i]!) wB
        (G2Num.L5.facAct (tupOf (buildStruct L P).t1) 0 (kapF (a2Of L P).1) wA y) =
        ((pairs2L L).map fun bg => T2v L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! bg.1 bg.2 wB *
          R1 L (stLoop L).1 (bg.1, bg.2, (stLoop L).2.1[i]!) wA y).sum := by
      unfold R2
      congr 1
      apply List.map_congr_left
      intro bg hbg
      have hb : bg.1 ≤ L ∧ bg.2 ≤ 2 * L := by
        unfold pairs2L at hbg
        simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at hbg
        obtain ⟨bb, ⟨_, hbb⟩, g, ⟨_, hg⟩, rfl⟩ := hbg
        exact ⟨by omega, by omega⟩
      unfold eT2
      dsimp only
      by_cases hadm : admB bg.1 bg.2 (stLoop L).2.1[i]! = true
      · rw [if_pos hadm]
        obtain ⟨hr, hx⟩ := hidx_spec L bg.1 bg.2 (stLoop L).2.1[i]!
          ((mem_admHubs L _ _ _).mpr ⟨hb.1, hb.2, btp, hadm⟩)
        rw [hz wA y _ hr, hx]
      · rw [if_neg hadm, R1_zero L _ _ _ _ wA y hadm, mul_zero]
    have hRHS : ∑ j ∈ Finset.range (buildStruct L P).nS, G2Num.L5.replayInner (buildStruct L P) wA wB i j * y j =
        ((admTriples L).map fun x => Gk L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! wA wB x *
          y ((admTriples L).idxOf x)).sum := by
      rw [nS_eq, ← sum_range_nodup (admTriples L) (nodup_admTriples L)
        (fun x j => Gk L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! wA wB x * y j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [replay_Gk L P i j wA wB hj]
    rw [hstep2, hR2, dense_eq L _ _ _ (stLoop L).1 (sidx_idx L) wA wB y, hRHS]

end G2S4a.L53
