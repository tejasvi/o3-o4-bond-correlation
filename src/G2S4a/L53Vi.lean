/-
G2S4a.L53Vi (kernel-only; L5.3 for the small-J N = 4 structure, part i;. The final assembly for
G2Num.StripS4v.buildStructV L L P (L ≤ 63, labels ≤ L, P = PilotS4c.P = 128): stmt_L53V_struct (L5StmtsFSJ
524842ed). States and hubs are L53a/L53e's (through L53Va's rfl links to stLoop); the factors are L53Vf/L53Vg's with Lv = L.
The final proof is L53i's with the renames of and the small-J core's objects.
-/
import G2S4a.L53Vh
import G2S4a.L53Va

set_option autoImplicit false

namespace G2S4a.L53

open G2Num.StripS
open G2Num.PilotS4c (Tup structOf B26 tupOf P)
open G2Num.L5SV4 (tupEnts tupG tupC clsCen csrRow rowEnts)

theorem nH_eqV (L Lv P : ℕ) : (G2Num.StripS4v.buildStructV L Lv P).nH = (admHubs L).length := by
  rw [buildStructV_nH, ← buildStruct_nH L 0, nH_eq L 0]

theorem nS_eqV (L Lv P : ℕ) : (G2Num.StripS4v.buildStructV L Lv P).nS = (admTriples L).length := by
  rw [G2S4a.L53V.buildStructV_nS, ← buildStruct_nS L 0, nS_eq L 0]

/-! ### The two factors -/

theorem a1_specV (L Lv P : ℕ) (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) :
    RI1sV L Lv P (admTriples L).length (stLoop L).1 (admHubs L) (a1LoopV L Lv P (stLoop L).1) := by
  rw [a1Loop_eqV]
  exact a1Fold_specV hL hLv (sidx_lt L)

theorem a2_specV (L Lv P : ℕ) (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) :
    RI2sV L Lv P (admHubs L).length (stLoop L).2.1 (stLoop L).2.2.1 (stLoop L).2.2.2 (hubLoop L).1
      (a1LoopV L Lv P (stLoop L).1).1 (stLoop L).2.1.size (a2OfV L Lv P) := by
  have HA := a1_specV L Lv P hL hLv
  unfold RI1sV at HA
  unfold a2OfV
  rw [a2Loop_eqV]
  exact a2Fold_specV hL hLv HA.map (hidx_lt L) (st_bounds L)

theorem tup1_eqV (L Lv P : ℕ) : tupOf (G2Num.StripS4v.buildStructV L Lv P).t1 =
    ⟨(hubLoop L).2, (a1LoopV L Lv P (stLoop L).1).2.2.2.1, (a1LoopV L Lv P (stLoop L).1).2.2.2.2.1,
      (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.1, (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.2.1,
      (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.2.2.1, (a1LoopV L Lv P (stLoop L).1).2.2.2.2.2.2.2.2⟩ := by
  unfold tupOf
  rw [buildStructV_t1]

theorem tup2_eqV (L Lv P : ℕ) : tupOf (G2Num.StripS4v.buildStructV L Lv P).t2 =
    ⟨(G2Num.StripS4v.buildStructV L Lv P).nS, (a2OfV L Lv P).2.2.2.1, (a2OfV L Lv P).2.2.2.2.1,
      (a2OfV L Lv P).2.2.2.2.2.1, (a2OfV L Lv P).2.2.2.2.2.2.1, (a2OfV L Lv P).2.2.2.2.2.2.2,
      Array.replicate (a2OfV L Lv P).2.2.2.2.2.2.1.size 1⟩ := by
  unfold tupOf
  rw [t2V_gmul, t2V_nr, t2V_indptr, t2V_indices, t2V_tptr, t2V_lab, t2V_cls]

theorem tupWF_ofV (T : Tup) (nr nc Lv nl : ℕ) (hnr : T.nr = nr) (hszp : T.indptr.size = nr + 1) (hp0 : T.indptr[0]! = 0)
    (hpm : ∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) (hpl : T.indptr[nr]! = T.indices.size)
    (hind : ∀ e < T.indices.size, T.indices[e]! < nc) (hszq : T.tptr.size = T.indices.size + 1)
    (hqle : ∀ e < T.tptr.size, T.tptr[e]! ≤ nl) (hqm : ∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!)
    (hlab : ∀ j < nl, T.lab[j]! ≤ Lv) : G2Num.L5SV4.TupWF T nr nc Lv :=
  ⟨hnr, hszp, hp0, hpm, hpl, hind, hqm, fun _ he _ hq => hlab _ (tupEnts_ltV hszq hqle hqm he hq)⟩

/-- the replay inner sum at an admissible input position is the replay kernel at that triple -/
theorem replay_GkV (L Lv P i j : ℕ) (wA wB : ℕ → ℝ) (hj : j < (admTriples L).length) :
    G2Num.L5SV4.replayInnerV (G2Num.StripS4v.buildStructV L Lv P) Lv wA wB i j =
      GkV L Lv (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! wA wB (admTriples L)[j]! := by
  have e : (admTriples L)[j]! = ((G2Num.StripS4v.buildStructV L Lv P).ts[j]!,
      (G2Num.StripS4v.buildStructV L Lv P).hs[j]!, (G2Num.StripS4v.buildStructV L Lv P).bs[j]!) := by
    rw [G2S4a.L53V.buildStructV_ts, G2S4a.L53V.buildStructV_hs, G2S4a.L53V.buildStructV_bs, ← buildStruct_ts L 0,
      ← buildStruct_hs L 0, ← buildStruct_bs L 0, ts_get L 0 j hj, hs_get L 0 j hj, bs_get L 0 j hj,
      getElem!_pos (admTriples L) j hj]
  rw [e]
  unfold G2Num.L5SV4.replayInnerV GkV
  dsimp only
  rw [buildStructV_L, G2S4a.L53V.buildStructV_ts, G2S4a.L53V.buildStructV_hs, G2S4a.L53V.buildStructV_bs]

/-- ★ stmt_L53V_struct (L5.3, small J, N = 4) -/
theorem stmt_L53V_struct_holds : G2Num.L5SV4.stmt_L53V_struct := by
  intro L hL
  dsimp only
  have hLv : L ≤ 2 * L := by omega
  have HA := a1_specV L L P hL hLv
  have HB := a2_specV L L P hL hLv
  unfold RI1sV at HA
  unfold RI2sV at HB
  have hext : Ext (a1LoopV L L P (stLoop L).1).1 (a2OfV L L P).1 := HB.ext
  have hcomp2 : Compat (kapF (a2OfV L L P).1) (a2OfV L L P).1 := compat_kapF HB.map
  have hcomp1 : Compat (kapF (a2OfV L L P).1) (a1LoopV L L P (stLoop L).1).1 := compat_of_ext hcomp2 hext
  have hpos1 : ∀ e < (a1LoopV L L P (stLoop L).1).2.2.2.2.1.size, ∀ q ∈ tupEnts (tupOf (G2Num.StripS4v.buildStructV L L P).t1) e,
      q < (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.1.size := by
    intro e he q hq
    rw [tup1_eqV] at hq
    exact tupEnts_ltV HA.szq HA.qle HA.qmono he hq
  have hpos2 : ∀ e < (a2OfV L L P).2.2.2.2.1.size, ∀ q ∈ tupEnts (tupOf (G2Num.StripS4v.buildStructV L L P).t2) e,
      q < (a2OfV L L P).2.2.2.2.2.2.1.size := by
    intro e he q hq
    rw [tup2_eqV] at hq
    exact tupEnts_ltV HB.szq HB.qle HB.qmono he hq
  have henc : ∀ c < (G2Num.StripS4v.buildStructV L L P).clsLo.size, (((G2Num.StripS4v.buildStructV L L P).clsLo[c]! : ℕ) : ℝ) ≤ kapF (a2OfV L L P).1 c * 2 ^ P ∧
      kapF (a2OfV L L P).1 c * 2 ^ P ≤ (((G2Num.StripS4v.buildStructV L L P).clsHi[c]! : ℕ) : ℝ) := by
    rw [buildStructV_clsLo, buildStructV_clsHi]
    exact kapF_encl HB.map
  -- the A1 factor at every hub row
  have hz : ∀ (wA y : ℕ → ℝ), ∀ r < (admHubs L).length,
      G2Num.L5SV4.facAct (tupOf (G2Num.StripS4v.buildStructV L L P).t1) 0 (kapF (a2OfV L L P).1) wA y r = R1V L L (stLoop L).1 (admHubs L)[r]! wA y := by
    intro wA y r hr
    rw [tup1_eqV, facAct_congrV _ _ _ _ r (entSum1 (a1LoopV L L P (stLoop L).1).2.2.2.2.2.1
      (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.1 (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.2.1
      (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.2.2 (kapF (a2OfV L L P).1) wA)]
    · exact HA.sem _ _ _ _ _ _ _ wA y (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _)
        (pref_refl _) hcomp1 r hr
    · intro e he
      have he' : e < (a1LoopV L L P (stLoop L).1).2.2.2.2.1.size :=
        rowEnts_ltV HA.ple (by rw [HA.szp]; omega) he
      unfold entSum1 tupEnts
      dsimp only
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' : j < (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.1.size := by
        rw [List.mem_range'_1] at hj
        have h1 := HA.qle (e + 1) (by rw [HA.szq]; omega)
        have h2 := HA.qmono e he'
        omega
      unfold tupG tupC
      dsimp only
      have hg1 : (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.2.2.size > 0 := by rw [HA.szg]; omega
      have hc1 : (a1LoopV L L P (stLoop L).1).2.2.2.2.2.2.2.1.size > 0 := by rw [HA.szc]; omega
      rw [if_pos hg1, if_pos hc1]
  refine ⟨buildStructV_L L L P, ?_, ?_, kapF (a2OfV L L P).1, ?_, ?_, ?_⟩
  · -- TupWF of A1
    rw [tup1_eqV, nH_eqV, nS_eqV]
    exact tupWF_ofV _ _ _ _ _ (hubLoop_hi L).2.1 HA.szp HA.p0 HA.pmono HA.plast HA.ind HA.szq HA.qle HA.qmono HA.lab
  · -- TupWF of A2
    rw [tup2_eqV, G2S4a.L53V.buildStructV_nS, nH_eqV]
    exact tupWF_ofV _ _ _ _ _ rfl HB.szp HB.p0 HB.pmono HB.plast HB.ind HB.szq HB.qle HB.qmono HB.lab
  · -- the classes enclose κ on A1
    refine classEncl_ofV _ _ _ (fun e he q hq => ?_) henc
    have he' : e < (a1LoopV L L P (stLoop L).1).2.2.2.2.1.size := by
      rw [tup1_eqV] at he
      exact he
    have hq' := hpos1 e he' q hq
    rw [tup1_eqV]
    unfold tupC
    dsimp only
    rw [if_pos (by rw [HA.szc]; omega), buildStructV_clsLo]
    exact clo_mono HA.map HB.map hext (HA.cls q hq')
  · -- the classes enclose κ on A2
    refine classEncl_ofV _ _ _ (fun e he q hq => ?_) henc
    have he' : e < (a2OfV L L P).2.2.2.2.1.size := by
      rw [tup2_eqV] at he
      exact he
    have hq' := hpos2 e he' q hq
    rw [tup2_eqV]
    unfold tupC
    dsimp only
    rw [if_pos (by rw [HB.szc]; omega), buildStructV_clsLo]
    exact HB.cls q hq'
  · -- A2(wB) A1(wA) = the replay inner sum
    intro wA wB y i hi
    have hi' : i < (stLoop L).2.1.size := by
      rw [← G2S4a.L53V.buildStructV_nS L L P]
      exact hi
    obtain ⟨btp, bhp, bbbp⟩ := st_bounds L i
    have hstep2 : G2Num.L5SV4.facAct (tupOf (G2Num.StripS4v.buildStructV L L P).t2) 0 (kapF (a2OfV L L P).1) wB
        (G2Num.L5SV4.facAct (tupOf (G2Num.StripS4v.buildStructV L L P).t1) 0 (kapF (a2OfV L L P).1) wA y) i =
        R2V L L (hubLoop L).1 ((stLoop L).2.1[i]!, (stLoop L).2.2.1[i]!, (stLoop L).2.2.2[i]!) wB
          (G2Num.L5SV4.facAct (tupOf (G2Num.StripS4v.buildStructV L L P).t1) 0 (kapF (a2OfV L L P).1) wA y) := by
      rw [tup2_eqV, facAct_congrV _ _ _ _ i (entSum2 (a2OfV L L P).2.2.2.2.2.1 (a2OfV L L P).2.2.2.2.2.2.1
        (a2OfV L L P).2.2.2.2.2.2.2 (kapF (a2OfV L L P).1) wB)]
      · rw [← tup2_eqV]
        exact HB.sem _ _ _ _ _ _ wB _ (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _) (pref_refl _) hcomp2 i hi'
      · intro e he
        have he' : e < (a2OfV L L P).2.2.2.2.1.size := rowEnts_ltV HB.ple (by rw [HB.szp]; omega) he
        unfold entSum2 tupEnts
        dsimp only
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj' : j < (a2OfV L L P).2.2.2.2.2.2.1.size := by
          rw [List.mem_range'_1] at hj
          have h1 := HB.qle (e + 1) (by rw [HB.szq]; omega)
          have h2 := HB.qmono e he'
          omega
        unfold tupG tupC
        dsimp only
        have hc2 : (a2OfV L L P).2.2.2.2.2.2.2.size > 0 := by rw [HB.szc]; omega
        have hg2 : (Array.replicate (a2OfV L L P).2.2.2.2.2.2.1.size 1).size > 0 := by
          rw [Array.size_replicate]; omega
        rw [if_pos hc2, if_pos hg2, getElem!_pos _ j (by rw [Array.size_replicate]; exact hj'),
          Array.getElem_replicate, Nat.cast_one, one_mul]
    have hR2 : R2V L L (hubLoop L).1 ((stLoop L).2.1[i]!, (stLoop L).2.2.1[i]!, (stLoop L).2.2.2[i]!) wB
        (G2Num.L5SV4.facAct (tupOf (G2Num.StripS4v.buildStructV L L P).t1) 0 (kapF (a2OfV L L P).1) wA y) =
        ((pairs2L L).map fun bg => T2vV L L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! bg.1 bg.2 wB *
          R1V L L (stLoop L).1 (bg.1, bg.2, (stLoop L).2.1[i]!) wA y).sum := by
      unfold R2V
      congr 1
      apply List.map_congr_left
      intro bg hbg
      have hb : bg.1 ≤ L ∧ bg.2 ≤ 2 * L := by
        unfold pairs2L at hbg
        simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at hbg
        obtain ⟨bb, ⟨_, hbb⟩, g, ⟨_, hg⟩, rfl⟩ := hbg
        exact ⟨by omega, by omega⟩
      unfold eT2V
      dsimp only
      by_cases hadm : admB bg.1 bg.2 (stLoop L).2.1[i]! = true
      · rw [if_pos hadm]
        obtain ⟨hr, hx⟩ := hidx_spec L bg.1 bg.2 (stLoop L).2.1[i]!
          ((mem_admHubs L _ _ _).mpr ⟨hb.1, hb.2, btp, hadm⟩)
        rw [hz wA y _ hr, hx]
      · rw [if_neg hadm, R1_zeroV L L _ _ _ _ wA y hadm, mul_zero]
    have hRHS : ∑ j ∈ Finset.range (G2Num.StripS4v.buildStructV L L P).nS, G2Num.L5SV4.replayInnerV (G2Num.StripS4v.buildStructV L L P) L wA wB i j * y j =
        ((admTriples L).map fun x => GkV L L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! wA wB x *
          y ((admTriples L).idxOf x)).sum := by
      rw [nS_eqV, ← sum_range_nodup (admTriples L) (nodup_admTriples L)
        (fun x j => GkV L L (stLoop L).2.1[i]! (stLoop L).2.2.1[i]! (stLoop L).2.2.2[i]! wA wB x * y j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [replay_GkV L L P i j wA wB hj]
    rw [hstep2, hR2, dense_eqV L L _ _ _ (stLoop L).1 (sidx_idx L) wA wB y, hRHS]

end G2S4a.L53

#check @G2S4a.L53.stmt_L53V_struct_holds
#print axioms G2S4a.L53.stmt_L53V_struct_holds
