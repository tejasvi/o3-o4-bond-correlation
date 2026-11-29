/- generated from G2SJ.Flip4H 6f4093b7 -/
/- generated (mode x2h) from Flip4.lean cae69a41 -/
/-
G2SJ.Flip4 (kernel-only, the small-J core c, N = 3): the FlipFacts provider stmt_flip_SJ3 of G2SJ.Spec4d from
generic lemma G2S4a.FlipGen.flipFacts_gen (4c275273, copied byte for byte). The core supplies two facts:
statesOf_flip, the flip array of G2Num.PilotS3c.statesOf is flipArr (one rfl lemma, the proof text of G2S4a.FlipStrip
f0f630dd for core 5c), and StatesOK for the state loop of buildStructV, which is buildStruct's loop (stLoop), so 
argument for buildStruct (FlipStrip's statesOK_buildStruct, copied, over frozen enumeration G2S4a.L53a 1e3881a5)
applies.
-/
import G2SJ.S0bSt3y
import G2S4a.FlipStrip3
import G2S4a.L53a

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.FL

open G2S4a G2Num.PilotS3c

/-- the flip array of the small-J core's statesOf is flipArr (as G2S4a.FlipStrip.statesOf_flip for core 5c) -/
theorem statesOf_flip (SL : G2Num.StripS3.StructL3) : (statesOf3 SL).flip = flipArr SL.L SL.ts SL.hs SL.bs := by
  simp only [statesOf3, flipArr, flipIdx, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run, bind_pure_comp,
    map_pure]
  rfl

/-- the state loop of the strip structure satisfies StatesOK (G2S4a.FlipStrip.statesOK_buildStruct, copied) -/
theorem statesOK_buildStruct (L P : ℕ) :
    StatesOK L (G2Num.StripS.buildStruct L P).ts (G2Num.StripS.buildStruct L P).hs (G2Num.StripS.buildStruct L P).bs := by
  have hts : (G2Num.StripS.buildStruct L P).ts.size = (L53.admTriples L).length := by
    rw [← Array.length_toList, L53.ts_toList, List.length_map]
  have hhs : (G2Num.StripS.buildStruct L P).hs.size = (L53.admTriples L).length := by
    rw [← Array.length_toList, L53.hs_toList, List.length_map]
  have hbs : (G2Num.StripS.buildStruct L P).bs.size = (L53.admTriples L).length := by
    rw [← Array.length_toList, L53.bs_toList, List.length_map]
  have hmem : ∀ s (hs : s < (L53.admTriples L).length), (L53.admTriples L)[s] ∈ L53.admTriples L :=
    fun s hs => List.getElem_mem hs
  refine ⟨hhs.trans hts.symm, hbs.trans hts.symm, fun s hs => ?_, fun s hs s' hs' e1 e2 e3 => ?_, fun s hs => ?_⟩
  · rw [hts] at hs
    rw [L53.ts_get L P s hs, L53.hs_get L P s hs, L53.bs_get L P s hs]
    have hm := (L53.mem_admTriples L _ _ _).mp (hmem s hs)
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  · rw [hts] at hs hs'
    rw [L53.ts_get L P s hs, L53.ts_get L P s' hs'] at e1
    rw [L53.hs_get L P s hs, L53.hs_get L P s' hs'] at e2
    rw [L53.bs_get L P s hs, L53.bs_get L P s' hs'] at e3
    have heq : (L53.admTriples L)[s] = (L53.admTriples L)[s'] := Prod.ext e1 (Prod.ext e2 e3)
    exact (List.Nodup.getElem_inj_iff (L53.nodup_admTriples L)).mp heq
  · rw [hts] at hs
    obtain ⟨hl1, hl2, hl3, had⟩ := (L53.mem_admTriples L _ _ _).mp (hmem s hs)
    have hm2 : ((L53.admTriples L)[s].2.2, (L53.admTriples L)[s].2.1, (L53.admTriples L)[s].1) ∈ L53.admTriples L :=
      (L53.mem_admTriples L _ _ _).mpr ⟨hl3, hl2, hl1, (adm_symm _ _ _).mp had⟩
    obtain ⟨s', hs', he⟩ := List.mem_iff_getElem.mp hm2
    refine ⟨s', by rw [hts]; exact hs', ?_, ?_, ?_⟩
    · rw [L53.ts_get L P s' hs', L53.bs_get L P s hs, he]
    · rw [L53.hs_get L P s' hs', L53.hs_get L P s hs, he]
    · rw [L53.bs_get L P s' hs', L53.ts_get L P s hs, he]

/-- StatesOK for the state loop of buildStructV (the loop of buildStruct) -/
theorem statesOK_buildStructV (L Lv P' : ℕ) :
    StatesOK L (G2Num.StripS3v.buildStruct3V L Lv P').ts (G2Num.StripS3v.buildStruct3V L Lv P').hs
      (G2Num.StripS3v.buildStruct3V L Lv P').bs := by
  rw [S0b.bsV_ts, S0b.bsV_hs, S0b.bsV_bs, ← S0b.bs_ts L 0, ← S0b.bs_hs L 0, ← S0b.bs_bs L 0]
  exact statesOK_buildStruct L 0

/-- **the FlipFacts provider** for the small-J core c: on the embedded states, flipL acts by the flip array of the check -/
theorem flip_SJ3_holds : stmt_flip_SJ3 := by
  intro iv _
  have hst : (s0Of iv).st.flip = flipArr iv.L (s0Of iv).SL.ts (s0Of iv).SL.hs (s0Of iv).SL.bs :=
    statesOf_flip (G2Num.StripS3v.buildStruct3V iv.L iv.L P)
  have hm : (s0Of iv).SL.ts.size = nSt iv := by
    show (G2Num.StripS3v.buildStruct3V iv.L iv.L P).ts.size = (G2Num.StripS3v.buildStruct3V iv.L iv.L P).nS
    rw [S0b.bsV_ts, S0b.bsV_nS]
  unfold FlipFacts
  rw [hst]
  exact flipFacts_gen3 (statesOK_buildStructV iv.L iv.L P) hm (stE iv) (fun i => rfl)

end G2Num.CertSJ3Y.FL
