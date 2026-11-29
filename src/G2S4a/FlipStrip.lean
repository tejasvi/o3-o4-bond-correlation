/-
G2S4a.FlipStrip (post-freeze; (c')): FlipFacts for every model-4 interval of core 5c, from the generic
lemma (G2S4a.FlipGen), the flip code of G2Num.PilotF5c.statesOf and the state enumeration of G2S4a.L53a.
-/
import G2S4a.FlipGen
import G2S4a.L53a
import G2NumX.CertS8bStmts

set_option autoImplicit false

noncomputable section

namespace G2S4a

open G2Num.PilotF5c

/-- the flip array of core 5c's statesOf is flipArr -/
theorem statesOf_flip (SL : G2Num.StripS.StructL) : (statesOf SL).flip = flipArr SL.L SL.ts SL.hs SL.bs := by
  simp only [statesOf, flipArr, flipIdx, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run, bind_pure_comp,
    map_pure]
  rfl

/-- the state loop of the strip structure satisfies StatesOK -/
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

/-- ★ FlipFacts for every model-4 interval of core 5c -/
theorem flipFacts_holds : ∀ iv : IvData, G2Num.Cert5c.HypC iv → G2Num.Cert5c.FlipFacts iv := by
  intro iv hC
  have hst : G2Num.Cert5c.stOf iv = statesOf (G2Num.StripS.buildStruct iv.L P) := by
    unfold G2Num.Cert5c.stOf
    rw [hC.1]
    rfl
  have hfl : (G2Num.Cert5c.stOf iv).flip = flipArr iv.L (G2Num.StripS.buildStruct iv.L P).ts
      (G2Num.StripS.buildStruct iv.L P).hs (G2Num.StripS.buildStruct iv.L P).bs := by
    rw [hst, statesOf_flip]
    rfl
  have hm : (G2Num.StripS.buildStruct iv.L P).ts.size = G2Num.Cert5c.nSt iv := by
    show (G2Num.StripS.buildStruct iv.L P).ts.size = (G2Num.StripS.buildStruct iv.L 0).nS
    rw [L53.buildStruct_ts, L53.buildStruct_nS]
  have hstE : ∀ i : Fin (G2Num.Cert5c.nSt iv), G2Num.Cert5c.stE iv i =
      ![(G2Num.StripS.buildStruct iv.L P).ts[i.val]!, (G2Num.StripS.buildStruct iv.L P).hs[i.val]!,
        (G2Num.StripS.buildStruct iv.L P).bs[i.val]!] := fun i => by
    show G2Num.Link.stRep iv.L i = _
    unfold G2Num.Link.stRep
    rw [L53.buildStruct_ts iv.L 0, L53.buildStruct_hs iv.L 0, L53.buildStruct_bs iv.L 0, L53.buildStruct_ts iv.L P,
      L53.buildStruct_hs iv.L P, L53.buildStruct_bs iv.L P]
  have hgen := flipFacts_gen (statesOK_buildStruct iv.L P) 4 hm (G2Num.Cert5c.stE iv) hstE
  unfold G2Num.Cert5c.FlipFacts
  rw [hfl]
  exact hgen

end G2S4a
