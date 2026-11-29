/-
G2S4a.FlipStrip3 (kernel-only;: FlipFacts3 (G2NumX/CertStmtsN3) for every model-3 interval of core 5c.
The model-3 states (statesOf3 of G2Num.StripS3.buildStruct3) have the flip code of statesOf and the strip's state arrays
(L53Va), so FlipGen's argument applies; on the signed basis eS3 the sign (-1)^((s0+s1+s2)/2) is reversal invariant, so
flipL 3 maps eS3 s to eS3 of the reversed triple.
-/
import G2S4a.FlipStrip
import G2S4a.L53Va
import G2NumX.CertStmtsN3

set_option autoImplicit false

noncomputable section

namespace G2S4a

open G2Num.PilotF5c

/-- the flip of a signed basis function: flipL 3 e'_(t,h,b) = e'_(b,h,t) -/
theorem flipL_eS3 (s : Fin 3 → ℕ) : flipL 3 (eS3 s) = eS3 ![s 2, s 1, s 0] := by
  unfold eS3
  rw [map_smul, flipL_eS]
  have e : (![s 2, s 1, s 0] 0 + ![s 2, s 1, s 0] 1 + ![s 2, s 1, s 0] 2) / 2 = (s 0 + s 1 + s 2) / 2 := by
    show (s 2 + s 1 + s 0) / 2 = (s 0 + s 1 + s 2) / 2
    omega
  rw [e]

/-- the generic FlipFacts on the signed basis (FlipGen's flipFacts_gen with eS3) -/
theorem flipFacts_gen3 {L : ℕ} {ts hs bs : Array ℕ} (h : StatesOK L ts hs bs) {m : ℕ} (hm : ts.size = m)
    (st : Fin m → Fin 3 → ℕ) (hst : ∀ i : Fin m, st i = ![ts[i.val]!, hs[i.val]!, bs[i.val]!]) :
    (flipArr L ts hs bs).size = m ∧ (∀ i < m, (flipArr L ts hs bs)[i]! < m) ∧
      ∀ y : EuclideanSpace ℝ (Fin m), flipL 3 (embS3 st y) =
        embS3 st (WithLp.toLp 2 (fun i => if h : (flipArr L ts hs bs)[i.val]! < m then y ⟨_, h⟩ else 0)) := by
  obtain ⟨hsize, hspec⟩ := flipArr_spec h
  have hinj := h.2.2.2.1
  subst hm
  refine ⟨hsize, fun i hi => (hspec i hi).1, fun y => ?_⟩
  let fl : Fin ts.size → Fin ts.size := fun i => ⟨(flipArr L ts hs bs)[i.val]!, (hspec i.val i.isLt).1⟩
  have hst_fl : ∀ i, st (fl i) = ![st i 2, st i 1, st i 0] := fun i => by
    obtain ⟨_, e1, e2, e3⟩ := hspec i.val i.isLt
    rw [hst (fl i), hst i]
    show ![ts[(flipArr L ts hs bs)[i.val]!]!, hs[(flipArr L ts hs bs)[i.val]!]!, bs[(flipArr L ts hs bs)[i.val]!]!] =
      ![bs[i.val]!, hs[i.val]!, ts[i.val]!]
    rw [e1, e2, e3]
  have hinvol : ∀ i, fl (fl i) = i := fun i => by
    apply Fin.ext
    obtain ⟨_, e1, e2, e3⟩ := hspec i.val i.isLt
    obtain ⟨hk, f1, f2, f3⟩ := hspec (fl i).val (fl i).isLt
    exact hinj _ hk _ i.isLt (f1.trans e3) (f2.trans e2) (f3.trans e1)
  have hL : ∀ i : Fin ts.size, flipL 3 (y i • eS3 (st i)) = y i • eS3 (st (fl i)) := fun i => by
    rw [map_smul, flipL_eS3, hst_fl]
  unfold embS3
  rw [map_sum]
  refine Fintype.sum_equiv (Function.Involutive.toPerm fl hinvol) _ _ fun i => ?_
  show flipL 3 (y i • eS3 (st i)) =
    (if h : (flipArr L ts hs bs)[(fl i).val]! < ts.size then y ⟨_, h⟩ else 0) • eS3 (st (fl i))
  rw [hL, dif_pos (hspec (fl i).val (fl i).isLt).1]
  have e : (⟨(flipArr L ts hs bs)[(fl i).val]!, (hspec (fl i).val (fl i).isLt).1⟩ : Fin ts.size) = i := hinvol i
  rw [e]

/-- the flip array of core 5c's statesOf3 is flipArr -/
theorem statesOf3_flip (SL : G2Num.StripS3.StructL3) : (statesOf3 SL).flip = flipArr SL.L SL.ts SL.hs SL.bs := by
  simp only [statesOf3, flipArr, flipIdx, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run, bind_pure_comp,
    map_pure]
  rfl

/-- the state loop of the model-3 strip satisfies StatesOK (its states are the N = 4 strip's, L53Va) -/
theorem statesOK_buildStruct3 (L P : ℕ) :
    StatesOK L (G2Num.StripS3.buildStruct3 L P).ts (G2Num.StripS3.buildStruct3 L P).hs
      (G2Num.StripS3.buildStruct3 L P).bs := by
  rw [L53V.buildStruct3_ts, L53V.buildStruct3_hs, L53V.buildStruct3_bs, ← L53.buildStruct_ts L 0,
    ← L53.buildStruct_hs L 0, ← L53.buildStruct_bs L 0]
  exact statesOK_buildStruct L 0

/-- ★ FlipFacts3 for every model-3 interval of core 5c -/
theorem flipFacts3_holds : ∀ iv : IvData, iv.model = 3 → G2Num.Cert5c.FlipFacts3 iv := by
  intro iv hmod
  have hst : G2Num.Cert5c.stOf iv = statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) := by
    unfold G2Num.Cert5c.stOf
    rw [hmod]
    rfl
  have hfl : (G2Num.Cert5c.stOf iv).flip = flipArr iv.L (G2Num.StripS3.buildStruct3 iv.L P).ts
      (G2Num.StripS3.buildStruct3 iv.L P).hs (G2Num.StripS3.buildStruct3 iv.L P).bs := by
    rw [hst, statesOf3_flip]
    rfl
  have hm : (G2Num.StripS3.buildStruct3 iv.L P).ts.size = G2Num.Cert5c.nSt iv := by
    show (G2Num.StripS3.buildStruct3 iv.L P).ts.size = (G2Num.StripS.buildStruct iv.L 0).nS
    rw [L53V.buildStruct3_ts, L53.buildStruct_nS]
  have hstE : ∀ i : Fin (G2Num.Cert5c.nSt iv), G2Num.Cert5c.stE iv i =
      ![(G2Num.StripS3.buildStruct3 iv.L P).ts[i.val]!, (G2Num.StripS3.buildStruct3 iv.L P).hs[i.val]!,
        (G2Num.StripS3.buildStruct3 iv.L P).bs[i.val]!] := fun i => by
    show G2Num.Link.stRep iv.L i = _
    unfold G2Num.Link.stRep
    rw [L53.buildStruct_ts iv.L 0, L53.buildStruct_hs iv.L 0, L53.buildStruct_bs iv.L 0, L53V.buildStruct3_ts iv.L P,
      L53V.buildStruct3_hs iv.L P, L53V.buildStruct3_bs iv.L P]
  have hgen := flipFacts_gen3 (statesOK_buildStruct3 iv.L P) hm (G2Num.Cert5c.stE iv) hstE
  unfold G2Num.Cert5c.FlipFacts3
  rw [hfl]
  exact hgen

end G2S4a

#check @G2S4a.flipFacts3_holds
#print axioms G2S4a.flipFacts3_holds
