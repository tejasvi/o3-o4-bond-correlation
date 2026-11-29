/-
G2S4a.L53Va (kernel-only): the three state equalities of L5.3 analogues (L5StmtsF3 4c0d1d4d, L5StmtsFSJ 524842ed):
the N = 3 strip (buildStruct3), the small-J N = 4 structure (buildStructV L L) and the small-J N = 3 structure (buildStruct3V L L)
have the cut states of the N = 4 strip (buildStruct L 0). The state loops are the same code up to bound-variable names, and
the class precision does not enter them: each builder's states are L53a's stLoop by definitional unfolding (one rfl per
field, against stLoop, never builder against builder: a direct comparison of two StructL values sends the kernel into the
tuple loops).
-/
import G2Num.L5StmtsFSJ
import G2S4a.L53a

set_option autoImplicit false

namespace G2S4a.L53V

open G2S4a.L53

theorem buildStructV_ts (L Lv P : ℕ) : (G2Num.StripS4v.buildStructV L Lv P).ts = (stLoop L).2.1 := rfl
theorem buildStructV_hs (L Lv P : ℕ) : (G2Num.StripS4v.buildStructV L Lv P).hs = (stLoop L).2.2.1 := rfl
theorem buildStructV_bs (L Lv P : ℕ) : (G2Num.StripS4v.buildStructV L Lv P).bs = (stLoop L).2.2.2 := rfl
theorem buildStructV_nS (L Lv P : ℕ) : (G2Num.StripS4v.buildStructV L Lv P).nS = (stLoop L).2.1.size := rfl

theorem buildStruct3_ts (L P : ℕ) : (G2Num.StripS3.buildStruct3 L P).ts = (stLoop L).2.1 := rfl
theorem buildStruct3_hs (L P : ℕ) : (G2Num.StripS3.buildStruct3 L P).hs = (stLoop L).2.2.1 := rfl
theorem buildStruct3_bs (L P : ℕ) : (G2Num.StripS3.buildStruct3 L P).bs = (stLoop L).2.2.2 := rfl
theorem buildStruct3_nS (L P : ℕ) : (G2Num.StripS3.buildStruct3 L P).nS = (stLoop L).2.1.size := rfl

theorem buildStruct3V_ts (L Lv P : ℕ) : (G2Num.StripS3v.buildStruct3V L Lv P).ts = (stLoop L).2.1 := rfl
theorem buildStruct3V_hs (L Lv P : ℕ) : (G2Num.StripS3v.buildStruct3V L Lv P).hs = (stLoop L).2.2.1 := rfl
theorem buildStruct3V_bs (L Lv P : ℕ) : (G2Num.StripS3v.buildStruct3V L Lv P).bs = (stLoop L).2.2.2 := rfl
theorem buildStruct3V_nS (L Lv P : ℕ) : (G2Num.StripS3v.buildStruct3V L Lv P).nS = (stLoop L).2.1.size := rfl

/-- ★ the small-J N = 4 structure has the strip's cut states -/
theorem stmt_statesV_eq_holds : G2Num.L5SV4.stmt_statesV_eq := by
  intro L P'
  exact ⟨(buildStructV_nS L L P').trans (buildStruct_nS L 0).symm, (buildStructV_ts L L P').trans (buildStruct_ts L 0).symm,
    (buildStructV_hs L L P').trans (buildStruct_hs L 0).symm, (buildStructV_bs L L P').trans (buildStruct_bs L 0).symm⟩

/-- ★ the N = 3 strip has the N = 4 strip's cut states -/
theorem stmt_states3_eq_holds : G2Num.L5.stmt_states3_eq := by
  intro L P'
  exact ⟨(buildStruct3_nS L P').trans (buildStruct_nS L 0).symm, (buildStruct3_ts L P').trans (buildStruct_ts L 0).symm,
    (buildStruct3_hs L P').trans (buildStruct_hs L 0).symm, (buildStruct3_bs L P').trans (buildStruct_bs L 0).symm⟩

/-- ★ the small-J N = 3 structure has the strip's cut states -/
theorem stmt_states3V_eq_holds : G2Num.L5SV3.stmt_states3V_eq := by
  intro L P'
  exact ⟨(buildStruct3V_nS L L P').trans (buildStruct_nS L 0).symm,
    (buildStruct3V_ts L L P').trans (buildStruct_ts L 0).symm,
    (buildStruct3V_hs L L P').trans (buildStruct_hs L 0).symm, (buildStruct3V_bs L L P').trans (buildStruct_bs L 0).symm⟩

end G2S4a.L53V

#check @G2S4a.L53V.stmt_statesV_eq_holds
#check @G2S4a.L53V.stmt_states3_eq_holds
#check @G2S4a.L53V.stmt_states3V_eq_holds
#print axioms G2S4a.L53V.stmt_statesV_eq_holds
#print axioms G2S4a.L53V.stmt_states3_eq_holds
#print axioms G2S4a.L53V.stmt_states3V_eq_holds
