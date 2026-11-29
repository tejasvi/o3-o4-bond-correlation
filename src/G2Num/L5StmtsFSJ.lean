/-
G2Num.L5StmtsFSJ (statements only; rows in, section "L5.3 analogues"): L5.3 for the
small-J structures G2Num.StripS4v.buildStructV L L P (small-J N = 4 core types, namespace PilotS4c, P = 128) and
G2Num.StripS3v.buildStruct3V L L P (small-J N = 3 core types, namespace PilotS3c, P = 128), and the state equalities that transfer
enumeration. The tuple helpers of G2Num.L5StmtsF are restated over each core's types (Tup, Struct, B26, P); the replay sums
are those of G2Num.L5StmtsF and G2Num.L5StmtsF3 with the vertical labels ≤ L (Lv = L, the certified run's op mode), the hub label ≤ 2L.
-/
import G2Num.L5StmtsF3
import G2Num.PilotSmallJ4c
import G2Num.PilotSmallJ3c

set_option autoImplicit false

noncomputable section

namespace G2Num.L5SV4

open G2Num.PilotS4c

def rowEnts (indptr : Array ℕ) (r : ℕ) : List ℕ := List.range' indptr[r]! (indptr[r + 1]! - indptr[r]!)
def csrRow (indptr indices : Array ℕ) (a ξ : ℕ → ℝ) (r : ℕ) : ℝ := ((rowEnts indptr r).map (fun e => a e * ξ indices[e]!)).sum
def tupEnts (T : Tup) (e : ℕ) : List ℕ := List.range' T.tptr[e]! (T.tptr[e + 1]! - T.tptr[e]!)
def tupG (T : Tup) (q : ℕ) : ℕ := if T.gmul.size > 0 then T.gmul[q]! else 1
def tupC (T : Tup) (off q : ℕ) : ℕ := if T.cls.size > 0 then T.cls[q]! else off + q
def clsCen (S : Struct) (i : ℕ) : ℤ :=
  if S.kn[i]! then -((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ) else ((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ)
/-- the exact action of a tuple factor (as G2Num.L5.facAct, over this core's types) -/
def facAct (T : Tup) (off : ℕ) (κ w y : ℕ → ℝ) (r : ℕ) : ℝ :=
  csrRow T.indptr T.indices (fun e => ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum) y r
/-- the class limbs enclose κ at every tuple (as G2Num.L5.ClassEncl, at this core's P) -/
def ClassEncl (T : Tup) (S : Struct) (off : ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ e < T.indices.size, ∀ q ∈ tupEnts T e,
    |κ (tupC T off q) * 2 ^ P - (clsCen S (tupC T off q) : ℝ)| ≤ (S.kr[tupC T off q]! : ℝ)
/-- a tuple factor is well formed (as G2Num.L5.TupWF) -/
def TupWF (T : Tup) (nr nc Lv : ℕ) : Prop :=
  T.nr = nr ∧ T.indptr.size = nr + 1 ∧ T.indptr[0]! = 0 ∧ (∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) ∧
    T.indptr[nr]! = T.indices.size ∧ (∀ e < T.indices.size, T.indices[e]! < nc) ∧
    (∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!) ∧ (∀ e < T.indices.size, ∀ q ∈ tupEnts T e, T.lab[q]! ≤ Lv)

/-- the N = 4 replay inner sum with the vertical labels a, b ≤ Lv and the hub label g ≤ 2L (replayM4 without its two √W factors) -/
def replayInnerV (SL : G2Num.StripS.StructL) (Lv : ℕ) (wA wB : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ g ∈ Finset.range (2 * SL.L + 1), ∑ a ∈ Finset.range (Lv + 1), ∑ b ∈ Finset.range (Lv + 1),
    (G2Num.Link.sixjSqR SL.ts[i]! SL.hs[i]! SL.bs[i]! b SL.bs[j]! g * wB b) *
      (G2Num.Link.sixjSqR SL.bs[j]! g SL.ts[i]! a SL.ts[j]! SL.hs[j]! * ((g : ℝ) + 1) * wA a)

/-- **L5.3, small J, N = 4** -/
def stmt_L53V_struct : Prop :=
  ∀ L : ℕ, L ≤ 63 →
    let SL := G2Num.StripS4v.buildStructV L L P
    SL.L = L ∧ TupWF (tupOf SL.t1) SL.nH SL.nS L ∧ TupWF (tupOf SL.t2) SL.nS SL.nH L ∧
    ∃ κ : ℕ → ℝ, ClassEncl (tupOf SL.t1) (structOf SL) 0 κ ∧ ClassEncl (tupOf SL.t2) (structOf SL) 0 κ ∧
      ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < SL.nS →
        facAct (tupOf SL.t2) 0 κ wB (facAct (tupOf SL.t1) 0 κ wA y) i =
          ∑ j ∈ Finset.range SL.nS, replayInnerV SL L wA wB i j * y j

/-- the small-J N = 4 structure has the strip's cut states -/
def stmt_statesV_eq : Prop :=
  ∀ L P' : ℕ, (G2Num.StripS4v.buildStructV L L P').nS = (G2Num.StripS.buildStruct L 0).nS ∧
    (G2Num.StripS4v.buildStructV L L P').ts = (G2Num.StripS.buildStruct L 0).ts ∧
    (G2Num.StripS4v.buildStructV L L P').hs = (G2Num.StripS.buildStruct L 0).hs ∧
    (G2Num.StripS4v.buildStructV L L P').bs = (G2Num.StripS.buildStruct L 0).bs

end G2Num.L5SV4

namespace G2Num.L5SV3

open G2Num.PilotS3c

def rowEnts (indptr : Array ℕ) (r : ℕ) : List ℕ := List.range' indptr[r]! (indptr[r + 1]! - indptr[r]!)
def csrRow (indptr indices : Array ℕ) (a ξ : ℕ → ℝ) (r : ℕ) : ℝ := ((rowEnts indptr r).map (fun e => a e * ξ indices[e]!)).sum
def tupEnts (T : Tup) (e : ℕ) : List ℕ := List.range' T.tptr[e]! (T.tptr[e + 1]! - T.tptr[e]!)
def tupG (T : Tup) (q : ℕ) : ℕ := if T.gmul.size > 0 then T.gmul[q]! else 1
def tupC (T : Tup) (off q : ℕ) : ℕ := if T.cls.size > 0 then T.cls[q]! else off + q
def clsCen (S : Struct) (i : ℕ) : ℤ :=
  if S.kn[i]! then -((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ) else ((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ)
/-- the exact action of a tuple factor (as G2Num.L5.facAct, over this core's types) -/
def facAct (T : Tup) (off : ℕ) (κ w y : ℕ → ℝ) (r : ℕ) : ℝ :=
  csrRow T.indptr T.indices (fun e => ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum) y r
/-- the class limbs enclose κ at every tuple (as G2Num.L5.ClassEncl, at this core's P) -/
def ClassEncl (T : Tup) (S : Struct) (off : ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ e < T.indices.size, ∀ q ∈ tupEnts T e,
    |κ (tupC T off q) * 2 ^ P - (clsCen S (tupC T off q) : ℝ)| ≤ (S.kr[tupC T off q]! : ℝ)
/-- a tuple factor is well formed (as G2Num.L5.TupWF) -/
def TupWF (T : Tup) (nr nc Lv : ℕ) : Prop :=
  T.nr = nr ∧ T.indptr.size = nr + 1 ∧ T.indptr[0]! = 0 ∧ (∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) ∧
    T.indptr[nr]! = T.indices.size ∧ (∀ e < T.indices.size, T.indices[e]! < nc) ∧
    (∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!) ∧ (∀ e < T.indices.size, ∀ q ∈ tupEnts T e, T.lab[q]! ≤ Lv)

/-- **L5.3, small J, N = 3** -/
def stmt_L53V3_struct : Prop :=
  ∀ L : ℕ, L ≤ 63 →
    let SL := G2Num.StripS3v.buildStruct3V L L P
    SL.L = L ∧ TupWF (tupOf SL.t1) SL.nH SL.nS L ∧ TupWF (tupOf SL.t2) SL.nS SL.nH L ∧
    ∃ κ : ℕ → ℝ, ClassEncl (tupOf SL.t1) (structOf3 SL) 0 κ ∧ ClassEncl (tupOf SL.t2) (structOf3 SL) SL.n1 κ ∧
      ∀ (wP wQ y : ℕ → ℝ) (i : ℕ), i < SL.nS →
        facAct (tupOf SL.t2) SL.n1 κ wP (facAct (tupOf SL.t1) 0 κ wQ y) i =
          ∑ j ∈ Finset.range SL.nS, G2Num.L5.replayInner3 SL L wP wQ i j * y j

/-- the small-J N = 3 structure has the strip's cut states -/
def stmt_states3V_eq : Prop :=
  ∀ L P' : ℕ, (G2Num.StripS3v.buildStruct3V L L P').nS = (G2Num.StripS.buildStruct L 0).nS ∧
    (G2Num.StripS3v.buildStruct3V L L P').ts = (G2Num.StripS.buildStruct L 0).ts ∧
    (G2Num.StripS3v.buildStruct3V L L P').hs = (G2Num.StripS.buildStruct L 0).hs ∧
    (G2Num.StripS3v.buildStruct3V L L P').bs = (G2Num.StripS.buildStruct L 0).bs

end G2Num.L5SV3
