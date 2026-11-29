/-
G2Num.S3LeibStruct (package S0.3;: the structure facts of the corrected S0.3 statement.
The state arrays of G2Num.StripS.buildStruct L P are those of its first loop, copied here as `stLoop` (so they do not depend
on P: the cut states of stRep (P = 0), of the replay structure and of the mirror's stOf (P = 40) agree); statesOf keeps them;
for model 4 the mirror's stOf and swap flag are those of N = 4; the factors of the families BLOf (orders 0-3) and PTOf (orders
0-2) have the CSR shapes (indptr, indices) of the tuple factors (SOf iv).t1, (SOf iv).t2; J0 + t > 0 on the interval
(setupOk's J0Q − hQ > 0 and DataSize's j0Exp ≤ Q); c = cwQ/2^Q ≥ 0 when cwQ ≥ 0.
-/
import G2Num.CertStmtsS0b

set_option autoImplicit false

noncomputable section

namespace G2Num.S3L

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

/-- the first loop of G2Num.StripS.buildStruct (the states (t, h, bb), labels ≤ L, admissible, lexicographic), copied -/
def stLoop (L : Nat) : Array Nat × Array Nat × Array Nat := Id.run do
  let n := L + 1
  let mut sidx : Array Nat := Array.replicate (n * n * n) 0
  let mut ts : Array Nat := #[]
  let mut hs : Array Nat := #[]
  let mut bs : Array Nat := #[]
  for t in [0:n] do
    for h in [0:n] do
      for b in [0:n] do
        if G2Num.StripS.admB t h b then
          sidx := sidx.set! ((t * n + h) * n + b) ts.size
          ts := ts.push t
          hs := hs.push h
          bs := bs.push b
  return (ts, hs, bs)

theorem buildStruct_ts (L P' : ℕ) : (G2Num.StripS.buildStruct L P').ts = (stLoop L).1 := rfl

theorem buildStruct_hs (L P' : ℕ) : (G2Num.StripS.buildStruct L P').hs = (stLoop L).2.1 := rfl

theorem buildStruct_bs (L P' : ℕ) : (G2Num.StripS.buildStruct L P').bs = (stLoop L).2.2 := rfl

theorem buildStruct_L (L P' : ℕ) : (G2Num.StripS.buildStruct L P').L = L := rfl

theorem statesOf_t (SL : G2Num.StripS.StructL) : (statesOf SL).t = SL.ts := rfl

theorem statesOf_h (SL : G2Num.StripS.StructL) : (statesOf SL).h = SL.hs := rfl

theorem statesOf_b (SL : G2Num.StripS.StructL) : (statesOf SL).b = SL.bs := rfl

theorem stOf_model4 (iv : IvData) (h : iv.model = 4) : stOf iv = statesOf (G2Num.StripS.buildStruct iv.L P) := by
  simp [stOf, h]

theorem swpOf_model4 (iv : IvData) (h : iv.model = 4) : swpOf iv = false := by
  simp [swpOf, h]

theorem blof_swap (iv : IvData) : (BLOf iv).swap = swpOf iv := rfl

theorem ptof_swap (iv : IvData) : (PTOf iv).swap = swpOf iv := rfl

theorem toFacM_indptr (F : Fac) : (toFacM F).indptr = F.indptr := rfl

theorem toFacM_indices (F : Fac) : (toFacM F).indices = F.indices := rfl

theorem assembleF_indptr (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) :
    (assembleF T S off wlo whi).indptr = T.indptr := rfl

theorem assembleF_indices (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) :
    (assembleF T S off wlo whi).indices = T.indices := rfl

/-- the factors of BLOf (orders 0-3) have the CSR shapes of the tuple factors -/
theorem blof_shapes (iv : IvData) (f k : ℕ) (hf : f < 2) (hk : k ≤ 3) :
    ((BLOf iv).A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ ((BLOf iv).A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
      ((BLOf iv).A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ ((BLOf iv).A2M[f]!)[k]!.indices = (SOf iv).t2.indices := by
  interval_cases f <;> interval_cases k <;>
    simp [BLOf, buildBL, buildOp, toFacM_indptr, assembleF_indptr, toFacM_indices, assembleF_indices]

/-- the factors of PTOf (orders 0-2) have the CSR shapes of the tuple factors -/
theorem ptof_shapes (iv : IvData) (f k : ℕ) (hf : f < 2) (hk : k ≤ 2) :
    ((PTOf iv).A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ ((PTOf iv).A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
      ((PTOf iv).A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ ((PTOf iv).A2M[f]!)[k]!.indices = (SOf iv).t2.indices := by
  interval_cases f <;> interval_cases k <;>
    simp [PTOf, buildPT, buildOp, toFacM_indptr, assembleF_indptr, toFacM_indices, assembleF_indices]

/-- J0 + t > 0 on the interval of a model-4 interval -/
theorem J0_pos (iv : IvData) (hC : HypC iv) {t : ℝ} (ht : InI iv t) : 0 < J0F iv + t := by
  obtain ⟨_, hD, _, hS⟩ := hC
  have hexp : iv.j0Exp ≤ G2Num.PilotF5c.Q := hD.1.1
  have hset : G2Num.L5.hQ iv < G2Num.L5.J0Q iv := by
    simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq] at hS
    have h := hS.2.2
    omega
  have hJ : ((G2Num.L5.J0Q iv : ℤ) : ℝ) = J0F iv * 2 ^ G2Num.PilotF5c.Q := by
    unfold G2Num.L5.J0Q G2Num.Link5c.J0F
    push_cast
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hexp]
    ring
  have hI : |t| * 2 ^ G2Num.PilotF5c.Q ≤ ((G2Num.L5.hQ iv : ℤ) : ℝ) := ht
  have hset' : ((G2Num.L5.hQ iv : ℤ) : ℝ) < ((G2Num.L5.J0Q iv : ℤ) : ℝ) := by exact_mod_cast hset
  have h2 : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  have hneg : -|t| * 2 ^ G2Num.PilotF5c.Q ≤ t * 2 ^ G2Num.PilotF5c.Q :=
    mul_le_mul_of_nonneg_right (neg_abs_le t) h2.le
  have hprod : 0 < (J0F iv + t) * 2 ^ G2Num.PilotF5c.Q := by nlinarith
  exact (mul_pos_iff_of_pos_right h2).1 hprod

theorem cR_nonneg (iv : IvData) (hc : 0 ≤ iv.cwQ) : 0 ≤ cR iv := by
  unfold cR
  have : (0 : ℝ) ≤ (iv.cwQ : ℝ) := by exact_mod_cast hc
  positivity

end G2Num.S3L
