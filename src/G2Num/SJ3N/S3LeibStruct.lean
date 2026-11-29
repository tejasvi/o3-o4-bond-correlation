/- G2Num.SJ3N.S3LeibStruct (generated from G2Num.S3LeibStruct; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.S3LeibCalc
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.S3L

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertSJ3N.M G2Num.CertS3c

theorem blof_swap (iv : IvData) : (BLOf iv).swap = swpOf iv := rfl

theorem ptof_swap (iv : IvData) : (PTOf iv).swap = swpOf iv := rfl

theorem toFacM_indptr (F : Fac) : (toFacM F).indptr = F.indptr := rfl

theorem toFacM_indices (F : Fac) : (toFacM F).indices = F.indices := rfl

theorem assembleF_indptr (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) :
    (assembleF T S off wlo whi).indptr = T.indptr := rfl

theorem assembleF_indices (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) :
    (assembleF T S off wlo whi).indices = T.indices := rfl

theorem blof_shapes (iv : IvData) (f k : ℕ) (hf : f < 2) (hk : k ≤ 3) :
    ((BLOf iv).A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ ((BLOf iv).A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
      ((BLOf iv).A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ ((BLOf iv).A2M[f]!)[k]!.indices = (SOf iv).t2.indices := by
  interval_cases f <;> interval_cases k <;>
    simp [BLOf, buildBL, buildOp, toFacM_indptr, assembleF_indptr, toFacM_indices, assembleF_indices]

theorem ptof_shapes (iv : IvData) (f k : ℕ) (hf : f < 2) (hk : k ≤ 2) :
    ((PTOf iv).A1M[f]!)[k]!.indptr = (SOf iv).t1.indptr ∧ ((PTOf iv).A1M[f]!)[k]!.indices = (SOf iv).t1.indices ∧
      ((PTOf iv).A2M[f]!)[k]!.indptr = (SOf iv).t2.indptr ∧ ((PTOf iv).A2M[f]!)[k]!.indices = (SOf iv).t2.indices := by
  interval_cases f <;> interval_cases k <;>
    simp [PTOf, buildPT, buildOp, toFacM_indptr, assembleF_indptr, toFacM_indices, assembleF_indices]

theorem cR_nonneg (iv : IvData) (hc : 0 ≤ iv.cwQ) : 0 ≤ cR iv := by
  unfold cR
  have : (0 : ℝ) ≤ (iv.cwQ : ℝ) := by exact_mod_cast hc
  positivity

end G2Num.CertSJ3N.S3L
