/- G2Num.SJ3N.L5S0d (generated from G2Num.L5S0d; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5S0c
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

theorem blA_shape (iv : IvData) (f : ℕ) (hf : f < 2) (k : ℕ) (hk : k ≤ 3) :
    (((BLOf iv).A1M[f]!)[k]!).nr = (SOf iv).t1.nr ∧ (((BLOf iv).A1M[f]!)[k]!).indptr = (SOf iv).t1.indptr ∧
      (((BLOf iv).A1M[f]!)[k]!).indices = (SOf iv).t1.indices ∧
    (((BLOf iv).A2M[f]!)[k]!).nr = (SOf iv).t2.nr ∧ (((BLOf iv).A2M[f]!)[k]!).indptr = (SOf iv).t2.indptr ∧
      (((BLOf iv).A2M[f]!)[k]!).indices = (SOf iv).t2.indices := by
  rw [BLOf_eq, buildBL_eq, opfam_A1M _ _ _ _ _ _ f k hf hk, opfam_A2M _ _ _ _ _ _ f k hf hk, toFacM_spec, toFacM_spec,
    assembleF_spec, assembleF_spec]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end G2Num.CertSJ3N.M
