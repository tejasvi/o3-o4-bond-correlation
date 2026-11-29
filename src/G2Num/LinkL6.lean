/-
G2Num.LinkL6: the first proved statements of the replay link (the approval of the smaller start, 2026-11-27): the two new L6 lemmas
and the cover step of G2Num.LinkStmts, as `…_holds`. Kernel-only.
-/
import G2Num.LinkStmts
import G2Num.EigenLowRank

namespace G2Num.Link

open G2S4a G2Kernel

theorem stmt_eigenvalue_le_add_frobenius_holds : stmt_eigenvalue_le_add_frobenius := by
  intro m S F hS hF k hk
  exact G2Num.Eigen.eigenvalue_le_add_frobenius S F hS hF k hk

theorem stmt_eigenvalues_lowrank_ostrowski_holds : stmt_eigenvalues_lowrank_ostrowski := by
  intro m n V Λ hΛ hanti f hf hf1 hF k hk
  exact G2Num.Eigen.eigenvalues_lowrank_ostrowski V Λ hΛ hanti f hf hf1 hF k hk

theorem stmt_cert_cover_holds : stmt_cert_cover := by
  intro N ivs a b hcov hiv J hJ
  obtain ⟨p, hp, hJp⟩ := hcov J hJ
  exact hiv p hp J hJp

end G2Num.Link
