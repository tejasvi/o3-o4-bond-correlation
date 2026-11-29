/-
G2NumX.PairsB (kernel-only;: the three data hypotheses of the final statements from the
per-interval checks of G2NumX.PairsChkB: pairsOkB5c_spec (G2Num.Link5c.DataOK, core 5c, both models; DataSize from 
dataSizeB_spec), pairsOkBS4_spec (G2Num.Link5c.DataOKS4) and pairsOkBS3_spec (G2Num.LinkS3c.DataOKS3). J0 - h, J0 + h and J0 enter
as the dyadics of jLoD, jHiD and j0Num/2^j0Exp (jLoD_eq, jHiD_eq).
-/
import G2NumX.PairsArr
import G2NumX.PairsChkB
import G2Num.DataSizeLink
import G2Num.LinkStmtsS3c

set_option autoImplicit false

noncomputable section

namespace G2Num.PairsB

theorem jLoD_eq (j0n j0e hn he : ℕ) :
    ((jLoD j0n j0e hn he : ℤ) : ℝ) / 2 ^ (j0e + he) = (j0n : ℝ) / 2 ^ j0e - (hn : ℝ) / 2 ^ he := by
  unfold jLoD
  push_cast
  rw [pow_add]
  field_simp

theorem jHiD_eq (j0n j0e hn he : ℕ) :
    ((jHiD j0n j0e hn he : ℤ) : ℝ) / 2 ^ (j0e + he) = (j0n : ℝ) / 2 ^ j0e + (hn : ℝ) / 2 ^ he := by
  unfold jHiD
  push_cast
  rw [pow_add]
  field_simp

theorem jMid_eq (j0n j0e : ℕ) : (((j0n : ℤ) : ℝ)) / 2 ^ j0e = (j0n : ℝ) / 2 ^ j0e := by
  rw [Int.cast_natCast]

/-- ★ the core-5c data hypothesis (both models) from pairsOkB5c -/
theorem pairsOkB5c_spec (iv : G2Num.PilotF5c.IvData) (h : pairsOkB5c iv = true) : G2Num.Link5c.DataOK iv := by
  unfold pairsOkB5c at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hds, hlo⟩, hhi⟩, hmid⟩ := h
  refine ⟨G2Num.PilotF5c.dataSizeB_spec iv hds, ?_, ?_, ?_⟩
  · have := pairsOkArr_spec _ _ _ _ hlo
    rw [jLoD_eq] at this
    exact this
  · have := pairsOkArr_spec _ _ _ _ hhi
    rw [jHiD_eq] at this
    exact this
  · have := pairsOkArr_spec _ _ _ _ hmid
    rw [jMid_eq] at this
    exact this

/-- ★ the small-J-core-c data hypothesis (N = 4) from pairsOkBS4 -/
theorem pairsOkBS4_spec (iv : G2Num.PilotS4c.IvData) (h : pairsOkBS4 iv = true) : G2Num.Link5c.DataOKS4 iv := by
  unfold pairsOkBS4 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlo, hhi⟩, hmid⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := pairsOkArr_spec _ _ _ _ hlo
    rw [jLoD_eq] at this
    exact this
  · have := pairsOkArr_spec _ _ _ _ hhi
    rw [jHiD_eq] at this
    exact this
  · have := pairsOkArr_spec _ _ _ _ hmid
    rw [jMid_eq] at this
    exact this

/-- ★ the small-J N = 3 data hypothesis from pairsOkBS3 -/
theorem pairsOkBS3_spec (iv : G2Num.PilotS3c.IvData) (h : pairsOkBS3 iv = true) : G2Num.LinkS3c.DataOKS3 iv := by
  unfold pairsOkBS3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlo, hhi⟩, hmid⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := pairsOkArr_spec _ _ _ _ hlo
    rw [jLoD_eq] at this
    exact this
  · have := pairsOkArr_spec _ _ _ _ hhi
    rw [jHiD_eq] at this
    exact this
  · have := pairsOkArr_spec _ _ _ _ hmid
    rw [jMid_eq] at this
    exact this

end G2Num.PairsB
