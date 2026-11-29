/-
G2Num.DataSizeLink (kernel-only): the Bool data-size check of the core-5c replay modules gives the link's DataSize:
dataSizeB_spec : dataSizeB iv = true → G2Num.Link5c.DataSize iv (the DataOK condition 1: DataSize discharged for every
certified interval by the evaluation ds<k> : dataSizeB iv<k> = true in the marked replay modules).
-/
import G2Num.DataSize5c
import G2Num.LinkStmts5c

namespace G2Num.PilotF5c

theorem nSOf_eq (iv : IvData) : nSOf iv = G2Num.Link5c.nSF iv := by
  unfold nSOf G2Num.Link5c.nSF
  by_cases h : iv.model = 3
  · simp [h]
  · have h' : (iv.model == 3) = false := by simpa using h
    simp [h, h']

theorem dataSizeB_spec (iv : IvData) (hb : dataSizeB iv = true) : G2Num.Link5c.DataSize iv := by
  unfold dataSizeB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨he, hh⟩, hfr⟩, hsz⟩ := hb
  refine ⟨he, hh, by rw [hfr, nSOf_eq], ?_⟩
  by_cases h : iv.model = 3
  · rw [if_pos h] at hsz ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    exact ⟨hsz.1.1, hsz.1.2, hsz.2⟩
  · rw [if_neg h] at hsz ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    exact ⟨hsz.1.1, hsz.1.2, hsz.2⟩

end G2Num.PilotF5c
