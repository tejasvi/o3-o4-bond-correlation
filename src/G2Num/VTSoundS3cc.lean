/- generated (mode s4c2s3c) from VTSoundS4cc.lean 1633eaed -/
/- generated (mode f5c2s4c) from VTSound5cc.lean cc7dbb95 -/
/-
G2Num.VTSoundS3cc (kernel-only; L4.4 for core 5c, third part): the diagonal Taylor model times a vector Taylor model, vdm.
DTM.Encl h D n δ: d0, d1, d2 enclose the coefficient vectors, d3 the remainder at every t, dpr the polynomial part at every t.
-/
import G2Num.VTSoundS3cb

namespace G2Num.PilotS3c

/-- D encloses the diagonal function δ (n entries) on |t| 2^Q ≤ h; dpr holds its polynomial part at every such t -/
def DTM.Encl (h : ℤ) (D : DTM) (n : ℕ) (δ : ℝ → ℕ → ℝ) : Prop :=
  ∃ δ0 δ1 δ2 : ℕ → ℝ, D.d0.Mem n δ0 ∧ D.d1.Mem n δ1 ∧ D.d2.Mem n δ2 ∧
    ∀ t : ℝ, |t| * 2 ^ Q ≤ h → D.dpr.Mem n (fun i => δ0 i + δ1 i * t + δ2 i * t ^ 2) ∧
      ∃ ρ : ℕ → ℝ, D.d3.Mem n ρ ∧ ∀ i < n, δ t i = δ0 i + δ1 i * t + δ2 i * t ^ 2 + ρ i * t ^ 3

theorem encl_vdm {h : ℤ} {D : DTM} {v : VT} {n : ℕ} {δ φ : ℝ → ℕ → ℝ} (hD : D.Encl h n δ) (hv : v.Encl h n φ) :
    (vdm (mkCtx h) D v).Encl h n (fun t i => δ t i * φ t i) := by
  have hv' := hv
  obtain ⟨δ0, δ1, δ2, d0, d1, d2, dr⟩ := hD
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hv
  refine ⟨fun i => δ0 i * a0 i, fun i => δ0 i * a1 i + δ1 i * a0 i, fun i => δ0 i * a2 i + δ1 i * a1 i + δ2 i * a0 i,
    mem_dmul d0 h0, IVec.mem_add (mem_dmul d0 h1) (mem_dmul d1 h0),
    IVec.mem_add (IVec.mem_add (mem_dmul d0 h2) (mem_dmul d1 h1)) (mem_dmul d2 h0), fun t ht => ?_⟩
  obtain ⟨hpr, ρd, hρd, ed⟩ := dr t ht
  obtain ⟨ρv, hρv, ev⟩ := hr t ht
  have hR0 : (((dmul D.d1 v.c2).add (dmul D.d2 v.c1)).add
      ((tballP (mkCtx h).h (dmul D.d2 v.c2)).add (dmul D.d3 (vrange (mkCtx h) v)))).Mem n
      (fun i => (δ1 i * a2 i + δ2 i * a1 i) + (δ2 i * a2 i * t + ρd i * φ t i)) :=
    IVec.mem_add (IVec.mem_add (mem_dmul d1 h2) (mem_dmul d2 h1))
      (IVec.mem_add (mem_tballP (mem_dmul d2 h2) ht) (mem_dmul hρd (mem_vrange hv' ht)))
  have eR : (vdm (mkCtx h) D v).R = (if v.R.isZero then
      ((dmul D.d1 v.c2).add (dmul D.d2 v.c1)).add ((tballP (mkCtx h).h (dmul D.d2 v.c2)).add (dmul D.d3 (vrange (mkCtx h) v)))
    else (((dmul D.d1 v.c2).add (dmul D.d2 v.c1)).add
      ((tballP (mkCtx h).h (dmul D.d2 v.c2)).add (dmul D.d3 (vrange (mkCtx h) v)))).add (dmul D.dpr v.R)) := rfl
  by_cases hz : v.R.isZero = true
  · have hzero := IVec.isZero_mem hz hρv
    refine ⟨fun i => (δ1 i * a2 i + δ2 i * a1 i) + (δ2 i * a2 i * t + ρd i * φ t i), ?_, fun i hi => ?_⟩
    · rw [eR, if_pos hz]; exact hR0
    · beta_reduce
      rw [ed i hi, ev i hi, hzero i hi]; ring
  · refine ⟨fun i => (δ1 i * a2 i + δ2 i * a1 i) + (δ2 i * a2 i * t + ρd i * φ t i) +
      (δ0 i + δ1 i * t + δ2 i * t ^ 2) * ρv i, ?_, fun i hi => ?_⟩
    · rw [eR, if_neg hz]; exact IVec.mem_add hR0 (mem_dmul hpr hρv)
    · beta_reduce
      rw [ed i hi, ev i hi]; ring

end G2Num.PilotS3c
