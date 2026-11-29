/- generated (mode s4c2s3c) from VTSoundS4cb.lean 1ab09872 -/
/- generated (mode f5c2s4c) from VTSound5cb.lean f2976bc8 -/
/-
G2Num.VTSoundS3cb (kernel-only; L4.4 for core 5c, second part): vrange encloses the vector function at every t; vsmul (scalar TM
times VT), vdot (VT · VT as a scalar TM) and vnorm are sound.
-/
import G2Num.VTSoundS3c

namespace G2Num.PilotS3c

open Finset

/-- the radius of the cubic remainder in vrange -/
theorem rad3_bound {A h : ℤ} {y t : ℝ} (hA : |y| * 2 ^ P ≤ A) (ht : |t| * 2 ^ Q ≤ h) :
    |y * t ^ 3| * 2 ^ P ≤ ((cdQ (A * (mkCtx h).H3) : ℤ) : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hA0 : (0 : ℝ) ≤ A := le_trans (by positivity) hA
  have h3 := TM.mem_T3 ht
  obtain ⟨l3, r3⟩ := h3
  have hH3 : |t ^ 3| * 2 ^ Q ≤ ((mkCtx h).H3 : ℝ) := by
    have e1 : ((mkCtx h).T3.lo : ℝ) = -((mkCtx h).H3 : ℝ) := by
      show (((-(mkCtx h).H3 : ℤ)) : ℝ) = _
      push_cast; ring
    have e2 : ((mkCtx h).T3.hi : ℝ) = ((mkCtx h).H3 : ℝ) := rfl
    rw [e1] at l3
    rw [e2] at r3
    rw [show |t ^ 3| * 2 ^ Q = |t ^ 3 * 2 ^ Q| by rw [abs_mul, abs_of_pos hQ]]
    exact abs_le.mpr ⟨by linarith, r3⟩
  calc |y * t ^ 3| * 2 ^ P = (|y| * 2 ^ P) * (|t ^ 3| * 2 ^ Q) / 2 ^ Q := by
        rw [abs_mul]; field_simp
    _ ≤ (A : ℝ) * ((mkCtx h).H3 : ℝ) / 2 ^ Q :=
        div_le_div_of_nonneg_right (mul_le_mul hA hH3 (by positivity) hA0) hQ.le
    _ = (((A * (mkCtx h).H3) : ℤ) : ℝ) / 2 ^ Q := by push_cast; ring
    _ ≤ _ := le_cdQ _

theorem mem_vrange {h : ℤ} {v : VT} {n : ℕ} {φ : ℝ → ℕ → ℝ} (hv : v.Encl h n φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    (vrange (mkCtx h) v).Mem n (φ t) := by
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hv
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  have hp := mem_vprange h0 h1 h2 ht
  have hρ' := hρ
  obtain ⟨sp1, sp2, mp⟩ := hp
  obtain ⟨sr1, _, _⟩ := hρ
  have hsr : (IVec.absMax v.R).size = n := by rw [IVec.absMax_size, sr1]
  have hrs : ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3))).size = n := by simp [hsr]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (zipI (· - ·) (vprange (mkCtx h) v).lo ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3)))).size = n
    rw [zipI_size, sp1]
  · show (zipI (· + ·) (vprange (mkCtx h) v).hi ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3)))).size = n
    rw [zipI_size, sp2]
  · have er : ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3)))[i]! = cdQ ((IVec.absMax v.R)[i]! * (mkCtx h).H3) :=
      getElem!_amap _ _ (by rw [hsr]; exact hi)
    have e1 : (zipI (· - ·) (vprange (mkCtx h) v).lo ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3))))[i]! =
        (vprange (mkCtx h) v).lo[i]! - cdQ ((IVec.absMax v.R)[i]! * (mkCtx h).H3) := by
      rw [zipI_get _ _ _ (by rw [sp1]; exact hi), er]
    have e2 : (zipI (· + ·) (vprange (mkCtx h) v).hi ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3))))[i]! =
        (vprange (mkCtx h) v).hi[i]! + cdQ ((IVec.absMax v.R)[i]! * (mkCtx h).H3) := by
      rw [zipI_get _ _ _ (by rw [sp2]; exact hi), er]
    show ((zipI (· - ·) (vprange (mkCtx h) v).lo ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3))))[i]! : ℝ) ≤
        φ t i * 2 ^ P ∧
      φ t i * 2 ^ P ≤ ((zipI (· + ·) (vprange (mkCtx h) v).hi ((IVec.absMax v.R).map (fun x => cdQ (x * (mkCtx h).H3))))[i]! : ℝ)
    rw [e1, e2, e i hi]
    have kb := rad3_bound (IVec.mem_absMax hρ' hi) ht
    have kb' : |(ρ i * t ^ 3) * 2 ^ P| ≤ ((cdQ ((IVec.absMax v.R)[i]! * (mkCtx h).H3) : ℤ) : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]; exact kb
    obtain ⟨k1, k2⟩ := abs_le.mp kb'
    obtain ⟨l0, r0⟩ := mp i hi
    push_cast
    constructor <;> linarith

theorem encl_vsmul {h : ℤ} {s : TM} {σ : ℝ → ℝ} {v : VT} {n : ℕ} {φ : ℝ → ℕ → ℝ} (hs : s.Encl h σ) (hv : v.Encl h n φ) :
    (vsmul (mkCtx h) s v).Encl h n (fun t i => σ t * φ t i) := by
  have hv' := hv
  obtain ⟨σ0, σ1, σ2, s0, s1, s2, sr⟩ := hs
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hv
  refine ⟨fun i => σ0 * a0 i, fun i => σ0 * a1 i + σ1 * a0 i, fun i => σ0 * a2 i + σ1 * a1 i + σ2 * a0 i,
    mem_bscale s0 h0, IVec.mem_add (mem_bscale s0 h1) (mem_bscale s1 h0),
    IVec.mem_add (IVec.mem_add (mem_bscale s0 h2) (mem_bscale s1 h1)) (mem_bscale s2 h0), fun t ht => ?_⟩
  obtain ⟨ρs, hρs, es⟩ := sr t ht
  obtain ⟨ρv, hρv, ev⟩ := hr t ht
  have hR0 : (((bscale s.a1 v.c2).add (bscale s.a2 v.c1)).add
      ((bscale (s.a2 * (mkCtx h).T) v.c2).add (bscale s.R (vrange (mkCtx h) v)))).Mem n
      (fun i => (σ1 * a2 i + σ2 * a1 i) + ((σ2 * t) * a2 i + ρs * φ t i)) :=
    IVec.mem_add (IVec.mem_add (mem_bscale s1 h2) (mem_bscale s2 h1))
      (IVec.mem_add (mem_bscale (SI.mem_mul s2 (TM.mem_T ht)) h2) (mem_bscale hρs (mem_vrange hv' ht)))
  have eR : (vsmul (mkCtx h) s v).R = (if v.R.isZero then
      ((bscale s.a1 v.c2).add (bscale s.a2 v.c1)).add ((bscale (s.a2 * (mkCtx h).T) v.c2).add (bscale s.R (vrange (mkCtx h) v)))
    else (((bscale s.a1 v.c2).add (bscale s.a2 v.c1)).add
      ((bscale (s.a2 * (mkCtx h).T) v.c2).add (bscale s.R (vrange (mkCtx h) v)))).add
        (bscale (TM.prange (mkCtx h) s) v.R)) := rfl
  by_cases hz : v.R.isZero = true
  · have hzero := IVec.isZero_mem hz hρv
    refine ⟨fun i => (σ1 * a2 i + σ2 * a1 i) + ((σ2 * t) * a2 i + ρs * φ t i), ?_, fun i hi => ?_⟩
    · rw [eR, if_pos hz]; exact hR0
    · beta_reduce
      rw [es, ev i hi, hzero i hi]; ring
  · have hP := mem_bscale (TM.mem_prange s0 s1 s2 ht) hρv
    refine ⟨fun i => (σ1 * a2 i + σ2 * a1 i) + ((σ2 * t) * a2 i + ρs * φ t i) + (σ0 + σ1 * t + σ2 * t ^ 2) * ρv i, ?_,
      fun i hi => ?_⟩
    · rw [eR, if_neg hz]; exact IVec.mem_add hR0 hP
    · beta_reduce
      rw [es, ev i hi]; ring

theorem encl_vdot {h : ℤ} {u v : VT} {n : ℕ} {φ ψ : ℝ → ℕ → ℝ} (hu : u.Encl h n φ) (hv : v.Encl h n ψ) :
    (vdot (mkCtx h) u v).Encl h (fun t => ∑ i ∈ range n, φ t i * ψ t i) := by
  have hu' := hu
  have hv' := hv
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hu
  obtain ⟨b0, b1, b2, g0, g1, g2, gr⟩ := hv
  refine ⟨∑ i ∈ range n, a0 i * b0 i, (∑ i ∈ range n, a0 i * b1 i) + ∑ i ∈ range n, a1 i * b0 i,
    (∑ i ∈ range n, a0 i * b2 i) + (∑ i ∈ range n, a1 i * b1 i) + ∑ i ∈ range n, a2 i * b0 i,
    mem_mdot h0 g0, SI.mem_add (mem_mdot h0 g1) (mem_mdot h1 g0),
    SI.mem_add (SI.mem_add (mem_mdot h0 g2) (mem_mdot h1 g1)) (mem_mdot h2 g0), fun t ht => ?_⟩
  obtain ⟨ρu, hρu, eu⟩ := hr t ht
  obtain ⟨ρv, hρv, ev⟩ := gr t ht
  have hR0 : (mdot u.c1 v.c2 + mdot u.c2 v.c1 + (mkCtx h).T * mdot u.c2 v.c2).Mem
      ((∑ i ∈ range n, a1 i * b2 i) + (∑ i ∈ range n, a2 i * b1 i) + t * ∑ i ∈ range n, a2 i * b2 i) :=
    SI.mem_add (SI.mem_add (mem_mdot h1 g2) (mem_mdot h2 g1)) (SI.mem_mul (TM.mem_T ht) (mem_mdot h2 g2))
  have hR1 : (if u.R.isZero then SI.zero else mdot u.R (vrange (mkCtx h) v)).Mem (∑ i ∈ range n, ρu i * ψ t i) := by
    split_ifs with hz
    · have hzero := IVec.isZero_mem hz hρu
      have e0 : ∑ i ∈ range n, ρu i * ψ t i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hzero i (mem_range.mp hi), zero_mul])
      rw [e0]; exact TM.mem_zero
    · exact mem_mdot hρu (mem_vrange hv' ht)
  have hR2 : (if v.R.isZero then SI.zero else mdot (vprange (mkCtx h) u) v.R).Mem
      (∑ i ∈ range n, (a0 i + a1 i * t + a2 i * t ^ 2) * ρv i) := by
    split_ifs with hz
    · have hzero := IVec.isZero_mem hz hρv
      have e0 : ∑ i ∈ range n, (a0 i + a1 i * t + a2 i * t ^ 2) * ρv i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hzero i (mem_range.mp hi), mul_zero])
      rw [e0]; exact TM.mem_zero
    · exact mem_mdot (mem_vprange h0 h1 h2 ht) hρv
  refine ⟨_, SI.mem_add (SI.mem_add hR0 hR1) hR2, ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [eu i hi', ev i hi']
  ring

theorem vnorm_ge {h : ℤ} {v : VT} {n : ℕ} {φ : ℝ → ℕ → ℝ} (hv : v.Encl h n φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    Real.sqrt (∑ i ∈ range n, φ t i ^ 2) * 2 ^ Q ≤ (vnorm (mkCtx h) v : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hd := encl_vdot hv hv
  have hup := TM.le_upper hd ht
  set M := max (TM.upper (mkCtx h) (vdot (mkCtx h) v v)) 0 with hM
  have hsum : ∑ i ∈ range n, φ t i ^ 2 = ∑ i ∈ range n, φ t i * φ t i := by
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  have hX : 0 ≤ ∑ i ∈ range n, φ t i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hle : (∑ i ∈ range n, φ t i ^ 2) * 2 ^ Q ≤ (M : ℝ) := by
    rw [hsum]
    refine le_trans hup ?_
    exact_mod_cast le_max_left _ _
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
  have hpt : (SI.pt M).Mem ((M : ℝ) / 2 ^ Q) := SI.mem_pt M
  have hsq := SI.mem_sqrt hpt (div_nonneg hM0 hQ.le)
  have hmono : Real.sqrt (∑ i ∈ range n, φ t i ^ 2) ≤ Real.sqrt ((M : ℝ) / 2 ^ Q) := by
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hQ]
    exact hle
  calc Real.sqrt (∑ i ∈ range n, φ t i ^ 2) * 2 ^ Q ≤ Real.sqrt ((M : ℝ) / 2 ^ Q) * 2 ^ Q :=
        mul_le_mul_of_nonneg_right hmono hQ.le
    _ ≤ ((SI.sqrt (SI.pt M)).hi : ℝ) := hsq.2
    _ = (vnorm (mkCtx h) v : ℝ) := rfl

end G2Num.PilotS3c
