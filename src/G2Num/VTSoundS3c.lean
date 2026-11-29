/- generated (mode s4c2s3c) from VTSoundS4c.lean 92e12099 -/
/- generated (mode f5c2s4c) from VTSound5c.lean ccf11b0f -/
/-
G2Num.VTSoundS3c (kernel-only; L4.4 for core 5c, first part): vector Taylor models. VT.Encl h v n φ: v encloses the vector
function φ (n entries) on |t| 2^Q ≤ h. Soundness of VT.add, VT.sub, VT.perm, vprange, vrange, vsmul (scalar TM times VT), vdot
(VT · VT as a scalar TM), vnorm. The diagonal product vdm follows in its own module.
-/
import G2Num.IVecSoundS3c

namespace G2Num.PilotS3c

open Finset

/-- v encloses the vector function φ (n entries) on |t| 2^Q ≤ h -/
def VT.Encl (h : ℤ) (v : VT) (n : ℕ) (φ : ℝ → ℕ → ℝ) : Prop :=
  ∃ α0 α1 α2 : ℕ → ℝ, v.c0.Mem n α0 ∧ v.c1.Mem n α1 ∧ v.c2.Mem n α2 ∧
    ∀ t : ℝ, |t| * 2 ^ Q ≤ h → ∃ ρ : ℕ → ℝ, v.R.Mem n ρ ∧ ∀ i < n, φ t i = α0 i + α1 i * t + α2 i * t ^ 2 + ρ i * t ^ 3

/-- a zero interval vector holds only zeros -/
theorem IVec.isZero_mem {a : IVec} {n : ℕ} {ρ : ℕ → ℝ} (hz : a.isZero = true) (hρ : a.Mem n ρ) : ∀ i < n, ρ i = 0 := by
  obtain ⟨h1, h2, h3⟩ := hρ
  unfold IVec.isZero at hz
  rw [Bool.and_eq_true, Array.all_eq_true, Array.all_eq_true] at hz
  intro i hi
  have hi1 : i < a.lo.size := by rw [h1]; exact hi
  have hi2 : i < a.hi.size := by rw [h2]; exact hi
  have k1 := hz.1 i hi1
  have k2 := hz.2 i hi2
  simp only [beq_iff_eq] at k1 k2
  have hl : a.lo[i]! = 0 := by simp [hi1, k1]
  have hh : a.hi[i]! = 0 := by simp [hi2, k2]
  obtain ⟨l, r⟩ := h3 i hi
  rw [hl] at l
  rw [hh] at r
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  push_cast at l r
  have : ρ i * 2 ^ P = 0 := le_antisymm r l
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hP.ne'

namespace VT

theorem encl_add {h : ℤ} {u v : VT} {n : ℕ} {φ ψ : ℝ → ℕ → ℝ} (hu : u.Encl h n φ) (hv : v.Encl h n ψ) :
    (VT.add u v).Encl h n (fun t i => φ t i + ψ t i) := by
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hu
  obtain ⟨b0, b1, b2, g0, g1, g2, gr⟩ := hv
  refine ⟨fun i => a0 i + b0 i, fun i => a1 i + b1 i, fun i => a2 i + b2 i, IVec.mem_add h0 g0, IVec.mem_add h1 g1,
    IVec.mem_add h2 g2, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  obtain ⟨σ, hσ, e'⟩ := gr t ht
  refine ⟨fun i => ρ i + σ i, IVec.mem_add hρ hσ, fun i hi => ?_⟩
  beta_reduce
  rw [e i hi, e' i hi]; ring

theorem encl_sub {h : ℤ} {u v : VT} {n : ℕ} {φ ψ : ℝ → ℕ → ℝ} (hu : u.Encl h n φ) (hv : v.Encl h n ψ) :
    (VT.sub u v).Encl h n (fun t i => φ t i - ψ t i) := by
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hu
  obtain ⟨b0, b1, b2, g0, g1, g2, gr⟩ := hv
  refine ⟨fun i => a0 i - b0 i, fun i => a1 i - b1 i, fun i => a2 i - b2 i, IVec.mem_sub h0 g0, IVec.mem_sub h1 g1,
    IVec.mem_sub h2 g2, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  obtain ⟨σ, hσ, e'⟩ := gr t ht
  refine ⟨fun i => ρ i - σ i, IVec.mem_sub hρ hσ, fun i hi => ?_⟩
  beta_reduce
  rw [e i hi, e' i hi]; ring

theorem encl_perm {h : ℤ} {v : VT} {n : ℕ} {φ : ℝ → ℕ → ℝ} (hv : v.Encl h n φ) (p : Array ℕ) (hp : ∀ i < p.size, p[i]! < n) :
    (VT.perm v p).Encl h p.size (fun t i => φ t p[i]!) := by
  obtain ⟨a0, a1, a2, h0, h1, h2, hr⟩ := hv
  refine ⟨fun i => a0 p[i]!, fun i => a1 p[i]!, fun i => a2 p[i]!, IVec.mem_perm h0 p hp, IVec.mem_perm h1 p hp,
    IVec.mem_perm h2 p hp, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e⟩ := hr t ht
  exact ⟨fun i => ρ p[i]!, IVec.mem_perm hρ p hp, fun i hi => e _ (hp i hi)⟩

end VT

/-- the radius of vprange bounds the linear and quadratic terms -/
theorem rad_bound {A B h : ℤ} {x y t : ℝ} (hA : |x| * 2 ^ P ≤ A) (hB : |y| * 2 ^ P ≤ B) (ht : |t| * 2 ^ Q ≤ h) :
    |x * t + y * t ^ 2| * 2 ^ P ≤ ((cdQ (A * h + B * cdQ (h * h)) : ℤ) : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hA0 : (0 : ℝ) ≤ A := le_trans (by positivity) hA
  have hB0 : (0 : ℝ) ≤ B := le_trans (by positivity) hB
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hh0 : (0 : ℝ) ≤ h := le_trans (by positivity) ht
  -- t² 2^Q ≤ cdQ (h h)
  have ht2 : t ^ 2 * 2 ^ Q ≤ ((cdQ (h * h) : ℤ) : ℝ) := by
    have k := le_cdQ (h * h)
    have e : t ^ 2 * 2 ^ Q = (|t| * 2 ^ Q) * (|t| * 2 ^ Q) / 2 ^ Q := by
      rw [← sq_abs t]; field_simp
    rw [e]
    refine le_trans ?_ k
    push_cast
    have := mul_le_mul ht ht (by positivity) hh0
    exact div_le_div_of_nonneg_right this hQ.le
  have hH2 : (0 : ℝ) ≤ ((cdQ (h * h) : ℤ) : ℝ) := le_trans (by positivity) ht2
  calc |x * t + y * t ^ 2| * 2 ^ P ≤ (|x| * |t| + |y| * t ^ 2) * 2 ^ P := by
        apply mul_le_mul_of_nonneg_right _ hP.le
        calc |x * t + y * t ^ 2| ≤ |x * t| + |y * t ^ 2| := abs_add_le _ _
          _ = |x| * |t| + |y| * t ^ 2 := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
    _ = (|x| * 2 ^ P) * |t| + (|y| * 2 ^ P) * t ^ 2 := by ring
    _ ≤ (A : ℝ) * |t| + (B : ℝ) * t ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hA ht0) (mul_le_mul_of_nonneg_right hB (sq_nonneg t))
    _ = ((A : ℝ) * (|t| * 2 ^ Q) + (B : ℝ) * (t ^ 2 * 2 ^ Q)) / 2 ^ Q := by field_simp
    _ ≤ ((A : ℝ) * h + (B : ℝ) * ((cdQ (h * h) : ℤ) : ℝ)) / 2 ^ Q := by
        apply div_le_div_of_nonneg_right _ hQ.le
        exact add_le_add (mul_le_mul_of_nonneg_left ht hA0) (mul_le_mul_of_nonneg_left ht2 hB0)
    _ = (((A * h + B * cdQ (h * h)) : ℤ) : ℝ) / 2 ^ Q := by push_cast; ring
    _ ≤ _ := le_cdQ _

theorem mem_vprange {h : ℤ} {v : VT} {n : ℕ} {a0 a1 a2 : ℕ → ℝ} (h0 : v.c0.Mem n a0) (h1 : v.c1.Mem n a1)
    (h2 : v.c2.Mem n a2) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    (vprange (mkCtx h) v).Mem n (fun i => a0 i + a1 i * t + a2 i * t ^ 2) := by
  have h1' := h1
  have h2' := h2
  obtain ⟨s01, s02, m0⟩ := h0
  obtain ⟨s11, _, _⟩ := h1
  have hsz1 : (IVec.absMax v.c1).size = n := by rw [IVec.absMax_size, s11]
  have hrs : (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1) (IVec.absMax v.c2)).size = n := by
    rw [zipI_size, hsz1]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · show (zipI (· - ·) v.c0.lo (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1)
      (IVec.absMax v.c2))).size = n
    rw [zipI_size, s01]
  · show (zipI (· + ·) v.c0.hi (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1)
      (IVec.absMax v.c2))).size = n
    rw [zipI_size, s02]
  · have er : (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1) (IVec.absMax v.c2))[i]! =
        cdQ ((IVec.absMax v.c1)[i]! * h + (IVec.absMax v.c2)[i]! * cdQ (h * h)) :=
      zipI_get _ _ _ (by rw [hsz1]; exact hi)
    have e1 : (zipI (· - ·) v.c0.lo (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1)
        (IVec.absMax v.c2)))[i]! = v.c0.lo[i]! - cdQ ((IVec.absMax v.c1)[i]! * h + (IVec.absMax v.c2)[i]! * cdQ (h * h)) := by
      rw [zipI_get _ _ _ (by rw [s01]; exact hi), er]
    have e2 : (zipI (· + ·) v.c0.hi (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1)
        (IVec.absMax v.c2)))[i]! = v.c0.hi[i]! + cdQ ((IVec.absMax v.c1)[i]! * h + (IVec.absMax v.c2)[i]! * cdQ (h * h)) := by
      rw [zipI_get _ _ _ (by rw [s02]; exact hi), er]
    show ((zipI (· - ·) v.c0.lo (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2)) (IVec.absMax v.c1)
        (IVec.absMax v.c2)))[i]! : ℝ) ≤ (a0 i + a1 i * t + a2 i * t ^ 2) * 2 ^ P ∧
      (a0 i + a1 i * t + a2 i * t ^ 2) * 2 ^ P ≤ ((zipI (· + ·) v.c0.hi (zipI (fun x y => cdQ (x * (mkCtx h).h + y * (mkCtx h).H2))
        (IVec.absMax v.c1) (IVec.absMax v.c2)))[i]! : ℝ)
    rw [e1, e2]
    have kb := rad_bound (IVec.mem_absMax h1' hi) (IVec.mem_absMax h2' hi) ht
    have kb' : |(a1 i * t + a2 i * t ^ 2) * 2 ^ P| ≤
        ((cdQ ((IVec.absMax v.c1)[i]! * h + (IVec.absMax v.c2)[i]! * cdQ (h * h)) : ℤ) : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]; exact kb
    obtain ⟨k1, k2⟩ := abs_le.mp kb'
    obtain ⟨l0, r0⟩ := m0 i hi
    push_cast
    constructor <;> linarith

end G2Num.PilotS3c
