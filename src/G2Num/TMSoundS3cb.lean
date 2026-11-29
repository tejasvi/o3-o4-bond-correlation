/- generated from G2Num.TMSoundS4cb (a453f9f2..., unchanged up to the renames S4c -> S3c of the core module, the
namespace and the module names; 7 renames). Its own header follows. -/
/- generated from G2Num.TMSoundS4b (59a004fa..., unchanged up to the namespace and, in TMExtra, the margin steps) -/
/- generated from G2Num.TMSound4b (ba4263e3..., unchanged): namespace G2Num.PilotS3c, import G2Num.PilotSmallJ3c -/
/-
G2Num.TMSoundS3cb (kernel-only): the composition step TM.compose of the replay program G2Num.PilotSmallJ3c (behind TM.inv, TM.sqrt and
TM.invsqrt): if f encloses φ, f0, f1, f2 enclose F, F', F'' on a0 and f3r encloses F''' on the range interval of f, then
TM.compose f f0 f1 f2 f3r encloses F ∘ φ. Taylor's formula with the Lagrange remainder is G2Num.Taylor.taylor3_lt/gt.
-/
import G2Num.TMSoundS3c
import G2Num.Taylor3

namespace G2Num.PilotS3c

namespace TM
open Set

/-- an interval holds every value between two of its members -/
theorem mem_range_convex {a : SI} {x y z : ℝ} (hx : a.Mem x) (hz : a.Mem z) (h1 : min x z ≤ y) (h2 : y ≤ max x z) :
    a.Mem y := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨z1, z2⟩ := hz
  constructor
  · rcases min_choice x z with hm | hm <;> rw [hm] at h1 <;> nlinarith
  · rcases max_choice x z with hm | hm <;> rw [hm] at h2 <;> nlinarith

theorem encl_compose {h : ℤ} (hh : 0 ≤ h) {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ)
    {F F1 F2 F3 : ℝ → ℝ} {f0 f1 f2 f3r : SI}
    (hd0 : ∀ y, (TM.range (mkCtx h) f).Mem y → HasDerivAt F (F1 y) y)
    (hd1 : ∀ y, (TM.range (mkCtx h) f).Mem y → HasDerivAt F1 (F2 y) y)
    (hd2 : ∀ y, (TM.range (mkCtx h) f).Mem y → HasDerivAt F2 (F3 y) y)
    (e0 : ∀ y, f.a0.Mem y → f0.Mem (F y)) (e1 : ∀ y, f.a0.Mem y → f1.Mem (F1 y))
    (e2 : ∀ y, f.a0.Mem y → f2.Mem (F2 y)) (e3 : ∀ y, (TM.range (mkCtx h) f).Mem y → f3r.Mem (F3 y)) :
    (TM.compose (mkCtx h) f f0 f1 f2 f3r).Encl h (fun t => F (φ t)) := by
  have hf' := hf
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  have hz : |(0 : ℝ)| * 2 ^ Q ≤ h := by rw [abs_zero, zero_mul]; exact_mod_cast hh
  have hα0 : (TM.range (mkCtx h) f).Mem α0 := by
    have hm := mem_range hf' hz
    obtain ⟨ρ0, _, e⟩ := hr 0 hz
    have e' : φ 0 = α0 := by rw [e]; ring
    rw [e'] at hm
    exact hm
  refine ⟨F α0, F1 α0 * α1, F1 α0 * α2 + F2 α0 * α1 * α1 / ((2 : ℤ) : ℝ), e0 α0 h0, SI.mem_mul (e1 α0 h0) h1,
    SI.mem_add (SI.mem_mul (e1 α0 h0) h2) (SI.mem_divN 2 (by norm_num) (SI.mem_mul (SI.mem_mul (e2 α0 h0) h1) h1)),
    fun t ht => ?_⟩
  obtain ⟨ρ, hρ, eφ⟩ := hr t ht
  have hrt := mem_range hf' ht
  have hs : φ t - α0 = t * (α1 + α2 * t + ρ * t ^ 2) := by rw [eφ]; ring
  obtain ⟨ξ, hξ, eT⟩ : ∃ ξ, (TM.range (mkCtx h) f).Mem ξ ∧
      F (φ t) = F α0 + F1 α0 * (φ t - α0) + F2 α0 * (φ t - α0) ^ 2 / 2 + F3 ξ * (φ t - α0) ^ 3 / 6 := by
    rcases lt_trichotomy α0 (φ t) with hlt | heq | hgt
    · have mid : ∀ y ∈ Icc α0 (φ t), (TM.range (mkCtx h) f).Mem y := fun y hy =>
        mem_range_convex hα0 hrt (min_le_of_left_le hy.1) (le_max_of_le_right hy.2)
      obtain ⟨ξ, hξ, e⟩ := G2Num.Taylor.taylor3_lt hlt (fun y hy => hd0 y (mid y hy)) (fun y hy => hd1 y (mid y hy))
        (fun y hy => hd2 y (mid y hy))
      exact ⟨ξ, mid ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩, e⟩
    · exact ⟨α0, hα0, by rw [← heq]; ring⟩
    · have mid : ∀ y ∈ Icc (φ t) α0, (TM.range (mkCtx h) f).Mem y := fun y hy =>
        mem_range_convex hα0 hrt (min_le_of_right_le hy.1) (le_max_of_le_left hy.2)
      obtain ⟨ξ, hξ, e⟩ := G2Num.Taylor.taylor3_gt hgt (fun y hy => hd0 y (mid y hy)) (fun y hy => hd1 y (mid y hy))
        (fun y hy => hd2 y (mid y hy))
      exact ⟨ξ, mid ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩, e⟩
  have mS : (f.a1 + f.a2 * (mkCtx h).T + f.R * (mkCtx h).T2).Mem (α1 + α2 * t + ρ * t ^ 2) :=
    SI.mem_add (SI.mem_add h1 (SI.mem_mul h2 (mem_T ht))) (SI.mem_mul hρ (mem_T2 ht))
  refine ⟨F1 α0 * ρ + F2 α0 / ((2 : ℤ) : ℝ) * (α2 + ρ * t) * ((α1 + α2 * t + ρ * t ^ 2) + α1) +
      F3 ξ / ((6 : ℤ) : ℝ) * (α1 + α2 * t + ρ * t ^ 2) * (α1 + α2 * t + ρ * t ^ 2) * (α1 + α2 * t + ρ * t ^ 2), ?_, ?_⟩
  · exact SI.mem_add (SI.mem_add (SI.mem_mul (e1 α0 h0) hρ)
      (SI.mem_mul (SI.mem_mul (SI.mem_divN 2 (by norm_num) (e2 α0 h0)) (SI.mem_add h2 (SI.mem_mul hρ (mem_T ht))))
        (SI.mem_add mS h1)))
      (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_divN 6 (by norm_num) (e3 ξ hξ)) mS) mS) mS)
  · show F (φ t) = _
    rw [eT, hs]
    push_cast
    ring

end TM

end G2Num.PilotS3c
