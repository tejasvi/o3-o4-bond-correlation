/- generated from G2Num.TMSoundS4c (ea2b40f8..., unchanged up to the renames S4c -> S3c of the core module, the
namespace and the module names; 9 renames). Its own header follows. -/
/- generated from G2Num.TMSoundS4 (ddfee255..., unchanged up to the namespace and, in TMExtra, the margin steps) -/
/- generated from G2Num.TMSound4 (e36d6473..., unchanged): namespace G2Num.PilotS3c, import G2Num.PilotSmallJ3c -/
/-
G2Num.TMSoundS3c (kernel-only): soundness of the order-2 Taylor models TM of the replay program G2Num.PilotSmallJ3c on |t| ≤ h
(L4, second layer of the TM soundness; the first layer is G2Num.SISoundS3c). `f.Encl h φ`: there are fixed reals α_i ∈ a_i and, for
every t with |t| 2^Q ≤ h, a remainder ρ ∈ R with φ t = α0 + α1 t + α2 t² + ρ t³ (the model of tm2.TM2). The context is mkCtx h, as
in checkInterval. Nothing in G2Num.PilotSmallJ3c changes.
-/
import G2Num.SISoundS3c

namespace G2Num.PilotS3c

/-- f encloses φ on |t| 2^Q ≤ h -/
def TM.Encl (h : ℤ) (f : TM) (φ : ℝ → ℝ) : Prop :=
  ∃ α0 α1 α2 : ℝ, f.a0.Mem α0 ∧ f.a1.Mem α1 ∧ f.a2.Mem α2 ∧
    ∀ t : ℝ, |t| * 2 ^ Q ≤ h → ∃ ρ : ℝ, f.R.Mem ρ ∧ φ t = α0 + α1 * t + α2 * t ^ 2 + ρ * t ^ 3

namespace TM

theorem mem_zero : SI.zero.Mem 0 := by
  refine ⟨?_, ?_⟩ <;> simp [SI.zero]

theorem mem_T {h : ℤ} {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) : (mkCtx h).T.Mem t := SI.mem_sym ht

theorem mem_T2 {h : ℤ} {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) : (mkCtx h).T2.Mem (t ^ 2) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hsq : (|t| * 2 ^ Q) ^ 2 ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have e : t ^ 2 * 2 ^ Q = (|t| * 2 ^ Q) ^ 2 / 2 ^ Q := by
    rw [mul_pow, sq_abs]; field_simp
  have hc := le_cdQ (h * h)
  refine ⟨?_, ?_⟩
  · show ((0 : ℤ) : ℝ) ≤ t ^ 2 * 2 ^ Q
    push_cast; positivity
  · show t ^ 2 * 2 ^ Q ≤ ((cdQ (h * h) : ℤ) : ℝ)
    rw [e]
    refine le_trans ?_ hc
    rw [Int.cast_mul, ← sq]
    exact div_le_div_of_nonneg_right hsq hQ.le

theorem mem_T3 {h : ℤ} {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) : (mkCtx h).T3.Mem (t ^ 3) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hh : (0 : ℝ) ≤ h := le_trans (by positivity) ht
  have hc2 := le_cdQ (h * h)
  have hc3 := le_cdQ (cdQ (h * h) * h)
  have hcube : (|t| * 2 ^ Q) ^ 3 ≤ (h : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  have h2 : (h : ℝ) ^ 2 / 2 ^ Q ≤ ((cdQ (h * h) : ℤ) : ℝ) := by rw [sq, ← Int.cast_mul]; exact hc2
  have h3 : (h : ℝ) ^ 3 / 2 ^ Q / 2 ^ Q ≤ ((cdQ (cdQ (h * h) * h) : ℤ) : ℝ) := by
    refine le_trans ?_ hc3
    rw [Int.cast_mul]
    have e : (h : ℝ) ^ 3 / 2 ^ Q / 2 ^ Q = ((h : ℝ) ^ 2 / 2 ^ Q) * h / 2 ^ Q := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hh) hQ.le
  have key : |t ^ 3| * 2 ^ Q ≤ ((cdQ (cdQ (h * h) * h) : ℤ) : ℝ) := by
    refine le_trans ?_ h3
    have e : |t ^ 3| * 2 ^ Q = (|t| * 2 ^ Q) ^ 3 / 2 ^ Q / 2 ^ Q := by
      rw [abs_pow, mul_pow]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcube hQ.le) hQ.le
  exact SI.mem_sym key

theorem encl_ofSI (h : ℤ) {a : SI} {x : ℝ} (ha : a.Mem x) : (TM.ofSI a).Encl h (fun _ => x) :=
  ⟨x, 0, 0, ha, mem_zero, mem_zero, fun t _ => ⟨0, mem_zero, by ring⟩⟩

theorem encl_add {h : ℤ} {f g : TM} {φ ψ : ℝ → ℝ} (hf : f.Encl h φ) (hg : g.Encl h ψ) :
    (TM.add f g).Encl h (fun t => φ t + ψ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨β0, β1, β2, k0, k1, k2, kr⟩ := hg
  refine ⟨α0 + β0, α1 + β1, α2 + β2, SI.mem_add h0 k0, SI.mem_add h1 k1, SI.mem_add h2 k2, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  obtain ⟨σ, hσ, e2⟩ := kr t ht
  exact ⟨ρ + σ, SI.mem_add hρ hσ, by simp only [e1, e2]; ring⟩

theorem encl_neg {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) : (TM.neg f).Encl h (fun t => -φ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  refine ⟨-α0, -α1, -α2, SI.mem_neg h0, SI.mem_neg h1, SI.mem_neg h2, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  exact ⟨-ρ, SI.mem_neg hρ, by simp only [e1]; ring⟩

theorem encl_sub {h : ℤ} {f g : TM} {φ ψ : ℝ → ℝ} (hf : f.Encl h φ) (hg : g.Encl h ψ) :
    (TM.sub f g).Encl h (fun t => φ t - ψ t) := by
  have h1 := encl_add hf (encl_neg hg)
  have e : (fun t => φ t - ψ t) = (fun t => φ t + -ψ t) := by funext t; ring
  rw [e]
  exact h1

theorem encl_smulN {h : ℤ} (n : ℤ) {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) :
    (TM.smulN n f).Encl h (fun t => n * φ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  refine ⟨n * α0, n * α1, n * α2, SI.mem_smulN n h0, SI.mem_smulN n h1, SI.mem_smulN n h2, fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  exact ⟨n * ρ, SI.mem_smulN n hρ, by simp only [e1]; ring⟩

theorem encl_addball {h : ℤ} {f : TM} {φ : ℝ → ℝ} {r : ℤ} (hr0 : 0 ≤ r) (hf : f.Encl h φ) :
    (TM.addball f r).Encl h φ := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  exact ⟨α0, α1, α2, SI.mem_addRad hr0 h0, h1, h2, hr⟩

theorem mem_prange {h : ℤ} {f : TM} {α0 α1 α2 t : ℝ} (h0 : f.a0.Mem α0) (h1 : f.a1.Mem α1) (h2 : f.a2.Mem α2)
    (ht : |t| * 2 ^ Q ≤ h) : (TM.prange (mkCtx h) f).Mem (α0 + α1 * t + α2 * t ^ 2) :=
  SI.mem_add (SI.mem_add h0 (SI.mem_mul h1 (mem_T ht))) (SI.mem_mul h2 (mem_T2 ht))

theorem mem_range {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    (TM.range (mkCtx h) f).Mem (φ t) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  rw [e1]
  exact SI.mem_add (mem_prange h0 h1 h2 ht) (SI.mem_mul hρ (mem_T3 ht))

theorem encl_mul {h : ℤ} {f g : TM} {φ ψ : ℝ → ℝ} (hf : f.Encl h φ) (hg : g.Encl h ψ) :
    (TM.mul (mkCtx h) f g).Encl h (fun t => φ t * ψ t) := by
  have hg' := hg
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨β0, β1, β2, k0, k1, k2, kr⟩ := hg
  refine ⟨α0 * β0, α0 * β1 + α1 * β0, α0 * β2 + α1 * β1 + α2 * β0, SI.mem_mul h0 k0,
    SI.mem_add (SI.mem_mul h0 k1) (SI.mem_mul h1 k0),
    SI.mem_add (SI.mem_add (SI.mem_mul h0 k2) (SI.mem_mul h1 k1)) (SI.mem_mul h2 k0), fun t ht => ?_⟩
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  obtain ⟨σ, hσ, e2⟩ := kr t ht
  refine ⟨α1 * β2 + α2 * β1 + t * α2 * β2 + ρ * ψ t + σ * (α0 + α1 * t + α2 * t ^ 2), ?_, ?_⟩
  · exact SI.mem_add (SI.mem_add (SI.mem_add (SI.mem_add (SI.mem_mul h1 k2) (SI.mem_mul h2 k1))
      (SI.mem_mul (SI.mem_mul (mem_T ht) h2) k2)) (SI.mem_mul hρ (mem_range hg' ht)))
      (SI.mem_mul hσ (mem_prange h0 h1 h2 ht))
  · simp only [e1, e2]; ring

theorem mem_mag {a : SI} {x : ℝ} (ha : a.Mem x) : |x| * 2 ^ Q ≤ (SI.mag a : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨l, u⟩ := ha
  have e : |x| * 2 ^ Q = |x * 2 ^ Q| := by rw [abs_mul, abs_of_pos hQ]
  rw [e]
  have hmag : (SI.mag a : ℝ) = max |(a.lo : ℝ)| |(a.hi : ℝ)| := by
    unfold SI.mag
    simp only [Nat.cast_max, Nat.cast_natAbs, Int.cast_id, Int.cast_max, Int.cast_abs]
  have hm1 : |(a.lo : ℝ)| ≤ (SI.mag a : ℝ) := by rw [hmag]; exact le_max_left _ _
  have hm2 : |(a.hi : ℝ)| ≤ (SI.mag a : ℝ) := by rw [hmag]; exact le_max_right _ _
  rw [abs_le]
  constructor
  · have := neg_abs_le (a.lo : ℝ); linarith
  · have := le_abs_self (a.hi : ℝ); linarith

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

/-- the three bounds behind TM.lower and TM.upper, for a valid t -/
theorem tm_bounds {h : ℤ} {f : TM} {α1 α2 ρ t : ℝ} (h1 : f.a1.Mem α1) (h2 : f.a2.Mem α2) (hρ : f.R.Mem ρ)
    (ht : |t| * 2 ^ Q ≤ h) :
    |α1 * t| ≤ (SI.mag f.a1 : ℝ) / 2 ^ Q * ((h : ℝ) / 2 ^ Q) ∧
    ((min f.a2.lo 0 : ℤ) : ℝ) / 2 ^ Q * (((cdQ (h * h) : ℤ) : ℝ) / 2 ^ Q) ≤ α2 * t ^ 2 ∧
    α2 * t ^ 2 ≤ ((max f.a2.hi 0 : ℤ) : ℝ) / 2 ^ Q * (((cdQ (h * h) : ℤ) : ℝ) / 2 ^ Q) ∧
    |ρ * t ^ 3| ≤ (SI.mag f.R : ℝ) / 2 ^ Q * (((cdQ (cdQ (h * h) * h) : ℤ) : ℝ) / 2 ^ Q) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have ha1 : |α1| ≤ (SI.mag f.a1 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ]; exact mem_mag h1
  have hR : |ρ| ≤ (SI.mag f.R : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ]; exact mem_mag hρ
  have htt : |t| ≤ (h : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ]; exact ht
  have hT2 := mem_T2 ht
  have hT3 := mem_T3 ht
  have ht2 : t ^ 2 ≤ ((cdQ (h * h) : ℤ) : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ]; exact hT2.2
  have ht3 : |t ^ 3| ≤ ((cdQ (cdQ (h * h) * h) : ℤ) : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ]
    have l := hT3.1
    have u := hT3.2
    have e : |t ^ 3| * 2 ^ Q = |t ^ 3 * 2 ^ Q| := by rw [abs_mul, abs_of_pos hQ]
    rw [e, abs_le]
    have l2 : ((-(cdQ (cdQ (h * h) * h)) : ℤ) : ℝ) ≤ t ^ 3 * 2 ^ Q := l
    push_cast at l2
    exact ⟨l2, u⟩
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  have hm2 : ((min f.a2.lo 0 : ℤ) : ℝ) / 2 ^ Q ≤ α2 := by
    rw [div_le_iff₀ hQ]; push_cast; exact le_trans (min_le_left _ _) h2.1
  have hm2n : ((min f.a2.lo 0 : ℤ) : ℝ) / 2 ^ Q ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hQ.le; push_cast; exact min_le_right _ _
  have hM2 : α2 ≤ ((max f.a2.hi 0 : ℤ) : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ]; push_cast; exact le_trans h2.2 (le_max_left _ _)
  have hM2p : 0 ≤ ((max f.a2.hi 0 : ℤ) : ℝ) / 2 ^ Q := by
    apply div_nonneg _ hQ.le; push_cast; exact le_max_right _ _
  refine ⟨abs_mul_le_of ha1 htt, ?_, ?_, abs_mul_le_of hR ht3⟩
  · calc ((min f.a2.lo 0 : ℤ) : ℝ) / 2 ^ Q * (((cdQ (h * h) : ℤ) : ℝ) / 2 ^ Q)
        ≤ ((min f.a2.lo 0 : ℤ) : ℝ) / 2 ^ Q * t ^ 2 := mul_le_mul_of_nonpos_left ht2 hm2n
      _ ≤ α2 * t ^ 2 := mul_le_mul_of_nonneg_right hm2 hsq
  · calc α2 * t ^ 2 ≤ ((max f.a2.hi 0 : ℤ) : ℝ) / 2 ^ Q * t ^ 2 := mul_le_mul_of_nonneg_right hM2 hsq
      _ ≤ ((max f.a2.hi 0 : ℤ) : ℝ) / 2 ^ Q * (((cdQ (h * h) : ℤ) : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_left ht2 hM2p

theorem lower_le {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    (TM.lower (mkCtx h) f : ℝ) ≤ φ t * 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  obtain ⟨b1, b2, _, b4⟩ := tm_bounds h1 h2 hρ ht
  have hE := SI.mem_sub (SI.mem_add (SI.mem_sub h0 (SI.mem_mul (SI.mem_pt (SI.mag f.a1)) (SI.mem_pt h)))
    (SI.mem_mul (SI.mem_pt (min f.a2.lo 0)) (SI.mem_pt (cdQ (h * h)))))
    (SI.mem_mul (SI.mem_pt (SI.mag f.R)) (SI.mem_pt (cdQ (cdQ (h * h) * h))))
  refine le_trans hE.1 (mul_le_mul_of_nonneg_right ?_ hQ.le)
  rw [e1]
  have l1 := neg_abs_le (α1 * t)
  have l4 := neg_abs_le (ρ * t ^ 3)
  linarith

theorem le_upper {h : ℤ} {f : TM} {φ : ℝ → ℝ} (hf : f.Encl h φ) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    φ t * 2 ^ Q ≤ (TM.upper (mkCtx h) f : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  obtain ⟨ρ, hρ, e1⟩ := hr t ht
  obtain ⟨b1, _, b3, b4⟩ := tm_bounds h1 h2 hρ ht
  have hE := SI.mem_add (SI.mem_add (SI.mem_add h0 (SI.mem_mul (SI.mem_pt (SI.mag f.a1)) (SI.mem_pt h)))
    (SI.mem_mul (SI.mem_pt (max f.a2.hi 0)) (SI.mem_pt (cdQ (h * h)))))
    (SI.mem_mul (SI.mem_pt (SI.mag f.R)) (SI.mem_pt (cdQ (cdQ (h * h) * h))))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hQ.le) hE.2
  rw [e1]
  have u1 := le_abs_self (α1 * t)
  have u4 := le_abs_self (ρ * t ^ 3)
  linarith

end TM

end G2Num.PilotS3c
