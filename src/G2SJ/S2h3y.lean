/- generated from G2SJ.S2h3 22935b0b (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2h3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part h): the entry bound |M_{s+i0, s}| 2^{2P} ≤ qcEntry, from
the enclosures of T1 (dense column, S0c), of B = T1 Φ (applyK at order 1, S0b) and of the frame; the folds of qcCol and qcEntry
through fold_encl.
-/
import G2SJ.S2g3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

theorem range4_get {α : Type} [Inhabited α] (f : ℕ → α) (k : ℕ) (hk : k < 4) : ((Array.range 4).map f)[k]! = f k := by
  simp [hk]

/-- **the entry bound of M** -/
theorem qcEntry_bound (r : R0) (T1 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (s i0 : ℕ) (hs : s + i0 < pmN r)
    (hT1c : (denseCol r s).2.Mem (pmN r - s)
      (fun i0 => if h : s + i0 < pmN r ∧ s < pmN r then T1 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0))
    (hB : ∀ k < 4, ((pmB r)[k]!).Mem (pmN r) (BR r T1 k))
    (hPhs : ∀ k < 4, ((pmPhv r)[k]!).Mem (pmN r) (PhR r k)) :
    |MR r T1 (s + i0) s| * 2 ^ (2 * P) ≤
      (qcEntry (pmPhi r) (pmB r) (qcCol (pmPhi r) (pmB r) (pmCm r) s) (denseCol r s).2 s i0 : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hP2 : (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P := by rw [two_mul, pow_add]
  have hSP : ((SP : ℤ) : ℝ) = 2 ^ P := SP_cast
  have hsn : s < pmN r := by omega
  have hi0 : i0 < pmN r - s := by omega
  have hPh : ∀ k j, ((((pmPhi r)[k]!)[j]! : ℤ) : ℝ) = PhR r k j * 2 ^ P := by
    intro k j; simp only [PhR]; field_simp
  -- the enclosure of B at an index
  have hBj : ∀ k < 4, ∀ j < pmN r, ((((pmB r)[k]!).lo[j]! : ℤ) : ℝ) ≤ BR r T1 k j * 2 ^ P ∧
      BR r T1 k j * 2 ^ P ≤ ((((pmB r)[k]!).hi[j]! : ℤ) : ℝ) := fun k hk j hj => (hB k hk).2.2 j hj
  -- the C enclosure
  have hC : ∀ k < 4, ∀ l < 4, ((((pmCm r)[k]!)[l]!).1 : ℝ) ≤ CR r T1 k l * 2 ^ P ∧
      CR r T1 k l * 2 ^ P ≤ ((((pmCm r)[k]!)[l]!).2 : ℝ) := by
    intro k hk l hl
    have hm := mem_mdot (hPhs k hk) (hB l hl)
    have hcm : ((pmCm r)[k]!)[l]! = (toPlo (mdot (pmPhv r)[k]! (pmB r)[l]!), toPhi (mdot (pmPhv r)[k]! (pmB r)[l]!)) := by
      simp only [pmCm]; rw [range4_get _ k hk, range4_get _ l hl]
    rw [hcm]
    exact ⟨mem_toPlo hm, mem_toPhi hm⟩
  -- the D enclosure (scale P)
  have hD : ∀ k < 4, ((fdP (dsFold (pmPhi r) (pmCm r) s k).1 : ℤ) : ℝ) ≤ DR r T1 k s * 2 ^ P ∧
      DR r T1 k s * 2 ^ P ≤ ((cdP (dsFold (pmPhi r) (pmCm r) s k).2 : ℤ) : ℝ) := by
    intro k hk
    have hf := fold_encl (fun (acc : Int × Int) l =>
        let (a, b) := mulE ((Array.range 4).map (fun k => ((pmPhi r)[k]!)[s]!))[l]! ((pmCm r)[k]!)[l]!.1
          ((pmCm r)[k]!)[l]!.2
        (acc.1 + a, acc.2 + b)) (fun l => PhR r l s * CR r T1 k l * (2 ^ P * 2 ^ P)) (List.range' 0 4) (0, 0) 0
      (by simp) (by simp) (by
        intro acc v l hl h1 h2
        have hl4 : l < 4 := by simp at hl; omega
        rw [range4_get _ l hl4]
        obtain ⟨c1, c2⟩ := hC k hk l hl4
        obtain ⟨m1, m2⟩ := mulE_encl ((pmPhi r)[l]!)[s]! ((pmCm r)[k]!)[l]!.1 ((pmCm r)[k]!)[l]!.2
          (CR r T1 k l * 2 ^ P) c1 c2
        rcases hm : mulE ((pmPhi r)[l]!)[s]! ((pmCm r)[k]!)[l]!.1 ((pmCm r)[k]!)[l]!.2 with ⟨a, b⟩
        rw [hm] at m1 m2
        simp only [Int.cast_add]
        rw [hPh] at m1 m2
        constructor <;> nlinarith [m1, m2])
    simp only [zero_add, list_sum_range'] at hf
    have hDs : ∑ i ∈ Finset.range 4, PhR r i s * CR r T1 k i * (2 ^ P * 2 ^ P) = DR r T1 k s * 2 ^ P * 2 ^ P := by
      simp only [DR, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hDs] at hf
    obtain ⟨f1, f2⟩ := hf
    constructor
    · have := fdP_le (dsFold (pmPhi r) (pmCm r) s k).1
      have h3 : ((dsFold (pmPhi r) (pmCm r) s k).1 : ℝ) / 2 ^ P ≤ DR r T1 k s * 2 ^ P := by
        rw [div_le_iff₀ hP]; exact f1
      exact le_trans this h3
    · have := le_cdP (dsFold (pmPhi r) (pmCm r) s k).2
      have h3 : DR r T1 k s * 2 ^ P ≤ ((dsFold (pmPhi r) (pmCm r) s k).2 : ℝ) / 2 ^ P := by
        rw [le_div_iff₀ hP]; exact f2
      exact le_trans h3 this
  -- the main fold of qcEntry
  obtain ⟨_, _, hT⟩ := hT1c
  obtain ⟨hTl, hTu⟩ := hT i0 hi0
  simp only [hs, hsn, and_self, dif_pos] at hTl hTu
  have hfold := fold_encl (qeStep (pmPhi r) (pmB r) ((Array.range 4).map (fun k => ((pmB r)[k]!.lo[s]!, (pmB r)[k]!.hi[s]!)))
      ((Array.range 4).map (fun k => ((pmPhi r)[k]!)[s]!))
      ((Array.range 4).map (fun k => (fdP (dsFold (pmPhi r) (pmCm r) s k).1, cdP (dsFold (pmPhi r) (pmCm r) s k).2)))
      (s + i0))
    (fun k => (-(PhR r k (s + i0) * BR r T1 k s + BR r T1 k (s + i0) * PhR r k s) + PhR r k (s + i0) * DR r T1 k s) *
      (2 ^ P * 2 ^ P))
    (List.range' 0 4) ((denseCol r s).2.lo[i0]! * SP, (denseCol r s).2.hi[i0]! * SP)
    (T1 ⟨s + i0, hs⟩ ⟨s, hsn⟩ * (2 ^ P * 2 ^ P))
    (by simp only [Int.cast_mul, hSP]; nlinarith [hTl])
    (by simp only [Int.cast_mul, hSP]; nlinarith [hTu])
    (by
      intro acc v k hk h1 h2
      have hk4 : k < 4 := by simp at hk; omega
      obtain ⟨b1l, b1u⟩ := hBj k hk4 s hsn
      obtain ⟨b2l, b2u⟩ := hBj k hk4 (s + i0) hs
      obtain ⟨d1, d2⟩ := hD k hk4
      obtain ⟨m1l, m1u⟩ := mulE_encl ((pmPhi r)[k]!)[s + i0]! ((pmB r)[k]!.lo[s]!) ((pmB r)[k]!.hi[s]!)
        (BR r T1 k s * 2 ^ P) b1l b1u
      obtain ⟨m2l, m2u⟩ := mulE_encl ((pmPhi r)[k]!)[s]! ((pmB r)[k]!.lo[s + i0]!) ((pmB r)[k]!.hi[s + i0]!)
        (BR r T1 k (s + i0) * 2 ^ P) b2l b2u
      obtain ⟨m3l, m3u⟩ := mulE_encl ((pmPhi r)[k]!)[s + i0]! (fdP (dsFold (pmPhi r) (pmCm r) s k).1)
        (cdP (dsFold (pmPhi r) (pmCm r) s k).2) (DR r T1 k s * 2 ^ P) d1 d2
      simp only [qeStep, range4_get _ k hk4]
      rcases e1 : mulE ((pmPhi r)[k]!)[s + i0]! ((pmB r)[k]!.lo[s]!) ((pmB r)[k]!.hi[s]!) with ⟨a1, c1⟩
      rcases e2 : mulE ((pmPhi r)[k]!)[s]! ((pmB r)[k]!.lo[s + i0]!) ((pmB r)[k]!.hi[s + i0]!) with ⟨a2, c2⟩
      rcases e3 : mulE ((pmPhi r)[k]!)[s + i0]! (fdP (dsFold (pmPhi r) (pmCm r) s k).1)
        (cdP (dsFold (pmPhi r) (pmCm r) s k).2) with ⟨a3, c3⟩
      rw [e1] at m1l m1u
      rw [e2] at m2l m2u
      rw [e3] at m3l m3u
      simp only [Int.cast_add, Int.cast_sub]
      rw [hPh] at m1l m1u m3l m3u
      rw [hPh] at m2l m2u
      constructor <;> nlinarith [m1l, m1u, m2l, m2u, m3l, m3u])
  simp only [list_sum_range'] at hfold
  have hM : T1 ⟨s + i0, hs⟩ ⟨s, hsn⟩ * (2 ^ P * 2 ^ P) + ∑ k ∈ Finset.range 4,
      (-(PhR r k (s + i0) * BR r T1 k s + BR r T1 k (s + i0) * PhR r k s) + PhR r k (s + i0) * DR r T1 k s) *
        (2 ^ P * 2 ^ P) = MR r T1 (s + i0) s * 2 ^ (2 * P) := by
    simp only [MR, hs, hsn, and_self, dif_pos, hP2, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [hM] at hfold
  rw [qcEntry_eq]
  have hab := abs_le_natAbs_max _ _ _ hfold.1 hfold.2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * P))] at hab
  exact hab

end G2Num.CertSJ3Y
