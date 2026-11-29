/-
G2Num.L5QbG (kernel-only; L5.4 for core 5c, model 4, Qb, part G): the boundary sum split. The low and high parts of a sequence at ME
(lowI, highI) and their sums; the cube part of a sum over the triples as a finite triple sum (hasSum_cube); the pointwise split
f ≤ cube + three product pieces (the indicator algebra of "some index beyond ME"); the cast of the core's s0 to the finite triple sum.
-/
import G2Num.L5QbF

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

noncomputable def lowI (a : ℕ → ℝ) (ME : ℕ) (l : ℕ) : ℝ := if l ≤ ME then a l else 0
noncomputable def highI (a : ℕ → ℝ) (ME : ℕ) (l : ℕ) : ℝ := if ME < l then a l else 0

theorem lowI_nonneg {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (ME l : ℕ) : 0 ≤ lowI a ME l := by unfold lowI; split_ifs <;> simp [ha]
theorem highI_nonneg {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (ME l : ℕ) : 0 ≤ highI a ME l := by unfold highI; split_ifs <;> simp [ha]

theorem lowI_le {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (ME l : ℕ) : lowI a ME l ≤ a l := by unfold lowI; split_ifs <;> simp [ha]
theorem highI_le {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (ME l : ℕ) : highI a ME l ≤ a l := by unfold highI; split_ifs <;> simp [ha]

theorem summable_lowI {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (hs : Summable a) (ME : ℕ) : Summable (lowI a ME) :=
  Summable.of_nonneg_of_le (lowI_nonneg ha ME) (lowI_le ha ME) hs
theorem summable_highI {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (hs : Summable a) (ME : ℕ) : Summable (highI a ME) :=
  Summable.of_nonneg_of_le (highI_nonneg ha ME) (highI_le ha ME) hs

theorem tsum_lowI (a : ℕ → ℝ) (ME : ℕ) : ∑' l, lowI a ME l = ∑ l ∈ range (ME + 1), a l := by
  rw [tsum_eq_sum (s := range (ME + 1))]
  · exact Finset.sum_congr rfl (fun l hl => by unfold lowI; rw [if_pos (by rw [Finset.mem_range] at hl; omega)])
  · intro l hl; unfold lowI; rw [if_neg (by rw [Finset.mem_range] at hl; omega)]

theorem tsum_highI {a : ℕ → ℝ} (hs : Summable a) (ME : ℕ) : ∑' l, highI a ME l = ∑' n, a (ME + 1 + n) := by
  have hs' : Summable (highI a ME) := by
    have : ∀ l, |highI a ME l| ≤ |a l| := fun l => by unfold highI; split_ifs <;> simp
    exact Summable.of_norm_bounded hs.norm (fun l => by simpa [Real.norm_eq_abs] using this l)
  rw [← hs'.sum_add_tsum_nat_add (ME + 1)]
  have h0 : ∑ i ∈ range (ME + 1), highI a ME i = 0 :=
    Finset.sum_eq_zero (fun i hi => by unfold highI; rw [if_neg (by rw [Finset.mem_range] at hi; omega)])
  rw [h0, zero_add]
  exact tsum_congr (fun n => by unfold highI; rw [if_pos (by omega)]; congr 1; omega)

theorem tsum_split {a : ℕ → ℝ} (ha : ∀ l, 0 ≤ a l) (hs : Summable a) (ME : ℕ) :
    ∑' l, a l = ∑' l, lowI a ME l + ∑' l, highI a ME l := by
  have h : ∑' l, (lowI a ME l + highI a ME l) = ∑' l, lowI a ME l + ∑' l, highI a ME l :=
    (summable_lowI ha hs ME).tsum_add (summable_highI ha hs ME)
  rw [← h]
  exact tsum_congr (fun l => by unfold lowI highI; split_ifs <;> first | omega | simp)

/-- the cube part as a finite triple sum -/
theorem hasSum_cube (f : (Fin 3 → ℕ) → ℝ) (ME : ℕ) :
    HasSum (fun s : Fin 3 → ℕ => if s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME then f s else 0)
      (∑ t ∈ range (ME + 1), ∑ h ∈ range (ME + 1), ∑ b ∈ range (ME + 1), f ![t, h, b]) := by
  set R := range (ME + 1)
  have hG : HasSum (fun p : ℕ × ℕ × ℕ => if p ∈ R ×ˢ (R ×ˢ R) then f (e3.symm p) else 0)
      (∑ p ∈ R ×ˢ (R ×ˢ R), f (e3.symm p)) := by
    have : HasSum (fun p : ℕ × ℕ × ℕ => if p ∈ R ×ˢ (R ×ˢ R) then f (e3.symm p) else 0)
        (∑ p ∈ R ×ˢ (R ×ˢ R), (if p ∈ R ×ˢ (R ×ˢ R) then f (e3.symm p) else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun p hp => if_neg hp)
    rwa [Finset.sum_congr rfl (fun p hp => if_pos hp)] at this
  have h3 := (e3.hasSum_iff).mpr hG
  rw [Finset.sum_product] at h3
  simp only [Finset.sum_product] at h3
  refine h3.congr_fun (fun s => ?_)
  simp only [Function.comp_apply, Finset.mem_product, Finset.mem_range, R]
  have e : e3.symm (e3 s) = s := e3.symm_apply_apply s
  change (if s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME then f s else 0) =
    if s 0 < ME + 1 ∧ s 1 < ME + 1 ∧ s 2 < ME + 1 then f (e3.symm (e3 s)) else 0
  rw [e]
  by_cases hc : s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME
  · rw [if_pos hc, if_pos (by omega)]
  · rw [if_neg hc, if_neg (by omega)]

/-- the indicator algebra: outside the cube the product splits into the three pieces -/
theorem split_pieces (A B C : ℕ → ℝ) (ME : ℕ) (s : Fin 3 → ℕ) (hs : ¬ (s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME)) :
    A (s 0) * B (s 1) * C (s 2) = highI A ME (s 0) * B (s 1) * C (s 2) + lowI A ME (s 0) * highI B ME (s 1) * C (s 2) +
      lowI A ME (s 0) * lowI B ME (s 1) * highI C ME (s 2) := by
  unfold lowI highI
  by_cases h0 : s 0 ≤ ME
  · by_cases h1 : s 1 ≤ ME
    · have h2 : ME < s 2 := by omega
      rw [if_pos h0, if_neg (by omega), if_pos h1, if_neg (by omega), if_pos h2]; ring
    · rw [if_pos h0, if_neg (by omega), if_neg h1, if_pos (by omega)]; ring
  · rw [if_neg h0, if_pos (by omega)]; ring

/-- the cube is nonneg-summed in the three pieces -/
theorem pieces_nonneg {A B C : ℕ → ℝ} (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l) (hC : ∀ l, 0 ≤ C l) (ME : ℕ)
    (s : Fin 3 → ℕ) :
    0 ≤ highI A ME (s 0) * B (s 1) * C (s 2) + lowI A ME (s 0) * highI B ME (s 1) * C (s 2) +
      lowI A ME (s 0) * lowI B ME (s 1) * highI C ME (s 2) := by
  have := highI_nonneg hA ME (s 0); have := lowI_nonneg hA ME (s 0); have := highI_nonneg hB ME (s 1)
  have := lowI_nonneg hB ME (s 1); have := highI_nonneg hC ME (s 2); have := hB (s 1); have := hC (s 2)
  positivity

theorem cast_range'_sum (g : ℕ → ℤ) (n : ℕ) : ((((List.range' 0 n).map g).sum : ℤ) : ℝ) = ∑ x ∈ range n, (g x : ℝ) := by
  rw [← List.range_eq_range']
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Int.cast_add, ih, Finset.sum_range_succ]; simp

/-- the core's s0 as a real finite triple sum -/
theorem s0_cast (cf : Cfg) (ks : Array SI) (Jl : SI) :
    ((s01Of 4 cf ks Jl).1 : ℝ) / 2 ^ Q = ∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1),
      (if condC cf t h b = true then ((b2C cf ks t h b : ℤ) : ℝ) / 2 ^ Q else 0) := by
  rw [s01Of_eq]
  dsimp only
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs <;> simp

end G2Num.L5
