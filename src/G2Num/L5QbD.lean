/-
G2Num.L5QbD (kernel-only; L5.4 for core 5c, model 4, Qb and RQb, part D): the real tails. tail_bound: a nonnegative sequence with
ratio at most q < 1 beyond AEX is summable, its sum splits at ME + 1, and its tail beyond ME is at most the explicit terms up to AEX plus
a(AEX) q/(1 - q). The ratio bounds beyond AEX of K3 = (l+1) k_l³, K1 = (l+1) k_l and of their r-weighted forms rr·K3, rr·K1
(k_{l+1}/k_l ≤ J/(2l+3), L5TruncR ratio_le; (l+2)/(l+1) ≤ m2; rr(l+1)/rr(l) ≤ ((l+1)/l)² ≤ rq).
-/
import G2Num.L5QbC

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

theorem tail_bound {a : ℕ → ℝ} {ME AEX : ℕ} {q : ℝ} (hME : ME < AEX) (ha : ∀ l, 0 ≤ a l) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ l, AEX ≤ l → a (l + 1) ≤ q * a l) :
    Summable a ∧ ∑' n, a (ME + 1 + n) ≤ ∑ i ∈ range (AEX - ME), a (ME + 1 + i) + a AEX * (q / (1 - q)) ∧
      ∑' l, a l = ∑ l ∈ range (ME + 1), a l + ∑' n, a (ME + 1 + n) := by
  obtain ⟨hs, hb⟩ := geom_tail (A := AEX) ha hq0 hq1 hr
  have hsa : Summable a := by
    have : Summable (fun n => a (n + (AEX + 1))) := by
      refine hs.congr (fun n => ?_); congr 1; omega
    exact (summable_nat_add_iff (AEX + 1)).mp this
  have hsb : Summable (fun n => a (ME + 1 + n)) := by
    have : Summable (fun n => a (n + (ME + 1))) := (summable_nat_add_iff (ME + 1)).mpr hsa
    exact this.congr (fun n => by congr 1; omega)
  have hsplit := hsb.sum_add_tsum_nat_add (AEX - ME)
  have hshift : ∀ i, a (ME + 1 + (i + (AEX - ME))) = a (AEX + 1 + i) := fun i => by congr 1; omega
  simp only [hshift] at hsplit
  refine ⟨hsa, ?_, ?_⟩
  · rw [← hsplit]; linarith
  · have h2 := hsa.sum_add_tsum_nat_add (ME + 1)
    rw [← h2]
    congr 1
    exact tsum_congr (fun n => by congr 1; omega)

/-! ### ratios beyond AEX -/

theorem kConc4_nonneg {J : ℝ} (hJ : 0 ≤ J) (l : ℕ) : 0 ≤ kConc 4 l J := kConc_nonneg' (N := 4) (by norm_num) l hJ

theorem K3R_nonneg {J : ℝ} (hJ : 0 ≤ J) (l : ℕ) : 0 ≤ K3R J l := by unfold K3R; have := kConc4_nonneg hJ l; positivity
theorem K1R_nonneg {J : ℝ} (hJ : 0 ≤ J) (l : ℕ) : 0 ≤ K1R J l := by unfold K1R; have := kConc4_nonneg hJ l; positivity
theorem rrR_nonneg (Jl : ℝ) (l : ℕ) : 0 ≤ rrR Jl l := by unfold rrR; positivity

/-- the multiplicity ratio (l+2)/(l+1) ≤ (A+2)/(A+1) for l ≥ A -/
theorem mult_ratio_le {A l : ℕ} (hl : A ≤ l) : ((l : ℝ) + 2) / ((l : ℝ) + 1) ≤ m2R A := by
  unfold m2R
  have hA : (A : ℝ) ≤ l := by exact_mod_cast hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- the k ratio k_{l+1}/k_l ≤ Jh/(2A+3) for l ≥ A and 0 < J ≤ Jh -/
theorem k_ratio_le {A l : ℕ} {J Jh : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hl : A ≤ l) :
    kConc 4 (l + 1) J / kConc 4 l J ≤ krR A Jh := by
  unfold krR
  have h1 := ratio_le l hJ
  have hA : (A : ℝ) ≤ l := by exact_mod_cast hl
  calc kConc 4 (l + 1) J / kConc 4 l J ≤ J / (2 * (l : ℝ) + 3) := h1
    _ ≤ Jh / (2 * (l : ℝ) + 3) := div_le_div_of_nonneg_right hJJ (by positivity)
    _ ≤ Jh / (2 * (A : ℝ) + 3) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)

theorem K3R_ratio {A l : ℕ} {J Jh : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hl : A ≤ l) :
    K3R J (l + 1) ≤ (m2R A * krR A Jh * krR A Jh * krR A Jh) * K3R J l := by
  have hk := kConc_pos (N := 4) (by norm_num) l hJ
  have hk1 := kConc_pos (N := 4) (by norm_num) (l + 1) hJ
  have hR := k_ratio_le (A := A) hJ hJJ hl
  have hM := mult_ratio_le (A := A) hl
  have hR0 : 0 ≤ kConc 4 (l + 1) J / kConc 4 l J := by positivity
  have e : K3R J (l + 1) = (((l : ℝ) + 2) / ((l : ℝ) + 1) * (kConc 4 (l + 1) J / kConc 4 l J) ^ 3) * K3R J l := by
    unfold K3R; push_cast; field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (K3R_nonneg hJ.le l)
  have h3 : (kConc 4 (l + 1) J / kConc 4 l J) ^ 3 ≤ krR A Jh ^ 3 := pow_le_pow_left₀ hR0 hR 3
  calc ((l : ℝ) + 2) / ((l : ℝ) + 1) * (kConc 4 (l + 1) J / kConc 4 l J) ^ 3 ≤ m2R A * krR A Jh ^ 3 :=
        mul_le_mul hM h3 (by positivity) (by unfold m2R; positivity)
    _ = m2R A * krR A Jh * krR A Jh * krR A Jh := by ring

theorem K1R_ratio {A l : ℕ} {J Jh : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hl : A ≤ l) :
    K1R J (l + 1) ≤ (m2R A * krR A Jh) * K1R J l := by
  have hk := kConc_pos (N := 4) (by norm_num) l hJ
  have hR := k_ratio_le (A := A) hJ hJJ hl
  have hM := mult_ratio_le (A := A) hl
  have hR0 : 0 ≤ kConc 4 (l + 1) J / kConc 4 l J := by have := kConc_pos (N := 4) (by norm_num) (l + 1) hJ; positivity
  have e : K1R J (l + 1) = (((l : ℝ) + 2) / ((l : ℝ) + 1) * (kConc 4 (l + 1) J / kConc 4 l J)) * K1R J l := by
    unfold K1R; push_cast; field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (K1R_nonneg hJ.le l)
  exact mul_le_mul hM hR hR0 (by unfold m2R; positivity)

/-- rr(l+1)/rr(l) ≤ ((A+1)/A)² for l ≥ A ≥ 1 -/
theorem rrR_ratio {A l : ℕ} {Jl : ℝ} (hJl : 0 < Jl) (hA : 1 ≤ A) (hl : A ≤ l) : rrR Jl (l + 1) ≤ rqR A * rrR Jl l := by
  unfold rrR rqR
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hl' : (A : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  have hb : ((l : ℝ) + 1) / Jl + 1 ≤ ((A : ℝ) + 1) / (A : ℝ) * ((l : ℝ) / Jl + 1) := by
    rw [div_add_one hJl.ne', div_add_one hJl.ne', div_mul_div_comm, div_le_div_iff₀ hJl (by positivity)]
    nlinarith
  have h0 : 0 ≤ ((l : ℝ) + 1) / Jl + 1 := by positivity
  calc (((l : ℝ) + 1) / Jl + 1) ^ 2 ≤ (((A : ℝ) + 1) / (A : ℝ) * ((l : ℝ) / Jl + 1)) ^ 2 := pow_le_pow_left₀ h0 hb 2
    _ = ((A : ℝ) + 1) / (A : ℝ) * (((A : ℝ) + 1) / (A : ℝ)) * ((l : ℝ) / Jl + 1) ^ 2 := by ring

theorem rrK3_ratio {A l : ℕ} {J Jh Jl : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl : 0 < Jl) (hA : 1 ≤ A) (hl : A ≤ l) :
    rrR Jl (l + 1) * K3R J (l + 1) ≤ (rqR A * m2R A * krR A Jh * krR A Jh * krR A Jh) * (rrR Jl l * K3R J l) := by
  have h1 := rrR_ratio (Jl := Jl) hJl hA hl
  have h2 := K3R_ratio (A := A) hJ hJJ hl
  have p1 := rrR_nonneg Jl (l + 1)
  have p2 := K3R_nonneg hJ.le (l + 1)
  have p3 := rrR_nonneg Jl l
  have p4 := K3R_nonneg hJ.le l
  have hq : 0 ≤ m2R A * krR A Jh * krR A Jh * krR A Jh := by
    unfold m2R krR; have : 0 ≤ Jh := by linarith
    positivity
  calc rrR Jl (l + 1) * K3R J (l + 1) ≤ (rqR A * rrR Jl l) * ((m2R A * krR A Jh * krR A Jh * krR A Jh) * K3R J l) :=
        mul_le_mul h1 h2 p2 (mul_nonneg (by unfold rqR; positivity) (rrR_nonneg Jl l))
    _ = _ := by ring

theorem rrK1_ratio {A l : ℕ} {J Jh Jl : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl : 0 < Jl) (hA : 1 ≤ A) (hl : A ≤ l) :
    rrR Jl (l + 1) * K1R J (l + 1) ≤ (rqR A * m2R A * krR A Jh) * (rrR Jl l * K1R J l) := by
  have h1 := rrR_ratio (Jl := Jl) hJl hA hl
  have h2 := K1R_ratio (A := A) hJ hJJ hl
  have p2 := K1R_nonneg hJ.le (l + 1)
  calc rrR Jl (l + 1) * K1R J (l + 1) ≤ (rqR A * rrR Jl l) * ((m2R A * krR A Jh) * K1R J l) :=
        mul_le_mul h1 h2 p2 (mul_nonneg (by unfold rqR; positivity) (rrR_nonneg Jl l))
    _ = _ := by ring

end G2Num.L5
