/-
G2NumX.PairsEnc (kernel-only; the request of 2026-11-28): the abstract enclosure of a Bessel datum, independent of the
checker's integer arithmetic. Termwise bounds lo m ≤ t_m ≤ up m below the cut-off M, a bound tM ≥ t_M and a ratio bound
r_M ≤ rM < 1 give Σ lo ≤ besselDatum ≤ Σ up + tM/(1 - rM) (G2NumX.PairsSer: sum_le_besselDatum, besselDatum_le), hence
A/2^512 ≤ besselDatum ≤ B/2^512 whenever the scaled integers A, B bracket these sums.
-/
import G2NumX.PairsSer

set_option autoImplicit false

noncomputable section

namespace G2Num.PairsB

open Finset

/-- ★ (d) the abstract enclosure of the Bessel datum of entry i at scale 2^512 -/
theorem encl_of_bounds (model i : ℕ) {J : ℝ} (hJ : 0 ≤ J) (hi : model = 3 ∨ 1 ≤ i) (M : ℕ) (lo up : ℕ → ℝ)
    (tM rM : ℝ) (A B : ℤ) (hlo : ∀ m < M, lo m ≤ bt model i J m) (hup : ∀ m < M, bt model i J m ≤ up m)
    (ht : bt model i J M ≤ tM) (hr : br model i J M ≤ rM) (hr1 : rM < 1)
    (hA : (A : ℝ) / 2 ^ 512 ≤ ∑ m ∈ Finset.range M, lo m)
    (hB : ∑ m ∈ Finset.range M, up m + tM / (1 - rM) ≤ (B : ℝ) / 2 ^ 512) :
    (A : ℝ) / 2 ^ 512 ≤ G2Num.Link.besselDatum model i J ∧ G2Num.Link.besselDatum model i J ≤ (B : ℝ) / 2 ^ 512 := by
  have hsl : ∑ m ∈ Finset.range M, lo m ≤ ∑ m ∈ Finset.range M, bt model i J m :=
    Finset.sum_le_sum fun m hm => hlo m (Finset.mem_range.mp hm)
  have hsu : ∑ m ∈ Finset.range M, bt model i J m ≤ ∑ m ∈ Finset.range M, up m :=
    Finset.sum_le_sum fun m hm => hup m (Finset.mem_range.mp hm)
  have hbr1 : br model i J M < 1 := lt_of_le_of_lt hr hr1
  have hbt0 : 0 ≤ bt model i J M := bt_nonneg model i hJ M
  have hD1 : 0 < 1 - rM := by linarith
  have hD2 : 1 - rM ≤ 1 - br model i J M := by linarith
  have htail : bt model i J M / (1 - br model i J M) ≤ tM / (1 - rM) :=
    calc bt model i J M / (1 - br model i J M) ≤ tM / (1 - br model i J M) :=
          div_le_div_of_nonneg_right ht (by linarith)
      _ ≤ tM / (1 - rM) := div_le_div_of_nonneg_left (hbt0.trans ht) hD1 hD2
  refine ⟨hA.trans (hsl.trans (sum_le_besselDatum model i hJ hi M)), ?_⟩
  calc G2Num.Link.besselDatum model i J
      ≤ ∑ m ∈ Finset.range M, bt model i J m + bt model i J M / (1 - br model i J M) :=
        besselDatum_le model i hJ hi M hbr1
    _ ≤ ∑ m ∈ Finset.range M, up m + tM / (1 - rM) := add_le_add hsu htail
    _ ≤ (B : ℝ) / 2 ^ 512 := hB

end G2Num.PairsB
