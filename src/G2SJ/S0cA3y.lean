/- generated from G2SJ.S0cA e8e05fb8 -/
/-
G2SJ.S0cA (kernel-only): the generic CSR algebra of S0c. The (r, c) entry `ent` of a CSR factor; a row sum regrouped
by columns (`regroup`); a CSR row against a unit vector (`csr_es_inner`); the column sum of the transposed pair (LimbCol.colSum,
the sum that zaCol encloses) is the (r, s) entry of the product A2 A1 of the untransposed factors (`colSum_eq`, from the
row-sum identities of mem_transposeF); interval vectors from a slice and from the rounded zaCol blocks; the limb family of an
array of mid-radius factors (lfamOf) encloses what the factors enclose (`lfam_mem`).
-/
import G2SJ.Stage3by
import G2Num.TransposeSoundS3c
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S0c

open G2Num.PilotS3c

/-- the (r, c) entry of a CSR factor with entry values a -/
def ent (F : Fac) (a : ℕ → ℝ) (r c : ℕ) : ℝ := ((rowEnts F.indptr r).map (fun e => if F.indices[e]! = c then a e else 0)).sum

theorem sum_range'_ind (nc c : ℕ) (hc : c < nc) (v : ℝ) (φ : ℕ → ℝ) :
    ((List.range' 0 nc).map (fun g => (if c = g then v else 0) * φ g)).sum = v * φ c := by
  rw [list_sum_range'_Ico, zero_add]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hc⟩)]

theorem sum_range'_ind' (nc c : ℕ) (hc : c < nc) (φ : ℕ → ℝ) :
    ((List.range' 0 nc).map (fun g => φ g * (if g = c then 1 else 0))).sum = φ c := by
  rw [list_sum_range'_Ico, zero_add]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hc⟩)]

theorem regroup (R : List ℕ) (ix : Array ℕ) (a φ : ℕ → ℝ) (nc : ℕ) (h : ∀ e ∈ R, ix[e]! < nc) :
    (R.map (fun e => a e * φ ix[e]!)).sum =
      ((List.range' 0 nc).map (fun g => (R.map (fun e => if ix[e]! = g then a e else 0)).sum * φ g)).sum := by
  induction R with
  | nil => simp
  | cons e R ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [List.sum_map_add, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')),
      sum_range'_ind nc _ (h e (List.mem_cons_self ..)) (a e) φ]

theorem csr_es_inner (p ix : Array ℕ) (a d : ℕ → ℝ) (s g : ℕ) :
    csrRow p ix a (fun s' => d s' * (if s' = s then 1 else 0)) g =
      d s * ((rowEnts p g).map (fun e => if ix[e]! = s then a e else 0)).sum := by
  simp only [csrRow]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left (fun e _ => ?_)
  by_cases h : ix[e]! = s
  · rw [if_pos h, if_pos h, h]; ring
  · rw [if_neg h, if_neg h]; ring

theorem ents_eq (ip : Array ℕ) (i : ℕ) : G2S4a.LimbCol.ents ip i = rowEnts ip i := rfl

theorem ents_lt {F : Fac} {nc r e : ℕ} (hwf : F.WF nc) (hr : r < F.nr) (he : e ∈ rowEnts F.indptr r) :
    e < F.indices.size := by
  unfold rowEnts at he
  have hm := (mem_range'_iff.mp he).2
  have h1 : F.indptr[r]! ≤ F.indptr[r + 1]! := indptr_le hwf (by omega) (by omega)
  have h2 : F.indptr[r + 1]! ≤ F.indptr[F.nr]! := indptr_le hwf (by omega) le_rfl
  have h3 := hwf.2.2.2.1
  omega

/-- the column sum of the transposed pair is the (r, s) entry of A2 A1 -/
theorem colSum_eq (F1 F2 : Fac) (a1 a2 aT1 aT2 : ℕ → ℝ) (n nH s : ℕ)
    (hT1 : ∀ j < n, ∀ ξ : ℕ → ℝ, csrRow (transposeF F1 n).indptr (transposeF F1 n).indices aT1 ξ j =
      ((List.range' 0 F1.nr).map (fun r => ent F1 a1 r j * ξ r)).sum)
    (hT2 : ∀ j < nH, ∀ ξ : ℕ → ℝ, csrRow (transposeF F2 nH).indptr (transposeF F2 nH).indices aT2 ξ j =
      ((List.range' 0 F2.nr).map (fun r => ent F2 a2 r j * ξ r)).sum)
    (hcol1 : ∀ e ∈ rowEnts (transposeF F1 n).indptr s, (transposeF F1 n).indices[e]! < nH)
    (hs : s < n) (r : ℕ) (hr : r < F2.nr) :
    G2S4a.LimbCol.colSum (transposeF F1 n).indptr (transposeF F1 n).indices (transposeF F2 nH).indptr
        (transposeF F2 nH).indices s r (fun e1 e2 => aT2 e2 * aT1 e1) =
      ((List.range' 0 F1.nr).map (fun g => ent F1 a1 g s * ent F2 a2 r g)).sum := by
  have hB : ∀ g < nH, ((rowEnts (transposeF F2 nH).indptr g).map (fun e2 =>
      if (transposeF F2 nH).indices[e2]! = r then aT2 e2 else 0)).sum = ent F2 a2 r g := by
    intro g hg
    have h := hT2 g hg (fun x => if x = r then 1 else 0)
    rw [sum_range'_ind' F2.nr r hr (fun r' => ent F2 a2 r' g)] at h
    rw [← h]
    simp only [csrRow]
    congr 1
    refine List.map_congr_left (fun e _ => ?_)
    by_cases hx : (transposeF F2 nH).indices[e]! = r
    · rw [if_pos hx, if_pos hx, mul_one]
    · rw [if_neg hx, if_neg hx, mul_zero]
  unfold G2S4a.LimbCol.colSum
  simp only [ents_eq]
  have hA : ∀ e1 ∈ rowEnts (transposeF F1 n).indptr s,
      ((rowEnts (transposeF F2 nH).indptr (transposeF F1 n).indices[e1]!).map (fun e2 =>
        if (transposeF F2 nH).indices[e2]! = r then aT2 e2 * aT1 e1 else 0)).sum =
        aT1 e1 * ent F2 a2 r (transposeF F1 n).indices[e1]! := by
    intro e1 he1
    rw [← hB _ (hcol1 e1 he1), ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left (fun e2 _ => ?_)
    by_cases hx : (transposeF F2 nH).indices[e2]! = r
    · rw [if_pos hx, if_pos hx]; ring
    · rw [if_neg hx, if_neg hx, mul_zero]
  rw [List.map_congr_left hA]
  have h1 := hT1 s hs (fun g => ent F2 a2 r g)
  simp only [csrRow] at h1
  rw [h1]

/-- interval vector of the slice [s, n) -/
theorem sliceV_mem {v : IVec} {n : ℕ} {x : ℕ → ℝ} (hv : v.Mem n x) (s : ℕ) :
    (sliceV v s n).Mem (n - s) (fun i0 => x (s + i0)) := by
  obtain ⟨h1, h2, h3⟩ := hv
  unfold sliceV
  refine ⟨by simp [h1], by simp [h2], fun i0 hi0 => ?_⟩
  have hl : s + i0 < v.lo.size := by omega
  have hh : s + i0 < v.hi.size := by omega
  rw [getElem!_pos (v.lo.extract s n) i0 (by simp [h1]; omega), getElem!_pos (v.hi.extract s n) i0 (by simp [h2]; omega),
    Array.getElem_extract, Array.getElem_extract, ← getElem!_pos v.lo (s + i0) hl, ← getElem!_pos v.hi (s + i0) hh]
  exact h3 (s + i0) (by omega)

/-- interval vector of rounded blocks -/
theorem zvec_mem (len : ℕ) (lo hi : ℕ → ℤ) (x : ℕ → ℝ)
    (h : ∀ i0 < len, (lo i0 : ℝ) ≤ x i0 * 2 ^ P ∧ x i0 * 2 ^ P ≤ (hi i0 : ℝ)) :
    (⟨((List.range len).map lo).toArray, ((List.range len).map hi).toArray⟩ : IVec).Mem len x := by
  refine ⟨by simp, by simp, fun i0 hi0 => ?_⟩
  rw [getElem!_pos _ i0 (by simpa using hi0), getElem!_pos _ i0 (by simpa using hi0)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  exact h i0 hi0

/-- the limb family of an array of mid-radius factors encloses what the factors enclose -/
theorem lfam_mem {A : Array FacM} {o e : ℕ} {a : ℕ → ℝ} (hM : (A[o]!).MemM a) (he : e < (A[o]!).indices.size) :
    (lfamOf A).Mem P o e (a e) := by
  obtain ⟨h1, h2⟩ := hM e he
  refine ⟨?_, h2⟩
  show (A[o]!).ca[e]! = (A[o]!).c1[e]! * 2 ^ 26 + (A[o]!).c0[e]!
  rw [h1]
  rfl

end G2Num.CertSJ3Y.S0c
