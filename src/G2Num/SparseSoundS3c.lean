/- generated (mode s4c2s3c) from SparseSoundS4c.lean 6b542d24 -/
/- generated (mode f5c2s4c) from SparseSound5c.lean bc221903 -/
/-
G2Num.SparseSoundS3c (kernel-only; L4.3 rest for core 5c, first part): sparse factors. Fac.Mem F a: the CSR entries enclose the
reals a (scale 2^P); FacM.MemM F a: the mid-radius limb form encloses them (|c| = c1 2^26 + c0, |a 2^P - c| ≤ r with c the signed
center). mem_toFacM: toFacM turns an enclosure into a limb enclosure on the same CSR pattern.
-/
import G2Num.VTSoundS3cc

namespace G2Num.PilotS3c

/-- F encloses the entries a at its CSR positions, scale 2^P -/
def Fac.Mem (F : Fac) (a : ℕ → ℝ) : Prop :=
  ∀ e < F.indices.size, (F.dlo[e]! : ℝ) ≤ a e * 2 ^ P ∧ a e * 2 ^ P ≤ (F.dhi[e]! : ℝ)

/-- the signed center of a limb entry -/
def FacM.cen (F : FacM) (e : ℕ) : ℤ := if F.neg[e]! then -(F.ca[e]! : ℤ) else (F.ca[e]! : ℤ)

/-- the limb form encloses the entries a: |c| = c1 2^26 + c0 and |a 2^P - c| ≤ r at every CSR position -/
def FacM.MemM (F : FacM) (a : ℕ → ℝ) : Prop :=
  ∀ e < F.indices.size, F.ca[e]! = F.c1[e]! * B26 + F.c0[e]! ∧ |a e * 2 ^ P - (F.cen e : ℝ)| ≤ (F.r[e]! : ℝ)

theorem foldl_quint {α1 α2 α3 α4 α5 : Type} (f1 : ℕ → α1) (f2 : ℕ → α2) (f3 : ℕ → α3) (f4 : ℕ → α4) (f5 : ℕ → α5)
    (l : List ℕ) (A1 : Array α1) (A2 : Array α2) (A3 : Array α3) (A4 : Array α4) (A5 : Array α5) :
    List.foldl (fun b a => (b.1.push (f1 a), b.2.1.push (f2 a), b.2.2.1.push (f3 a), b.2.2.2.1.push (f4 a),
      b.2.2.2.2.push (f5 a))) (A1, A2, A3, A4, A5) l =
    (List.foldl (fun b a => b.push (f1 a)) A1 l, List.foldl (fun b a => b.push (f2 a)) A2 l,
      List.foldl (fun b a => b.push (f3 a)) A3 l, List.foldl (fun b a => b.push (f4 a)) A4 l,
      List.foldl (fun b a => b.push (f5 a)) A5 l) := by
  induction l generalizing A1 A2 A3 A4 A5 with
  | nil => rfl
  | cons x xs ih => exact ih _ _ _ _ _

/-- the center of an interval, fdiv (lo + hi) 2 -/
def cenI (lo hi : ℤ) : ℤ := fdiv (lo + hi) 2

/-- the limb arrays of toFacM as list maps -/
theorem toFacM_spec (F : Fac) : toFacM F = ⟨F.nr, F.indptr, F.indices,
    (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs / B26) (List.range' 0 F.indices.size)).toArray,
    (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs % B26) (List.range' 0 F.indices.size)).toArray,
    (List.map (fun e => decide (cenI F.dlo[e]! F.dhi[e]! < 0)) (List.range' 0 F.indices.size)).toArray,
    (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs) (List.range' 0 F.indices.size)).toArray,
    (List.map (fun e => (F.dhi[e]! - cenI F.dlo[e]! F.dhi[e]!).toNat) (List.range' 0 F.indices.size)).toArray⟩ := by
  simp only [toFacM, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rw [foldl_quint]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

/-- an interval member lies within the radius hi - c of the center c = ⌊(lo + hi)/2⌋ -/
theorem near_cen {lo hi : ℤ} {y : ℝ} (h1 : (lo : ℝ) ≤ y) (h2 : y ≤ (hi : ℝ)) :
    |y - (cenI lo hi : ℝ)| ≤ (((hi - cenI lo hi).toNat : ℕ) : ℝ) ∧ 0 ≤ hi - cenI lo hi := by
  have hc := fdiv_le (lo + hi) 2 (by norm_num)
  have hc2 : (lo + hi : ℝ) / 2 - 1 < ((fdiv (lo + hi) 2 : ℤ) : ℝ) := by
    unfold fdiv
    have h := Int.lt_ediv_add_one_mul_self (lo + hi) (by norm_num : (0 : ℤ) < 2)
    have h' : ((lo + hi : ℤ) : ℝ) < (((lo + hi) / 2 + 1) * 2 : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  push_cast at hc
  have hlh : (lo : ℝ) ≤ hi := le_trans h1 h2
  have hnn : 0 ≤ hi - cenI lo hi := by
    have : ((cenI lo hi : ℤ) : ℝ) ≤ hi := by unfold cenI; linarith
    exact_mod_cast (sub_nonneg.mpr (by exact_mod_cast this))
  refine ⟨?_, hnn⟩
  have e : (((hi - cenI lo hi).toNat : ℕ) : ℝ) = (hi : ℝ) - (cenI lo hi : ℝ) := by
    have : (((hi - cenI lo hi).toNat : ℕ) : ℤ) = hi - cenI lo hi := Int.toNat_of_nonneg hnn
    have e2 : (((hi - cenI lo hi).toNat : ℕ) : ℝ) = ((hi - cenI lo hi : ℤ) : ℝ) := by exact_mod_cast this
    rw [e2]; push_cast; ring
  rw [e]
  unfold cenI
  rw [abs_le]
  constructor <;> linarith

theorem mem_toFacM {F : Fac} {a : ℕ → ℝ} (hF : F.Mem a) : (toFacM F).MemM a := by
  rw [toFacM_spec]
  intro e he
  have hc1 := getElem!_map_range' (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs / B26) he
  have hc0 := getElem!_map_range' (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs % B26) he
  have hng := getElem!_map_range' (fun e => decide (cenI F.dlo[e]! F.dhi[e]! < 0)) he
  have hca := getElem!_map_range' (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs) he
  have hr := getElem!_map_range' (fun e => (F.dhi[e]! - cenI F.dlo[e]! F.dhi[e]!).toNat) he
  refine ⟨?_, ?_⟩
  · show (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs) (List.range' 0 F.indices.size)).toArray[e]! =
      (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs / B26) (List.range' 0 F.indices.size)).toArray[e]! * B26 +
        (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs % B26) (List.range' 0 F.indices.size)).toArray[e]!
    rw [hca, hc1, hc0]
    exact (Nat.div_add_mod' _ _).symm
  · obtain ⟨l, r⟩ := hF e he
    obtain ⟨k, _⟩ := near_cen l r
    have hcen : (FacM.cen ⟨F.nr, F.indptr, F.indices,
        (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs / B26) (List.range' 0 F.indices.size)).toArray,
        (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs % B26) (List.range' 0 F.indices.size)).toArray,
        (List.map (fun e => decide (cenI F.dlo[e]! F.dhi[e]! < 0)) (List.range' 0 F.indices.size)).toArray,
        (List.map (fun e => (cenI F.dlo[e]! F.dhi[e]!).natAbs) (List.range' 0 F.indices.size)).toArray,
        (List.map (fun e => (F.dhi[e]! - cenI F.dlo[e]! F.dhi[e]!).toNat) (List.range' 0 F.indices.size)).toArray⟩ e : ℤ) =
        cenI F.dlo[e]! F.dhi[e]! := by
      unfold FacM.cen
      dsimp only
      rw [hng, hca]
      by_cases hneg : cenI F.dlo[e]! F.dhi[e]! < 0
      · simp only [hneg, decide_true, if_true]
        rw [Int.natCast_natAbs, abs_of_neg hneg]; ring
      · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
        rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
    show |a e * 2 ^ P - ((FacM.cen _ e : ℤ) : ℝ)| ≤
      (((List.map (fun e => (F.dhi[e]! - cenI F.dlo[e]! F.dhi[e]!).toNat) (List.range' 0 F.indices.size)).toArray[e]! : ℕ) : ℝ)
    rw [hcen, hr]
    exact k

end G2Num.PilotS3c
