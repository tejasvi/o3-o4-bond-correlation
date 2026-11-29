/- generated (mode s4c2s3c) from SparseSoundS4cb.lean b8bc8ddf -/
/- generated (mode f5c2s4c) from SparseSound5cb.lean 96eaf964 -/
/-
G2Num.SparseSoundS3cb (kernel-only; L4.3 rest for core 5c, second part): the exact limb product matvecM. csrRow F a ξ r is the row
sum of the CSR matrix with entries a over the entries e of row r (List.range' over [indptr r, indptr (r + 1))).
mem_matvecM: a limb enclosure of the entries and an enclosure of the vector give an enclosure of every row sum.
-/
import G2Num.SparseSoundS3c

namespace G2Num.PilotS3c

/-- the entries of row r -/
def rowEnts (indptr : Array ℕ) (r : ℕ) : List ℕ := List.range' indptr[r]! (indptr[r + 1]! - indptr[r]!)

/-- the CSR row sum with entries a and vector ξ -/
noncomputable def csrRow (indptr indices : Array ℕ) (a ξ : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((rowEnts indptr r).map (fun e => a e * ξ indices[e]!)).sum

/-- the limb arrays of a vector (as matvecM builds them) -/
def xl1 (x : IVec) : Array ℕ := (List.map (fun j => (cenI x.lo[j]! x.hi[j]!).natAbs / B26) (List.range' 0 x.size)).toArray
def xl0 (x : IVec) : Array ℕ := (List.map (fun j => (cenI x.lo[j]! x.hi[j]!).natAbs % B26) (List.range' 0 x.size)).toArray
def xln (x : IVec) : Array Bool := (List.map (fun j => decide (cenI x.lo[j]! x.hi[j]! < 0)) (List.range' 0 x.size)).toArray
def xla (x : IVec) : Array ℕ := (List.map (fun j => (cenI x.lo[j]! x.hi[j]!).natAbs) (List.range' 0 x.size)).toArray
def xlr (x : IVec) : Array ℕ := (List.map (fun j => (x.hi[j]! - cenI x.lo[j]! x.hi[j]!).toNat) (List.range' 0 x.size)).toArray

/-- one step of the entry loop of matvecM (the accumulators p2 p1 p0 n2 n1 n0 R) -/
def mvStep (F : FacM) (x : IVec) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (e : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if (F.neg[e]! != (xln x)[F.indices[e]!]!) = true then
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1 + F.c1[e]! * (xl1 x)[F.indices[e]!]!,
      s.2.2.2.2.1 + (F.c1[e]! * (xl0 x)[F.indices[e]!]! + F.c0[e]! * (xl1 x)[F.indices[e]!]!),
      s.2.2.2.2.2.1 + F.c0[e]! * (xl0 x)[F.indices[e]!]!,
      s.2.2.2.2.2.2 + F.ca[e]! * (xlr x)[F.indices[e]!]! + F.r[e]! * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!))
  else
    (s.1 + F.c1[e]! * (xl1 x)[F.indices[e]!]!,
      s.2.1 + (F.c1[e]! * (xl0 x)[F.indices[e]!]! + F.c0[e]! * (xl1 x)[F.indices[e]!]!),
      s.2.2.1 + F.c0[e]! * (xl0 x)[F.indices[e]!]!, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
      s.2.2.2.2.2.2 + F.ca[e]! * (xlr x)[F.indices[e]!]! + F.r[e]! * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!))

/-- the row accumulators after the entry loop -/
def mvAcc (F : FacM) (x : IVec) (r : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  List.foldl (mvStep F x) (0, 0, 0, 0, 0, 0, 0) (rowEnts F.indptr r)

/-- the signed center sum C and the radius R of an accumulator -/
def accC (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ :=
  ((s.1 * B52 + s.2.1 * B26 + s.2.2.1 : ℕ) : ℤ) - ((s.2.2.2.1 * B52 + s.2.2.2.2.1 * B26 + s.2.2.2.2.2.1 : ℕ) : ℤ)
def accR (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ := (s.2.2.2.2.2.2 : ℤ)

theorem ite_yield7 (c : Prop) [Decidable c] (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem matvecM_spec (F : FacM) (x : IVec) : matvecM F x =
    ⟨(List.map (fun r => fdP (accC (mvAcc F x r) - accR (mvAcc F x r))) (List.range' 0 F.nr)).toArray,
      (List.map (fun r => cdP (accC (mvAcc F x r) + accR (mvAcc F x r))) (List.range' 0 F.nr)).toArray⟩ := by
  simp only [matvecM, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, ite_yield7]
  rw [foldl_quint]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append, List.forIn_pure_yield_eq_foldl, map_pure]
  rw [foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

end G2Num.PilotS3c
