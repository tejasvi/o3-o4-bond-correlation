/- generated (mode s4c2s3c) from SparseSoundS4ce.lean 03b6a9d8 -/
/- generated (mode f5c2s4c) from SparseSound5ce.lean e2532bad -/
/-
G2Num.SparseSoundS3ce (kernel-only; L4.3 rest for core 5c, fifth part): the factor assembly assembleF. Each factor entry e sums,
over its tuples q, the multiplicity g_q times the class value κ (class ci q, center (-1)^kn (k1 2^26 + k0), radius kr) times the
weight w (label lab q, enclosed by [wlo, whi]); the limb products are exact, one outward rounding per entry.
mem_assembleF: the assembled factor encloses these sums at its CSR positions.
-/
import G2Num.SparseSoundS3cd

namespace G2Num.PilotS3c

/-- the tuples of entry e -/
def tupEnts (T : Tup) (e : ℕ) : List ℕ := List.range' T.tptr[e]! (T.tptr[e + 1]! - T.tptr[e]!)

/-- multiplicity and class of tuple q (as assembleF reads them) -/
def tupG (T : Tup) (q : ℕ) : ℕ := if T.gmul.size > 0 then T.gmul[q]! else 1
def tupC (T : Tup) (off q : ℕ) : ℕ := if T.cls.size > 0 then T.cls[q]! else off + q

/-- the signed center of class i, scale 2^P -/
def clsCen (S : Struct) (i : ℕ) : ℤ := if S.kn[i]! then -((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ) else ((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ)

/-- the weight limb arrays (as assembleF builds them) -/
def wl1 (wlo whi : Array ℤ) : Array ℕ := (List.map (fun l => (cenI wlo[l]! whi[l]!).natAbs / B26) (List.range' 0 wlo.size)).toArray
def wl0 (wlo whi : Array ℤ) : Array ℕ := (List.map (fun l => (cenI wlo[l]! whi[l]!).natAbs % B26) (List.range' 0 wlo.size)).toArray
def wln (wlo whi : Array ℤ) : Array Bool := (List.map (fun l => decide (cenI wlo[l]! whi[l]! < 0)) (List.range' 0 wlo.size)).toArray
def wla (wlo whi : Array ℤ) : Array ℕ := (List.map (fun l => (cenI wlo[l]! whi[l]!).natAbs) (List.range' 0 wlo.size)).toArray
def wlr (wlo whi : Array ℤ) : Array ℕ := (List.map (fun l => (whi[l]! - cenI wlo[l]! whi[l]!).toNat) (List.range' 0 wlo.size)).toArray

/-- one tuple step of assembleF -/
def asmStep (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (q : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if (S.kn[if T.cls.size > 0 then T.cls[q]! else off + q]! != (wln wlo whi)[T.lab[q]!]!) = true then
    (s.1, s.2.1, s.2.2.1,
      s.2.2.2.1 + (if T.gmul.size > 0 then T.gmul[q]! else 1) * (S.k1[if T.cls.size > 0 then T.cls[q]! else off + q]! *
        (wl1 wlo whi)[T.lab[q]!]!),
      s.2.2.2.2.1 + (if T.gmul.size > 0 then T.gmul[q]! else 1) * (S.k1[if T.cls.size > 0 then T.cls[q]! else off + q]! *
        (wl0 wlo whi)[T.lab[q]!]! + S.k0[if T.cls.size > 0 then T.cls[q]! else off + q]! * (wl1 wlo whi)[T.lab[q]!]!),
      s.2.2.2.2.2.1 + (if T.gmul.size > 0 then T.gmul[q]! else 1) * (S.k0[if T.cls.size > 0 then T.cls[q]! else off + q]! *
        (wl0 wlo whi)[T.lab[q]!]!),
      s.2.2.2.2.2.2 + (if T.gmul.size > 0 then T.gmul[q]! else 1) *
        ((S.k1[if T.cls.size > 0 then T.cls[q]! else off + q]! * B26 + S.k0[if T.cls.size > 0 then T.cls[q]! else off + q]!) *
          (wlr wlo whi)[T.lab[q]!]! + S.kr[if T.cls.size > 0 then T.cls[q]! else off + q]! *
          ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!)))
  else
    (s.1 + (if T.gmul.size > 0 then T.gmul[q]! else 1) * (S.k1[if T.cls.size > 0 then T.cls[q]! else off + q]! *
        (wl1 wlo whi)[T.lab[q]!]!),
      s.2.1 + (if T.gmul.size > 0 then T.gmul[q]! else 1) * (S.k1[if T.cls.size > 0 then T.cls[q]! else off + q]! *
        (wl0 wlo whi)[T.lab[q]!]! + S.k0[if T.cls.size > 0 then T.cls[q]! else off + q]! * (wl1 wlo whi)[T.lab[q]!]!),
      s.2.2.1 + (if T.gmul.size > 0 then T.gmul[q]! else 1) * (S.k0[if T.cls.size > 0 then T.cls[q]! else off + q]! *
        (wl0 wlo whi)[T.lab[q]!]!),
      s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
      s.2.2.2.2.2.2 + (if T.gmul.size > 0 then T.gmul[q]! else 1) *
        ((S.k1[if T.cls.size > 0 then T.cls[q]! else off + q]! * B26 + S.k0[if T.cls.size > 0 then T.cls[q]! else off + q]!) *
          (wlr wlo whi)[T.lab[q]!]! + S.kr[if T.cls.size > 0 then T.cls[q]! else off + q]! *
          ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!)))

/-- the accumulators of entry e -/
def asmAcc (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) (e : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  List.foldl (asmStep T S off wlo whi) (0, 0, 0, 0, 0, 0, 0) (tupEnts T e)

theorem assembleF_spec (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) : assembleF T S off wlo whi =
    ⟨T.nr, T.indptr, T.indices,
      (List.map (fun e => fdP (accC (asmAcc T S off wlo whi e) - accR (asmAcc T S off wlo whi e)))
        (List.range' 0 T.indices.size)).toArray,
      (List.map (fun e => cdP (accC (asmAcc T S off wlo whi e) + accR (asmAcc T S off wlo whi e)))
        (List.range' 0 T.indices.size)).toArray⟩ := by
  simp only [assembleF, Id.run, Array.mkEmpty_eq, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, ite_yield7]
  rw [foldl_quint]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append, List.forIn_pure_yield_eq_foldl, map_pure]
  rw [foldl_pair]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

end G2Num.PilotS3c
