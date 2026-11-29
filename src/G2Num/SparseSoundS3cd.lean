/- generated (mode s4c2s3c) from SparseSoundS4cd.lean dce76065 -/
/- generated (mode f5c2s4c) from SparseSound5cd.lean 6683a139 -/
/-
G2Num.SparseSoundS3cd (kernel-only; L4.3 rest for core 5c, fourth part): mem_matvecM. The fold of the entry loop (mv_fold), the
limb facts of the vector (xcen = the interval center, |c| = x1 2^26 + x0, the radius), the entrywise bound
|a 2^P · ξ 2^P - c_a c_x| ≤ |c_a| r_x + r_a (|c_x| + r_x), and the row enclosure with one outward rounding.
-/
import G2Num.SparseSoundS3cc

namespace G2Num.PilotS3c

theorem cast_sum_map (E : List ℕ) (f : ℕ → ℤ) : (((E.map f).sum : ℤ) : ℝ) = (E.map (fun e => (f e : ℝ))).sum := by
  induction E with
  | nil => simp
  | cons e E ih => simp [ih]

theorem list_sum_near {E : List ℕ} {f g h : ℕ → ℝ} (hb : ∀ e ∈ E, |f e - g e| ≤ h e) :
    |(E.map f).sum - (E.map g).sum| ≤ (E.map h).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hb e (List.mem_cons_self ..)
    have h2 := ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))
    calc |f e + (E.map f).sum - (g e + (E.map g).sum)| = |(f e - g e) + ((E.map f).sum - (E.map g).sum)| := by
          congr 1; ring
      _ ≤ |f e - g e| + |(E.map f).sum - (E.map g).sum| := abs_add_le _ _
      _ ≤ h e + (E.map h).sum := add_le_add h1 h2

theorem mv_fold (F : FacM) (x : IVec) (E : List ℕ) (hca : ∀ e ∈ E, F.ca[e]! = F.c1[e]! * B26 + F.c0[e]!)
    (hxa : ∀ e ∈ E, (xla x)[F.indices[e]!]! = (xl1 x)[F.indices[e]!]! * B26 + (xl0 x)[F.indices[e]!]!) :
    ∀ s, accC (List.foldl (mvStep F x) s E) = accC s + (E.map (fun e => F.cen e * xcen x F.indices[e]!)).sum ∧
      accR (List.foldl (mvStep F x) s E) = accR s + (E.map (fun e => ((F.ca[e]! * (xlr x)[F.indices[e]!]! +
        F.r[e]! * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!) : ℕ) : ℤ))).sum := by
  induction E with
  | nil => intro s; simp
  | cons e E ih =>
    intro s
    have h1 := mvStep_acc F x s e (hca e (List.mem_cons_self ..)) (hxa e (List.mem_cons_self ..))
    have h2 := ih (fun e' he' => hca e' (List.mem_cons_of_mem _ he')) (fun e' he' => hxa e' (List.mem_cons_of_mem _ he'))
      (mvStep F x s e)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    constructor
    · rw [h2.1, h1.1]; ring
    · rw [h2.2, h1.2]; ring

theorem mem_matvecM {F : FacM} {a : ℕ → ℝ} (hF : F.MemM a) {x : IVec} {n : ℕ} {ξ : ℕ → ℝ} (hx : x.Mem n ξ)
    (hwf : ∀ r < F.nr, ∀ e ∈ rowEnts F.indptr r, e < F.indices.size ∧ F.indices[e]! < n) :
    (matvecM F x).Mem F.nr (csrRow F.indptr F.indices a ξ) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hxs : x.size = n := hx1
  -- the limb facts of x at j < n
  have hj : ∀ j < n, (xla x)[j]! = (xl1 x)[j]! * B26 + (xl0 x)[j]! ∧ xcen x j = cenI x.lo[j]! x.hi[j]! ∧
      (xla x)[j]! = (cenI x.lo[j]! x.hi[j]!).natAbs ∧ (xlr x)[j]! = (x.hi[j]! - cenI x.lo[j]! x.hi[j]!).toNat := by
    intro j hjn
    have hj' : j < x.size := by rw [hxs]; exact hjn
    have e1 : (xl1 x)[j]! = (cenI x.lo[j]! x.hi[j]!).natAbs / B26 := getElem!_map_range' _ hj'
    have e0 : (xl0 x)[j]! = (cenI x.lo[j]! x.hi[j]!).natAbs % B26 := getElem!_map_range' _ hj'
    have ea : (xla x)[j]! = (cenI x.lo[j]! x.hi[j]!).natAbs := getElem!_map_range' _ hj'
    have en : (xln x)[j]! = decide (cenI x.lo[j]! x.hi[j]! < 0) := getElem!_map_range' _ hj'
    have er : (xlr x)[j]! = (x.hi[j]! - cenI x.lo[j]! x.hi[j]!).toNat := getElem!_map_range' _ hj'
    refine ⟨by rw [ea, e1, e0]; exact (Nat.div_add_mod' _ _).symm, ?_, ea, er⟩
    unfold xcen
    rw [en, ea]
    by_cases hneg : cenI x.lo[j]! x.hi[j]! < 0
    · simp only [hneg, decide_true, if_true]
      rw [Int.natCast_natAbs, abs_of_neg hneg]; ring
    · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
      rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
  rw [matvecM_spec]
  refine ⟨size_map_range' _ _, size_map_range' _ _, fun r hr => ?_⟩
  rw [getElem!_map_range' _ hr, getElem!_map_range' _ hr]
  have hE := hwf r hr
  obtain ⟨hC, hR⟩ := mv_fold F x (rowEnts F.indptr r) (fun e he => (hF e (hE e he).1).1)
    (fun e he => (hj _ (hE e he).2).1) (0, 0, 0, 0, 0, 0, 0)
  have hC0 : accC ((0, 0, 0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) = 0 := by unfold accC; simp
  have hR0 : accR ((0, 0, 0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) = 0 := by unfold accR; simp
  rw [hC0, zero_add] at hC
  rw [hR0, zero_add] at hR
  -- the entrywise bound
  have hb : ∀ e ∈ rowEnts F.indptr r,
      |(a e * 2 ^ P) * (ξ F.indices[e]! * 2 ^ P) - ((F.cen e * xcen x F.indices[e]! : ℤ) : ℝ)| ≤
        (((F.ca[e]! * (xlr x)[F.indices[e]!]! + F.r[e]! * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!) : ℕ) : ℤ) : ℝ) := by
    intro e he
    obtain ⟨he1, he2⟩ := hE e he
    obtain ⟨_, hxc, hxa, hxr⟩ := hj _ he2
    obtain ⟨_, hae⟩ := hF e he1
    obtain ⟨l, rr⟩ := hx3 _ he2
    obtain ⟨knear, _⟩ := near_cen l rr
    rw [← hxr] at knear
    have hcen_abs : |(F.cen e : ℝ)| = (F.ca[e]! : ℝ) := by
      unfold FacM.cen
      split_ifs <;> simp
    have hY : |((xcen x F.indices[e]! : ℤ) : ℝ)| = ((xla x)[F.indices[e]!]! : ℝ) := by
      rw [hxc, hxa]; push_cast; simp
    rw [← hxc] at knear
    set A := a e * 2 ^ P
    set X := ξ F.indices[e]! * 2 ^ P
    set C := ((F.cen e : ℤ) : ℝ)
    set Y := ((xcen x F.indices[e]! : ℤ) : ℝ)
    have hX : |X| ≤ ((xla x)[F.indices[e]!]! : ℝ) + ((xlr x)[F.indices[e]!]! : ℝ) := by
      calc |X| = |Y + (X - Y)| := by ring_nf
        _ ≤ |Y| + |X - Y| := abs_add_le _ _
        _ ≤ _ := by rw [hY]; linarith
    have e1 : A * X - ((F.cen e * xcen x F.indices[e]! : ℤ) : ℝ) = (A - C) * X + C * (X - Y) := by push_cast; ring
    rw [e1]
    push_cast
    calc |(A - C) * X + C * (X - Y)| ≤ |(A - C) * X| + |C * (X - Y)| := abs_add_le _ _
      _ = |A - C| * |X| + |C| * |X - Y| := by rw [abs_mul (A - C) X, abs_mul C (X - Y)]
      _ ≤ (F.r[e]! : ℝ) * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!) + (F.ca[e]! : ℝ) * (xlr x)[F.indices[e]!]! := by
          rw [hcen_abs]
          exact add_le_add (mul_le_mul hae hX (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left knear (by positivity))
      _ = _ := by ring
  have hsum := list_sum_near hb
  have hPP : (0 : ℝ) < 2 ^ P := by positivity
  have eS : ((rowEnts F.indptr r).map (fun e => (a e * 2 ^ P) * (ξ F.indices[e]! * 2 ^ P))).sum =
      csrRow F.indptr F.indices a ξ r * 2 ^ P * 2 ^ P := by
    unfold csrRow
    have ht : ∀ e, (a e * 2 ^ P) * (ξ F.indices[e]! * 2 ^ P) = (a e * ξ F.indices[e]!) * (2 ^ P * 2 ^ P) := fun e => by ring
    simp only [ht, List.sum_map_mul_right]
    ring
  have hCr : ((accC (mvAcc F x r) : ℤ) : ℝ) =
      ((rowEnts F.indptr r).map (fun e => ((F.cen e * xcen x F.indices[e]! : ℤ) : ℝ))).sum := by
    unfold mvAcc; rw [hC, cast_sum_map]
  have hRr : ((accR (mvAcc F x r) : ℤ) : ℝ) = ((rowEnts F.indptr r).map (fun e =>
      (((F.ca[e]! * (xlr x)[F.indices[e]!]! + F.r[e]! * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!) : ℕ) : ℤ) : ℝ))).sum := by
    unfold mvAcc; rw [hR, cast_sum_map]
  rw [eS, ← hCr, ← hRr] at hsum
  obtain ⟨k1, k2⟩ := abs_le.mp hsum
  constructor
  · calc ((fdP (accC (mvAcc F x r) - accR (mvAcc F x r)) : ℤ) : ℝ)
        ≤ ((accC (mvAcc F x r) - accR (mvAcc F x r) : ℤ) : ℝ) / 2 ^ P := fdP_le _
      _ ≤ (csrRow F.indptr F.indices a ξ r * 2 ^ P * 2 ^ P) / 2 ^ P := by
          apply div_le_div_of_nonneg_right _ hPP.le
          push_cast; linarith
      _ = csrRow F.indptr F.indices a ξ r * 2 ^ P := by field_simp
  · calc csrRow F.indptr F.indices a ξ r * 2 ^ P = (csrRow F.indptr F.indices a ξ r * 2 ^ P * 2 ^ P) / 2 ^ P := by
          field_simp
      _ ≤ ((accC (mvAcc F x r) + accR (mvAcc F x r) : ℤ) : ℝ) / 2 ^ P := by
          apply div_le_div_of_nonneg_right _ hPP.le
          push_cast; linarith
      _ ≤ ((cdP (accC (mvAcc F x r) + accR (mvAcc F x r)) : ℤ) : ℝ) := le_cdP _

end G2Num.PilotS3c
