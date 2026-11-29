/- generated (mode s4c2s3c) from SparseSoundS4cf.lean b7da3d92 -/
/- generated (mode f5c2s4c) from SparseSound5cf.lean 26a40a11 -/
/-
G2Num.SparseSoundS3cf (kernel-only; L4.3 rest for core 5c, sixth part): mem_assembleF, the soundness of the factor assembly.
Per tuple q of entry e the exact limb product adds g_q · c_κ · c_w (c the signed centers) to the center sum and
g_q (|c_κ| r_w + r_κ (|c_w| + r_w)) to the radius; the entry sum lies within that radius; one outward rounding to scale 2^P.
-/
import G2Num.SparseSoundS3ce

namespace G2Num.PilotS3c

/-- the signed center of weight l (from its limb arrays) -/
def wcen (wlo whi : Array ℤ) (l : ℕ) : ℤ := if (wln wlo whi)[l]! then -((wla wlo whi)[l]! : ℤ) else ((wla wlo whi)[l]! : ℤ)

theorem clsCen_mul_wcen (S : Struct) (wlo whi : Array ℤ) (i l : ℕ) :
    clsCen S i * wcen wlo whi l = (if (S.kn[i]! != (wln wlo whi)[l]!) = true then -1 else 1) *
      (((S.k1[i]! * B26 + S.k0[i]! : ℕ) : ℤ) * ((wla wlo whi)[l]! : ℤ)) := by
  unfold clsCen wcen
  cases hn : S.kn[i]! <;> cases hx : (wln wlo whi)[l]! <;> simp <;> ring

theorem abs_signed_nat (b : Bool) (k : ℕ) : |((if b then -(k : ℤ) else (k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
  cases b <;> simp

/-- asmStep with the multiplicity and the class named -/
theorem asmStep_eq (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (q : ℕ) :
    asmStep T S off wlo whi s q =
      if (S.kn[tupC T off q]! != (wln wlo whi)[T.lab[q]!]!) = true then
        (s.1, s.2.1, s.2.2.1,
          s.2.2.2.1 + tupG T q * (S.k1[tupC T off q]! * (wl1 wlo whi)[T.lab[q]!]!),
          s.2.2.2.2.1 + tupG T q * (S.k1[tupC T off q]! * (wl0 wlo whi)[T.lab[q]!]! +
            S.k0[tupC T off q]! * (wl1 wlo whi)[T.lab[q]!]!),
          s.2.2.2.2.2.1 + tupG T q * (S.k0[tupC T off q]! * (wl0 wlo whi)[T.lab[q]!]!),
          s.2.2.2.2.2.2 + tupG T q * ((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]!) * (wlr wlo whi)[T.lab[q]!]! +
            S.kr[tupC T off q]! * ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!)))
      else
        (s.1 + tupG T q * (S.k1[tupC T off q]! * (wl1 wlo whi)[T.lab[q]!]!),
          s.2.1 + tupG T q * (S.k1[tupC T off q]! * (wl0 wlo whi)[T.lab[q]!]! +
            S.k0[tupC T off q]! * (wl1 wlo whi)[T.lab[q]!]!),
          s.2.2.1 + tupG T q * (S.k0[tupC T off q]! * (wl0 wlo whi)[T.lab[q]!]!),
          s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
          s.2.2.2.2.2.2 + tupG T q * ((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]!) * (wlr wlo whi)[T.lab[q]!]! +
            S.kr[tupC T off q]! * ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!))) := rfl

/-- the accumulator identities over generic naturals (small kernel terms) -/
theorem acc_pos (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (g k1 k0 x1 x0 xa r : ℕ) (hxa : xa = x1 * B26 + x0) :
    accC (s.1 + g * (k1 * x1), s.2.1 + g * (k1 * x0 + k0 * x1), s.2.2.1 + g * (k0 * x0),
      s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2 + r) =
      accC s + (g : ℤ) * (1 * (((k1 * B26 + k0 : ℕ) : ℤ) * (xa : ℤ))) := by
  subst hxa; unfold accC; rw [B52_eq]; push_cast; ring

theorem acc_neg (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (g k1 k0 x1 x0 xa r : ℕ) (hxa : xa = x1 * B26 + x0) :
    accC (s.1, s.2.1, s.2.2.1, s.2.2.2.1 + g * (k1 * x1), s.2.2.2.2.1 + g * (k1 * x0 + k0 * x1),
      s.2.2.2.2.2.1 + g * (k0 * x0), s.2.2.2.2.2.2 + r) =
      accC s + (g : ℤ) * (-1 * (((k1 * B26 + k0 : ℕ) : ℤ) * (xa : ℤ))) := by
  subst hxa; unfold accC; rw [B52_eq]; push_cast; ring

theorem accR_add (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (a b c d e f t : ℕ) :
    accR (a, b, c, d, e, f, s.2.2.2.2.2.2 + t) = accR s + (t : ℤ) := by
  unfold accR; dsimp only; exact Nat.cast_add _ _

/-- one tuple step: the center sum moves by g · cen_κ · cen_w, the radius by g (|cen_κ| r_w + r_κ (|cen_w| + r_w)) -/
theorem asmStep_acc (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (q : ℕ)
    (hwa : (wla wlo whi)[T.lab[q]!]! = (wl1 wlo whi)[T.lab[q]!]! * B26 + (wl0 wlo whi)[T.lab[q]!]!) :
    accC (asmStep T S off wlo whi s q) = accC s + (tupG T q : ℤ) * (clsCen S (tupC T off q) * wcen wlo whi T.lab[q]!) ∧
      accR (asmStep T S off wlo whi s q) = accR s + ((tupG T q * ((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]!) *
        (wlr wlo whi)[T.lab[q]!]! + S.kr[tupC T off q]! * ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!)) : ℕ) : ℤ) := by
  rw [clsCen_mul_wcen, asmStep_eq]
  by_cases hb : (S.kn[tupC T off q]! != (wln wlo whi)[T.lab[q]!]!) = true
  · rw [if_pos hb, if_pos hb]
    exact ⟨acc_neg s _ _ _ _ _ _ _ hwa, accR_add s _ _ _ _ _ _ _⟩
  · rw [if_neg hb, if_neg hb]
    exact ⟨acc_pos s _ _ _ _ _ _ _ hwa, accR_add s _ _ _ _ _ _ _⟩

theorem asm_fold (T : Tup) (S : Struct) (off : ℕ) (wlo whi : Array ℤ) (E : List ℕ)
    (hwa : ∀ q ∈ E, (wla wlo whi)[T.lab[q]!]! = (wl1 wlo whi)[T.lab[q]!]! * B26 + (wl0 wlo whi)[T.lab[q]!]!) :
    ∀ s, accC (List.foldl (asmStep T S off wlo whi) s E) = accC s +
        (E.map (fun q => (tupG T q : ℤ) * (clsCen S (tupC T off q) * wcen wlo whi T.lab[q]!))).sum ∧
      accR (List.foldl (asmStep T S off wlo whi) s E) = accR s + (E.map (fun q => ((tupG T q * ((S.k1[tupC T off q]! * B26 +
        S.k0[tupC T off q]!) * (wlr wlo whi)[T.lab[q]!]! + S.kr[tupC T off q]! * ((wla wlo whi)[T.lab[q]!]! +
        (wlr wlo whi)[T.lab[q]!]!)) : ℕ) : ℤ))).sum := by
  induction E with
  | nil => intro s; simp
  | cons q E ih =>
    intro s
    have h1 := asmStep_acc T S off wlo whi s q (hwa q (List.mem_cons_self ..))
    have h2 := ih (fun q' hq' => hwa q' (List.mem_cons_of_mem _ hq')) (asmStep T S off wlo whi s q)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    constructor
    · rw [h2.1, h1.1]; ring
    · rw [h2.2, h1.2]; ring

/-- the product bound: |A X - C Y| ≤ |C| r_X + r_A (|Y| + r_X) -/
theorem near_prod_bound {A C X Y kr ca xa xr : ℝ} (hA : |A - C| ≤ kr) (hXY : |X - Y| ≤ xr) (hC : |C| = ca)
    (hY : |Y| = xa) : |A * X - C * Y| ≤ ca * xr + kr * (xa + xr) := by
  have hX : |X| ≤ xa + xr := by
    calc |X| = |Y + (X - Y)| := by congr 1; ring
      _ ≤ |Y| + |X - Y| := abs_add_le _ _
      _ ≤ xa + xr := by rw [hY]; linarith
  have hkr : 0 ≤ kr := le_trans (abs_nonneg _) hA
  have hca : 0 ≤ ca := by rw [← hC]; exact abs_nonneg C
  have e1 : A * X - C * Y = (A - C) * X + C * (X - Y) := by ring
  rw [e1]
  calc |(A - C) * X + C * (X - Y)| ≤ |(A - C) * X| + |C * (X - Y)| := abs_add_le _ _
    _ = |A - C| * |X| + |C| * |X - Y| := by rw [abs_mul (A - C) X, abs_mul C (X - Y)]
    _ ≤ kr * (xa + xr) + ca * xr := by
        rw [hC]
        exact add_le_add (mul_le_mul hA hX (abs_nonneg _) hkr) (mul_le_mul_of_nonneg_left hXY hca)
    _ = ca * xr + kr * (xa + xr) := by ring

/-- mem_assembleF: class values κ enclosed by the limb classes of S (at the classes the tuples use) and weights w enclosed by
[wlo, whi] give an enclosure of every entry sum Σ_q g_q κ(class q) w(lab q) of the assembled factor. -/
theorem mem_assembleF {T : Tup} {S : Struct} {off : ℕ} {wlo whi : Array ℤ} {κ w : ℕ → ℝ}
    (hκ : ∀ e < T.indices.size, ∀ q ∈ tupEnts T e,
      |κ (tupC T off q) * 2 ^ P - (clsCen S (tupC T off q) : ℝ)| ≤ (S.kr[tupC T off q]! : ℝ))
    (hw : ∀ l < wlo.size, (wlo[l]! : ℝ) ≤ w l * 2 ^ P ∧ w l * 2 ^ P ≤ (whi[l]! : ℝ))
    (hlab : ∀ e < T.indices.size, ∀ q ∈ tupEnts T e, T.lab[q]! < wlo.size) :
    (assembleF T S off wlo whi).Mem
      (fun e => ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum) := by
  -- the limb facts of the weights at l < wlo.size
  have hl : ∀ l < wlo.size, (wla wlo whi)[l]! = (wl1 wlo whi)[l]! * B26 + (wl0 wlo whi)[l]! ∧
      wcen wlo whi l = cenI wlo[l]! whi[l]! ∧ (wla wlo whi)[l]! = (cenI wlo[l]! whi[l]!).natAbs ∧
      (wlr wlo whi)[l]! = (whi[l]! - cenI wlo[l]! whi[l]!).toNat := by
    intro l hl'
    have e1 : (wl1 wlo whi)[l]! = (cenI wlo[l]! whi[l]!).natAbs / B26 := getElem!_map_range' _ hl'
    have e0 : (wl0 wlo whi)[l]! = (cenI wlo[l]! whi[l]!).natAbs % B26 := getElem!_map_range' _ hl'
    have ea : (wla wlo whi)[l]! = (cenI wlo[l]! whi[l]!).natAbs := getElem!_map_range' _ hl'
    have en : (wln wlo whi)[l]! = decide (cenI wlo[l]! whi[l]! < 0) := getElem!_map_range' _ hl'
    have er : (wlr wlo whi)[l]! = (whi[l]! - cenI wlo[l]! whi[l]!).toNat := getElem!_map_range' _ hl'
    refine ⟨by rw [ea, e1, e0]; exact (Nat.div_add_mod' _ _).symm, ?_, ea, er⟩
    unfold wcen
    rw [en, ea]
    by_cases hneg : cenI wlo[l]! whi[l]! < 0
    · simp only [hneg, decide_true, if_true]
      rw [Int.natCast_natAbs, abs_of_neg hneg]; ring
    · simp only [hneg, decide_false, Bool.false_eq_true, if_false]
      rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
  rw [assembleF_spec]
  intro e he
  replace he : e < T.indices.size := he
  dsimp only
  rw [getElem!_map_range' _ he, getElem!_map_range' _ he]
  obtain ⟨hC, hR⟩ := asm_fold T S off wlo whi (tupEnts T e) (fun q hq => (hl _ (hlab e he q hq)).1) (0, 0, 0, 0, 0, 0, 0)
  have hC0 : accC ((0, 0, 0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) = 0 := by unfold accC; simp
  have hR0 : accR ((0, 0, 0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) = 0 := by unfold accR; simp
  rw [hC0, zero_add] at hC
  rw [hR0, zero_add] at hR
  -- the tuplewise bound
  have hb : ∀ q ∈ tupEnts T e,
      |(tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]! * 2 ^ P * 2 ^ P -
        (((tupG T q : ℤ) * (clsCen S (tupC T off q) * wcen wlo whi T.lab[q]!) : ℤ) : ℝ)| ≤
      (((tupG T q * ((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]!) * (wlr wlo whi)[T.lab[q]!]! +
        S.kr[tupC T off q]! * ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!)) : ℕ) : ℤ) : ℝ) := by
    intro q hq
    have hlq := hlab e he q hq
    obtain ⟨_, hwc, hwa, hwr⟩ := hl _ hlq
    have hk := hκ e he q hq
    obtain ⟨hw1, hw2⟩ := hw _ hlq
    obtain ⟨knear, _⟩ := near_cen hw1 hw2
    rw [← hwr] at knear
    rw [← hwc] at knear
    have hC_abs : |((clsCen S (tupC T off q) : ℤ) : ℝ)| =
        ((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]! : ℕ) : ℝ) := by
      unfold clsCen; exact abs_signed_nat _ _
    have hY : |((wcen wlo whi T.lab[q]! : ℤ) : ℝ)| = ((wla wlo whi)[T.lab[q]!]! : ℝ) := by
      rw [hwc, hwa]; push_cast; simp
    have hg : (0 : ℝ) ≤ (tupG T q : ℝ) := Nat.cast_nonneg _
    have e1 : (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]! * 2 ^ P * 2 ^ P -
        (((tupG T q : ℤ) * (clsCen S (tupC T off q) * wcen wlo whi T.lab[q]!) : ℤ) : ℝ) =
        (tupG T q : ℝ) * ((κ (tupC T off q) * 2 ^ P) * (w T.lab[q]! * 2 ^ P) -
          ((clsCen S (tupC T off q) : ℤ) : ℝ) * ((wcen wlo whi T.lab[q]! : ℤ) : ℝ)) := by push_cast; ring
    rw [e1, abs_mul, abs_of_nonneg hg]
    have key := near_prod_bound hk knear hC_abs hY
    calc (tupG T q : ℝ) * |(κ (tupC T off q) * 2 ^ P) * (w T.lab[q]! * 2 ^ P) -
          ((clsCen S (tupC T off q) : ℤ) : ℝ) * ((wcen wlo whi T.lab[q]! : ℤ) : ℝ)|
        ≤ (tupG T q : ℝ) * (((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]! : ℕ) : ℝ) * ((wlr wlo whi)[T.lab[q]!]! : ℝ) +
          (S.kr[tupC T off q]! : ℝ) * (((wla wlo whi)[T.lab[q]!]! : ℝ) + ((wlr wlo whi)[T.lab[q]!]! : ℝ))) :=
          mul_le_mul_of_nonneg_left key hg
      _ = _ := by push_cast; ring
  have hsum := list_sum_near hb
  have hPP : (0 : ℝ) < 2 ^ P := by positivity
  have eS : ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]! * 2 ^ P * 2 ^ P)).sum =
      ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum * 2 ^ P * 2 ^ P := by
    have ht : ∀ q, (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]! * 2 ^ P * 2 ^ P =
        ((tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!) * (2 ^ P * 2 ^ P) := fun q => by ring
    simp only [ht, List.sum_map_mul_right]
    ring
  have hCr : ((accC (asmAcc T S off wlo whi e) : ℤ) : ℝ) = ((tupEnts T e).map (fun q =>
      (((tupG T q : ℤ) * (clsCen S (tupC T off q) * wcen wlo whi T.lab[q]!) : ℤ) : ℝ))).sum := by
    unfold asmAcc; rw [hC, cast_sum_map]
  have hRr : ((accR (asmAcc T S off wlo whi e) : ℤ) : ℝ) = ((tupEnts T e).map (fun q =>
      (((tupG T q * ((S.k1[tupC T off q]! * B26 + S.k0[tupC T off q]!) * (wlr wlo whi)[T.lab[q]!]! +
        S.kr[tupC T off q]! * ((wla wlo whi)[T.lab[q]!]! + (wlr wlo whi)[T.lab[q]!]!)) : ℕ) : ℤ) : ℝ))).sum := by
    unfold asmAcc; rw [hR, cast_sum_map]
  rw [eS, ← hCr, ← hRr] at hsum
  obtain ⟨hs1, hs2⟩ := abs_le.mp hsum
  set V := ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum with hV
  constructor
  · calc ((fdP (accC (asmAcc T S off wlo whi e) - accR (asmAcc T S off wlo whi e)) : ℤ) : ℝ)
        ≤ ((accC (asmAcc T S off wlo whi e) - accR (asmAcc T S off wlo whi e) : ℤ) : ℝ) / 2 ^ P := fdP_le _
      _ ≤ (V * 2 ^ P * 2 ^ P) / 2 ^ P := by
          apply div_le_div_of_nonneg_right _ hPP.le
          push_cast; linarith
      _ = V * 2 ^ P := by field_simp
  · calc V * 2 ^ P = (V * 2 ^ P * 2 ^ P) / 2 ^ P := by field_simp
      _ ≤ ((accC (asmAcc T S off wlo whi e) + accR (asmAcc T S off wlo whi e) : ℤ) : ℝ) / 2 ^ P := by
          apply div_le_div_of_nonneg_right _ hPP.le
          push_cast; linarith
      _ ≤ ((cdP (accC (asmAcc T S off wlo whi e) + accR (asmAcc T S off wlo whi e)) : ℤ) : ℝ) := le_cdP _

end G2Num.PilotS3c
