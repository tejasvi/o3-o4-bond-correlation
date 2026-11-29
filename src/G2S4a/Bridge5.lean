/-
G2S4a.Bridge5: the transfer-matrix formula for a pair (Section 6.3):
  ⟨1, ℓ_n(pair data, flags eL, eR)⟩ = ⟨Vec_{eL}(left end), T^m Vec_{eR}(right end)⟩.
-/
import G2S4a.Bridge4

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- a plain stretch of the chain advances by VK per column -/
theorem lvecL_advance (J : ℝ) (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (c : ℕ) :
    ∀ j : ℕ, (∀ k, c < k → k ≤ c + j → w k = vJ N J) → (∀ k, c ≤ k → k < c + j → κ k = κJ N J) →
      lvecL w κ (c + j) = ((Vop N J ∘L Kop N J) ^ j) (lvecL w κ c) := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro h1 h2
    have hk : κ (c + j) = κJ N J := h2 (c + j) (by omega) (by omega)
    have hw : w (c + j + 1) = vJ N J := h1 (c + j + 1) (by omega) (by omega)
    have hsym : ∀ x y, κ (c + j) (x, y) = κ (c + j) (y, x) := by rw [hk]; exact κJ_symm J
    have ih' := ih (fun k hk1 hk2 => h1 k hk1 (by omega)) (fun k hk1 hk2 => h2 k hk1 (by omega))
    rw [show c + (j + 1) = (c + j) + 1 by ring, lvecL_succ w κ (c + j) hsym, hw, hk, ih', pow_succ']
    rfl

/-- T^{m+1} = K^{1/2} (VK)^m V K^{1/2} -/
theorem Top_pow_succ_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m : ℕ) (x : Lp ℝ 2 (mu3 N)) :
    (Top N J ^ (m + 1)) x = Khalf N J (((Vop N J ∘L Kop N J) ^ m) (Vop N J (Khalf N J x))) := by
  rw [pow_succ]
  show (Top N J ^ m) (Khalf N J (Vop N J (Khalf N J x))) = _
  rw [Top_pow_Khalf hN hJ]

theorem gop_two (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (eL eR : Bool) (tyL tyR : EType)
    (hne : ¬ (eL = true ∧ eR = true ∧ tyL = tyR ∧ tyL.isHor = true)) :
    kop (mu3 N) (κJ N J * (if eL = true then bondIns N tyL else 1) * (if eR = true then bondIns N tyR else 1)) =
      Gop N J eL tyL ∘L Gop N J eR tyR := by
  have h1 : κJ N J * (1 : C(Col N × Col N, ℝ)) = κJ N J := mul_one _
  have hr := RKhalf_comp_RKhalf hN hJ (N := N) (J := J)
  have hkr := Khalf_comp_RKhalf hN hJ (N := N) (J := J)
  have hrk := RKhalf_comp_Khalf hN hJ (N := N) (J := J)
  have hkk := Khalf_comp_Khalf hN hJ (N := N) (J := J)
  cases eL <;> cases eR <;> cases tyL <;> cases tyR <;>
    simp_all [Gop, bondIns, Kop, EType.isHor]

theorem colIns_ite_eq (ty : EType) (e : Bool) (b : Prop) [Decidable b] (hb : ty.isHor = false → b) :
    (if e = true ∧ b then colIns N ty else 1) = (if e = true then colIns N ty else 1) := by
  by_cases hh : ty.isHor = true
  · split_ifs <;> ext x <;> simp [colIns_hor ty hh]
  · have := hb (by simpa using hh)
    simp [this]

theorem bondIns_ite_eq (ty : EType) (e : Bool) (b : Prop) [Decidable b] (hb : ty.isHor = true → b) :
    (if e = true ∧ b then bondIns N ty else 1) = (if e = true then bondIns N ty else 1) := by
  by_cases hh : ty.isHor = true
  · simp [hb hh]
  · have hh' : ty.isHor = false := by simpa using hh
    split_ifs <;> ext p <;> simp [bondIns_ver ty hh']

theorem pos_ge (ty : EType) (i : ℕ) : i ≤ pos ty i := by unfold pos; split_ifs <;> omega

theorem pos_hor (ty : EType) (i : ℕ) (h : ty.isHor = true) : pos ty i = i := by simp [pos, h]

theorem pos_ver (ty : EType) (i : ℕ) (h : ty.isHor = false) : pos ty i = i + 1 := by simp [pos, h]

theorem pairW_plain (J : ℝ) (d : PairD) (eL eR : Bool) (c : ℕ) (h1 : c ≠ pos d.tyL d.iL)
    (h2 : c + pos d.tyR d.iR + 1 ≠ d.ncol) : pairW N J d eL eR c = vJ N J := by
  show vJ N J * (if eL = true ∧ c = pos d.tyL d.iL then colIns N d.tyL else 1) *
    (if eR = true ∧ c + pos d.tyR d.iR + 1 = d.ncol then colIns N d.tyR else 1) = vJ N J
  rw [if_neg (show ¬(eL = true ∧ c = pos d.tyL d.iL) from fun h => h1 h.2),
    if_neg (show ¬(eR = true ∧ c + pos d.tyR d.iR + 1 = d.ncol) from fun h => h2 h.2), mul_one, mul_one]

theorem pairW_left (J : ℝ) (d : PairD) (eL eR : Bool) (h2 : pos d.tyL d.iL + pos d.tyR d.iR + 1 ≠ d.ncol) :
    pairW N J d eL eR (pos d.tyL d.iL) = vJ N J * (if eL = true then colIns N d.tyL else 1) := by
  show vJ N J * (if eL = true ∧ pos d.tyL d.iL = pos d.tyL d.iL then colIns N d.tyL else 1) *
    (if eR = true ∧ pos d.tyL d.iL + pos d.tyR d.iR + 1 = d.ncol then colIns N d.tyR else 1) = _
  rw [if_neg (show ¬(eR = true ∧ pos d.tyL d.iL + pos d.tyR d.iR + 1 = d.ncol) from fun h => h2 h.2), mul_one]
  simp only [and_true]

theorem pairW_right (J : ℝ) (d : PairD) (eL eR : Bool) (c : ℕ) (hc : c + pos d.tyR d.iR + 1 = d.ncol)
    (h1 : c ≠ pos d.tyL d.iL) : pairW N J d eL eR c = vJ N J * (if eR = true then colIns N d.tyR else 1) := by
  show vJ N J * (if eL = true ∧ c = pos d.tyL d.iL then colIns N d.tyL else 1) *
    (if eR = true ∧ c + pos d.tyR d.iR + 1 = d.ncol then colIns N d.tyR else 1) = _
  rw [if_neg (show ¬(eL = true ∧ c = pos d.tyL d.iL) from fun h => h1 h.2), mul_one]
  simp only [hc, and_true]

theorem pairK_plain (J : ℝ) (d : PairD) (eL eR : Bool) (c : ℕ) (h1 : c ≠ pos d.tyL d.iL)
    (h2 : c + 2 + d.iR ≠ d.ncol) : pairK N J d eL eR c = κJ N J := by
  show κJ N J * (if eL = true ∧ c = pos d.tyL d.iL then bondIns N d.tyL else 1) *
    (if eR = true ∧ c + 2 + d.iR = d.ncol then bondIns N d.tyR else 1) = κJ N J
  rw [if_neg (show ¬(eL = true ∧ c = pos d.tyL d.iL) from fun h => h1 h.2),
    if_neg (show ¬(eR = true ∧ c + 2 + d.iR = d.ncol) from fun h => h2 h.2), mul_one, mul_one]

theorem pairK_left (J : ℝ) (d : PairD) (eL eR : Bool) (h2 : pos d.tyL d.iL + 2 + d.iR ≠ d.ncol) :
    pairK N J d eL eR (pos d.tyL d.iL) = κJ N J * (if eL = true then bondIns N d.tyL else 1) := by
  show κJ N J * (if eL = true ∧ pos d.tyL d.iL = pos d.tyL d.iL then bondIns N d.tyL else 1) *
    (if eR = true ∧ pos d.tyL d.iL + 2 + d.iR = d.ncol then bondIns N d.tyR else 1) = _
  rw [if_neg (show ¬(eR = true ∧ pos d.tyL d.iL + 2 + d.iR = d.ncol) from fun h => h2 h.2), mul_one]
  simp only [and_true]

theorem pairK_both (J : ℝ) (d : PairD) (eL eR : Bool) (h2 : pos d.tyL d.iL + 2 + d.iR = d.ncol) :
    pairK N J d eL eR (pos d.tyL d.iL) = κJ N J * (if eL = true then bondIns N d.tyL else 1) *
      (if eR = true then bondIns N d.tyR else 1) := by
  show κJ N J * (if eL = true ∧ pos d.tyL d.iL = pos d.tyL d.iL then bondIns N d.tyL else 1) *
    (if eR = true ∧ pos d.tyL d.iL + 2 + d.iR = d.ncol then bondIns N d.tyR else 1) = _
  simp only [and_true, h2]

theorem pairK_right (J : ℝ) (d : PairD) (eL eR : Bool) (c : ℕ) (hc : c + 2 + d.iR = d.ncol)
    (h1 : c ≠ pos d.tyL d.iL) : pairK N J d eL eR c = κJ N J * (if eR = true then bondIns N d.tyR else 1) := by
  show κJ N J * (if eL = true ∧ c = pos d.tyL d.iL then bondIns N d.tyL else 1) *
    (if eR = true ∧ c + 2 + d.iR = d.ncol then bondIns N d.tyR else 1) = _
  rw [if_neg (show ¬(eL = true ∧ c = pos d.tyL d.iL) from fun h => h1 h.2), mul_one]
  simp only [hc, and_true]

theorem bondIns_one_of_ver (ty : EType) (e : Bool) (h : ty.isHor = false) :
    (if e = true then bondIns N ty else 1) = 1 := by
  split_ifs
  · ext p; simp [bondIns_ver ty h]
  · rfl

theorem colIns_one_of_hor (ty : EType) (e : Bool) (h : ty.isHor = true) :
    vJ N J * (if e = true then colIns N ty else 1) = vJ N J := by
  split_ifs
  · ext x; simp [colIns_hor ty h]
  · exact mul_one _

/-- **the transfer-matrix formula for a pair** -/
theorem pair_formula (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (d : PairD)
    (hv : ¬ (d.m = 0 ∧ d.tyL = d.tyR ∧ d.tyL.isHor = true)) (eL eR : Bool) (n : ℕ) (hn : d.ncol = n + 1) :
    ⟪one N, lvecL (pairW N J d eL eR) (pairK N J d eL eR) n⟫_ℝ =
      ⟪Vec N J eL d.tyL d.iL, (Top N J ^ d.m) (Vec N J eR d.tyR d.iR)⟫_ℝ := by
  have hnc : d.ncol = pos d.tyL d.iL + d.m + pos d.tyR d.iR + 2 := rfl
  have hn' : n = pos d.tyL d.iL + d.m + pos d.tyR d.iR + 1 := by omega
  have hiR := pos_ge d.tyR d.iR
  have hκ : ∀ c x y, pairK N J d eL eR c (x, y) = pairK N J d eL eR c (y, x) :=
    fun c x y => pairK_symm J d eL eR c x y
  have hGL := Vec_eq hN hJ eL d.tyL d.iL
  have hGR := Vec_eq hN hJ eR d.tyR d.iR
  -- the left part
  have hleft : lvecL (pairW N J d eL eR) (pairK N J d eL eR) (pos d.tyL d.iL) = pre N J eL d.tyL d.iL :=
    lvecL_end hN hJ _ _ eL d.tyL d.iL (fun j hj => pairW_plain J d eL eR j (by omega) (by omega))
      (fun j hj => pairK_plain J d eL eR j (by omega) (by omega)) (pairW_left J d eL eR (by omega))
  -- the right part, read from the right end
  have hright : lvecL (revW (pairW N J d eL eR) n) (revK (pairK N J d eL eR) n) (pos d.tyR d.iR) =
      pre N J eR d.tyR d.iR := by
    refine lvecL_end hN hJ _ _ eR d.tyR d.iR (fun j hj => ?_) (fun j hj => ?_) ?_
    · exact pairW_plain J d eL eR (n - j) (by omega) (by omega)
    · show pairK N J d eL eR (n - 1 - j) = κJ N J
      by_cases hh : d.tyR.isHor = true
      · have hp := pos_hor d.tyR d.iR hh
        exact pairK_plain J d eL eR (n - 1 - j) (by omega) (by omega)
      · have hh' : d.tyR.isHor = false := by simpa using hh
        by_cases hc : n - 1 - j + 2 + d.iR = d.ncol
        · rw [pairK_right J d eL eR (n - 1 - j) hc (by omega), bondIns_one_of_ver d.tyR eR hh', mul_one]
        · exact pairK_plain J d eL eR (n - 1 - j) (by omega) hc
    · show pairW N J d eL eR (n - pos d.tyR d.iR) = _
      exact pairW_right J d eL eR (n - pos d.tyR d.iR) (by omega) (by omega)
  rw [hn', show pos d.tyL d.iL + d.m + pos d.tyR d.iR + 1 = pos d.tyL d.iL + (d.m + pos d.tyR d.iR) + 1 by ring,
    glue _ _ hκ (d.m + pos d.tyR d.iR) (pos d.tyL d.iL),
    show pos d.tyL d.iL + (d.m + pos d.tyR d.iR) + 1 = n by omega, hleft]
  rcases Nat.eq_zero_or_pos d.m with hm | hm
  · -- m = 0: the middle bond carries both insertions
    rw [show d.m + pos d.tyR d.iR = pos d.tyR d.iR by omega, hright]
    have hmid : pairK N J d eL eR (pos d.tyL d.iL) = κJ N J * (if eL = true then bondIns N d.tyL else 1) *
        (if eR = true then bondIns N d.tyR else 1) := by
      by_cases hh : d.tyR.isHor = true
      · have hp := pos_hor d.tyR d.iR hh
        exact pairK_both J d eL eR (by omega)
      · have hh' : d.tyR.isHor = false := by simpa using hh
        have hp := pos_ver d.tyR d.iR hh'
        rw [pairK_left J d eL eR (by omega), bondIns_one_of_ver d.tyR eR hh', mul_one]
    have hsaL : IsSelfAdjoint (Gop N J eL d.tyL) := by
      cases eL <;> cases d.tyL <;> simp [Gop, Khalf_isSelfAdjoint hN hJ, RKhalf_isSelfAdjoint hN hJ]
    have hsaK : IsSelfAdjoint (kop (mu3 N) (pairK N J d eL eR (pos d.tyL d.iL))) :=
      kop_isSelfAdjoint _ _ (hκ _)
    rw [← sa_inner _ hsaK, ← real_inner_comm (kop (mu3 N) (pairK N J d eL eR (pos d.tyL d.iL))
      (pre N J eR d.tyR d.iR)) (pre N J eL d.tyL d.iL)]
    rw [hmid, gop_two hN hJ eL eR d.tyL d.tyR (by intro h; exact hv ⟨hm, h.2.2.1, h.2.2.2⟩), hm, pow_zero,
      ContinuousLinearMap.one_apply, hGL, hGR, ContinuousLinearMap.comp_apply, ← sa_inner _ hsaL]
  · -- m ≥ 1
    obtain ⟨k, hk⟩ : ∃ k, d.m = k + 1 := ⟨d.m - 1, by omega⟩
    have hmid : pairK N J d eL eR (pos d.tyL d.iL) = κJ N J * (if eL = true then bondIns N d.tyL else 1) :=
      pairK_left J d eL eR (by omega)
    have hstep : lvecL (revW (pairW N J d eL eR) n) (revK (pairK N J d eL eR) n) (pos d.tyR d.iR + 1) =
        Vop N J (kop (mu3 N) (κJ N J * (if eR = true then bondIns N d.tyR else 1)) (pre N J eR d.tyR d.iR)) := by
      rw [lvecL_succ (revW (pairW N J d eL eR) n) (revK (pairK N J d eL eR) n) (pos d.tyR d.iR)
        (fun x y => hκ _ x y), hright]
      have hw1 : revW (pairW N J d eL eR) n (pos d.tyR d.iR + 1) = vJ N J :=
        pairW_plain J d eL eR (n - (pos d.tyR d.iR + 1)) (by omega) (by omega)
      have hk1 : revK (pairK N J d eL eR) n (pos d.tyR d.iR) =
          κJ N J * (if eR = true then bondIns N d.tyR else 1) := by
        show pairK N J d eL eR (n - 1 - pos d.tyR d.iR) = _
        by_cases hh : d.tyR.isHor = true
        · have hp := pos_hor d.tyR d.iR hh
          exact pairK_right J d eL eR (n - 1 - pos d.tyR d.iR) (by omega) (by omega)
        · have hh' : d.tyR.isHor = false := by simpa using hh
          have hp := pos_ver d.tyR d.iR hh'
          rw [pairK_plain J d eL eR (n - 1 - pos d.tyR d.iR) (by omega) (by omega),
            bondIns_one_of_ver d.tyR eR hh', mul_one]
      rw [hw1, hk1]
      rfl
    have hadv : lvecL (revW (pairW N J d eL eR) n) (revK (pairK N J d eL eR) n) (d.m + pos d.tyR d.iR) =
        ((Vop N J ∘L Kop N J) ^ k)
          (lvecL (revW (pairW N J d eL eR) n) (revK (pairK N J d eL eR) n) (pos d.tyR d.iR + 1)) := by
      rw [show d.m + pos d.tyR d.iR = (pos d.tyR d.iR + 1) + k by omega]
      exact lvecL_advance J _ _ (pos d.tyR d.iR + 1) k
        (fun j hj1 hj2 => pairW_plain J d eL eR (n - j) (by omega) (by omega))
        (fun j hj1 hj2 => pairK_plain J d eL eR (n - 1 - j) (by omega) (by omega))
    rw [hadv, hstep, hmid, hk, Top_pow_succ_eq hN hJ k, hGL, hGR]
    rw [(kop_bond_eq hN hJ eL d.tyL).1, (kop_bond_eq hN hJ eR d.tyR).1]
    simp only [ContinuousLinearMap.comp_apply]
    rw [real_inner_comm, ← sa_inner _ (Khalf_isSelfAdjoint hN hJ)]

end G2S4a
