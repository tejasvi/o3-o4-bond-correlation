/-
G2S4a.ModesC: the mode data of a pair (Lemma 6.3, display (6)) and the proof of their identity.
Notation of Section 6.3: u¹₁ = ⟨φ_1, L¹⟩, ũ = (Lᴱ - c_e L¹)/u¹₁, ε_L = (L¹ - u¹₁ φ_1)/u¹₁, â_l = ⟨φ_l, ũ⟩;
the right edge uses the same functions of its type and distance (b̂_l, ṽ, ε_R).
-/
import G2S4a.ModesB

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- φ_1 -/
abbrev phi1 (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) := dPhi (S0op N J) 0
/-- u¹₁ = ⟨φ_1, L¹⟩ -/
def u1 (N : ℕ) (J : ℝ) (ty : EType) (i : ℕ) : ℝ := ⟪phi1 N J, L1 N J ty i⟫_ℝ
/-- ũ = (Lᴱ - c_e L¹)/u¹₁ with c_e = ⟨φ_1, Lᴱ⟩/u¹₁ -/
def uTil (N : ℕ) (J : ℝ) (ty : EType) (i : ℕ) : Lp ℝ 2 (mu3 N) := uT (phi1 N J) (L1 N J ty i) (LE N J ty i)
/-- ε_L = (L¹ - u¹₁ φ_1)/u¹₁ -/
def epsL (N : ℕ) (J : ℝ) (ty : EType) (i : ℕ) : Lp ℝ 2 (mu3 N) := eT (phi1 N J) (L1 N J ty i)
/-- â_l = ⟨φ_l, ũ⟩ -/
def ahat (N : ℕ) (J : ℝ) (ty : EType) (i : ℕ) (l : ℕ) : ℝ := ⟪phi N J l, uTil N J ty i⟫_ℝ

/-- **the mode data of a pair** (Lemma 6.3) -/
def modeData (N : ℕ) (J : ℝ) (d : PairD) (cov : ℝ) : ModeData where
  l1 := lam N J 1
  l2 := lam N J 2
  l3 := lam N J 3
  l4 := lam N J 4
  l5 := lam N J 5
  a2 := ahat N J d.tyL d.iL 2
  a3 := ahat N J d.tyL d.iL 3
  a4 := ahat N J d.tyL d.iL 4
  b2 := ahat N J d.tyR d.iR 2
  b3 := ahat N J d.tyR d.iR 3
  b4 := ahat N J d.tyR d.iR 4
  Sinf := ⟪Q5 N J (uTil N J d.tyL d.iL), (Top N J ^ d.m) (Q5 N J (uTil N J d.tyR d.iR))⟫_ℝ / lam N J 1 ^ d.m
  RCE := detD (Top N J ^ d.m) (uTil N J d.tyL d.iL) (epsL N J d.tyL d.iL) (uTil N J d.tyR d.iR)
    (epsL N J d.tyR d.iR) / lam N J 1 ^ (2 * d.m)
  q5u := ‖Q5 N J (uTil N J d.tyL d.iL)‖
  q5v := ‖Q5 N J (uTil N J d.tyR d.iR)‖
  nu := ‖uTil N J d.tyL d.iL‖
  nv := ‖uTil N J d.tyR d.iR‖
  eL := ‖epsL N J d.tyL d.iL‖
  eR := ‖epsL N J d.tyR d.iR‖
  Ncal := ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ /
    (u1 N J d.tyL d.iL * u1 N J d.tyR d.iR * lam N J 1 ^ d.m)
  cov := cov
  m := d.m

theorem u1_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) :
    u1 N J ty i = dLam (S0op N J) 0 ^ pos ty i * ⟪phi1 N J, bvec N J⟫_ℝ := by
  unfold u1 L1
  rw [← Top_pow_isSelfAdjoint hN hJ, Top_pow_dPhi hN hJ, inner_smul_left]
  rfl

theorem u1_ne (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : u1 N J ty i ≠ 0 := by
  rw [u1_eq hN hJ]
  exact mul_ne_zero (pow_ne_zero _ (lam1_pos hN hJ).ne') (inner_phi1_bvec_ne hN hJ (lam1_pos hN hJ))

theorem u1_mul_pos (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty ty' : EType) (i i' : ℕ) :
    0 < u1 N J ty i * u1 N J ty' i' := by
  rw [u1_eq hN hJ, u1_eq hN hJ]
  have hb := inner_phi1_bvec_ne hN hJ (lam1_pos hN hJ)
  have hl := lam1_pos hN hJ (N := N) (J := J)
  have h1 : 0 < dLam (S0op N J) 0 ^ pos ty i * dLam (S0op N J) 0 ^ pos ty' i' := by positivity
  have h2 : 0 < ⟪phi1 N J, bvec N J⟫_ℝ ^ 2 := by positivity
  nlinarith

theorem uTil_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : uTil N J ty i ∈ Hinv N := by
  unfold uTil uT
  exact (Hinv N).smul_mem _ ((Hinv N).sub_mem (LE_mem hN hJ ty i) ((Hinv N).smul_mem _ (L1_mem hN hJ ty i)))

theorem epsL_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : epsL N J ty i ∈ Hinv N := by
  unfold epsL eT
  exact (Hinv N).smul_mem _ ((Hinv N).sub_mem (L1_mem hN hJ ty i) ((Hinv N).smul_mem _ (dPhi_mem hN hJ 0)))

theorem phi1_inner_self (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : ⟪phi1 N J, phi1 N J⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, phi1_unit hN hJ (lam1_pos hN hJ)]; norm_num

theorem uTil_orth (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : ⟪phi1 N J, uTil N J ty i⟫_ℝ = 0 :=
  inner_uT _ _ _ (phi1_inner_self hN hJ) (u1_ne hN hJ ty i)

theorem epsL_orth (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : ⟪phi1 N J, epsL N J ty i⟫_ℝ = 0 :=
  inner_eT _ _ (phi1_inner_self hN hJ) (u1_ne hN hJ ty i)

/-- **Lemma 6.3 for the concrete mode data**: if cov Z² = det with Z = ⟨L¹, T^m R¹⟩ > 0, the mode data satisfy (6)
and its bounds -/
theorem modeData_identity (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (d : PairD) (cov : ℝ)
    (hZ : 0 < ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ)
    (hcov : cov * ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 = pDet N J d) :
    (modeData N J d cov).identity := by
  set φ := phi1 N J
  set l := dLam (S0op N J) 0
  obtain ⟨A, hA⟩ : ∃ A, A = Top N J ^ d.m := ⟨_, rfl⟩
  have hl : 0 < l := lam1_pos hN hJ
  have hμ : 0 < l ^ d.m := pow_pos hl _
  have hAsa : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by rw [hA]; exact Top_pow_isSelfAdjoint hN hJ d.m
  have hAφ : A φ = l ^ d.m • φ := by rw [hA]; exact Top_pow_dPhi hN hJ 0 d.m
  have hu := u1_ne hN hJ d.tyL d.iL
  have hv := u1_ne hN hJ d.tyR d.iR
  obtain ⟨hdet, hZe⟩ := det_expand A hAsa φ (phi1_inner_self hN hJ) (l ^ d.m) hAφ (L1 N J d.tyL d.iL)
    (LE N J d.tyL d.iL) (L1 N J d.tyR d.iR) (LE N J d.tyR d.iR) hu hv
  set ut := uTil N J d.tyL d.iL
  set vt := uTil N J d.tyR d.iR
  set eLv := epsL N J d.tyL d.iL
  set eRv := epsL N J d.tyR d.iR
  set u := u1 N J d.tyL d.iL
  set v := u1 N J d.tyR d.iR
  have hpdet : pDet N J d = detD A (LE N J d.tyL d.iL) (L1 N J d.tyL d.iL) (LE N J d.tyR d.iR) (L1 N J d.tyR d.iR) := by
    rw [hA]; rfl
  change detD A _ _ _ _ = u ^ 2 * v ^ 2 * (l ^ d.m * ⟪ut, A vt⟫_ℝ + detD A ut eLv vt eRv) at hdet
  change ⟪L1 N J d.tyL d.iL, A (L1 N J d.tyR d.iR)⟫_ℝ = u * v * (l ^ d.m + ⟪eLv, A eRv⟫_ℝ) at hZe
  have hmode := mode_expansion hN hJ d.m ut vt (uTil_mem hN hJ _ _) (uTil_mem hN hJ _ _) (uTil_orth hN hJ _ _)
  rw [← hA] at hmode
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hmode
  rw [← hA] at hZ hcov
  set Z := ⟪L1 N J d.tyL d.iL, A (L1 N J d.tyR d.iR)⟫_ℝ
  have hZne : Z ≠ 0 := hZ.ne'
  have huv : 0 < u * v := u1_mul_pos hN hJ _ _ _ _
  unfold ModeData.identity
  simp only [modeData, ← hA]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the identity (6)
    show cov * (Z / (u * v * l ^ d.m)) ^ 2 =
      (dLam (S0op N J) 1 / l) ^ d.m * (⟪dPhi (S0op N J) 1, ut⟫_ℝ * ⟪dPhi (S0op N J) 1, vt⟫_ℝ) +
      (dLam (S0op N J) 2 / l) ^ d.m * (⟪dPhi (S0op N J) 2, ut⟫_ℝ * ⟪dPhi (S0op N J) 2, vt⟫_ℝ) +
      (dLam (S0op N J) 3 / l) ^ d.m * (⟪dPhi (S0op N J) 3, ut⟫_ℝ * ⟪dPhi (S0op N J) 3, vt⟫_ℝ) +
      ⟪Q5 N J ut, A (Q5 N J vt)⟫_ℝ / l ^ d.m + detD A ut eLv vt eRv / l ^ (2 * d.m)
    have hc : cov = pDet N J d / Z ^ 2 := by field_simp; linarith [hcov]
    rw [hc, hpdet, hdet, hmode]
    simp only [div_pow, inv_pow]
    have hu0 : u ≠ 0 := hu
    have hv0 : v ≠ 0 := hv
    have hl0 : l ≠ 0 := hl.ne'
    have hlm : l ^ d.m ≠ 0 := pow_ne_zero _ hl0
    field_simp
    ring
  · -- 𝒩 > 0
    show 0 < Z / (u * v * l ^ d.m)
    exact div_pos hZ (mul_pos huv hμ)
  · exact dLam_nonneg _ (S0op_good hN hJ) 4
  · -- the bound on S_∞
    show |⟪Q5 N J ut, A (Q5 N J vt)⟫_ℝ / l ^ d.m| ≤ (dLam (S0op N J) 4 / l) ^ d.m * (‖Q5 N J ut‖ * ‖Q5 N J vt‖)
    have hQ : ‖A (Q5 N J vt)‖ ≤ dLam (S0op N J) 4 ^ d.m * ‖Q5 N J vt‖ := by
      rw [hA]; exact norm_Top_pow_le hN hJ 4 _ (Q5_mem hN hJ _) (fun j hj => inner_dPhi_Q5 hN hJ j hj _) d.m
    rw [abs_div, abs_of_pos hμ, div_pow, div_le_iff₀ hμ]
    calc |⟪Q5 N J ut, A (Q5 N J vt)⟫_ℝ| ≤ ‖Q5 N J ut‖ * ‖A (Q5 N J vt)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Q5 N J ut‖ * (dLam (S0op N J) 4 ^ d.m * ‖Q5 N J vt‖) := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _ = dLam (S0op N J) 4 ^ d.m / l ^ d.m * (‖Q5 N J ut‖ * ‖Q5 N J vt‖) * l ^ d.m := by
          field_simp
  · -- the bound on R_CE
    show |detD A ut eLv vt eRv / l ^ (2 * d.m)| ≤
      (dLam (S0op N J) 1 / l) ^ (2 * d.m) * (‖ut‖ * ‖eLv‖ * ‖vt‖ * ‖eRv‖)
    have hv1 : ‖A vt‖ ≤ dLam (S0op N J) 1 ^ d.m * ‖vt‖ := by
      rw [hA]
      exact norm_Top_pow_le hN hJ 1 _ (uTil_mem hN hJ _ _) (fun j hj => by
        have : j = 0 := by omega
        subst this; exact uTil_orth hN hJ _ _) d.m
    have he1 : ‖A eRv‖ ≤ dLam (S0op N J) 1 ^ d.m * ‖eRv‖ := by
      rw [hA]
      exact norm_Top_pow_le hN hJ 1 _ (epsL_mem hN hJ _ _) (fun j hj => by
        have : j = 0 := by omega
        subst this; exact epsL_orth hN hJ _ _) d.m
    have hμ2 : 0 < l ^ (2 * d.m) := pow_pos hl _
    have hl2 := dLam_nonneg _ (S0op_good hN hJ) 1
    rw [abs_div, abs_of_pos hμ2, div_pow, div_le_iff₀ hμ2]
    have hD := abs_det_le ut eLv (A vt) (A eRv)
    unfold detD
    calc |⟪ut, A vt⟫_ℝ * ⟪eLv, A eRv⟫_ℝ - ⟪ut, A eRv⟫_ℝ * ⟪eLv, A vt⟫_ℝ|
        ≤ ‖ut‖ * ‖eLv‖ * ‖A vt‖ * ‖A eRv‖ := hD
      _ ≤ ‖ut‖ * ‖eLv‖ * (dLam (S0op N J) 1 ^ d.m * ‖vt‖) * (dLam (S0op N J) 1 ^ d.m * ‖eRv‖) := by
          gcongr
      _ = dLam (S0op N J) 1 ^ (2 * d.m) / l ^ (2 * d.m) * (‖ut‖ * ‖eLv‖ * ‖vt‖ * ‖eRv‖) * l ^ (2 * d.m) := by
          field_simp
          ring

end G2S4a
