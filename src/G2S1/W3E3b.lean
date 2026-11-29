/-
G2S1.W3E3b (W3c;: (E3) ‖ũ‖ ≤ c_U J (c_U = 0.28 at N = 3, 0.181 at N = 4) and
(E4) ‖Q_5ũ‖ ≤ c_{Q5}J³ (0.59, 0.78) of Lemma A.4, the §A.8 table values.
Horizontal types: ‖P_1ũ‖ ≤ (1/N + O(J²))‖P_1y‖/|u¹₁| and ‖P_1y‖/|u¹₁| ≤ √(2/N)J(1 + O(J)) (margins 2.7% at N = 3 and
2.3% at N = 4); vertical types: ‖P_1ũ‖ ≤ √κ_1(N^{-1/2}e^{2J} + O(J)) (margin about 28%). (E4): Q_5ũ = Q_5Pũ + Q_5Q_wũ
on H, ‖Q_5P‖ ≤ √max(...) (Q5_parity) and ‖Q_5‖ ≤ 1 on H; 0.7496·0.28 + 0.35 = 0.560 ≤ 0.59 at N = 3.
-/
import G2S1.W3E3a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem cU_3 : cU 3 = 28 / 100 := if_pos rfl
theorem cU_4 : cU 4 = 181 / 1000 := if_neg (by norm_num)
theorem cQ5_3 : cQ5 3 = 59 / 100 := if_pos rfl
theorem cQ5_4 : cQ5 4 = 78 / 100 := if_neg (by norm_num)

/-- the level-1 R_τK^{1/2} coefficients at N = 3 -/
theorem cR_M3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) :
    ∀ k : Fin 4, k ≠ 0 → |cR 3 J τ (sIdx k)| ≤ 33336 / 100000 := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  obtain ⟨-, hK⟩ := kbounds3 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K3] at hU0 hU1
  obtain ⟨-, hcM⟩ := cR_sIdx hN hJ hJ' τ _ _ hU0 hU1
  intro i hi
  have h := hcM i hi
  push_cast at h
  have h2 : cR 3 J τ (sIdx i) ^ 2 ≤ (33336 / 100000) ^ 2 := by
    have : J ^ 2 * cR 3 J τ (sIdx i) ^ 2 ≤ J ^ 2 * (33336 / 100000) ^ 2 := by
      have hJ4 : J ^ 2 * J ^ 2 ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
      nlinarith [h]
    exact le_of_mul_le_mul_left this hp2
  rw [← sq_abs] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2

/-- the level-1 R_τK^{1/2} coefficients at N = 4 -/
theorem cR_M4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) :
    ∀ k : Fin 4, k ≠ 0 → |cR 4 J τ (sIdx k)| ≤ 25002 / 100000 := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  obtain ⟨-, hK⟩ := kbounds4 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K4] at hU0 hU1
  obtain ⟨-, hcM⟩ := cR_sIdx hN hJ hJ' τ _ _ hU0 hU1
  intro i hi
  have h := hcM i hi
  push_cast at h
  have h2 : cR 4 J τ (sIdx i) ^ 2 ≤ (25002 / 100000) ^ 2 := by
    have : J ^ 2 * cR 4 J τ (sIdx i) ^ 2 ≤ J ^ 2 * (25002 / 100000) ^ 2 := by
      have hJ4 : J ^ 2 * J ^ 2 ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
      nlinarith [h]
    exact le_of_mul_le_mul_left this hp2
  rw [← sq_abs] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2

/-- ‖P_1Ve_0‖ ≤ 0.81654J at N = 3 -/
theorem P1Ve0_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ‖Pw 3 (Vop 3 J (eL 3 0)) - ⟪eL 3 0, Vop 3 J (eL 3 0)⟫_ℝ • eL 3 0‖ ≤ 81654 / 100000 * J := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp2 := pow_pos hJ 2
  obtain ⟨-, hK⟩ := kbounds3 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K3] at hU0 hU1
  have k0 := (kConc_pos hN 0 hJ).le
  have k1 := (kConc_pos hN 1 hJ).le
  have a0 : kConc 3 0 J ^ 2 ≤ (1000017 / 1000000) ^ 2 := pow_le_pow_left₀ k0 hU0 2
  have a1 : kConc 3 1 J ^ 2 ≤ (33334 / 100000 * J) ^ 2 := pow_le_pow_left₀ k1 hU1 2
  have a2 : kConc 3 1 J ^ 2 * (2 * kConc 3 0 J ^ 2 + kConc 3 1 J ^ 2) ≤
      (33334 / 100000 * J) ^ 2 * (2 * (1000017 / 1000000) ^ 2 + (33334 / 100000 * J) ^ 2) :=
    mul_le_mul a1 (by linarith) (by positivity) (by positivity)
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
      _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
  have hb : ‖Pw 3 (Vop 3 J (eL 3 0)) - ⟪eL 3 0, Vop 3 J (eL 3 0)⟫_ℝ • eL 3 0‖ ^ 2 ≤ (81654 / 100000 * J) ^ 2 := by
    rw [norm_P1_Ve0_sq hN J]
    push_cast
    linarith [a2, hJ42]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hb

/-- ‖P_1Ve_0‖ ≤ 0.70714J at N = 4 -/
theorem P1Ve0_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ‖Pw 4 (Vop 4 J (eL 4 0)) - ⟪eL 4 0, Vop 4 J (eL 4 0)⟫_ℝ • eL 4 0‖ ≤ 70714 / 100000 * J := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp2 := pow_pos hJ 2
  obtain ⟨-, hK⟩ := kbounds4 hJ hJ1
  have hU0 := hK 0 (by norm_num)
  have hU1 := hK 1 (by norm_num)
  simp only [K4] at hU0 hU1
  have k0 := (kConc_pos hN 0 hJ).le
  have k1 := (kConc_pos hN 1 hJ).le
  have a0 : kConc 4 0 J ^ 2 ≤ (1000013 / 1000000) ^ 2 := pow_le_pow_left₀ k0 hU0 2
  have a1 : kConc 4 1 J ^ 2 ≤ (250003 / 1000000 * J) ^ 2 := pow_le_pow_left₀ k1 hU1 2
  have a2 : kConc 4 1 J ^ 2 * (2 * kConc 4 0 J ^ 2 + kConc 4 1 J ^ 2) ≤
      (250003 / 1000000 * J) ^ 2 * (2 * (1000013 / 1000000) ^ 2 + (250003 / 1000000 * J) ^ 2) :=
    mul_le_mul a1 (by linarith) (by positivity) (by positivity)
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
      _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
  have hb : ‖Pw 4 (Vop 4 J (eL 4 0)) - ⟪eL 4 0, Vop 4 J (eL 4 0)⟫_ℝ • eL 4 0‖ ^ 2 ≤ (70714 / 100000 * J) ^ 2 := by
    rw [norm_P1_Ve0_sq hN J]
    push_cast
    linarith [a2, hJ42]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hb

set_option maxHeartbeats 1000000 in
/-- (E3) for the horizontal types at N = 3 -/
theorem e3_hor_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 3 J ty i = Khalf 3 J (chainVec 3 J i)) (hLE : LE 3 J ty i = RKhalf 3 J τ (chainVec 3 J i))
    (hQ : ‖Qw 3 (uTil 3 J ty i)‖ ≤ 35 / 100 * J ^ 3) :
    ‖uTil 3 J ty i‖ ≤ 28 / 100 * J := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, hRφ⟩ := e2_facts3 hJ hJ1 τ
  obtain ⟨hP, hφ0⟩ := phi1_P_N3 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cChi1_3] at c1
  have c1' : ‖Qw 3 (G2S4a.phi1 3 J)‖ ≤ 174 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hB0 := P1Ve0_N3 hJ hJ1
  have hM := cR_M3 hJ hJ1 τ
  have hRφu : 33335 / 100000 * J + 33336 / 100000 * (272231 / 1000000 * J ^ 2) + 5 / 29 * J * (174 / 1000 * J ^ 4) ≤
      3344 / 10000 * J := by
    have a1 : J ^ 2 ≤ J * (1 / 100) := by nlinarith
    have a2 : J * (174 / 1000 * J ^ 4) ≤ J * (174 / 1000 * (1 / 100000000)) :=
      mul_le_mul_of_nonneg_left (by linarith) hJ.le
    nlinarith
  obtain ⟨hu, hY, hYP⟩ := hor_chain_facts hN hJ hJ' i (9999 / 10000) (215 / 1000 * J ^ 4)
    (272231 / 1000000 * J ^ 2) (174 / 1000 * J ^ 4) (81654 / 100000 * J) hk21 hk10 hlam1 hφ1 (by norm_num) hb hE hP
    c1' hB0
  have hE1 : 1 + 215 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hJ3 : J ^ 3 ≤ J * (1 / 10000) := by
    calc J ^ 3 = J * J ^ 2 := by ring
      _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
  have hJ3' : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ6 : J ^ 6 ≤ J ^ 3 * (1 / 1000000) := by
    calc J ^ 6 = J ^ 3 * J ^ 3 := by ring
      _ ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3' hp3.le
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
      _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
  have hYm : max (Real.exp (2 * J) / (9999 / 10000)) (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) *
      (1 + 215 / 1000 * J ^ 4))) ≤ 103 / 100 := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · have := mul_le_mul he (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) (by positivity) (by norm_num)
      linarith
  have hPm : max (81654 / 100000 * J / (9999 / 10000)) (Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4) *
      (81654 / 100000 * J) + Real.exp (2 * J) * (Real.sqrt (kap1 3 J) * (272231 / 1000000 * J ^ 2 +
      215 / 1000 * J ^ 4) + Real.sqrt (kap2 3 J) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4))) ≤
      81663 / 100000 * J := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · have t1 : Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4) * (81654 / 100000 * J) ≤
          100003 / 100000 * (100000001 / 100000000) * (81654 / 100000 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) (by positivity)
      have hPE : 272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4 ≤ 273 / 1000 * J ^ 2 := by linarith
      have hXE : 174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4 ≤ 389 / 1000 * J ^ 4 := by linarith
      have t2 : Real.sqrt (kap1 3 J) * (272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4) +
          Real.sqrt (kap2 3 J) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4) ≤
          33335 / 100000 * J * (273 / 1000 * J ^ 2) + J ^ 2 / 11 * (389 / 1000 * J ^ 4) :=
        add_le_add (mul_le_mul hs1 hPE (by positivity) (by positivity))
          (mul_le_mul hs2 hXE (by positivity) (by positivity))
      have t3 := mul_le_mul he t2 (by positivity) (by norm_num)
      linarith [t1, t3, hJ3, hJ6]
  have hY' := hY.trans (mul_le_mul_of_nonneg_right hYm (abs_nonneg _))
  have hYP' := hYP.trans (mul_le_mul_of_nonneg_right hPm (abs_nonneg _))
  have hcore := e3_hor_core hN hJ ty τ i hL1 hLE (33336 / 100000) (3344 / 10000 * J) (103 / 100)
    (81663 / 100000 * J) (33335 / 100000 * J) hM (hRφ.trans hRφu) hu hY' hYP' hs1
  have hlo := norm_le_orth hN (G2S4a.phi1 3 J) (uTil 3 J ty i) (dPhi_mem hN hJ 0) (uTil_mem hN hJ ty i)
    (uTil_orth ty i) (99996 / 100000) (2723 / 10000 * J ^ 2) (by norm_num) hφ0 (by linarith)
  have hδ : (99997 / 100000 : ℝ) ≤ 1 - 2723 / 10000 * J ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_right hδ (norm_nonneg (uTil 3 J ty i))
  linarith [hlo, hcore, hQ, hJ3, hm]

set_option maxHeartbeats 1000000 in
/-- (E3) for the horizontal types at N = 4 -/
theorem e3_hor_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (τ : Fin 3) (i : ℕ)
    (hL1 : L1 4 J ty i = Khalf 4 J (chainVec 4 J i)) (hLE : LE 4 J ty i = RKhalf 4 J τ (chainVec 4 J i))
    (hQ : ‖Qw 4 (uTil 4 J ty i)‖ ≤ 45 / 100 * J ^ 3) :
    ‖uTil 4 J ty i‖ ≤ 181 / 1000 * J := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, hRφ⟩ := e2_facts4 hJ hJ1 τ
  obtain ⟨hP, hφ0⟩ := phi1_P_N4 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have c1' : ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hB0 := P1Ve0_N4 hJ hJ1
  have hM := cR_M4 hJ hJ1 τ
  have hRφu : 25001 / 100000 * J + 25002 / 100000 * (176801 / 1000000 * J ^ 2) + 11 / 100 * J * (103 / 1000 * J ^ 4) ≤
      2506 / 10000 * J := by
    have a1 : J ^ 2 ≤ J * (1 / 100) := by nlinarith
    have a2 : J * (103 / 1000 * J ^ 4) ≤ J * (103 / 1000 * (1 / 100000000)) :=
      mul_le_mul_of_nonneg_left (by linarith) hJ.le
    nlinarith
  obtain ⟨hu, hY, hYP⟩ := hor_chain_facts hN hJ hJ' i (9999 / 10000) (102 / 1000 * J ^ 4)
    (176801 / 1000000 * J ^ 2) (103 / 1000 * J ^ 4) (70714 / 100000 * J) hk21 hk10 hlam1 hφ1 (by norm_num) hb hE hP
    c1' hB0
  have hE1 : 1 + 102 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hJ3 : J ^ 3 ≤ J * (1 / 10000) := by
    calc J ^ 3 = J * J ^ 2 := by ring
      _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
  have hJ3' : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ6 : J ^ 6 ≤ J ^ 3 * (1 / 1000000) := by
    calc J ^ 6 = J ^ 3 * J ^ 3 := by ring
      _ ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3' hp3.le
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
      _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
  have hYm : max (Real.exp (2 * J) / (9999 / 10000)) (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) *
      (1 + 102 / 1000 * J ^ 4))) ≤ 103 / 100 := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · have := mul_le_mul he (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) (by positivity) (by norm_num)
      linarith
  have hPm : max (70714 / 100000 * J / (9999 / 10000)) (Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) *
      (70714 / 100000 * J) + Real.exp (2 * J) * (Real.sqrt (kap1 4 J) * (176801 / 1000000 * J ^ 2 +
      102 / 1000 * J ^ 4) + Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4))) ≤
      70722 / 100000 * J := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · have t1 : Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) * (70714 / 100000 * J) ≤
          100002 / 100000 * (100000001 / 100000000) * (70714 / 100000 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) (by positivity)
      have hPE : 176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4 ≤ 1769 / 10000 * J ^ 2 := by linarith
      have hXE : 103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4 ≤ 205 / 1000 * J ^ 4 := by linarith
      have t2 : Real.sqrt (kap1 4 J) * (176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4) +
          Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4) ≤
          25001 / 100000 * J * (1769 / 10000 * J ^ 2) + J ^ 2 / 19 * (205 / 1000 * J ^ 4) :=
        add_le_add (mul_le_mul hs1 hPE (by positivity) (by positivity))
          (mul_le_mul hs2 hXE (by positivity) (by positivity))
      have t3 := mul_le_mul he t2 (by positivity) (by norm_num)
      linarith [t1, t3, hJ3, hJ6]
  have hY' := hY.trans (mul_le_mul_of_nonneg_right hYm (abs_nonneg _))
  have hYP' := hYP.trans (mul_le_mul_of_nonneg_right hPm (abs_nonneg _))
  have hcore := e3_hor_core hN hJ ty τ i hL1 hLE (25002 / 100000) (2506 / 10000 * J) (103 / 100)
    (70722 / 100000 * J) (25001 / 100000 * J) hM (hRφ.trans hRφu) hu hY' hYP' hs1
  have hlo := norm_le_orth hN (G2S4a.phi1 4 J) (uTil 4 J ty i) (dPhi_mem hN hJ 0) (uTil_mem hN hJ ty i)
    (uTil_orth ty i) (99996 / 100000) (17683 / 100000 * J ^ 2) (by norm_num) hφ0 (by linarith)
  have hδ : (99998 / 100000 : ℝ) ≤ 1 - 17683 / 100000 * J ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_right hδ (norm_nonneg (uTil 4 J ty i))
  linarith [hlo, hcore, hQ, hJ3, hm]

set_option maxHeartbeats 1000000 in
/-- (E3) in the vertical form at N = 3: x = u⁻¹K^{1/2}(X - c)VK^{1/2}h with |c||u¹₁| ≤ ‖φ_1‖‖TXh‖ and x ⊥ φ_1 -/
theorem e3_ver_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (i : ℕ) (c : ℝ)
    (hc : |c| * |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| ≤
      ‖G2S4a.phi1 3 J‖ * ‖TX 3 J ((Top 3 J ^ i) (bvec 3 J))‖) (x : Lp ℝ 2 (mu3 3))
    (hx : x = (⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ)⁻¹ •
      Khalf 3 J (mop (mu3 3) (vJ 3 J * (XC 3 - c • 1)) (Khalf 3 J ((Top 3 J ^ i) (bvec 3 J)))))
    (horth : ⟪G2S4a.phi1 3 J, x⟫_ℝ = 0) : ‖x‖ ≤ 28 / 100 * J := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts3 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, -⟩ := e2_facts3 hJ hJ1 0
  obtain ⟨hP, hφ0⟩ := phi1_P_N3 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cChi1_3] at c1
  have c1' : ‖Qw 3 (G2S4a.phi1 3 J)‖ ≤ 174 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hB0 := P1Ve0_N3 hJ hJ1
  obtain ⟨u', hsplit, hεH, hu'0, hu, hTX⟩ := vert_setup hN hJ hJ' i (215 / 1000 * J ^ 4) hk21 hk10 hlam1 hφ1
    (by linarith) (hE i)
  have hu0 := lt_of_lt_of_le hu'0 hu
  have hE1 : 1 + 215 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hcabs : |c| ≤ 103 / 100 := by
    have hc' := hc
    rw [hφ1, one_mul] at hc'
    have a1 : |c| * |u'| ≤ |c| * |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| :=
      mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    have a2 : Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) * (|u'| * (1 + 215 / 1000 * J ^ 4)))) ≤
        100003 / 100000 * (10203 / 10000 * (100003 / 100000 * (|u'| * (100000001 / 100000000)))) :=
      mul_le_mul hsk0 (mul_le_mul he (mul_le_mul hsk0 (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
        (by positivity) (by norm_num)) (by positivity) (by norm_num)) (by positivity) (by norm_num)
    have a4 : |c| * |u'| ≤ 103 / 100 * |u'| := by linarith [a1, a2, hc', hTX, hu'0.le]
    exact le_of_mul_le_mul_right a4 hu'0
  have hxH : x ∈ Hinv 3 := by
    rw [hx]
    exact (Hinv 3).smul_mem _ (Khalf_mem hN hJ _ (mopIns_mem J _ (fun A y => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, XC_rot]) _
      (Khalf_mem hN hJ _ (Top_pow_mem hN hJ i _ (bvec_mem hN hJ)))))
  have hQ := e2_ver_N3 hJ hJ1 i c hc
  have hcore := e3_ver_core hN hJ hJ' _ u' c _ _ (dPhi_mem hN hJ 0) hεH hφ1 (272231 / 1000000 * J ^ 2)
    (174 / 1000 * J ^ 4) (215 / 1000 * J ^ 4) (81654 / 100000 * J) hP c1' (hE i) hB0 hu hu0
  rw [← hsplit, ← hx] at hcore
  rw [← hx] at hQ
  have hs3 : (Real.sqrt ((3 : ℕ) : ℝ))⁻¹ ≤ 57736 / 100000 := by
    have h1 : (173205 / 100000 : ℝ) ≤ Real.sqrt ((3 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : 0 < Real.sqrt ((3 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) h1
    rw [inv_eq_one_div, div_le_iff₀ h2]
    linarith
  have hJ3' : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ6 : J ^ 6 ≤ 1 / 1000000000000 := by
    have h33 := mul_le_mul hJ3' hJ3' hp3.le (by norm_num)
    nlinarith [h33]
  have hB : Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4) *
      ((Real.sqrt ((3 : ℕ) : ℝ))⁻¹ * Real.exp (2 * J) + |c| * (81654 / 100000 * J)) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 3 J) * (272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4) +
        Real.sqrt (kap2 3 J) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4)) ≤ 6 / 10 := by
    have ta := mul_le_mul hs3 he (Real.exp_pos _).le (by norm_num)
    have tb := mul_le_mul_of_nonneg_right hcabs (by positivity : (0 : ℝ) ≤ 81654 / 100000 * J)
    have hA : (Real.sqrt ((3 : ℕ) : ℝ))⁻¹ * Real.exp (2 * J) + |c| * (81654 / 100000 * J) ≤ 5976 / 10000 := by
      linarith
    have t1 := mul_le_mul (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) hA (by positivity) (by norm_num)
    have hc1 : 1 + |c| ≤ 203 / 100 := by linarith
    have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
      calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
        _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
    have hPE : 272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4 ≤ 273 / 1000 * J ^ 2 := by linarith
    have hXE : 174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4 ≤ 389 / 1000 * J ^ 4 := by linarith
    have t2 : Real.sqrt (kap1 3 J) * (272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4) +
        Real.sqrt (kap2 3 J) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4) ≤
        33335 / 100000 * J * (273 / 1000 * J ^ 2) + J ^ 2 / 11 * (389 / 1000 * J ^ 4) :=
      add_le_add (mul_le_mul hs1 hPE (by positivity) (by positivity))
        (mul_le_mul hs2 hXE (by positivity) (by positivity))
    have t3 := mul_le_mul (mul_le_mul he hc1 (by positivity) (by norm_num)) t2 (by positivity) (by norm_num)
    linarith [t1, t3, hJ3', hJ6]
  have hP1x := hcore.trans (mul_le_mul hs1 hB (by positivity) (by positivity))
  have hlo := norm_le_orth hN (G2S4a.phi1 3 J) x (dPhi_mem hN hJ 0) hxH horth (99996 / 100000)
    (2723 / 10000 * J ^ 2) (by norm_num) hφ0 (by nlinarith [mul_le_mul_of_nonneg_left hJ2 hp2.le])
  have hδ : (99997 / 100000 : ℝ) ≤ 1 - 2723 / 10000 * J ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_right hδ (norm_nonneg x)
  have hJ3 : J ^ 3 ≤ J * (1 / 10000) := by
    calc J ^ 3 = J * J ^ 2 := by ring
      _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
  linarith [hlo, hP1x, hQ, hJ3, hm]

set_option maxHeartbeats 1000000 in
/-- (E3) in the vertical form at N = 4 -/
theorem e3_ver_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (i : ℕ) (c : ℝ)
    (hc : |c| * |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| ≤
      ‖G2S4a.phi1 4 J‖ * ‖TX 4 J ((Top 4 J ^ i) (bvec 4 J))‖) (x : Lp ℝ 2 (mu3 4))
    (hx : x = (⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ)⁻¹ •
      Khalf 4 J (mop (mu3 4) (vJ 4 J * (XC 4 - c • 1)) (Khalf 4 J ((Top 4 J ^ i) (bvec 4 J)))))
    (horth : ⟪G2S4a.phi1 4 J, x⟫_ℝ = 0) : ‖x‖ ≤ 181 / 1000 * J := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, -⟩ := e2_facts4 hJ hJ1 0
  obtain ⟨hP, hφ0⟩ := phi1_P_N4 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have c1' : ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hB0 := P1Ve0_N4 hJ hJ1
  obtain ⟨u', hsplit, hεH, hu'0, hu, hTX⟩ := vert_setup hN hJ hJ' i (102 / 1000 * J ^ 4) hk21 hk10 hlam1 hφ1
    (by linarith) (hE i)
  have hu0 := lt_of_lt_of_le hu'0 hu
  have hE1 : 1 + 102 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hcabs : |c| ≤ 103 / 100 := by
    have hc' := hc
    rw [hφ1, one_mul] at hc'
    have a1 : |c| * |u'| ≤ |c| * |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| :=
      mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    have a2 : Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) * (|u'| * (1 + 102 / 1000 * J ^ 4)))) ≤
        100002 / 100000 * (10203 / 10000 * (100002 / 100000 * (|u'| * (100000001 / 100000000)))) :=
      mul_le_mul hsk0 (mul_le_mul he (mul_le_mul hsk0 (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
        (by positivity) (by norm_num)) (by positivity) (by norm_num)) (by positivity) (by norm_num)
    have a4 : |c| * |u'| ≤ 103 / 100 * |u'| := by linarith [a1, a2, hc', hTX, hu'0.le]
    exact le_of_mul_le_mul_right a4 hu'0
  have hxH : x ∈ Hinv 4 := by
    rw [hx]
    exact (Hinv 4).smul_mem _ (Khalf_mem hN hJ _ (mopIns_mem J _ (fun A y => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, XC_rot]) _
      (Khalf_mem hN hJ _ (Top_pow_mem hN hJ i _ (bvec_mem hN hJ)))))
  have hQ := e2_ver_N4 hJ hJ1 i c hc
  have hcore := e3_ver_core hN hJ hJ' _ u' c _ _ (dPhi_mem hN hJ 0) hεH hφ1 (176801 / 1000000 * J ^ 2)
    (103 / 1000 * J ^ 4) (102 / 1000 * J ^ 4) (70714 / 100000 * J) hP c1' (hE i) hB0 hu hu0
  rw [← hsplit, ← hx] at hcore
  rw [← hx] at hQ
  have hs4 : (Real.sqrt ((4 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.sqrt ((4 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : 0 < Real.sqrt ((4 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) h1
    rw [inv_eq_one_div, div_le_iff₀ h2]
    linarith
  have hJ3' : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ6 : J ^ 6 ≤ 1 / 1000000000000 := by
    have h33 := mul_le_mul hJ3' hJ3' hp3.le (by norm_num)
    nlinarith [h33]
  have hB : Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) *
      ((Real.sqrt ((4 : ℕ) : ℝ))⁻¹ * Real.exp (2 * J) + |c| * (70714 / 100000 * J)) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 4 J) * (176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4) +
        Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4)) ≤ 52 / 100 := by
    have ta := mul_le_mul hs4 he (Real.exp_pos _).le (by norm_num)
    have tb := mul_le_mul_of_nonneg_right hcabs (by positivity : (0 : ℝ) ≤ 70714 / 100000 * J)
    have hA : (Real.sqrt ((4 : ℕ) : ℝ))⁻¹ * Real.exp (2 * J) + |c| * (70714 / 100000 * J) ≤ 5175 / 10000 := by
      linarith
    have t1 := mul_le_mul (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) hA (by positivity) (by norm_num)
    have hc1 : 1 + |c| ≤ 203 / 100 := by linarith
    have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
      calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
        _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
    have hPE : 176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4 ≤ 1769 / 10000 * J ^ 2 := by linarith
    have hXE : 103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4 ≤ 205 / 1000 * J ^ 4 := by linarith
    have t2 : Real.sqrt (kap1 4 J) * (176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4) +
        Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4) ≤
        25001 / 100000 * J * (1769 / 10000 * J ^ 2) + J ^ 2 / 19 * (205 / 1000 * J ^ 4) :=
      add_le_add (mul_le_mul hs1 hPE (by positivity) (by positivity))
        (mul_le_mul hs2 hXE (by positivity) (by positivity))
    have t3 := mul_le_mul (mul_le_mul he hc1 (by positivity) (by norm_num)) t2 (by positivity) (by norm_num)
    linarith [t1, t3, hJ3', hJ6]
  have hP1x := hcore.trans (mul_le_mul hs1 hB (by positivity) (by positivity))
  have hlo := norm_le_orth hN (G2S4a.phi1 4 J) x (dPhi_mem hN hJ 0) hxH horth (99996 / 100000)
    (17683 / 100000 * J ^ 2) (by norm_num) hφ0 (by nlinarith [mul_le_mul_of_nonneg_left hJ2 hp2.le])
  have hδ : (99998 / 100000 : ℝ) ≤ 1 - 17683 / 100000 * J ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_right hδ (norm_nonneg x)
  have hJ3 : J ^ 3 ≤ J * (1 / 10000) := by
    calc J ^ 3 = J * J ^ 2 := by ring
      _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
  linarith [hlo, hP1x, hQ, hJ3, hm]

/-- (E3) at N = 3, all five types -/
theorem errE3_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (i : ℕ) :
    ‖uTil 3 J ty i‖ ≤ 28 / 100 * J := by
  have hN : 2 ≤ 3 := by norm_num
  cases ty
  · exact e3_hor_N3 hJ hJ1 EType.t 0 i (L1_t hN hJ i) rfl (errE2_hor_N3 hJ hJ1 EType.t rfl i)
  · exact e3_hor_N3 hJ hJ1 EType.h 1 i (L1_h hN hJ i) rfl (errE2_hor_N3 hJ hJ1 EType.h rfl i)
  · exact e3_hor_N3 hJ hJ1 EType.bb 2 i (L1_bb hN hJ i) rfl (errE2_hor_N3 hJ hJ1 EType.bb rfl i)
  · have ho := uTil_orth (N := 3) (J := J) EType.a i
    rw [uTil_a_eq] at ho ⊢
    refine e3_ver_N3 hJ hJ1 i _ ?_ _ rfl ho
    exact (w3_absdiv_mul_le _ _).trans (abs_real_inner_le_norm _ _)
  · have hφf : flipL 3 (G2S4a.phi1 3 J) = G2S4a.phi1 3 J := (errE0_parity (N := 3) (Or.inl rfl) hJ hJ1).1
    have ho : ⟪G2S4a.phi1 3 J, flipL 3 (uTil 3 J EType.b i)⟫_ℝ = 0 := by
      rw [← flipL_adj, hφf, uTil_orth]
    have e : ‖TY 3 J ((Top 3 J ^ i) (bvec 3 J))‖ = ‖TX 3 J ((Top 3 J ^ i) (bvec 3 J))‖ := by
      rw [← flipL_norm (TY 3 J _), flipL_TY hN hJ, flipL_Tpow_b hN hJ]
    rw [← flipL_norm]
    rw [uTil_b_eq, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ, flipL_Tpow_b hN hJ] at ho ⊢
    refine e3_ver_N3 hJ hJ1 i _ ?_ _ rfl ho
    refine (w3_absdiv_mul_le _ _).trans ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [e]

/-- (E3) at N = 4, all five types -/
theorem errE3_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (i : ℕ) :
    ‖uTil 4 J ty i‖ ≤ 181 / 1000 * J := by
  have hN : 2 ≤ 4 := by norm_num
  cases ty
  · exact e3_hor_N4 hJ hJ1 EType.t 0 i (L1_t hN hJ i) rfl (errE2_hor_N4 hJ hJ1 EType.t rfl i)
  · exact e3_hor_N4 hJ hJ1 EType.h 1 i (L1_h hN hJ i) rfl (errE2_hor_N4 hJ hJ1 EType.h rfl i)
  · exact e3_hor_N4 hJ hJ1 EType.bb 2 i (L1_bb hN hJ i) rfl (errE2_hor_N4 hJ hJ1 EType.bb rfl i)
  · have ho := uTil_orth (N := 4) (J := J) EType.a i
    rw [uTil_a_eq] at ho ⊢
    refine e3_ver_N4 hJ hJ1 i _ ?_ _ rfl ho
    exact (w3_absdiv_mul_le _ _).trans (abs_real_inner_le_norm _ _)
  · have hφf : flipL 4 (G2S4a.phi1 4 J) = G2S4a.phi1 4 J := (errE0_parity (N := 4) (Or.inr rfl) hJ hJ1).1
    have ho : ⟪G2S4a.phi1 4 J, flipL 4 (uTil 4 J EType.b i)⟫_ℝ = 0 := by
      rw [← flipL_adj, hφf, uTil_orth]
    have e : ‖TY 4 J ((Top 4 J ^ i) (bvec 4 J))‖ = ‖TX 4 J ((Top 4 J ^ i) (bvec 4 J))‖ := by
      rw [← flipL_norm (TY 4 J _), flipL_TY hN hJ, flipL_Tpow_b hN hJ]
    rw [← flipL_norm]
    rw [uTil_b_eq, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ, flipL_Tpow_b hN hJ] at ho ⊢
    refine e3_ver_N4 hJ hJ1 i _ ?_ _ rfl ho
    refine (w3_absdiv_mul_le _ _).trans ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [e]

/-- **(E3) of Lemma A.4 at N = 3 and N = 4** -/
theorem errE3 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ (ty : EType) (i : ℕ), ‖uTil N J ty i‖ ≤ cU N * J := by
  intro ty i
  rcases hN with rfl | rfl
  · rw [cU_3]; exact errE3_N3 hJ hJ1 ty i
  · rw [cU_4]; exact errE3_N4 hJ hJ1 ty i

/-- **(E4) of Lemma A.4 at N = 3 and N = 4** -/
theorem errE4 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ (ty : EType) (i : ℕ), ‖Q5 N J (uTil N J ty i)‖ ≤ cQ5 N * J ^ 3 := by
  intro ty i
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> norm_num
  have hdec : ∀ m < 4, dLam (S0op N J) (m + 1) < dLam (S0op N J) m := by
    rcases hN with rfl | rfl
    · exact lam_dec3 hJ hJ1
    · exact lam_dec4 hJ hJ1
  have hx := uTil_mem hN2 hJ ty i
  have hQQ : ‖Q5 N J (Qw N (uTil N J ty i))‖ ≤ ‖Qw N (uTil N J ty i)‖ := by
    have h := Q5_norm_sq hN2 hJ (fun j => dPhi (S0op N J) j) (fun j => rfl) (dPhi_orthonormal4 hN2 hJ hdec)
      _ (Qw_mem hN2 (uTil N J ty i))
    have h2 : ‖Q5 N J (Qw N (uTil N J ty i))‖ ^ 2 ≤ ‖Qw N (uTil N J ty i)‖ ^ 2 := by
      rw [h]; exact sub_le_self _ (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hQP := Q5_parity hN hJ hJ1 _ (Pw_mem_H4 (uTil N J ty i))
  have hsplit : ‖Q5 N J (uTil N J ty i)‖ ≤ ‖Q5 N J (Pw N (uTil N J ty i))‖ + ‖Q5 N J (Qw N (uTil N J ty i))‖ := by
    have e : Q5 N J (uTil N J ty i) = Q5 N J (Pw N (uTil N J ty i)) + Q5 N J (Qw N (uTil N J ty i)) := by
      rw [← map_add, Pw_add_Qw _ hx]
    rw [e]; exact norm_add_le _ _
  have hPn : ‖Pw N (uTil N J ty i)‖ ≤ ‖uTil N J ty i‖ := norm_Pw_le hN2 _
  have hE2 := errE2 hN hJ hJ1 ty i
  have hE3 := errE3 hN hJ hJ1 ty i
  obtain ⟨c1, c2⟩ := errE0_chi hN hJ hJ1
  have q2 := c2 2 (by norm_num) (by norm_num)
  have q3 := c2 3 (by norm_num) (by norm_num)
  have q4 := c2 4 (by norm_num) (by norm_num)
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hp4 := pow_pos hJ 4
  have hJ8 : J ^ 8 ≤ J ^ 4 * (1 / 100000000) := by
    have h4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
    calc J ^ 8 = J ^ 4 * J ^ 4 := by ring
      _ ≤ J ^ 4 * (1 / 100000000) := mul_le_mul_of_nonneg_left h4 hp4.le
  have a1 := pow_le_pow_left₀ (norm_nonneg _) c1 2
  have a2 := pow_le_pow_left₀ (norm_nonneg _) q2 2
  have a3 := pow_le_pow_left₀ (norm_nonneg _) q3 2
  have a4 := pow_le_pow_left₀ (norm_nonneg _) q4 2
  rcases hN with rfl | rfl
  · rw [cQ5_3]
    rw [cChi1_3] at a1
    rw [cChi_3] at a2 a3 a4
    have hS : Real.sqrt (max (‖Qw 3 (phi 3 J 1)‖ ^ 2 + ‖Qw 3 (phi 3 J 2)‖ ^ 2 + ‖Qw 3 (phi 3 J 4)‖ ^ 2)
        (‖Qw 3 (phi 3 J 3)‖ ^ 2)) ≤ 7496 / 10000 * J ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, max_le ?_ ?_⟩
      · linarith [a1, a2, a4, hJ8]
      · linarith [a3]
    have hc35 : (if ty.isHor then cE2h 3 else cE2v 3) ≤ 35 / 100 := by
      split_ifs <;> norm_num [cE2h, cE2v]
    have hQw := hE2.trans (mul_le_mul_of_nonneg_right hc35 hp3.le)
    have hPu := mul_le_mul hS (hPn.trans hE3) (norm_nonneg _) (by positivity)
    rw [cU_3] at hPu
    linarith [hsplit, hQP, hQQ, hQw, hPu]
  · rw [cQ5_4]
    rw [cChi1_4] at a1
    rw [cChi_4] at a2 a3 a4
    have hS : Real.sqrt (max (‖Qw 4 (phi 4 J 1)‖ ^ 2 + ‖Qw 4 (phi 4 J 2)‖ ^ 2 + ‖Qw 4 (phi 4 J 4)‖ ^ 2)
        (‖Qw 4 (phi 4 J 3)‖ ^ 2)) ≤ 587 / 1000 * J ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, max_le ?_ ?_⟩
      · linarith [a1, a2, a4, hJ8]
      · linarith [a3]
    have hc45 : (if ty.isHor then cE2h 4 else cE2v 4) ≤ 45 / 100 := by
      split_ifs <;> norm_num [cE2h, cE2v]
    have hQw := hE2.trans (mul_le_mul_of_nonneg_right hc45 hp3.le)
    have hPu := mul_le_mul hS (hPn.trans hE3) (norm_nonneg _) (by positivity)
    rw [cU_4] at hPu
    linarith [hsplit, hQP, hQQ, hQw, hPu]

end G2S1W
