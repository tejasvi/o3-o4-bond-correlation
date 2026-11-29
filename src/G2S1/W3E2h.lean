/-
G2S1.W3E2h (W3c;: (E2) for the vertical edge types a, b (≤ 0.05J³ at N = 3,
≤ 0.03J³ at N = 4, the §A.8 table values) and errE2 (Lemma A.4 (E2)) at both N.
ũ_a = K^{1/2}(X - c_e)VK^{1/2}h/u¹₁ with h = T^i b = u'(φ_1 + ε) and u¹₁ = λ_1u', so
‖Q_wũ_a‖ ≤ √κ_2‖Q_w((X - c_e)VK^{1/2}h)‖/|u¹₁| (W3E2g), and |c_e| ≤ ‖TXh‖/|u¹₁| ≤ κ_0e^{2J}(1 + ‖ε‖)/λ_1 ≤ 1.03.
Type b is type a under the top-bottom reflection: flipL fixes h = T^i b, commutes with K^{1/2} and Q_w, and carries
(Y - c)V to (X - c)V; also ‖TYh‖ = ‖TXh‖.
-/
import G2S1.W3E2g

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem cE2h_3 : cE2h 3 = 35 / 100 := if_pos rfl
theorem cE2h_4 : cE2h 4 = 45 / 100 := if_neg (by norm_num)
theorem cE2v_3 : cE2v 3 = 5 / 100 := if_pos rfl
theorem cE2v_4 : cE2v 4 = 3 / 100 := if_neg (by norm_num)

theorem w3_absdiv_mul_le (a u : ℝ) : |a / u| * |u| ≤ |a| := by
  rw [abs_div]
  rcases eq_or_ne |u| 0 with h | h
  · rw [h, mul_zero]; exact abs_nonneg _
  · rw [div_mul_cancel₀ _ h]

/-! ### The reflection carries type b to type a -/

theorem Yf_flip (x : Col N) : Yf (flipC N x) = Xf x := by
  simp only [Xf, Yf, flipC_apply']
  have e1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right _ _
  rw [e1, e2, dot_comm]

theorem flipL_mop (v w : C(Col N, ℝ)) (hvw : ∀ x, v (flipC N x) = w x) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (mop (mu3 N) v f) = mop (mu3 N) w (flipL N f) := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (mop (mu3 N) v f : Col N → ℝ) (flipC N x)) =ᵐ[mu3 N]
      fun x => v (flipC N x) * (f : Col N → ℝ) (flipC N x) :=
    mp_flipC.quasiMeasurePreserving.ae_eq_comp (mop_ae (mu3 N) v f)
  filter_upwards [flipL_ae (mop (mu3 N) v f), h1, mop_ae (mu3 N) w (flipL N f), flipL_ae f]
    with x a1 a2 a3 a4
  rw [a1, Function.comp_apply, a2, a3, a4, Function.comp_apply, hvw]

theorem flipL_YX (J c : ℝ) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (mop (mu3 N) (vJ N J * (YC N - c • 1)) f) = mop (mu3 N) (vJ N J * (XC N - c • 1)) (flipL N f) := by
  refine flipL_mop _ _ (fun x => ?_) f
  have e : YC N (flipC N x) = XC N x := Yf_flip x
  simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    vJ_flip, e]

theorem flipL_TY (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) :
    flipL N (TY N J f) = TX N J (flipL N f) := by
  have hv : ∀ x, (vJ N J * YC N) (flipC N x) = (vJ N J * XC N) x := fun x => by
    have e : YC N (flipC N x) = XC N x := Yf_flip x
    simp only [ContinuousMap.mul_apply, vJ_flip, e]
  show flipL N (Khalf N J (mop (mu3 N) (vJ N J * YC N) (Khalf N J f))) =
    Khalf N J (mop (mu3 N) (vJ N J * XC N) (Khalf N J (flipL N f)))
  rw [flipL_Khalf hN hJ, flipL_mop _ _ hv, flipL_Khalf hN hJ]

theorem flipL_bvec (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : flipL N (bvec N J) = bvec N J := by
  have e : Equiv.swap (1 : Fin 4) 3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h1 : flipL N (one N) = one N := by
    rw [← eL0_eq_one, flipL_eL hN, e]
  show flipL N (Khalf N J (Vop N J (one N))) = Khalf N J (Vop N J (one N))
  rw [flipL_Khalf hN hJ, flipL_Vop, h1]

theorem flipL_Tpow_b (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    flipL N ((Top N J ^ i) (bvec N J)) = (Top N J ^ i) (bvec N J) := by
  induction i with
  | zero => rw [pow_zero, ContinuousLinearMap.one_apply, flipL_bvec hN hJ]
  | succ k ih => rw [pow_apply_succ, flipL_Top hN hJ, ih]

/-- ũ for the vertical type b: K^{1/2}(Y - c_e)V K^{1/2}h/u¹₁ with h = T^i b -/
theorem uTil_b_eq {J : ℝ} (i : ℕ) :
    uTil N J EType.b i = (⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ)⁻¹ •
      Khalf N J (mop (mu3 N) (vJ N J * (YC N - (⟪G2S4a.phi1 N J, TY N J ((Top N J ^ i) (bvec N J))⟫_ℝ /
        ⟪G2S4a.phi1 N J, Top N J ((Top N J ^ i) (bvec N J))⟫_ℝ) • 1)) (Khalf N J ((Top N J ^ i) (bvec N J)))) := by
  have hL1 : L1 N J EType.b i = Top N J ((Top N J ^ i) (bvec N J)) := by
    show (Top N J ^ (i + 1)) (bvec N J) = _
    rw [pow_apply_succ]
  unfold uTil uT
  rw [hL1, show LE N J EType.b i = TY N J ((Top N J ^ i) (bvec N J)) from rfl]
  congr 1
  set h := (Top N J ^ i) (bvec N J)
  set c := ⟪G2S4a.phi1 N J, TY N J h⟫_ℝ / ⟪G2S4a.phi1 N J, Top N J h⟫_ℝ
  have key : mop (mu3 N) (vJ N J * (YC N - c • 1)) (Khalf N J h) =
      mop (mu3 N) (vJ N J * YC N) (Khalf N J h) - c • mop (mu3 N) (vJ N J) (Khalf N J h) := by
    have e : vJ N J * (YC N - c • 1) = vJ N J * YC N + (-c) • vJ N J := by
      rw [mul_sub, mul_smul_comm, mul_one, neg_smul, ← sub_eq_add_neg]
    rw [e, mop_add_v, mop_smul_v, neg_smul, ← sub_eq_add_neg]
  rw [key, map_sub, map_smul]
  rfl

/-! ### The vertical bound -/

/-- ‖TXh‖ ≤ κ_0e^{2J}‖h‖ on H -/
theorem norm_TX_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (hk21 : kap2 N J ≤ kap1 N J)
    (hk10 : kap1 N J ≤ kap0 N J) (h : Lp ℝ 2 (mu3 N)) (hh : h ∈ Hinv N) :
    ‖TX N J h‖ ≤ Real.sqrt (kap0 N J) * (Real.exp (2 * J) * (Real.sqrt (kap0 N J) * ‖h‖)) := by
  have hK := Khalf_mem hN hJ h hh
  have hXK : mop (mu3 N) (vJ N J * XC N) (Khalf N J h) ∈ Hinv N :=
    mopIns_mem J (XC N) (fun A x => XC_rot A x) _ hK
  have hv : ‖vJ N J * XC N‖ ≤ Real.exp (2 * J) := by
    have h0 := norm_vJXc hN hJ.le 0
    rwa [zero_smul, sub_zero, abs_zero, add_zero, mul_one] at h0
  show ‖Khalf N J (mop (mu3 N) (vJ N J * XC N) (Khalf N J h))‖ ≤ _
  refine (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ hXK).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (norm_mop_apply_le _ _).trans (mul_le_mul hv (Khalf_norm_le0 hN hJ hJ1 hk21 hk10 _ hh) (norm_nonneg _)
    (Real.exp_pos _).le)

/-- **the core of the vertical (E2)**: ũ = u⁻¹K^{1/2}(X - c)VK^{1/2}h with h = u'(φ + ε), |u'| ≤ |u| -/
theorem e2_ver_core (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1) (u u' c : ℝ) (φ ε : Lp ℝ 2 (mu3 N))
    (hφH : φ ∈ Hinv N) (hεH : ε ∈ Hinv N) (hφ1 : ‖φ‖ = 1) (P X E q Q : ℝ)
    (hP : ‖Pw N φ - ⟪eL N 0, φ⟫_ℝ • eL N 0‖ ≤ P) (hX : ‖Qw N φ‖ ≤ X) (hE : ‖ε‖ ≤ E)
    (hq : Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) ≤ q) (hQ : Real.sqrt (1 / N + c ^ 2) ≤ Q)
    (hu : |u'| ≤ |u|) (hu0 : 0 < |u|) :
    ‖Qw N (u⁻¹ • Khalf N J (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε)))))‖ ≤
      Real.sqrt (kap2 N J) * (Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := by
  have hH : u' • (φ + ε) ∈ Hinv N := (Hinv N).smul_mem _ ((Hinv N).add_mem hφH hεH)
  have hw : mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε))) ∈ Hinv N :=
    mopIns_mem J _ (fun A x => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, XC_rot]) _
      (Khalf_mem hN hJ _ hH)
  rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, Qw_Khalf hN hJ _ hw]
  have hK := norm_Khalf_level2 hN hJ hJ1 _
    (Qw_mem hN (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε))))) (Qw_orth hN _)
  have hV := Qw_XVK hN hJ hJ1 c _ hH
  have h0 : |⟪eL N 0, u' • (φ + ε)⟫_ℝ| ≤ |u'| * (1 + E) := by
    rw [real_inner_smul_right, inner_add_right, abs_mul]
    have a1 := abs_e0_le hN φ
    have a2 := abs_e0_le hN ε
    rw [hφ1] at a1
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have h1 : ‖Pw N (u' • (φ + ε)) - ⟪eL N 0, u' • (φ + ε)⟫_ℝ • eL N 0‖ ≤ |u'| * (P + E) := by
    rw [P1_smul, P1_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP ((norm_P1_le hN ε).trans hE)))
      (abs_nonneg _)
  have h2 : ‖Qw N (u' • (φ + ε))‖ ≤ |u'| * (X + E) := by
    rw [map_smul, map_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hX ((norm_Qw_le hN ε).trans hE)))
      (abs_nonneg _)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hP0 : 0 ≤ P := (norm_nonneg _).trans hP
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hq0 : 0 ≤ q := (Real.sqrt_nonneg _).trans hq
  have hQ0 : 0 ≤ Q := (Real.sqrt_nonneg _).trans hQ
  have hρ0 := rho2_nonneg hJ.le
  have s0 := Real.sqrt_nonneg (kap0 N J)
  have s1 := Real.sqrt_nonneg (kap1 N J)
  have s2 := Real.sqrt_nonneg (kap2 N J)
  have hec : 0 ≤ Real.exp (2 * J) * (1 + |c|) := by positivity
  have hA : J * Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) + rho2 J * Real.sqrt (1 / N + c ^ 2) ≤
      J * q + rho2 J * Q :=
    add_le_add (mul_le_mul_of_nonneg_left hq hJ.le) (mul_le_mul_of_nonneg_left hQ hρ0)
  have hA0 : 0 ≤ J * Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) + rho2 J * Real.sqrt (1 / N + c ^ 2) :=
    add_nonneg (mul_nonneg hJ.le (Real.sqrt_nonneg _)) (mul_nonneg hρ0 (Real.sqrt_nonneg _))
  have t1 : Real.sqrt (kap0 N J) * |⟪eL N 0, u' • (φ + ε)⟫_ℝ| *
      (J * Real.sqrt (1 / N - 1 / N * (1 / N) * (1 / N)) + rho2 J * Real.sqrt (1 / N + c ^ 2)) ≤
      Real.sqrt (kap0 N J) * (|u'| * (1 + E)) * (J * q + rho2 J * Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h0 s0) hA hA0 (mul_nonneg s0 (mul_nonneg (abs_nonneg _) (by linarith)))
  have t2 : Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) *
      ‖Pw N (u' • (φ + ε)) - ⟪eL N 0, u' • (φ + ε)⟫_ℝ • eL N 0‖ + Real.sqrt (kap2 N J) * ‖Qw N (u' • (φ + ε))‖) ≤
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (|u'| * (P + E)) +
        Real.sqrt (kap2 N J) * (|u'| * (X + E))) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 s1) (mul_le_mul_of_nonneg_left h2 s2)) hec
  have hVB : ‖Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε))))‖ ≤
      |u'| * (Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := by
    refine hV.trans ?_
    have e : Real.sqrt (kap0 N J) * (|u'| * (1 + E)) * (J * q + rho2 J * Q) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (|u'| * (P + E)) +
          Real.sqrt (kap2 N J) * (|u'| * (X + E))) =
        |u'| * (Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
          Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))) := by
      ring
    linarith [t1, t2, e]
  have hB0 : 0 ≤ Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)) := by
    have a1 : 0 ≤ Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) :=
      mul_nonneg (mul_nonneg s0 (by linarith)) (add_nonneg (mul_nonneg hJ.le hq0) (mul_nonneg hρ0 hQ0))
    have a2 : 0 ≤ Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)) :=
      mul_nonneg hec (add_nonneg (mul_nonneg s1 (by linarith)) (mul_nonneg s2 (by linarith)))
    linarith
  have hratio : |u|⁻¹ * |u'| ≤ 1 := by rw [← div_eq_inv_mul, div_le_one hu0]; exact hu
  calc |u|⁻¹ * ‖Khalf N J (Qw N (mop (mu3 N) (vJ N J * (XC N - c • 1)) (Khalf N J (u' • (φ + ε)))))‖
      ≤ |u|⁻¹ * (Real.sqrt (kap2 N J) * (|u'| * (Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E))))) :=
        mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hVB s2)) (inv_nonneg.mpr (abs_nonneg _))
    _ = (|u|⁻¹ * |u'|) * (Real.sqrt (kap2 N J) * (Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)))) := by
        ring
    _ ≤ 1 * (Real.sqrt (kap2 N J) * (Real.sqrt (kap0 N J) * (1 + E) * (J * q + rho2 J * Q) +
        Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 N J) * (P + E) + Real.sqrt (kap2 N J) * (X + E)))) :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg s2 hB0)
    _ = _ := one_mul _

/-- √κ_2 ≤ 0.08704J² at N = 3 (κ_2 ≤ J⁴/132 from the §A.6 box, as in kap_facts3) -/
theorem skap2_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) : Real.sqrt (kap2 3 J) ≤ 8704 / 100000 * J ^ 2 := by
  have hN : 2 ≤ 3 := by norm_num
  obtain ⟨-, -, hk2e⟩ := kap_eq_N hN hJ
  have htau := G2Num.WeakA2PaperN3.tau_bound hJ.le hJ1
  have hk2n := kap2_nonneg hN hJ
  have hexp : 1 ≤ Real.exp (2 * J) := Real.one_le_exp (by linarith)
  have hk2 : kap2 3 J ≤ J ^ 4 / 132 := by
    rw [hk2e] at hk2n ⊢
    nlinarith [mul_le_mul_of_nonneg_right hexp hk2n]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [pow_pos hJ 4]⟩

set_option maxHeartbeats 1000000 in
/-- (E2) in the vertical form at N = 3: for h = T^i b, u¹₁ = ⟨φ_1, Th⟩ and any c with |c||u¹₁| ≤ ‖φ_1‖‖TXh‖ -/
theorem e2_ver_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (i : ℕ) (c : ℝ)
    (hc : |c| * |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| ≤
      ‖G2S4a.phi1 3 J‖ * ‖TX 3 J ((Top 3 J ^ i) (bvec 3 J))‖) :
    ‖Qw 3 ((⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ)⁻¹ •
      Khalf 3 J (mop (mu3 3) (vJ 3 J * (XC 3 - c • 1)) (Khalf 3 J ((Top 3 J ^ i) (bvec 3 J)))))‖ ≤
      5 / 100 * J ^ 3 := by
  have hN : 2 ≤ 3 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨-, hk10, hk21, hs1, -⟩ := kap_facts3 hJ hJ1
  have hs2 := skap2_N3 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, -⟩ := e2_facts3 hJ hJ1 0
  obtain ⟨hP, -⟩ := phi1_P_N3 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 3) (Or.inl rfl) hJ hJ1
  rw [cChi1_3] at c1
  have c1' : ‖Qw 3 (G2S4a.phi1 3 J)‖ ≤ 174 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hρ0 := rho2_nonneg hJ.le
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hρ' : rho2 J ≤ 20178 / 10000 * J ^ 2 := by nlinarith
  have hbne : ⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ ≠ 0 := by intro h0; rw [h0, abs_zero] at hb; norm_num at hb
  have hsplit := Tpow_b_split hN hJ i hbne
  have hl1 := lam1_pos hN hJ
  have hu1 : ⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ =
      dLam (S0op 3 J) 0 * (dLam (S0op 3 J) 0 ^ i * ⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ) := by
    have h := u1_eq hN hJ EType.t (i + 1)
    rw [show u1 3 J EType.t (i + 1) = ⟪G2S4a.phi1 3 J, (Top 3 J ^ (i + 1)) (bvec 3 J)⟫_ℝ from rfl,
      pow_apply_succ] at h
    rw [h]; show dLam (S0op 3 J) 0 ^ (i + 1) * _ = _; ring
  set u' := dLam (S0op 3 J) 0 ^ i * ⟪G2S4a.phi1 3 J, bvec 3 J⟫_ℝ with hu'
  have hu'0 : 0 < |u'| := by
    rw [hu', abs_mul, abs_pow, abs_of_pos hl1]; exact mul_pos (pow_pos hl1 _) (by linarith)
  have huabs : |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| = dLam (S0op 3 J) 0 * |u'| := by
    rw [hu1, abs_mul, abs_of_pos hl1]
  have hlamu : |u'| ≤ dLam (S0op 3 J) 0 * |u'| := le_mul_of_one_le_left (abs_nonneg _) hlam1
  have hu : |u'| ≤ |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| := by rw [huabs]; exact hlamu
  have hu0 : 0 < |⟪G2S4a.phi1 3 J, Top 3 J ((Top 3 J ^ i) (bvec 3 J))⟫_ℝ| := lt_of_lt_of_le hu'0 hu
  have hφH := dPhi_mem hN hJ 0
  have hεH : epsL 3 J EType.t i ∈ Hinv 3 := by
    have h := (Hinv 3).sub_mem (Top_pow_mem hN hJ i _ (bvec_mem hN hJ)) ((Hinv 3).smul_mem u' hφH)
    have e : epsL 3 J EType.t i = u'⁻¹ • ((Top 3 J ^ i) (bvec 3 J) - u' • G2S4a.phi1 3 J) := by
      rw [hsplit, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (abs_pos.mp hu'0), one_smul]
    rw [e]; exact (Hinv 3).smul_mem _ h
  have hhn : ‖(Top 3 J ^ i) (bvec 3 J)‖ ≤ |u'| * (1 + 215 / 1000 * J ^ 4) := by
    rw [hsplit, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [hφ1]; linarith [hE i])) (abs_nonneg _)
  have hTX := norm_TX_le hN hJ hJ' hk21 hk10 _ (Top_pow_mem hN hJ i _ (bvec_mem hN hJ))
  have hcabs : |c| ≤ 103 / 100 := by
    rw [huabs, hφ1, one_mul] at hc
    have a1 : |c| * |u'| ≤ |c| * (dLam (S0op 3 J) 0 * |u'|) := mul_le_mul_of_nonneg_left hlamu (abs_nonneg _)
    have a2 : Real.sqrt (kap0 3 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 3 J) * ‖(Top 3 J ^ i) (bvec 3 J)‖)) ≤
        100003 / 100000 * (10203 / 10000 * (100003 / 100000 * (|u'| * (1 + 215 / 1000 * J ^ 4)))) :=
      mul_le_mul hsk0 (mul_le_mul he (mul_le_mul hsk0 hhn (norm_nonneg _) (by norm_num)) (by positivity)
        (by norm_num)) (by positivity) (by norm_num)
    have a3 : J ^ 4 * |u'| ≤ 1 / 100000000 * |u'| := mul_le_mul_of_nonneg_right hJ4 (abs_nonneg _)
    have a4 : |c| * |u'| ≤ 103 / 100 * |u'| := by linarith [a1, a2, a3, hc, hTX, hu'0.le]
    exact le_of_mul_le_mul_right a4 hu'0
  have hc2 : c ^ 2 ≤ 10609 / 10000 := by
    have h := mul_le_mul hcabs hcabs (abs_nonneg c) (by norm_num)
    rw [abs_mul_abs_self] at h
    nlinarith [h]
  have hq : Real.sqrt (1 / ((3 : ℕ) : ℝ) - 1 / ((3 : ℕ) : ℝ) * (1 / ((3 : ℕ) : ℝ)) * (1 / ((3 : ℕ) : ℝ))) ≤
      5444 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hQ : Real.sqrt (1 / ((3 : ℕ) : ℝ) + c ^ 2) ≤ 1181 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by push_cast; nlinarith [hc2]⟩
  have hcore := e2_ver_core hN hJ hJ' _ u' c _ _ hφH hεH hφ1 (272231 / 1000000 * J ^ 2) (174 / 1000 * J ^ 4)
    (215 / 1000 * J ^ 4) _ _ hP c1' (hE i) hq hQ hu hu0
  rw [← hsplit] at hcore
  refine hcore.trans ?_
  have hE1 : 1 + 215 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hJ1' : J ^ 2 ≤ J * (1 / 100) := by nlinarith
  have hA : J * (5444 / 10000) + rho2 J * (1181 / 1000) ≤ 568231 / 1000000 * J := by
    linarith [hρ', hJ1']
  have hA0 : 0 ≤ J * (5444 / 10000) + rho2 J * (1181 / 1000) :=
    add_nonneg (by positivity) (mul_nonneg hρ0 (by norm_num))
  have t1 : Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4) * (J * (5444 / 10000) + rho2 J * (1181 / 1000)) ≤
      100003 / 100000 * (100000001 / 100000000) * (568231 / 1000000 * J) :=
    mul_le_mul (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) hA hA0 (by norm_num)
  have hc1 : 1 + |c| ≤ 203 / 100 := by linarith
  have hJ42 : J ^ 4 ≤ J ^ 2 * (1 / 10000) := by
    calc J ^ 4 = J ^ 2 * J ^ 2 := by ring
      _ ≤ J ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hp2.le
  have hPE : 272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4 ≤ 273 / 1000 * J ^ 2 := by linarith
  have hXE : 174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4 ≤ 389 / 1000 * J ^ 4 := by linarith
  have t2 : Real.sqrt (kap1 3 J) * (272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4) +
      Real.sqrt (kap2 3 J) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4) ≤
      33335 / 100000 * J * (273 / 1000 * J ^ 2) + 8704 / 100000 * J ^ 2 * (389 / 1000 * J ^ 4) :=
    add_le_add (mul_le_mul hs1 hPE (by positivity) (by positivity))
      (mul_le_mul hs2 hXE (by positivity) (by positivity))
  have t3 : Real.exp (2 * J) * (1 + |c|) ≤ 10203 / 10000 * (203 / 100) :=
    mul_le_mul he hc1 (by positivity) (by norm_num)
  have t4 := mul_le_mul t3 t2 (by positivity) (by norm_num)
  have hJ3 : J ^ 3 ≤ J * (1 / 10000) := by
    calc J ^ 3 = J * J ^ 2 := by ring
      _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
  have hJ3' : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ6 : J ^ 6 ≤ J ^ 3 * (1 / 1000000) := by
    calc J ^ 6 = J ^ 3 * J ^ 3 := by ring
      _ ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3' hp3.le
  have hB : Real.sqrt (kap0 3 J) * (1 + 215 / 1000 * J ^ 4) * (J * (5444 / 10000) + rho2 J * (1181 / 1000)) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 3 J) * (272231 / 1000000 * J ^ 2 + 215 / 1000 * J ^ 4) +
        Real.sqrt (kap2 3 J) * (174 / 1000 * J ^ 4 + 215 / 1000 * J ^ 4)) ≤ 56828 / 100000 * J := by
    linarith [t1, t4, hJ3, hJ6]
  calc _ ≤ Real.sqrt (kap2 3 J) * (56828 / 100000 * J) := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ ≤ 8704 / 100000 * J ^ 2 * (56828 / 100000 * J) := mul_le_mul_of_nonneg_right hs2 (by positivity)
    _ = 494630912 / 10000000000 * J ^ 3 := by ring
    _ ≤ 5 / 100 * J ^ 3 := by linarith

set_option maxHeartbeats 1000000 in
/-- (E2) in the vertical form at N = 4 -/
theorem e2_ver_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (i : ℕ) (c : ℝ)
    (hc : |c| * |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| ≤
      ‖G2S4a.phi1 4 J‖ * ‖TX 4 J ((Top 4 J ^ i) (bvec 4 J))‖) :
    ‖Qw 4 ((⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ)⁻¹ •
      Khalf 4 J (mop (mu3 4) (vJ 4 J * (XC 4 - c • 1)) (Khalf 4 J ((Top 4 J ^ i) (bvec 4 J)))))‖ ≤
      3 / 100 * J ^ 3 := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ' : J ≤ 1 := by linarith
  have hp2 := pow_pos hJ 2
  have hp3 := pow_pos hJ 3
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨-, hk10, hk21, hs1, hs2⟩ := kap_facts4 hJ hJ1
  obtain ⟨hsk0, hlam1, hφ1, hb, hE, -⟩ := e2_facts4 hJ hJ1 0
  obtain ⟨hP, -⟩ := phi1_P_N4 hJ hJ1
  obtain ⟨c1, -⟩ := errE0_chi (N := 4) (Or.inr rfl) hJ hJ1
  rw [cChi1_4] at c1
  have c1' : ‖Qw 4 (G2S4a.phi1 4 J)‖ ≤ 103 / 1000 * J ^ 4 := c1
  have hρ := rho2_le hJ.le hJ1
  have hρ0 := rho2_nonneg hJ.le
  have hexp : Real.exp (2 * J) = 1 + 2 * J + rho2 J := by unfold rho2; ring
  have he : Real.exp (2 * J) ≤ 10203 / 10000 := by rw [hexp]; nlinarith
  have hρ' : rho2 J ≤ 20178 / 10000 * J ^ 2 := by nlinarith
  have hbne : ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ ≠ 0 := by intro h0; rw [h0, abs_zero] at hb; norm_num at hb
  have hsplit := Tpow_b_split hN hJ i hbne
  have hl1 := lam1_pos hN hJ
  have hu1 : ⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ =
      dLam (S0op 4 J) 0 * (dLam (S0op 4 J) 0 ^ i * ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ) := by
    have h := u1_eq hN hJ EType.t (i + 1)
    rw [show u1 4 J EType.t (i + 1) = ⟪G2S4a.phi1 4 J, (Top 4 J ^ (i + 1)) (bvec 4 J)⟫_ℝ from rfl,
      pow_apply_succ] at h
    rw [h]; show dLam (S0op 4 J) 0 ^ (i + 1) * _ = _; ring
  set u' := dLam (S0op 4 J) 0 ^ i * ⟪G2S4a.phi1 4 J, bvec 4 J⟫_ℝ with hu'
  have hu'0 : 0 < |u'| := by
    rw [hu', abs_mul, abs_pow, abs_of_pos hl1]; exact mul_pos (pow_pos hl1 _) (by linarith)
  have huabs : |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| = dLam (S0op 4 J) 0 * |u'| := by
    rw [hu1, abs_mul, abs_of_pos hl1]
  have hlamu : |u'| ≤ dLam (S0op 4 J) 0 * |u'| := le_mul_of_one_le_left (abs_nonneg _) hlam1
  have hu : |u'| ≤ |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| := by rw [huabs]; exact hlamu
  have hu0 : 0 < |⟪G2S4a.phi1 4 J, Top 4 J ((Top 4 J ^ i) (bvec 4 J))⟫_ℝ| := lt_of_lt_of_le hu'0 hu
  have hφH := dPhi_mem hN hJ 0
  have hεH : epsL 4 J EType.t i ∈ Hinv 4 := by
    have h := (Hinv 4).sub_mem (Top_pow_mem hN hJ i _ (bvec_mem hN hJ)) ((Hinv 4).smul_mem u' hφH)
    have e : epsL 4 J EType.t i = u'⁻¹ • ((Top 4 J ^ i) (bvec 4 J) - u' • G2S4a.phi1 4 J) := by
      rw [hsplit, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (abs_pos.mp hu'0), one_smul]
    rw [e]; exact (Hinv 4).smul_mem _ h
  have hhn : ‖(Top 4 J ^ i) (bvec 4 J)‖ ≤ |u'| * (1 + 102 / 1000 * J ^ 4) := by
    rw [hsplit, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [hφ1]; linarith [hE i])) (abs_nonneg _)
  have hTX := norm_TX_le hN hJ hJ' hk21 hk10 _ (Top_pow_mem hN hJ i _ (bvec_mem hN hJ))
  have hcabs : |c| ≤ 103 / 100 := by
    rw [huabs, hφ1, one_mul] at hc
    have a1 : |c| * |u'| ≤ |c| * (dLam (S0op 4 J) 0 * |u'|) := mul_le_mul_of_nonneg_left hlamu (abs_nonneg _)
    have a2 : Real.sqrt (kap0 4 J) * (Real.exp (2 * J) * (Real.sqrt (kap0 4 J) * ‖(Top 4 J ^ i) (bvec 4 J)‖)) ≤
        100002 / 100000 * (10203 / 10000 * (100002 / 100000 * (|u'| * (1 + 102 / 1000 * J ^ 4)))) :=
      mul_le_mul hsk0 (mul_le_mul he (mul_le_mul hsk0 hhn (norm_nonneg _) (by norm_num)) (by positivity)
        (by norm_num)) (by positivity) (by norm_num)
    have a3 : J ^ 4 * |u'| ≤ 1 / 100000000 * |u'| := mul_le_mul_of_nonneg_right hJ4 (abs_nonneg _)
    have a4 : |c| * |u'| ≤ 103 / 100 * |u'| := by linarith [a1, a2, a3, hc, hTX, hu'0.le]
    exact le_of_mul_le_mul_right a4 hu'0
  have hc2 : c ^ 2 ≤ 10609 / 10000 := by
    have h := mul_le_mul hcabs hcabs (abs_nonneg c) (by norm_num)
    rw [abs_mul_abs_self] at h
    nlinarith [h]
  have hq : Real.sqrt (1 / ((4 : ℕ) : ℝ) - 1 / ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) * (1 / ((4 : ℕ) : ℝ))) ≤
      4842 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hQ : Real.sqrt (1 / ((4 : ℕ) : ℝ) + c ^ 2) ≤ 1145 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by push_cast; nlinarith [hc2]⟩
  have hcore := e2_ver_core hN hJ hJ' _ u' c _ _ hφH hεH hφ1 (176801 / 1000000 * J ^ 2) (103 / 1000 * J ^ 4)
    (102 / 1000 * J ^ 4) _ _ hP c1' (hE i) hq hQ hu hu0
  rw [← hsplit] at hcore
  refine hcore.trans ?_
  have hE1 : 1 + 102 / 1000 * J ^ 4 ≤ 100000001 / 100000000 := by linarith
  have hJ1' : J ^ 2 ≤ J * (1 / 100) := by nlinarith
  have hA : J * (4842 / 10000) + rho2 J * (1145 / 1000) ≤ 507304 / 1000000 * J := by
    linarith [hρ', hJ1']
  have hA0 : 0 ≤ J * (4842 / 10000) + rho2 J * (1145 / 1000) :=
    add_nonneg (by positivity) (mul_nonneg hρ0 (by norm_num))
  have t1 : Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) * (J * (4842 / 10000) + rho2 J * (1145 / 1000)) ≤
      100002 / 100000 * (100000001 / 100000000) * (507304 / 1000000 * J) :=
    mul_le_mul (mul_le_mul hsk0 hE1 (by positivity) (by norm_num)) hA hA0 (by norm_num)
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
  have t3 : Real.exp (2 * J) * (1 + |c|) ≤ 10203 / 10000 * (203 / 100) :=
    mul_le_mul he hc1 (by positivity) (by norm_num)
  have t4 := mul_le_mul t3 t2 (by positivity) (by norm_num)
  have hJ3 : J ^ 3 ≤ J * (1 / 10000) := by
    calc J ^ 3 = J * J ^ 2 := by ring
      _ ≤ J * (1 / 10000) := mul_le_mul_of_nonneg_left hJ2 hJ.le
  have hJ3' : J ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hJ6 : J ^ 6 ≤ J ^ 3 * (1 / 1000000) := by
    calc J ^ 6 = J ^ 3 * J ^ 3 := by ring
      _ ≤ J ^ 3 * (1 / 1000000) := mul_le_mul_of_nonneg_left hJ3' hp3.le
  have hB : Real.sqrt (kap0 4 J) * (1 + 102 / 1000 * J ^ 4) * (J * (4842 / 10000) + rho2 J * (1145 / 1000)) +
      Real.exp (2 * J) * (1 + |c|) * (Real.sqrt (kap1 4 J) * (176801 / 1000000 * J ^ 2 + 102 / 1000 * J ^ 4) +
        Real.sqrt (kap2 4 J) * (103 / 1000 * J ^ 4 + 102 / 1000 * J ^ 4)) ≤ 50734 / 100000 * J := by
    linarith [t1, t4, hJ3, hJ6]
  calc _ ≤ Real.sqrt (kap2 4 J) * (50734 / 100000 * J) := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ ≤ J ^ 2 / 19 * (50734 / 100000 * J) := mul_le_mul_of_nonneg_right hs2 (by positivity)
    _ = 50734 / 1900000 * J ^ 3 := by ring
    _ ≤ 3 / 100 * J ^ 3 := by linarith

/-- **(E2) for the vertical types at N = 3** -/
theorem errE2_ver_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (hty : ty.isHor = false) (i : ℕ) :
    ‖Qw 3 (uTil 3 J ty i)‖ ≤ 5 / 100 * J ^ 3 := by
  have hN : 2 ≤ 3 := by norm_num
  cases ty
  · exact absurd hty (by decide)
  · exact absurd hty (by decide)
  · exact absurd hty (by decide)
  · rw [uTil_a_eq]
    refine e2_ver_N3 hJ hJ1 i _ ?_
    exact (w3_absdiv_mul_le _ _).trans (abs_real_inner_le_norm _ _)
  · have e : ‖TY 3 J ((Top 3 J ^ i) (bvec 3 J))‖ = ‖TX 3 J ((Top 3 J ^ i) (bvec 3 J))‖ := by
      rw [← flipL_norm (TY 3 J _), flipL_TY hN hJ, flipL_Tpow_b hN hJ]
    rw [uTil_b_eq, ← flipL_norm, flipL_Qw hN, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ,
      flipL_Tpow_b hN hJ]
    refine e2_ver_N3 hJ hJ1 i _ ?_
    refine (w3_absdiv_mul_le _ _).trans ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [e]

/-- **(E2) for the vertical types at N = 4** -/
theorem errE2_ver_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (ty : EType) (hty : ty.isHor = false) (i : ℕ) :
    ‖Qw 4 (uTil 4 J ty i)‖ ≤ 3 / 100 * J ^ 3 := by
  have hN : 2 ≤ 4 := by norm_num
  cases ty
  · exact absurd hty (by decide)
  · exact absurd hty (by decide)
  · exact absurd hty (by decide)
  · rw [uTil_a_eq]
    refine e2_ver_N4 hJ hJ1 i _ ?_
    exact (w3_absdiv_mul_le _ _).trans (abs_real_inner_le_norm _ _)
  · have e : ‖TY 4 J ((Top 4 J ^ i) (bvec 4 J))‖ = ‖TX 4 J ((Top 4 J ^ i) (bvec 4 J))‖ := by
      rw [← flipL_norm (TY 4 J _), flipL_TY hN hJ, flipL_Tpow_b hN hJ]
    rw [uTil_b_eq, ← flipL_norm, flipL_Qw hN, map_smul, flipL_Khalf hN hJ, flipL_YX, flipL_Khalf hN hJ,
      flipL_Tpow_b hN hJ]
    refine e2_ver_N4 hJ hJ1 i _ ?_
    refine (w3_absdiv_mul_le _ _).trans ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [e]

/-- **(E2) of Lemma A.4 at N = 3 and N = 4** -/
theorem errE2 (hN : N = 3 ∨ N = 4) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ (ty : EType) (i : ℕ), ‖Qw N (uTil N J ty i)‖ ≤ (if ty.isHor then cE2h N else cE2v N) * J ^ 3 := by
  intro ty i
  cases hty : ty.isHor
  · rw [if_neg Bool.false_ne_true]
    rcases hN with rfl | rfl
    · rw [cE2v_3]; exact errE2_ver_N3 hJ hJ1 ty hty i
    · rw [cE2v_4]; exact errE2_ver_N4 hJ hJ1 ty hty i
  · rw [if_pos rfl]
    rcases hN with rfl | rfl
    · rw [cE2h_3]; exact errE2_hor_N3 hJ hJ1 ty hty i
    · rw [cE2h_4]; exact errE2_hor_N4 hJ hJ1 ty hty i

end G2S1W
