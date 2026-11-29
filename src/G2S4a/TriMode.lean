/-
G2S4a.TriMode (post-freeze; certint6 truncation mode `tri`, UNIF_NOTES 9.24 (1) and 9.25 (T2)): a cut state with a label
above the cutoff L has its other two labels summing to at least L + 1, so on the admissible states
k_s ≤ κ_Q^Δ = k_{L+1} max_{a+b=L+1} k_a k_b. Non-admissible states carry no O(N)-invariant function: the named hypothesis
`hAdmVanish` (the vanishing half of multiplicity one), implied by hRecoupling4 (i) for all L. Then on H
‖Q_L S0 Q_L‖ ≤ e^{2J} κ_Q^Δ (tau_inf), ‖Q_L S0 P_L‖ ≤ e^{2J} √(k_0³ κ_Q^Δ) (cQ), the same for T_X, T_Y, T_XY, and the Schur
bound with these constants; the boundary sums run over admissible states (N = 4).
-/
import G2S4a.SchurH

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### Non-admissible states carry no invariant function -/

/-- the vanishing half of multiplicity one: Π_s P_H = 0 for every non-admissible label triple -/
def hAdmVanish (N : ℕ) : Prop :=
  ∀ (s : Fin 3 → ℕ) (x : Lp ℝ 2 (mu3 N)), x ∈ Hinv N → ¬ adm (s 0) (s 1) (s 2) → PiS N s x = 0

theorem PiS_PL (hN : 2 ≤ N) {L : ℕ} {s : Fin 3 → ℕ} (hs : s ∈ box L) (x : Lp ℝ 2 (mu3 N)) :
    PiS N s (PL N L x) = PiS N s x := by
  simp only [PL, ContinuousLinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single s]
  · exact PiS_idem hN s x
  · intro s' _ hs'
    rw [← ContinuousLinearMap.comp_apply, PiS_comp hN, if_neg (Ne.symm hs')]
    simp
  · intro h'; exact absurd hs h'

theorem PiS_eS_ne (hN : 2 ≤ N) {s s' : Fin 3 → ℕ} (h : s ≠ s') : PiS N s (eS N s') = 0 := by
  rw [← PiS_eS hN s', ← ContinuousLinearMap.comp_apply, PiS_comp hN, if_neg h]
  simp

theorem mem_box_sum (s : Fin 3 → ℕ) : s ∈ box (s 0 + s 1 + s 2) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_range]
  intro τ
  have h1 : s τ ≤ ∑ τ', s τ' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
  rw [Fin.sum_univ_three] at h1
  omega

/-- ★ hRecoupling4 (i) for all L gives the vanishing of the non-admissible components -/
theorem hAdmVanish_of_hRecoupling4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (h : ∀ L, hRecoupling4 sixjSq L) :
    hAdmVanish 4 := by
  intro s x hx hna
  have h1 := (h (s 0 + s 1 + s 2)).1 x hx
  rw [← PiS_PL (by norm_num) (mem_box_sum s) x, h1, map_sum]
  refine Finset.sum_eq_zero fun s' hs' => ?_
  have hne : s' ≠ s := by
    intro he
    rw [he] at hs'
    exact hna (Finset.mem_filter.mp hs').2
  rw [map_smul, PiS_eS_ne (by norm_num) (Ne.symm hne), smul_zero]

/-! ### κ_Q by the triangle rule -/

/-- κ_Q^Δ = k_{L+1} max_{a+b=L+1} k_a k_b (certint6 `kapQ_tri`) -/
def kapQtri (N : ℕ) (J : ℝ) (L : ℕ) : ℝ :=
  kConc N (L + 1) J *
    (Finset.range (L + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun a => kConc N a J * kConc N (L + 1 - a) J)

theorem prod_le_kapQtri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L m a b : ℕ) (hm : L + 1 ≤ m) (hab : L + 1 ≤ a + b) :
    kConc N m J * (kConc N a J * kConc N b J) ≤ kapQtri N J L := by
  have hn : ∀ l, 0 ≤ kConc N l J := fun l => kConc_nonneg' hN l hJ.le
  have hanti := kConc_antitone hN hJ (N := N)
  obtain ⟨a', ha'⟩ : ∃ a', a' = min a (L + 1) := ⟨_, rfl⟩
  have ha'a : a' ≤ a := by rw [ha']; exact min_le_left _ _
  have ha'L : a' < L + 2 := by rw [ha']; omega
  have hb' : L + 1 - a' ≤ b := by rw [ha']; omega
  have h1 : kConc N m J ≤ kConc N (L + 1) J := hanti hm
  have h2 : kConc N a J ≤ kConc N a' J := hanti ha'a
  have h3 : kConc N b J ≤ kConc N (L + 1 - a') J := hanti hb'
  have h4 : kConc N a' J * kConc N (L + 1 - a') J ≤
      (Finset.range (L + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun a => kConc N a J * kConc N (L + 1 - a) J) :=
    Finset.le_sup' (fun a => kConc N a J * kConc N (L + 1 - a) J) (Finset.mem_range.mpr ha'L)
  unfold kapQtri
  calc kConc N m J * (kConc N a J * kConc N b J) ≤ kConc N (L + 1) J * (kConc N a' J * kConc N (L + 1 - a') J) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (hn _) (hn _)) (mul_nonneg (hn _) (hn _)) (hn _)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hn _)

/-- ★ k_s ≤ κ_Q^Δ on the admissible states above the cutoff -/
theorem kS_le_kapQtri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (s : Fin 3 → ℕ) (hs : s ∉ box L)
    (ha : adm (s 0) (s 1) (s 2)) : kS N J s ≤ kapQtri N J L := by
  obtain ⟨-, h01, h02, h03⟩ := ha
  have hex : L + 1 ≤ s 0 ∨ L + 1 ≤ s 1 ∨ L + 1 ≤ s 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨c0, c1, c2⟩ := hc
    apply hs
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]
    intro τ
    fin_cases τ
    · exact c0
    · exact c1
    · exact c2
  have hk : kS N J s = kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J := by
    simp only [kS, Fin.prod_univ_three]
  rw [hk]
  rcases hex with h | h | h
  · have := prod_le_kapQtri hN hJ L (s 0) (s 1) (s 2) h (by omega)
    calc _ = kConc N (s 0) J * (kConc N (s 1) J * kConc N (s 2) J) := by ring
      _ ≤ _ := this
  · have := prod_le_kapQtri hN hJ L (s 1) (s 0) (s 2) h (by omega)
    calc _ = kConc N (s 1) J * (kConc N (s 0) J * kConc N (s 2) J) := by ring
      _ ≤ _ := this
  · have := prod_le_kapQtri hN hJ L (s 2) (s 0) (s 1) h (by omega)
    calc _ = kConc N (s 2) J * (kConc N (s 0) J * kConc N (s 1) J) := by ring
      _ ≤ _ := this

theorem kapQtri_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) : 0 ≤ kapQtri N J L := by
  unfold kapQtri
  refine mul_nonneg (kConc_nonneg' hN _ hJ.le) ?_
  exact le_trans (mul_nonneg (kConc_nonneg' hN 0 hJ.le) (kConc_nonneg' hN _ hJ.le))
    (Finset.le_sup' (fun a => kConc N a J * kConc N (L + 1 - a) J) (Finset.mem_range.mpr (by omega : 0 < L + 2)))

/-- the triangle rule never does worse than op mode -/
theorem kapQtri_le_kapQ (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    kapQtri N J L ≤ kConc N (L + 1) J * kConc N 0 J ^ 2 := by
  unfold kapQtri
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun a _ => ?_) (kConc_nonneg' hN _ hJ.le)
  rw [sq]
  exact mul_le_mul (kConc_antitone hN hJ (Nat.zero_le a)) (kConc_antitone hN hJ (Nat.zero_le _))
    (kConc_nonneg' hN _ hJ.le) (kConc_nonneg' hN _ hJ.le)

/-! ### The operator bounds on H -/

theorem Khalf_comm_PH (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Lp ℝ 2 (mu3 N)) :
    PH N (Khalf N J x) = Khalf N J (PH N x) :=
  comm_PH _ (Khalf_isSelfAdjoint hN hJ) (fun f hf => Khalf_mem hN hJ f hf) x

theorem Vop_comm_PH (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : PH N (Vop N J x) = Vop N J (PH N x) :=
  comm_PH _ (mop_isSelfAdjoint (mu3 N) (vJ N J)) (fun f hf => Vop_mem J f hf) x

theorem XVop_comm_PH (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : PH N (XVop N J x) = XVop N J (PH N x) :=
  comm_PH _ (mop_isSelfAdjoint (mu3 N) _) (fun f hf => mopIns_mem J (XC N) XC_rot f hf) x

theorem YVop_comm_PH (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : PH N (YVop N J x) = YVop N J (PH N x) :=
  comm_PH _ (mop_isSelfAdjoint (mu3 N) _) (fun f hf => mopIns_mem J (YC N) YC_rot f hf) x

theorem XYVop_comm_PH (J : ℝ) (x : Lp ℝ 2 (mu3 N)) : PH N (XYVop N J x) = XYVop N J (PH N x) :=
  comm_PH _ (mop_isSelfAdjoint (mu3 N) _) (fun f hf => mop_mem_Hinv _ (fun A x => by
    simp only [ContinuousMap.mul_apply, vJ_rot, XC_rot, YC_rot]) f hf) x

/-- Bessel for the projections Π_s, infinite form -/
theorem tsum_norm_sq_PiS_le (hN : 2 ≤ N) (v : Lp ℝ 2 (mu3 N)) :
    Summable (fun s => ‖PiS N s v‖ ^ 2) ∧ ∑' s, ‖PiS N s v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  ⟨summable_of_sum_le (fun s => sq_nonneg _) (fun F => sum_norm_sq_PiS_le hN F v),
    Real.tsum_le_of_sum_le (fun s => sq_nonneg _) (fun F => sum_norm_sq_PiS_le hN F v)⟩

/-- ★ ‖Q_L K^{1/2} P_H‖ ≤ √κ_Q^Δ -/
theorem norm_QL_Khalf_PH_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L Khalf N J ∘L PH N‖ ≤ Real.sqrt (kapQtri N J L) := by
  have hκ := kapQtri_nonneg hN hJ L (N := N)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hvH : PH N x ∈ Hinv N := PH_mem x
  have h1 := hasSum_norm_sq_QL hN L _ _ (hasSum_Khalf hN hJ) (PH N x)
  obtain ⟨hsumm, hbess⟩ := tsum_norm_sq_PiS_le hN (PH N x)
  have hle : ∀ s, (if s ∈ box L then 0 else Real.sqrt (kS N J s) ^ 2 * ‖PiS N s (PH N x)‖ ^ 2) ≤
      kapQtri N J L * ‖PiS N s (PH N x)‖ ^ 2 := by
    intro s
    split_ifs with hs
    · exact mul_nonneg hκ (sq_nonneg _)
    · by_cases ha : adm (s 0) (s 1) (s 2)
      · rw [Real.sq_sqrt (kS_nonneg hN hJ.le s)]
        exact mul_le_mul_of_nonneg_right (kS_le_kapQtri hN hJ L s hs ha) (sq_nonneg _)
      · rw [hA s _ hvH ha, norm_zero]
        simp
  have h2 : ‖QL N L (Khalf N J (PH N x))‖ ^ 2 ≤ kapQtri N J L * ‖PH N x‖ ^ 2 := by
    calc ‖QL N L (Khalf N J (PH N x))‖ ^ 2 ≤ ∑' s, kapQtri N J L * ‖PiS N s (PH N x)‖ ^ 2 :=
          hasSum_le hle h1 (hsumm.mul_left _).hasSum
      _ = kapQtri N J L * ∑' s, ‖PiS N s (PH N x)‖ ^ 2 := tsum_mul_left
      _ ≤ kapQtri N J L * ‖PH N x‖ ^ 2 := mul_le_mul_of_nonneg_left hbess hκ
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hκ, Real.sqrt_sq (norm_nonneg _)] at h3
  calc ‖(QL N L ∘L Khalf N J ∘L PH N) x‖ = ‖QL N L (Khalf N J (PH N x))‖ := rfl
    _ ≤ Real.sqrt (kapQtri N J L) * ‖PH N x‖ := h3
    _ ≤ Real.sqrt (kapQtri N J L) * ‖x‖ := mul_le_mul_of_nonneg_left (norm_PH_le x) (Real.sqrt_nonneg _)

theorem norm_Khalf_PL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    ‖Khalf N J ∘L PL N L‖ ≤ Real.sqrt (kConc N 0 J ^ 3) := by
  rw [Khalf_comp_PL hN hJ]
  refine norm_finite_diag_le hN _ _ _ (Real.sqrt_nonneg _) fun s _ => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (kS_le_kapP hN hJ s)

/-- ‖Q_L (K^{1/2} M K^{1/2}) P_H Q_L‖ ≤ ‖M‖ κ_Q^Δ for M commuting with P_H -/
theorem norm_sandwich_tri_QL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ)
    (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hM : ∀ x, PH N (M x) = M (PH N x)) :
    ‖QL N L ∘L ((Khalf N J ∘L M ∘L Khalf N J) ∘L PH N) ∘L QL N L‖ ≤ ‖M‖ * kapQtri N J L := by
  have hκ := kapQtri_nonneg hN hJ L (N := N)
  have hKQ : ∀ y, Khalf N J (QL N L y) = QL N L (Khalf N J y) := fun y => by
    have := congrArg (fun A => A y) (Khalf_comp_QL hN hJ L)
    simpa using this
  have hPP : ∀ y, PH N (PH N y) = PH N y := fun y => PH_of_mem _ (PH_mem y)
  have e : QL N L ∘L ((Khalf N J ∘L M ∘L Khalf N J) ∘L PH N) ∘L QL N L =
      (QL N L ∘L Khalf N J ∘L PH N) ∘L M ∘L (QL N L ∘L Khalf N J ∘L PH N) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [PH_QL, hKQ, hM, PH_QL, Khalf_comm_PH hN hJ, hPP]
  rw [e]
  have hq := norm_QL_Khalf_PH_le hN hJ hA L
  calc ‖(QL N L ∘L Khalf N J ∘L PH N) ∘L M ∘L (QL N L ∘L Khalf N J ∘L PH N)‖
      ≤ ‖QL N L ∘L Khalf N J ∘L PH N‖ * (‖M‖ * ‖QL N L ∘L Khalf N J ∘L PH N‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt (kapQtri N J L) * (‖M‖ * Real.sqrt (kapQtri N J L)) := by gcongr
    _ = ‖M‖ * kapQtri N J L := by
        rw [show Real.sqrt (kapQtri N J L) * (‖M‖ * Real.sqrt (kapQtri N J L)) =
          ‖M‖ * (Real.sqrt (kapQtri N J L) * Real.sqrt (kapQtri N J L)) by ring, Real.mul_self_sqrt hκ]

/-- ‖Q_L (K^{1/2} M K^{1/2}) P_H P_L‖ ≤ ‖M‖ √(k_0³ κ_Q^Δ) for M commuting with P_H -/
theorem norm_sandwich_tri_PL_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ)
    (M : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hM : ∀ x, PH N (M x) = M (PH N x)) :
    ‖QL N L ∘L ((Khalf N J ∘L M ∘L Khalf N J) ∘L PH N) ∘L PL N L‖ ≤
      ‖M‖ * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L) := by
  have hκ := kapQtri_nonneg hN hJ L (N := N)
  have hk3 : 0 ≤ kConc N 0 J ^ 3 := pow_nonneg (kConc_nonneg' hN 0 hJ.le) 3
  have e : QL N L ∘L ((Khalf N J ∘L M ∘L Khalf N J) ∘L PH N) ∘L PL N L =
      (QL N L ∘L Khalf N J ∘L PH N) ∘L M ∘L (Khalf N J ∘L PL N L) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply]
    rw [hM, Khalf_comm_PH hN hJ]
  rw [e]
  have hq := norm_QL_Khalf_PH_le hN hJ hA L
  have hp := norm_Khalf_PL_le hN hJ L (N := N)
  calc ‖(QL N L ∘L Khalf N J ∘L PH N) ∘L M ∘L (Khalf N J ∘L PL N L)‖
      ≤ ‖QL N L ∘L Khalf N J ∘L PH N‖ * (‖M‖ * ‖Khalf N J ∘L PL N L‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt (kapQtri N J L) * (‖M‖ * Real.sqrt (kConc N 0 J ^ 3)) := by gcongr
    _ = ‖M‖ * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L) := by rw [Real.sqrt_mul hk3]; ring

/-- ★ certint6 tri `tau_inf`: ‖Q_L S0 Q_L‖ ≤ e^{2J} κ_Q^Δ -/
theorem norm_QL_S0_QL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L S0op N J ∘L QL N L‖ ≤ Real.exp (2 * J) * kapQtri N J L :=
  (norm_sandwich_tri_QL_le hN hJ hA L (Vop N J) (Vop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_Vop_le hJ.le) (kapQtri_nonneg hN hJ L))

/-- ★ certint6 tri `cQ`: ‖Q_L S0 P_L‖ ≤ e^{2J} √(k_0³ κ_Q^Δ) -/
theorem norm_QL_S0_PL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L S0op N J ∘L PL N L‖ ≤ Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L) :=
  (norm_sandwich_tri_PL_le hN hJ hA L (Vop N J) (Vop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_Vop_le hJ.le) (Real.sqrt_nonneg _))

theorem norm_QL_TX_QL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L (TX N J ∘L PH N) ∘L QL N L‖ ≤ Real.exp (2 * J) * kapQtri N J L :=
  (norm_sandwich_tri_QL_le hN hJ hA L (XVop N J) (XVop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_XVop_le hJ.le) (kapQtri_nonneg hN hJ L))

theorem norm_QL_TX_PL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L (TX N J ∘L PH N) ∘L PL N L‖ ≤ Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L) :=
  (norm_sandwich_tri_PL_le hN hJ hA L (XVop N J) (XVop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_XVop_le hJ.le) (Real.sqrt_nonneg _))

theorem norm_QL_TY_QL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L (TY N J ∘L PH N) ∘L QL N L‖ ≤ Real.exp (2 * J) * kapQtri N J L :=
  (norm_sandwich_tri_QL_le hN hJ hA L (YVop N J) (YVop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_YVop_le hJ.le) (kapQtri_nonneg hN hJ L))

theorem norm_QL_TY_PL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L (TY N J ∘L PH N) ∘L PL N L‖ ≤ Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L) :=
  (norm_sandwich_tri_PL_le hN hJ hA L (YVop N J) (YVop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_YVop_le hJ.le) (Real.sqrt_nonneg _))

theorem norm_QL_TXY_QL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L (TXY N J ∘L PH N) ∘L QL N L‖ ≤ Real.exp (2 * J) * kapQtri N J L :=
  (norm_sandwich_tri_QL_le hN hJ hA L (XYVop N J) (XYVop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_XYVop_le hJ.le) (kapQtri_nonneg hN hJ L))

theorem norm_QL_TXY_PL_le_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L : ℕ) :
    ‖QL N L ∘L (TXY N J ∘L PH N) ∘L PL N L‖ ≤ Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L) :=
  (norm_sandwich_tri_PL_le hN hJ hA L (XYVop N J) (XYVop_comm_PH J)).trans
    (mul_le_mul_of_nonneg_right (norm_XYVop_le hJ.le) (Real.sqrt_nonneg _))

/-- ★ the Schur complement bound with the tri constants -/
theorem dLam_le_schur_tri (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hA : hAdmVanish N) (L k : ℕ)
    (hμ : Real.exp (2 * J) * kapQtri N J L < dLam (PL N L ∘L S0op N J ∘L PL N L) k) :
    dLam (S0op N J) k ≤ dLam (PL N L ∘L S0op N J ∘L PL N L) k +
      (Real.exp (2 * J) * Real.sqrt (kConc N 0 J ^ 3 * kapQtri N J L)) ^ 2 /
        (dLam (PL N L ∘L S0op N J ∘L PL N L) k - Real.exp (2 * J) * kapQtri N J L) :=
  dLam_le_schur (PL N L) (PL_isSelfAdjoint L) (PL_idem hN L) (S0op N J) (S0op_good hN hJ) k _ _
    (norm_QL_S0_PL_le_tri hN hJ hA L) (norm_QL_S0_QL_le_tri hN hJ hA L) hμ

/-! ### The boundary sums over admissible states (N = 4) -/

theorem Theta4_eq (s : Fin 3 → ℕ) :
    Theta 4 s = if adm (s 0) (s 1) (s 2) then (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) else 0 := by
  have e : s = ![s 0, s 1, s 2] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [e]
  exact Theta_N4 (s 0) (s 1) (s 2)

/-- ★ 9.25 (T2): ‖Q_L b‖² over the admissible cut states, b(s)² = W_t W_h W_bb k_t² k_bb² -/
theorem norm_QL_bvec_sq_adm4 {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    HasSum (fun s : Fin 3 → ℕ => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 * (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)))
      (‖QL 4 L (bvec 4 J)‖ ^ 2) := by
  refine (norm_QL_bvec_sq (by norm_num) hJ L).congr_fun fun s => ?_
  rw [Theta4_eq]
  by_cases hs : s ∈ box L
  · simp [hs]
  · by_cases ha : adm (s 0) (s 1) (s 2)
    · simp [hs, ha]
    · simp [hs, ha]

/-- the same with r_{s_τ}² for Q_L R_τ K^{1/2} V 1 -/
theorem norm_QL_RKhalf_V_sq_adm4 {J : ℝ} (hJ : 0 < J) (L : ℕ) (τ : Fin 3) :
    HasSum (fun s : Fin 3 → ℕ => if s ∈ box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s τ) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)))
      (‖QL 4 L (RKhalf 4 J τ (Vop 4 J (one 4)))‖ ^ 2) := by
  refine (norm_QL_RKhalf_V_sq (by norm_num) hJ L τ).congr_fun fun s => ?_
  rw [Theta4_eq]
  by_cases hs : s ∈ box L
  · simp [hs]
  · by_cases ha : adm (s 0) (s 1) (s 2)
    · simp [hs, ha]
    · simp [hs, ha]

end G2S4a
