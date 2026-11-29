/- patched from CertS6eH.lean d6c5894f with (4 replacements) -/
/- generated from G2Num.SJ4.CertS6eH ddde99c1 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS6eH (S6 of the small-J cert chain, N = 4, route (A), part 5): the truncation half of the block
angle. With U the span of φ_2, φ_3, φ_4 (true eigenvectors, eigenvalues λ_a in [λ_3, λ_1]) and V the span of phiS_1..3:
for y = Φ x ∈ U, the point w = embS(z - projI z) of V (z the coordinates of P y, projI the components outside {1, 2, 3})
gives y - w = Q y + embS(projI z), so infDist y V ≤ ‖Q Φ‖ ‖x‖ + ‖projI ∘ coord ∘ P ∘ Φ‖ ‖x‖, where
- ‖Q Φ‖ ≤ ‖Q S P‖/(λ_3 - ‖Q S Q‖) ≤ cQs/(llo_3 - τ_s) (blockQ_gen, S5);
- ‖projI ∘ coord ∘ P ∘ Φ‖ ≤ ‖X~ Z - Z (s Λ)‖/(deltaB/2^Q) (dk_op: the eigenvalues of X~ outside {1, 2, 3} lie deltaB/2^Q
  outside [s λ_3, s λ_1], lamT-based), and the commutator is s projI((A - M4) z - coord(P S Q y)), of norm at most
  (epsVs/2^Q + cQs/2^Q · cQs/(llo_3 - τ_s)) ‖x‖ (the vertical truncation in coordinates and the leak ‖P S Q‖ ‖Q y‖).
-/
import G2Num.SJ3Y.CertS6dH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the true block -/

/-- the true eigenvectors φ_2, φ_3, φ_4 (dPhi S0 1, 2, 3) and their eigenvalues -/
def phiB (iv : IvData) (t : ℝ) : Fin 3 → Lp ℝ 2 (mu3 3) := fun a => dPhi (S0op 3 (J0S3 iv + t)) (a.val + 1)
def lamB (iv : IvData) (t : ℝ) : Fin 3 → ℝ := fun a => dLam (S0op 3 (J0S3 iv + t)) (a.val + 1)

theorem phiB_facts {iv : IvData} (hH : HypSJ iv) {t : ℝ} (ht : InI iv t)
    (hpos : 0 < dLam (S0op 3 (J0S3 iv + t)) 3) :
    Orthonormal ℝ (phiB iv t) ∧ (∀ a, S0op 3 (J0S3 iv + t) (phiB iv t a) = lamB iv t a • phiB iv t a) ∧
      (∀ a, phiB iv t a ∈ Hinv 3) ∧
      (∀ a, dLam (S0op 3 (J0S3 iv + t)) 3 ≤ lamB iv t a ∧ lamB iv t a ≤ dLam (S0op 3 (J0S3 iv + t)) 1) := by
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH ht
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hanti := dLam_antitone _ hG
  have hpa : ∀ a : Fin 3, 0 < lamB iv t a := fun a => lt_of_lt_of_le hpos (hanti (by omega))
  refine ⟨?_, fun a => apply_dPhi _ hG _, fun a => dPhi_mem (by norm_num) hJ _,
    fun a => ⟨hanti (by omega), hanti (by omega)⟩⟩
  refine orthonormal_iff_ite.mpr fun a b => ?_
  by_cases hab : a = b
  · subst hab
    have hu : ‖phiB iv t a‖ = 1 := dPhi_unit_of_pos _ hG _ (hpa a)
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hu]
    norm_num
  · rw [if_neg hab]
    exact inner_dPhi_ne _ hG (fun h => hab (Fin.ext (by omega)))

theorem coordS_add' {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a b : Lp ℝ 2 (mu3 3)) :
    coordS3 st (a + b) = coordS3 st a + coordS3 st b := by
  rw [← coordSL_apply, ← coordSL_apply, ← coordSL_apply, map_add]

theorem coordS_smul' {m : ℕ} (st : Fin m → Fin 3 → ℕ) (c : ℝ) (a : Lp ℝ 2 (mu3 3)) :
    coordS3 st (c • a) = c • coordS3 st a := by
  rw [← coordSL_apply, ← coordSL_apply, map_smul]

theorem diagL_smul {m : ℕ} (s : ℝ) (d : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    diagL (fun a => s * d a) x = s • diagL d x := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.smul_apply, diagL_apply, diagL_apply, smul_eq_mul]
  ring

/-- a vector without components on I in an eigenbasis: the shift bound from the separation outside I -/
theorem shift_outside {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (I : Finset (Fin n)) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (hout : ∀ j, j ∉ I → ρ ≤ |hT.eigenvalues hn j - c|) (z : E) (hz : ∀ j ∈ I, ⟪hT.eigenvectorBasis hn j, z⟫_ℝ = 0) :
    ρ * ‖z‖ ≤ ‖T z - c • z‖ := by
  have h1 : (ρ * ‖z‖) ^ 2 ≤ ‖T z - c • z‖ ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_eig hn hT z, norm_sq_eq_sum_eig hn hT (T z - c • z), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [inner_sub_right, real_inner_smul_right, inner_eig_apply hn hT z j, ← sub_mul, mul_pow]
    by_cases hj : j ∈ I
    · rw [hz j hj]
      norm_num
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hT.eigenvalues hn j - c)]
      exact pow_le_pow_left₀ hρ (hout j hj) 2
  exact (pow_le_pow_iff_left₀ (mul_nonneg hρ (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp h1

/-- the basis eigenvectors 1, 2, 3 of X~ lie in the span of phiS_1..3 -/
theorem embS_basis_mem {iv : IvData} {t : ℝ} (hT : (Matrix.toEuclideanLin (Xtil iv .S t)).IsSymmetric)
    (i : Fin (nSt iv)) (hi : i ∈ Iblk (nSt iv)) :
    embS3 (stE iv) (hT.eigenvectorBasis finrank_euclideanSpace_fin i) ∈
      Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) := by
  obtain ⟨hi1, hi4⟩ := (mem_Iblk i).mp hi
  have hmem : phiS iv ((⟨i.val - 1, by omega⟩ : Fin 3).val + 1) t ∈
      Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) :=
    Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, rfl⟩
  have hk : (⟨i.val - 1, by omega⟩ : Fin 3).val + 1 = i.val := by
    show i.val - 1 + 1 = i.val
    omega
  have e : phiS iv ((⟨i.val - 1, by omega⟩ : Fin 3).val + 1) t =
      embS3 (stE iv) (hT.eigenvectorBasis finrank_euclideanSpace_fin i) := by
    unfold phiS
    rw [hk, eigvecR_eq hT i.isLt]
  rw [← e]
  exact hmem

set_option maxHeartbeats 1600000 in
/-- ★ the truncation half of the block angle -/
theorem true_block (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) (hang : angleOk iv = true) {t : ℝ} (ht : InI iv t) :
    ∀ y ∈ Submodule.span ℝ (Set.range (phiB iv t)),
      Metric.infDist y (Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) : Set (Lp ℝ 2 (mu3 3))) ≤
        ((cQsOf iv : ℝ) / 2 ^ Q / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) +
          (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
            ((cQsOf iv : ℝ) / 2 ^ Q / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q)) *
          ‖y‖ := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ : 0 < J0S3 iv + t := S0b.InI_pos iv hH ht
  have hcR : 0 < cR iv := IR.s3_cR_pos h1 hH hfr hs1
  have hs : 0 < P5.sF iv t := P5.sF_pos hcR t
  have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hR := hH.2.1 iv.L
  have hT := xsym h0b hH t
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have hanti := hT.eigenvalues_antitone hn
  obtain ⟨h5a, -, h5c, h5d, -⟩ := P5.S5_pt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht
  obtain ⟨hlo3, hTL3, hT03, hpos3⟩ := lam_pos h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht (l := 3) (by norm_num)
  obtain ⟨hdB, -⟩ := angle_ok hang
  have hdBR : (0 : ℝ) < ((s6Of iv).deltaB : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdB) hQp
  obtain ⟨edB, -, -⟩ := s6_block_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)
  have e : (s6Of iv).deltaB = min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) -
      2 * resBR (s3Of iv) := edB
  have hrb0 := resB_nonneg iv
  have hdB1 : (s6Of iv).deltaB ≤ TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) := by
    rw [e]
    have := min_le_left (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv)
    omega
  have hdB2 : (s6Of iv).deltaB ≤ lloOf iv 3 - lam5fullOf iv := by
    rw [e]
    have := min_le_right (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv)
    omega
  have hG := S0op_good (N := 3) (by norm_num) hJ
  have hPsa := PL_isSelfAdjoint (N := 3) iv.L
  have hPP := PL_idem (N := 3) (by norm_num) iv.L
  obtain ⟨honB, hφB, hHB, hrange⟩ := phiB_facts hH ht hpos3
  have hcQ0 : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := (mul_nonneg hs.le (norm_nonneg _)).trans h5c
  have hLT : (0 : ℝ) < ((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q := div_pos (by linarith) hQp
  have hqb0 : (0 : ℝ) ≤ ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) := div_nonneg hcQ0 hLT.le
  -- (i) the Q-part of the block: ‖Q Φ‖ ≤ cQs/(llo_3 - τ_s)
  have hτlt : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ < dLam (S0op 3 (J0S3 iv + t)) 3 := by
    have h1' : P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ <
        P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3 := by
      have : (tausOf iv : ℝ) / 2 ^ Q < (lloOf iv 3 : ℝ) / 2 ^ Q := div_lt_div_of_pos_right hTL3 hQp
      linarith
    exact lt_of_mul_lt_mul_left h1' hs.le
  have hblk1 : ‖blockL (phiB iv t)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    rw [blockL_apply, norm_embE honB, one_mul]
  have hQB0 := blockQ_gen (PL 3 iv.L) (S0op 3 (J0S3 iv + t)) hPP (phiB iv t) (lamB iv t) hφB
    (dLam (S0op 3 (J0S3 iv + t)) 3) (dLam (S0op 3 (J0S3 iv + t)) 1)
    ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ ((hrange 0).1.trans (hrange 0).2) hrange (le_refl _) hτlt
  have hQSPB : ‖(((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L) ∘L
      blockL (phiB iv t)‖ ≤ ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hblk1 (norm_nonneg (QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L))
    rw [mul_one] at this
    exact this
  have hQB : ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) ∘L blockL (phiB iv t)‖ ≤
      ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) := by
    refine hQB0.trans ((div_le_div_of_nonneg_right hQSPB (sub_pos.mpr hτlt).le).trans ?_)
    have e2 : ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ /
        (dLam (S0op 3 (J0S3 iv + t)) 3 - ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) =
        (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) /
          (P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3 -
            P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖) := by
      rw [← mul_sub, mul_div_mul_left _ _ hs.ne']
    rw [e2]
    have hden2 : ((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q ≤
        P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3 - P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L QL 3 iv.L‖ := by
      rw [sub_div]
      linarith
    exact (div_le_div_of_nonneg_right h5c (hLT.le.trans hden2)).trans (div_le_div_of_nonneg_left hcQ0 hLT hden2)
  -- (ii) the vertical truncation in coordinates
  obtain ⟨A, hA⟩ : ∃ A, A = MOp3 sixjR three0R (J0S3 iv + t) iv.L iv.L (fun a => kConc 3 a (J0S3 iv + t))
      (fun a => kConc 3 a (J0S3 iv + t)) (stE iv) := ⟨_, rfl⟩
  have hXA : Xtil iv .S t = P5.sF iv t • A := by
    rw [hA]
    rfl
  have hsymA : ∀ i j, A i j = A j i := fun i j => by
    have h := (h0b iv hH).1 t i j
    rw [hXA] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hs.ne' h
  have hHA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact hsymA j i
  have hTA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHA
  have hM := M3_isSymmetric sixjR three0R hR hJ hst
  have hBs : (Matrix.toEuclideanLin A - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv))).IsSymmetric := by
    intro a c
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hTA a c, hM a c]
  have he0 : 0 ≤ P14.tailK .S (J0S3 iv + t) iv.L := (norm_nonneg _).trans (P14.norm_kOp_sub_le hJ iv.L .S)
  have hq : ∀ z : EuclideanSpace ℝ (Fin (nSt iv)),
      |⟪z, (Matrix.toEuclideanLin A - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv))) z⟫_ℝ| ≤
        P14.tailK .S (J0S3 iv + t) iv.L * ‖z‖ ^ 2 := by
    intro z
    rw [LinearMap.sub_apply, inner_sub_right, real_inner_comm (Matrix.toEuclideanLin A z) z,
      real_inner_comm (Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z) z, hA]
    exact abs_quad_M3v_sub_le sixjR three0R hR hJ (stE iv) hst iv.L z
  have hTX : Matrix.toEuclideanLin (Xtil iv .S t) = P5.sF iv t • Matrix.toEuclideanLin A := by
    rw [hXA, map_smul]
  have hev := P5.tail_le_epsVs h4 hH htr hcR ht
  have heR : (0 : ℝ) ≤ ((s5Of iv).epsVs : ℝ) / 2 ^ Q := (mul_nonneg hs.le he0).trans hev
  -- the separation outside {1, 2, 3}
  have hm0 := eig_memAt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht (k := 0) (by norm_num)
  have hl01 := lower_sub_le hm0 (h5a 1 (by norm_num)) ht
  have h5f := lam5_le_full h1 h4 hH hfr htr hs1
  have hd1 : ((s6Of iv).deltaB : ℝ) / 2 ^ Q ≤ (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) / 2 ^ Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdB1) hQp.le
  have hd2 : ((s6Of iv).deltaB : ℝ) / 2 ^ Q ≤ ((lloOf iv 3 : ℝ) - lam5fullOf iv) / 2 ^ Q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdB2) hQp.le
  rw [sub_div] at hd2
  have hlo3' : (lloOf iv 3 : ℝ) / 2 ^ Q ≤ P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3 := hlo3
  have hl13 : P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3 ≤ P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 :=
    mul_le_mul_of_nonneg_left ((hrange 0).1.trans (hrange 0).2) hs.le
  have hr : 0 ≤ (P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 - P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2 := by
    linarith
  have hout : ∀ j : Fin (nSt iv), j ∉ Iblk (nSt iv) →
      (P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 - P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2 +
          ((s6Of iv).deltaB : ℝ) / 2 ^ Q ≤
        |hT.eigenvalues hn j -
          (P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 + P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2| := by
    intro j hj
    have hj' : j.val = 0 ∨ 4 ≤ j.val := by
      by_contra hc
      push_neg at hc
      exact hj ((mem_Iblk j).mpr ⟨by omega, by omega⟩)
    rcases hj' with h0 | h4'
    · have he0' : hT.eigenvalues hn j = eigR (Xtil iv .S t) 0 := by
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj0, eigR_eq hT (show 0 < nSt iv by omega)]
      rw [he0']
      exact le_trans (by linarith) (le_abs_self _)
    · have h4lt : 4 < nSt iv := lt_of_le_of_lt h4' j.isLt
      have hmono : hT.eigenvalues hn j ≤ eigR (Xtil iv .S t) 4 := by
        rw [eigR_eq hT h4lt]
        exact hanti (show (⟨4, h4lt⟩ : Fin (nSt iv)) ≤ j from Fin.mk_le_mk.mpr h4')
      have h5 := h2 iv hH hfr hpt t ht
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  -- the map Z = projI ∘ coord ∘ P ∘ Φ and Davis-Kahan in operator norm
  obtain ⟨Z, hZ⟩ : ∃ Z : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (nSt iv)),
      Z = projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) ∘L coordSL (stE iv) ∘L PL 3 iv.L ∘L blockL (phiB iv t) :=
    ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : EuclideanSpace ℝ (Fin (nSt iv)) →L[ℝ] EuclideanSpace ℝ (Fin (nSt iv)),
      T' = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Xtil iv .S t)) := ⟨_, rfl⟩
  have hT'z : ∀ v, T' v = Matrix.toEuclideanLin (Xtil iv .S t) v := fun v => by
    rw [hT']
    rfl
  have hZv : ∀ v, Z v = projI (hT.eigenvectorBasis hn) (Iblk (nSt iv))
      (coordS3 (stE iv) (PL 3 iv.L (blockL (phiB iv t) v))) := fun v => by
    rw [hZ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      coordSL_apply]
  have hAZ : ∀ x, ((P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 - P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2 +
      ((s6Of iv).deltaB : ℝ) / 2 ^ Q) * ‖Z x‖ ≤
      ‖T' (Z x) - ((P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 + P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2) •
        Z x‖ := by
    intro x
    have hz : ∀ j ∈ Iblk (nSt iv), ⟪hT.eigenvectorBasis hn j, Z x⟫_ℝ = 0 := by
      intro j hj
      rw [hZv, inner_projI, if_pos hj]
    rw [hT'z]
    exact shift_outside hn hT (Iblk (nSt iv)) _ _ (by linarith) hout (Z x) hz
  have hLm : ∀ x, ‖diagL (fun a => P5.sF iv t * lamB iv t a) x -
      ((P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 + P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2) • x‖ ≤
      (P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 1 - P5.sF iv t * dLam (S0op 3 (J0S3 iv + t)) 3) / 2 * ‖x‖ := by
    refine diagL_bound _ _ _ hr (fun a => ?_)
    have h3 := mul_le_mul_of_nonneg_left (hrange a).1 hs.le
    have h1' := mul_le_mul_of_nonneg_left (hrange a).2 hs.le
    beta_reduce
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have key := dk_op Z T' (diagL (fun a => P5.sF iv t * lamB iv t a)) _ _ _ hdBR hr hAZ hLm
  -- the commutator: s projI((A - M4) z - coord(P S Q y))
  have hcomm : ‖T' ∘L Z - Z ∘L diagL (fun a => P5.sF iv t * lamB iv t a)‖ ≤
      ((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
        (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg heR (mul_nonneg hcQ0 hqb0)) fun x => ?_
    obtain ⟨b, hbx⟩ : ∃ b, b = blockL (phiB iv t) x := ⟨_, rfl⟩
    have hbn : ‖b‖ = ‖x‖ := by
      rw [hbx, blockL_apply]
      exact norm_embE honB x
    have hbH : b ∈ Hinv 3 := by
      rw [hbx, blockL_apply]
      unfold embE
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hHB a)
    have hPbH : PL 3 iv.L b ∈ Hinv 3 := PL_mem iv.L _ hbH
    obtain ⟨z, hz⟩ : ∃ z, z = coordS3 (stE iv) (PL 3 iv.L b) := ⟨_, rfl⟩
    have hembz : embS3 (stE iv) z = PL 3 iv.L b := by
      rw [hz]
      exact embS3_coordS3 sixjR three0R hR hst _ hPbH (proj_idem _ hPP _)
    have hzn : ‖z‖ ≤ ‖x‖ := by
      rw [← hbn, hz]
      exact (norm_coordS_le (hH.2.1 iv.L) hst _).trans (norm_proj_le _ hPsa hPP b)
    have hdg : blockL (phiB iv t) (diagL (fun a => P5.sF iv t * lamB iv t a) x) = P5.sF iv t • S0op 3 (J0S3 iv + t) b := by
      rw [diagL_smul, map_smul, ← blockL_eig _ (phiB iv t) (lamB iv t) hφB x, hbx]
    have hM4z : Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z =
        coordS3 (stE iv) (PL 3 iv.L (S0op 3 (J0S3 iv + t) (PL 3 iv.L b))) := by
      have h := PL_S0_embS3 sixjR three0R hR hJ hst z
      rw [hembz] at h
      rw [h, coordS3_embS3 sixjR three0R (hH.2.1 iv.L) hst]
    have hsplit : PL 3 iv.L (S0op 3 (J0S3 iv + t) b) = PL 3 iv.L (S0op 3 (J0S3 iv + t) (PL 3 iv.L b)) +
        (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) b := by
      conv_lhs => rw [proj_add_compl (PL 3 iv.L) b]
      rw [map_add, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    -- the value of the commutator at x
    have hval : (T' ∘L Z - Z ∘L diagL (fun a => P5.sF iv t * lamB iv t a)) x =
        P5.sF iv t • projI (hT.eigenvectorBasis hn) (Iblk (nSt iv))
          ((Matrix.toEuclideanLin A z - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z) -
            coordS3 (stE iv) ((PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L
              ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) b)) := by
      have hZx : Z x = projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z := by
        rw [hZv, ← hbx, ← hz]
      have hZd : Z (diagL (fun a => P5.sF iv t * lamB iv t a) x) =
          P5.sF iv t • projI (hT.eigenvectorBasis hn) (Iblk (nSt iv))
            (coordS3 (stE iv) (PL 3 iv.L (S0op 3 (J0S3 iv + t) b))) := by
        rw [hZv, hdg, map_smul, coordS_smul', map_smul]
      have hTZ : T' (Z x) = projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) (Matrix.toEuclideanLin (Xtil iv .S t) z) := by
        rw [hT'z, hZx]
        exact projI_comm (hT.eigenvectorBasis hn) (Iblk (nSt iv)) _ hT (hT.eigenvalues hn)
          (fun i => hT.apply_eigenvectorBasis hn i) z
      have hv1 : (T' ∘L Z - Z ∘L diagL (fun a => P5.sF iv t * lamB iv t a)) x =
          projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) (Matrix.toEuclideanLin (Xtil iv .S t) z -
            P5.sF iv t • coordS3 (stE iv) (PL 3 iv.L (S0op 3 (J0S3 iv + t) b))) := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hTZ, hZd,
          map_sub, map_smul]
      have hv2 : Matrix.toEuclideanLin (Xtil iv .S t) z - P5.sF iv t • coordS3 (stE iv) (PL 3 iv.L (S0op 3 (J0S3 iv + t) b)) =
          P5.sF iv t • ((Matrix.toEuclideanLin A z - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z) -
            coordS3 (stE iv) ((PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L
              ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) b)) := by
        rw [hTX, LinearMap.smul_apply, hsplit, coordS_add', ← hM4z, smul_sub, smul_sub, smul_add]
        abel
      rw [hv1, hv2, map_smul]
    rw [hval, norm_smul, Real.norm_of_nonneg hs.le]
    have hw1 : ‖Matrix.toEuclideanLin A z - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z‖ ≤
        P14.tailK .S (J0S3 iv + t) iv.L * ‖x‖ := by
      have h := norm_apply_le_of_quad hn hBs _ he0 hq z
      rw [LinearMap.sub_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_left hzn he0)
    have hQQ : ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)
        (((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) b) =
        ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) b := compl_apply_idem _ hPP b
    have hQb : ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) b‖ ≤
        ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) * ‖x‖ := by
      have h := ContinuousLinearMap.le_opNorm (((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) ∘L
        blockL (phiB iv t)) x
      rw [ContinuousLinearMap.comp_apply, ← hbx] at h
      exact h.trans (mul_le_mul_of_nonneg_right hQB (norm_nonneg _))
    have hw2 : ‖coordS3 (stE iv) ((PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L
        ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) b)‖ ≤
        ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
          (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) * ‖x‖) := by
      refine (norm_coordS_le (hH.2.1 iv.L) hst _).trans ?_
      have e3 : (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) b =
          (PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L))
            (((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) b) := by
        simp only [ContinuousLinearMap.comp_apply, hQQ]
      rw [e3]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_PSQ_eq (PL 3 iv.L) (S0op 3 (J0S3 iv + t)) hPsa hG.2.1]
      exact mul_le_mul_of_nonneg_left hQb (norm_nonneg _)
    calc P5.sF iv t * ‖projI (hT.eigenvectorBasis hn) (Iblk (nSt iv))
          ((Matrix.toEuclideanLin A z - Matrix.toEuclideanLin (M3 sixjR three0R (J0S3 iv + t) iv.L (stE iv)) z) -
            coordS3 (stE iv) ((PL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L
              ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L)) b))‖
        ≤ P5.sF iv t * (P14.tailK .S (J0S3 iv + t) iv.L * ‖x‖ + ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖ *
          (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left ((norm_projI_le _ _ _).trans ((norm_sub_le _ _).trans (add_le_add hw1 hw2))) hs.le
      _ = ((P5.sF iv t * P14.tailK .S (J0S3 iv + t) iv.L) + (P5.sF iv t * ‖QL 3 iv.L ∘L S0op 3 (J0S3 iv + t) ∘L PL 3 iv.L‖) *
          (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) * ‖x‖ := by ring
      _ ≤ (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
          (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (add_le_add hev (mul_le_mul_of_nonneg_right h5c hqb0)) (norm_nonneg _)
  have hZb : ‖Z‖ ≤ (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
      (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q) :=
    key.trans (div_le_div_of_nonneg_right hcomm hdBR.le)
  -- (iii) the point of V near y
  intro y hy
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x = WithLp.toLp 2 c := ⟨_, rfl⟩
  have hyx : ∑ a, c a • phiB iv t a = blockL (phiB iv t) x := by
    rw [blockL_apply, hx]
    rfl
  rw [hyx]
  have hxn : ‖blockL (phiB iv t) x‖ = ‖x‖ := by
    rw [blockL_apply]
    exact norm_embE honB x
  have hbH : blockL (phiB iv t) x ∈ Hinv 3 := by
    rw [blockL_apply]
    unfold embE
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hHB a)
  obtain ⟨z, hz⟩ : ∃ z, z = coordS3 (stE iv) (PL 3 iv.L (blockL (phiB iv t) x)) := ⟨_, rfl⟩
  have hembz : embS3 (stE iv) z = PL 3 iv.L (blockL (phiB iv t) x) := by
    rw [hz]
    exact embS3_coordS3 sixjR three0R hR hst _ (PL_mem iv.L _ hbH) (proj_idem _ hPP _)
  have hwV : embS3 (stE iv) (z - projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z) ∈
      Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) := by
    rw [sub_projI_eq, embS_sum']
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (embS_basis_mem hT i hi)
  have hdiff : blockL (phiB iv t) x - embS3 (stE iv) (z - projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z) =
      ((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) (blockL (phiB iv t) x) +
        embS3 (stE iv) (projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z) := by
    rw [embS_sub', hembz, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    abel
  have hZx : Z x = projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z := by
    rw [hZv, hz]
  calc Metric.infDist (blockL (phiB iv t) x)
        (Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) : Set (Lp ℝ 2 (mu3 3)))
      ≤ dist (blockL (phiB iv t) x) (embS3 (stE iv) (z - projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z)) :=
        Metric.infDist_le_dist_of_mem hwV
    _ = ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) (blockL (phiB iv t) x) +
          embS3 (stE iv) (projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z)‖ := by rw [dist_eq_norm, hdiff]
    _ ≤ ‖((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) (blockL (phiB iv t) x)‖ +
          ‖embS3 (stE iv) (projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) z)‖ := norm_add_le _ _
    _ = ‖(((1 : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) - PL 3 iv.L) ∘L blockL (phiB iv t)) x‖ + ‖Z x‖ := by
        rw [hZx, norm_embS3 sixjR three0R (hH.2.1 iv.L) hst, ContinuousLinearMap.comp_apply]
    _ ≤ ((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q) * ‖x‖ +
          (((s5Of iv).epsVs : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q *
            (((cQsOf iv : ℝ) / 2 ^ Q) / (((lloOf iv 3 : ℝ) - tausOf iv) / 2 ^ Q))) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q) *
            ‖x‖ :=
        add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hQB (norm_nonneg _)))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hZb (norm_nonneg _)))
    _ = _ := by rw [hxn]; ring

end G2Num.CertSJ3Y.P6

#print axioms G2Num.CertSJ3Y.P6.true_block
