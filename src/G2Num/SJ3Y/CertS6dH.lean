/- patched from CertS6dH.lean c813173f with (3 replacements) -/
/- generated from G2Num.SJ4.CertS6dH 2869c671 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS6dH (S6 of the small-J cert chain, N = 4, route (A), part 4): the frame half of the block angle.
With V the span of phiS_1, phiS_2, phiS_3 (the unit eigenvectors 1..3 of X~ in L²) and W the span of the normalized frames
1..3: each frame is within rr_k/deltaB of V (Davis-Kahan against the eigenvalues of X~ outside {1, 2, 3}, which deltaB
separates from ρ_k: lamT_0 holds eig_0(X~), lamT_1 holds ρ_1, lamT_3 holds ρ_3, and eig_i ≤ lam5 ≤ lam5full beyond index 4);
the frames have Gram deviation ef < 1, so W is within resB/(deltaB √(1 - ef)) of V (frame_compl_bound), and the bound turns
around between the two 3-dimensional spans (dist_proj_symm): every z ∈ V has infDist z W ≤ thBDK/2^Q ‖z‖. Port of 
CertS6h/CertS6i (core 5c); V is given by the matrix eigenvectors directly (route A), so no simplicity argument is needed.
-/
import G2Num.SJ3Y.CertS6gX

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the block fields of stage 6 (symbolic arguments) -/

/-- the block residual resB of stage 6 -/
def resBR (g : R3) : Int :=
  (SI.sqrt (SI.pt ((Array.range 3).foldl (fun a i => a + umul g.rr[i + 1]! g.rr[i + 1]!) 0))).hi

theorem s6_block_rec (r : R0) (f : R1) (g : R3) (s : R5) :
    (anglesS r f g s).deltaB = min (TM.lower r.c (s.lamT[0]! - s.lamT[1]!)) (s.llo[3]! - s.lam5full) - 2 * resBR g ∧
      (anglesS r f g s).s1ef = SI.sqrt (SI.one - SI.pt (anglesS r f g s).ef) ∧
      (anglesS r f g s).thB = (SI.pt (resBR g) / (anglesS r f g s).s1ef / SI.pt (anglesS r f g s).deltaB).hi +
        (SI.pt s.cQs / (SI.pt s.llo[3]! - SI.pt s.taus) +
          SI.pt ((SI.pt s.epsVs + s.cQ2 / (SI.pt s.llo[3]! - SI.pt s.taus)) / SI.pt (anglesS r f g s).deltaB).hi).hi := by
  unfold anglesS resBR
  exact ⟨rfl, rfl, rfl⟩

theorem angle_ok {iv : IvData} (h : angleOk iv = true) : 0 < (s6Of iv).deltaB ∧ 2 * efOf iv < SQ := by
  unfold angleOk angleOkR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem foldl3A (g : ℕ → ℤ) : (Array.range 3).foldl (fun a i => a + g i) 0 = g 0 + g 1 + g 2 := by
  rw [← Array.foldl_toList, Array.toList_range]
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

theorem resB_nonneg (iv : IvData) : 0 ≤ resBR (s3Of iv) :=
  IR.s3_sqrt_hi_nonneg _

/-- the frame residual radii below resB -/
theorem resB_ge (iv : IvData) :
    Real.sqrt (((rrOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 3 : ℝ) / 2 ^ Q) ^ 2) ≤
      (resBR (s3Of iv) : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hf := foldl3A (fun i => umul (s3Of iv).rr[i + 1]! (s3Of iv).rr[i + 1]!)
  beta_reduce at hf
  have hu : ∀ x : ℤ, ((x : ℝ) / 2 ^ Q) ^ 2 ≤ (umul x x : ℝ) / 2 ^ Q := by
    intro x
    have h : ((x * x : ℤ) : ℝ) / 2 ^ Q ≤ (cdQ (x * x) : ℝ) := le_cdQ (x * x)
    rw [Int.cast_mul] at h
    have e2 : ((x : ℝ) / 2 ^ Q) ^ 2 = (x : ℝ) * x / 2 ^ Q / 2 ^ Q := by rw [div_pow, sq, sq, div_div]
    rw [e2]
    exact div_le_div_of_nonneg_right h hQp.le
  have hsum : ((rrOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 3 : ℝ) / 2 ^ Q) ^ 2 ≤
      (((Array.range 3).foldl (fun a i => a + umul (s3Of iv).rr[i + 1]! (s3Of iv).rr[i + 1]!) 0 : ℤ) : ℝ) / 2 ^ Q := by
    rw [hf, Int.cast_add, Int.cast_add, add_div, add_div]
    exact add_le_add (add_le_add (hu (rrOf iv 1)) (hu (rrOf iv 2))) (hu (rrOf iv 3))
  have h0 : (0 : ℝ) ≤ (((Array.range 3).foldl (fun a i => a + umul (s3Of iv).rr[i + 1]! (s3Of iv).rr[i + 1]!) 0 : ℤ) : ℝ) /
      2 ^ Q := le_trans (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hsum
  exact le_trans (Real.sqrt_le_sqrt hsum) (P5.divQ_le_of_mem (SI.mem_sqrt (SI.mem_pt _) h0))

/-- the side of thBDK -/
theorem thbdk_gen (R D : ℤ) (s1 : SI) (ε : ℝ) (hs1 : s1.Mem (Real.sqrt (1 - ε))) (hlo : 0 < s1.lo) (hD : 0 < D) :
    ((R : ℝ) / 2 ^ Q) / ((D : ℝ) / 2 ^ Q) / Real.sqrt (1 - ε) ≤ ((SI.pt R / s1 / SI.pt D).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_div (SI.mem_pt R) hs1 (Or.inl hlo)
  have h2 := SI.mem_div h1 (SI.mem_pt D) (Or.inl (show (0 : ℤ) < (SI.pt D).lo from hD))
  have h3 := P5.divQ_le_of_mem h2
  rw [div_right_comm]
  exact h3

/-! ### frames and Rayleigh quotients at t -/

/-- lamT_k holds ρ_k(t) -/
theorem rho_memAt (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) {t : ℝ} (ht : InI iv t) {k : ℕ}
    (hk : k < 4) : TMMemAt (lamTOf iv k) t (rhoR iv k t) := by
  have hcR := IR.s3_cR_pos h1 hH hfr hs1
  have he0 := IR.s3_epsVs_nonneg h4 hH htr hcR
  have hr0 : 0 ≤ P5.radT iv k := IR.s3_lamT_r_nonneg hgp hs1 he0 hk
  rw [P5.lamT_eq iv hk]
  refine P5.memAt_ball (h1 iv hH hfr k hk).2.1 ht ?_
  rw [sub_self, abs_zero, zero_mul]
  exact_mod_cast hr0

/-- the residual of the normalized frame in X~ is at most rr_k/2^Q -/
theorem resid_le (h1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) (hgp : gapsOk iv = true)
    {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    ‖Matrix.toEuclideanLin (Xtil iv .S t) (WithLp.toLp 2 (vhat iv k t)) - rhoR iv k t • WithLp.toLp 2 (vhat iv k t)‖ ≤
      (rrOf iv k : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  obtain ⟨hden, -⟩ := IR.s3_gaps hgp
  have hS1k := h1 iv hH hfr k hk
  have hnv : (denloOf iv k : ℝ) / 2 ^ Q ≤ ‖P3.vE iv k t‖ ^ 2 := by
    rw [P3.normsq_vE, div_le_iff₀ hQp, P3.denlo_eq iv hk]
    exact TM.lower_le hS1k.1 ht
  have hdR : (0 : ℝ) < (denloOf iv k : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hden k hk) hQp
  have hsq : Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q) ≤ ‖P3.vE iv k t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (P3.vE iv k t))]
    exact Real.sqrt_le_sqrt hnv
  have hrk0 : (0 : ℝ) ≤ (frRk iv k : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) (hS1k.2.2.1 t ht)
  have hmin := norm_sub_rayleigh_le (Matrix.toEuclideanLin (Xtil iv Kind.S t)) (P3.vE iv k t)
    (midPoly (TM.midTM (frRho iv k)) t)
  rw [P3.res_vE iv k t (midPoly (TM.midTM (frRho iv k)) t), P3.rho_vE] at hmin
  have hresv := hmin.trans (hS1k.2.2.1 t ht)
  have e : Matrix.toEuclideanLin (Xtil iv .S t) (WithLp.toLp 2 (vhat iv k t)) - rhoR iv k t • WithLp.toLp 2 (vhat iv k t) =
      ‖P3.vE iv k t‖⁻¹ • (Matrix.toEuclideanLin (Xtil iv .S t) (P3.vE iv k t) - rhoR iv k t • P3.vE iv k t) := by
    rw [vhat_eq, map_smul, smul_sub, smul_comm (rhoR iv k t)]
  rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  calc ‖Matrix.toEuclideanLin (Xtil iv .S t) (P3.vE iv k t) - rhoR iv k t • P3.vE iv k t‖ / ‖P3.vE iv k t‖
      ≤ ((frRk iv k : ℝ) / 2 ^ Q) / ‖P3.vE iv k t‖ := div_le_div_of_nonneg_right hresv (norm_nonneg _)
    _ ≤ ((frRk iv k : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_left hrk0 (Real.sqrt_pos.mpr hdR) hsq
    _ ≤ _ := P3.R_le_rr iv k hk (hden k hk)

/-- the frames 1, 2, 3 have Gram deviation at most ef/2^Q -/
theorem gram3 (h1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) {t : ℝ} (ht : InI iv t) :
    Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3,
      (⟪vhatL iv (a.val + 1) t, vhatL iv (b.val + 1) t⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ (efOf iv : ℝ) / 2 ^ Q := by
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hin : ∀ k l : ℕ, ⟪vhatL iv k t, vhatL iv l t⟫_ℝ = dotR (vhat iv k t) (vhat iv l t) := by
    intro k l
    have h := inner_embE_embE (orthonormal_eS3_enum sixjR three0R (hH.2.1 iv.L) hst)
      (WithLp.toLp 2 (vhat iv k t) : EuclideanSpace ℝ (Fin (nSt iv))) (WithLp.toLp 2 (vhat iv l t))
    rw [inner_eucl] at h
    exact h
  have hsucc : ∀ (f : Fin 4 → ℝ), (∀ k, 0 ≤ f k) → ∑ a : Fin 3, f a.succ ≤ ∑ k : Fin 4, f k := by
    intro f hf
    rw [Fin.sum_univ_succ f]
    linarith [hf 0]
  refine le_trans (Real.sqrt_le_sqrt ?_) (gram_pt h1 hH hfr ht)
  have hrow : ∀ a : Fin 3, ∑ b : Fin 3,
      (⟪vhatL iv (a.val + 1) t, vhatL iv (b.val + 1) t⟫_ℝ - if a = b then 1 else 0) ^ 2 ≤
      ∑ l : Fin 4, (dotR (vhat iv (a.succ : ℕ) t) (vhat iv l t) - if a.succ = l then 1 else 0) ^ 2 := by
    intro a
    refine le_trans (le_of_eq ?_) (hsucc (fun l : Fin 4 =>
      (dotR (vhat iv (a.succ : ℕ) t) (vhat iv l t) - if a.succ = l then 1 else 0) ^ 2) (fun l => sq_nonneg _))
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hin, Fin.val_succ, Fin.val_succ]
    simp only [Fin.succ_inj]
  refine le_trans (Finset.sum_le_sum fun a _ => hrow a) ?_
  exact hsucc (fun k : Fin 4 => ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2)
    (fun k => Finset.sum_nonneg fun l _ => sq_nonneg _)

/-! ### the frame half -/

theorem embS_sum' {m : ℕ} (st : Fin m → Fin 3 → ℕ) (s : Finset (Fin m)) (c : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin m)) :
    embS3 st (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • embS3 st (u i) := by
  show embL (fun i => eS3 (st i)) (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • embL (fun i => eS3 (st i)) (u i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

theorem embS_sub' {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y z : EuclideanSpace ℝ (Fin m)) :
    embS3 st (y - z) = embS3 st y - embS3 st z := by
  show embL (fun i => eS3 (st i)) (y - z) = embL (fun i => eS3 (st i)) y - embL (fun i => eS3 (st i)) z
  rw [map_sub]

/-- the index set {1, 2, 3} of the block -/
def Iblk (m : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < 4

theorem mem_Iblk {m : ℕ} (i : Fin m) : i ∈ Iblk m ↔ 1 ≤ i.val ∧ i.val < 4 := by
  simp [Iblk]

/-- ★ the frame half of the block angle: every z ∈ span(phiS_1..3) is within thBDK/2^Q ‖z‖ of the frame span -/
theorem frames_block (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5)
    {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hfr : frameOk iv = true) (hpt : pointOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hs2 : schurOk2 iv = true)
    (hord : orderOkOf iv = true) (hang : angleOk iv = true) {t : ℝ} (ht : InI iv t) :
    ∀ z ∈ Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)),
      Metric.infDist z (Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL iv (a.val + 1) t)) : Set (Lp ℝ 2 (mu3 3))) ≤
        ((SI.pt (resBR (s3Of iv)) / (s6Of iv).s1ef / SI.pt (s6Of iv).deltaB).hi : ℝ) / 2 ^ Q * ‖z‖ := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have h4n := four_le_nSt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hs2 hord ht
  have hst : IsEnum iv.L (stE iv) := P14.stE_isEnum T3Iso.enum iv
  have hT := xsym h0b hH t
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have hanti := hT.eigenvalues_antitone hn
  have hρ := P3.rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht
  obtain ⟨hdB, hef⟩ := angle_ok hang
  have hdBR : (0 : ℝ) < ((s6Of iv).deltaB : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdB) hQp
  obtain ⟨edB, es1, -⟩ := s6_block_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)
  have hdB1 : (s6Of iv).deltaB ≤ TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) := by
    have h0 := resB_nonneg iv
    have e : (s6Of iv).deltaB = min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) -
        2 * resBR (s3Of iv) := edB
    rw [e]
    have := min_le_left (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv)
    omega
  have hdB2 : (s6Of iv).deltaB ≤ lloOf iv 3 - lam5fullOf iv := by
    have h0 := resB_nonneg iv
    have e : (s6Of iv).deltaB = min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) -
        2 * resBR (s3Of iv) := edB
    rw [e]
    have := min_le_right (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv)
    omega
  -- the span V of the matrix eigenvectors 1..3
  set V := Submodule.span ℝ (Set.range (fun a : Fin 3 => phiS iv (a.val + 1) t)) with hV
  haveI hVfd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hVop : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have heV : ∀ i ∈ Iblk (nSt iv), embS3 (stE iv) (hT.eigenvectorBasis hn i) ∈ V := by
    intro i hi
    obtain ⟨hi1, hi4⟩ := (mem_Iblk i).mp hi
    have hmem : phiS iv ((⟨i.val - 1, by omega⟩ : Fin 3).val + 1) t ∈ V :=
      Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, rfl⟩
    have hk : (⟨i.val - 1, by omega⟩ : Fin 3).val + 1 = i.val := by
      show i.val - 1 + 1 = i.val
      omega
    have e : phiS iv ((⟨i.val - 1, by omega⟩ : Fin 3).val + 1) t = embS3 (stE iv) (hT.eigenvectorBasis hn i) := by
      unfold phiS
      rw [hk, eigvecR_eq hT i.isLt]
    rw [← e]
    exact hmem
  -- the separation of the eigenvalues outside {1, 2, 3} from ρ_k
  have hm0 := eig_memAt h0b h1 h2 h4 hH hX hfr hpt hgp htr hs1 hord ht (k := 0) (by norm_num)
  have hr1 := rho_memAt h1 h4 hH hfr hgp htr hs1 ht (k := 1) (by norm_num)
  have hr3 := rho_memAt h1 h4 hH hfr hgp htr hs1 ht (k := 3) (by norm_num)
  have hl01 := lower_sub_le hm0 hr1 ht
  have hl3 : (lloOf iv 3 : ℝ) / 2 ^ Q ≤ rhoR iv 3 t := by
    rw [P5.llo_get iv (by norm_num)]
    exact IR.s3_lower_le_at hr3 ht
  have h5f := lam5_le_full h1 h4 hH hfr htr hs1
  have hgapk : ∀ k : ℕ, 1 ≤ k → k < 4 → ∀ i : Fin (nSt iv), i ∉ Iblk (nSt iv) →
      ((s6Of iv).deltaB : ℝ) / 2 ^ Q ≤ |hT.eigenvalues hn i - rhoR iv k t| := by
    intro k hk1 hk4 i hi
    have hi' : i.val = 0 ∨ 4 ≤ i.val := by
      by_contra hc
      push_neg at hc
      exact hi ((mem_Iblk i).mpr ⟨by omega, by omega⟩)
    rcases hi' with h0 | h4'
    · have hρk : rhoR iv k t ≤ rhoR iv 1 t := by
        rcases Nat.lt_or_ge 1 k with h | h
        · exact (hρ 1 k h hk4).le
        · have : k = 1 := by omega
          rw [this]
      have he0 : hT.eigenvalues hn i = eigR (Xtil iv .S t) 0 := by
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0, eigR_eq hT (show 0 < nSt iv by omega)]
      have hd1 : ((s6Of iv).deltaB : ℝ) / 2 ^ Q ≤
          (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) : ℝ) / 2 ^ Q :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdB1) hQp.le
      rw [he0]
      exact le_trans (by linarith) (le_abs_self _)
    · have hρk : rhoR iv 3 t ≤ rhoR iv k t := by
        rcases Nat.lt_or_ge k 3 with h | h
        · exact (hρ k 3 h (by norm_num)).le
        · have : k = 3 := by omega
          rw [this]
      have h4lt : 4 < nSt iv := lt_of_le_of_lt h4' i.isLt
      have hmono : hT.eigenvalues hn i ≤ eigR (Xtil iv .S t) 4 := by
        rw [eigR_eq hT h4lt]
        exact hanti (show (⟨4, h4lt⟩ : Fin (nSt iv)) ≤ i from Fin.mk_le_mk.mpr h4')
      have h5 := h2 iv hH hfr hpt t ht
      have hd2 : ((s6Of iv).deltaB : ℝ) / 2 ^ Q ≤ ((lloOf iv 3 : ℝ) - lam5fullOf iv) / 2 ^ Q :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdB2) hQp.le
      rw [sub_div] at hd2
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  -- each frame is within rr_k/deltaB of V
  have hframe : ∀ k : ℕ, 1 ≤ k → k < 4 →
      ‖vhatL iv k t - V.starProjection (vhatL iv k t)‖ ≤ ((rrOf iv k : ℝ) / 2 ^ Q) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q) := by
    intro k hk1 hk4
    have hw : embS3 (stE iv) (WithLp.toLp 2 (vhat iv k t) -
        projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) (WithLp.toLp 2 (vhat iv k t))) ∈ V := by
      rw [sub_projI_eq, embS_sum']
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (heV i hi)
    have h1' := norm_sub_proj_le V (vhatL iv k t) _ hw
    have hdiff : vhatL iv k t - embS3 (stE iv) (WithLp.toLp 2 (vhat iv k t) -
        projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) (WithLp.toLp 2 (vhat iv k t))) =
        embS3 (stE iv) (projI (hT.eigenvectorBasis hn) (Iblk (nSt iv)) (WithLp.toLp 2 (vhat iv k t))) := by
      rw [embS_sub', show vhatL iv k t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv k t)) from rfl, sub_sub_cancel]
    rw [hdiff, norm_embS3 sixjR three0R (hH.2.1 iv.L) hst] at h1'
    refine le_trans h1' ?_
    have hdk := sin_theta_vec_set hn hT (WithLp.toLp 2 (vhat iv k t)) (rhoR iv k t) (Iblk (nSt iv)) hdBR
      (hgapk k hk1 hk4)
    rw [← norm_sq_projI] at hdk
    have hres := resid_le h1 hH hfr hgp ht hk4
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (le_trans (norm_nonneg _) hres) hdBR.le)
      two_ne_zero).mp (le_trans hdk (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hdBR.le)
        (div_le_div_of_nonneg_right hres hdBR.le) 2))
  -- the frames: Gram deviation, the sum of squares, frame_compl_bound
  set w : Fin 3 → Lp ℝ 2 (mu3 3) := fun a => vhatL iv (a.val + 1) t with hw_def
  have hgw := gram3 h1 hH hfr ht
  have hef0 : (0 : ℝ) ≤ (efOf iv : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) (gram_pt h1 hH hfr ht)
  have hef0' : 0 ≤ efOf iv := by
    have := mul_nonneg hef0 hQp.le
    rw [div_mul_cancel₀ _ hQp.ne'] at this
    exact_mod_cast this
  have hεR : (efOf iv : ℝ) / 2 ^ Q < 1 := by
    have : (efOf iv : ℝ) < ((SQ : ℤ) : ℝ) := by exact_mod_cast (by omega : efOf iv < SQ)
    rw [SQ_cast] at this
    rwa [div_lt_one hQp]
  have hη : Real.sqrt (∑ a, ‖w a - V.starProjection (w a)‖ ^ 2) ≤
      ((resBR (s3Of iv) : ℝ) / 2 ^ Q) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q) := by
    have hsum : ∑ a, ‖w a - V.starProjection (w a)‖ ^ 2 ≤
        (((rrOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 3 : ℝ) / 2 ^ Q) ^ 2) /
          (((s6Of iv).deltaB : ℝ) / 2 ^ Q) ^ 2 := by
      rw [Fin.sum_univ_three, add_div, add_div]
      have f1 := pow_le_pow_left₀ (norm_nonneg _) (hframe 1 le_rfl (by norm_num)) 2
      have f2 := pow_le_pow_left₀ (norm_nonneg _) (hframe 2 (by norm_num) (by norm_num)) 2
      have f3 := pow_le_pow_left₀ (norm_nonneg _) (hframe 3 (by norm_num) (by norm_num)) 2
      rw [div_pow] at f1 f2 f3
      exact add_le_add (add_le_add f1 f2) f3
    have hrb := resB_ge iv
    refine le_trans (Real.sqrt_le_sqrt hsum) ?_
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hdBR.le]
    exact div_le_div_of_nonneg_right hrb hdBR.le
  have hcomp := frame_compl_bound V w hgw hεR hη
  -- the two spans have dimension 3
  set W := Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL iv (a.val + 1) t)) with hW
  have honS : Orthonormal ℝ (fun a : Fin 3 => phiS iv (a.val + 1) t) := by
    refine orthonormal_iff_ite.mpr fun a b => ?_
    have ea : phiS iv (a.val + 1) t = embS3 (stE iv) (hT.eigenvectorBasis hn ⟨a.val + 1, by omega⟩) := by
      unfold phiS
      rw [eigvecR_eq hT (show a.val + 1 < nSt iv by omega)]
    have eb : phiS iv (b.val + 1) t = embS3 (stE iv) (hT.eigenvectorBasis hn ⟨b.val + 1, by omega⟩) := by
      unfold phiS
      rw [eigvecR_eq hT (show b.val + 1 < nSt iv by omega)]
    rw [ea, eb]
    have h := inner_embE_embE (orthonormal_eS3_enum sixjR three0R (hH.2.1 iv.L) hst) (hT.eigenvectorBasis hn ⟨a.val + 1, by omega⟩)
      (hT.eigenvectorBasis hn ⟨b.val + 1, by omega⟩)
    refine (h.trans (orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal _ _)).trans ?_
    by_cases hab : a = b
    · subst hab
      simp
    · have hne : (⟨a.val + 1, by omega⟩ : Fin (nSt iv)) ≠ ⟨b.val + 1, by omega⟩ := by
        intro h'
        have h2' : a.val + 1 = b.val + 1 := congrArg Fin.val h'
        exact hab (Fin.ext (by omega))
      rw [if_neg hne, if_neg hab]
  have hliW : LinearIndependent ℝ (fun a : Fin 3 => vhatL iv (a.val + 1) t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hlow := frame_gram_lower w _ hgw c
    rw [show (∑ a, c a • w a) = 0 from hc, norm_zero] at hlow
    have hsum0 : ∑ a, c a ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ a, c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hpos : 0 < 1 - (efOf iv : ℝ) / 2 ^ Q := by linarith
      have h3 : (1 - (efOf iv : ℝ) / 2 ^ Q) * ∑ a, c a ^ 2 ≤ (1 - (efOf iv : ℝ) / 2 ^ Q) * 0 := by
        rw [mul_zero]
        simpa using hlow
      exact le_antisymm (le_of_mul_le_mul_left h3 hpos) h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (c a))).mp hsum0 a (Finset.mem_univ a)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  haveI hWfd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI hWop : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hdim : Module.finrank ℝ V = Module.finrank ℝ W := by
    rw [hV, hW, finrank_span_eq_card honS.linearIndependent, finrank_span_eq_card hliW]
  have hθ0 : 0 ≤ ((resBR (s3Of iv) : ℝ) / 2 ^ Q) / (((s6Of iv).deltaB : ℝ) / 2 ^ Q) /
      Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (div_nonneg (by exact_mod_cast resB_nonneg iv) hQp.le) hdBR.le) (Real.sqrt_nonneg _)
  have hsym := dist_proj_symm V W hdim hθ0 (fun x hx => hcomp x hx)
  -- the side of thBDK
  have hs1m : (s6Of iv).s1ef.Mem (Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q)) := by
    rw [show (s6Of iv).s1ef = SI.sqrt (SI.one - SI.pt (efOf iv)) from es1]
    exact SI.mem_sqrt (SI.mem_sub mem_one' (SI.mem_pt _)) (by linarith)
  have hs1lo : 0 < (s6Of iv).s1ef.lo := by
    rw [show (s6Of iv).s1ef = SI.sqrt (SI.one - SI.pt (efOf iv)) from es1]
    refine P3.sqrtSI_lo_pos _ ?_
    show (0 : ℤ) < 1 * SQ - efOf iv
    omega
  have hbd := thbdk_gen (resBR (s3Of iv)) (s6Of iv).deltaB (s6Of iv).s1ef _ hs1m hs1lo hdB
  intro z hz
  rw [infDist_eq_norm_sub_proj W z]
  exact le_trans (hsym z hz) (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))

end G2Num.CertSJ3Y.P6

#print axioms G2Num.CertSJ3Y.P6.frames_block
