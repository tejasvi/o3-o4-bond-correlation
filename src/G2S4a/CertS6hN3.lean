/- N = 3 port of G2S4a.CertS6h generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6h (kernel-only; S6 of the cert chain, part 8): facts for the block angle at a t of a certified interval.
- resid_hatN3: the residual of the normalized frame v̂_k in X~ is at most frRk_k/(2^Q √(denlo_k/2^Q)) ≤ rr_k/2^Q;
- rho_memAtN3: lamT_k holds ρ_k(t); gapB_lo, gapB_hi: s μ_0 - ρ_k ≥ deltaB/2^Q and ρ_k - s μ_i ≥ deltaB/2^Q (k ∈ {1,2,3},
  i ≥ 4), the same for s λ (lamT-based, so deltaB serves the compressed and the true blocks);
- gram3N3: the Gram deviation of the frames 1, 2, 3 is at most ef/2^Q; resB_geN3, thbdk_genN3: the interval sides.
-/
import G2S4a.CertS6gN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem resBOf_defN3 : resBOf = fun iv =>
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0))).hi := rfl
theorem deltaBOf_defN3 : deltaBOf = fun iv =>
    min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) - 2 * resBOf iv := rfl
theorem s1efOf_defN3 : s1efOf = fun iv => SI.sqrt (SI.one - SI.pt (efOf iv)) := rfl
theorem thBDKOf_defN3 : thBDKOf = fun iv => (SI.pt (resBOf iv) / s1efOf iv / SI.pt (deltaBOf iv)).hi := rfl

/-- the residual of the normalized frame in X~ -/
theorem resid_hatN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    ‖Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (WithLp.toLp 2 (vhat iv k t)) -
        rhoR3 iv k t • WithLp.toLp 2 (vhat iv k t)‖ ≤ (rrOf iv k : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  obtain ⟨hck, _, _⟩ := checks_atN3 hgp hs1
  obtain ⟨_, hdd, _⟩ := hck k hk
  have hnorm : (denloOf iv k : ℝ) / 2 ^ Q ≤ ‖vEN3 iv k t‖ ^ 2 := by
    rw [normsq_vEN3, div_le_iff₀ hQp]
    exact TM.lower_le (h1 iv hC2 hfr k hk).1 ht
  have hdposR : (0 : ℝ) < (denloOf iv k : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hdd) hQp
  have hsq : Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q) ≤ ‖vEN3 iv k t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (vEN3 iv k t))]
    exact Real.sqrt_le_sqrt hnorm
  have hrk0 : (0 : ℝ) ≤ (frRk iv k : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) ((h1 iv hC2 hfr k hk).2.2 t ht)
  have hmin := norm_sub_rayleigh_le (Matrix.toEuclideanLin (Xtil3 iv Kind.S t)) (vEN3 iv k t)
    (midPoly (TM.midTM (frRho iv k)) t)
  rw [res_vEN3 iv k t (midPoly (TM.midTM (frRho iv k)) t), rho_vEN3] at hmin
  have hres : ‖Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv k t) - rhoR3 iv k t • vEN3 iv k t‖ ≤
      (frRk iv k : ℝ) / 2 ^ Q := hmin.trans ((h1 iv hC2 hfr k hk).2.2 t ht)
  rw [xhat_eqN3, map_smul, smul_comm, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  calc _ ≤ ((frRk iv k : ℝ) / 2 ^ Q) / ‖vEN3 iv k t‖ := div_le_div_of_nonneg_right hres (norm_nonneg _)
    _ ≤ ((frRk iv k : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_left hrk0 (Real.sqrt_pos.mpr hdposR) hsq
    _ ≤ _ := R_le_rrN3 iv k hdd

/-- lamT_k holds ρ_k(t) -/
theorem rho_memAtN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    TMMemAt (lamTOf iv k) t (rhoR3 iv k t) := by
  obtain ⟨hck, _, _⟩ := checks_atN3 hgp hs1
  obtain ⟨hg, hd, hr⟩ := hck k hk
  rw [lamTOf_eqN3]
  refine memAt_addballN3 (h1 iv hC2 hfr k hk).2.1 ht ?_
  rw [sub_self, abs_zero, zero_mul]
  exact_mod_cast radT_nonnegN3 hg hd hr

theorem resB_nonnegN3 (iv : IvData) : 0 ≤ resBOf iv := by
  have e : resBOf iv = (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1))
      (rrOf iv (i + 1))) 0))).hi := congrFun resBOf_defN3 iv
  rw [e]
  show (0 : ℤ) ≤ ((ceilSqrt _ : ℕ) : ℤ)
  exact Int.natCast_nonneg _

/-- deltaB lies below the two lamT gaps -/
theorem deltaB_leN3 {iv : IvData} :
    deltaBOf iv ≤ TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) ∧ deltaBOf iv ≤ lloOf iv 3 - lam5fullOf iv := by
  have e : deltaBOf iv = min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) -
      2 * resBOf iv := congrFun deltaBOf_defN3 iv
  have h0 := resB_nonnegN3 iv
  rw [e]
  constructor <;> omega

/-- a sum over Fin 3 of the shifted terms lies below the sum over Fin 4 (nonnegative terms) -/
theorem sum_succ_leN3 (f : Fin 4 → ℝ) (hf : ∀ k, 0 ≤ f k) : ∑ a : Fin 3, f a.succ ≤ ∑ k : Fin 4, f k := by
  rw [Fin.sum_univ_succ f]
  linarith [hf 0]

/-- the frames 1, 2, 3 have Gram deviation at most ef/2^Q -/
theorem gram3N3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) {t : ℝ}
    (ht : InI iv t) :
    Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, (⟪vhatL3 iv (a.val + 1) t, vhatL3 iv (b.val + 1) t⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hin : ∀ k l : ℕ, ⟪vhatL3 iv k t, vhatL3 iv l t⟫_ℝ = dotR (vhat iv k t) (vhat iv l t) := by
    intro k l
    have h := inner_embE_embE (orthonormal_eS_enumN3 hst) (WithLp.toLp 2 (vhat iv k t) : EuclideanSpace ℝ (Fin (nSt iv)))
      (WithLp.toLp 2 (vhat iv l t))
    rw [inner_eucl] at h
    exact h
  refine le_trans (Real.sqrt_le_sqrt ?_) (gram_ptN3 h1 hC2 hfr ht)
  have hrow : ∀ a : Fin 3, ∑ b : Fin 3, (⟪vhatL3 iv (a.val + 1) t, vhatL3 iv (b.val + 1) t⟫_ℝ - if a = b then 1 else 0) ^ 2 ≤
      ∑ l : Fin 4, (dotR (vhat iv (a.succ : ℕ) t) (vhat iv l t) - if a.succ = l then 1 else 0) ^ 2 := by
    intro a
    refine le_trans (le_of_eq ?_) (sum_succ_leN3 (fun l : Fin 4 =>
      (dotR (vhat iv (a.succ : ℕ) t) (vhat iv l t) - if a.succ = l then 1 else 0) ^ 2) (fun l => sq_nonneg _))
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hin, Fin.val_succ, Fin.val_succ]
    simp only [Fin.succ_inj]
  refine le_trans (Finset.sum_le_sum fun a _ => hrow a) ?_
  exact sum_succ_leN3 (fun k : Fin 4 => ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2)
    (fun k => Finset.sum_nonneg fun l _ => sq_nonneg _)

/-- the side of thBDK -/
theorem thbdk_genN3 (R D : ℤ) (s1 : SI) (ε : ℝ) (hs1 : s1.Mem (Real.sqrt (1 - ε))) (hlo : 0 < s1.lo) (hD : 0 < D) :
    ((R : ℝ) / 2 ^ Q) / ((D : ℝ) / 2 ^ Q) / Real.sqrt (1 - ε) ≤ ((SI.pt R / s1 / SI.pt D).hi : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_div (SI.mem_pt R) hs1 (Or.inl hlo)
  have h2 := SI.mem_div h1 (SI.mem_pt D) (Or.inl (by rw [pt_loN3]; exact hD))
  have h3 := divQ_le_of_memN3 h2
  rw [div_right_comm]
  exact h3

/-- a three-term fold over a generic function (kept generic so that the kernel never evaluates the terms) -/
theorem foldl3N3 (g : ℕ → ℤ) : (List.range' 0 3).foldl (fun a i => a + g i) 0 = g 0 + g 1 + g 2 := by
  have hr : List.range' 0 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

/-- the frame residual radii below resB -/
theorem resB_geN3 (iv : IvData) :
    Real.sqrt (((rrOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 3 : ℝ) / 2 ^ Q) ^ 2) ≤
      (resBOf iv : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have e : resBOf iv = (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1))
      (rrOf iv (i + 1))) 0))).hi := congrFun resBOf_defN3 iv
  have hf := foldl3N3 (fun i => umul (rrOf iv (i + 1)) (rrOf iv (i + 1)))
  beta_reduce at hf
  have hu : ∀ x : ℤ, ((x : ℝ) / 2 ^ Q) ^ 2 ≤ (umul x x : ℝ) / 2 ^ Q := by
    intro x
    have h : ((x * x : ℤ) : ℝ) / 2 ^ Q ≤ (cdQ (x * x) : ℝ) := le_cdQ (x * x)
    rw [Int.cast_mul] at h
    have e2 : ((x : ℝ) / 2 ^ Q) ^ 2 = (x : ℝ) * x / 2 ^ Q / 2 ^ Q := by rw [div_pow, sq, sq, div_div]
    rw [e2]
    exact div_le_div_of_nonneg_right h hQp.le
  have hsum : ((rrOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((rrOf iv 3 : ℝ) / 2 ^ Q) ^ 2 ≤
      (((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0 : ℤ) : ℝ) / 2 ^ Q := by
    rw [hf, Int.cast_add, Int.cast_add, add_div, add_div]
    have h1 := hu (rrOf iv 1)
    have h2 := hu (rrOf iv 2)
    have h3 := hu (rrOf iv 3)
    exact add_le_add (add_le_add h1 h2) h3
  have h0 : 0 ≤ (((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0 : ℤ) : ℝ) / 2 ^ Q :=
    le_trans (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hsum
  rw [e]
  exact le_trans (Real.sqrt_le_sqrt hsum) (divQ_le_of_memN3 (SI.mem_sqrt (SI.mem_pt _) h0))

end G2S4a.Cert

#check @G2S4a.Cert.gram3N3
#check @G2S4a.Cert.resB_geN3
