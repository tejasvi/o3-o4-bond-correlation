/-
G2NumX.S3S10IterN3 (kernel-only; generated from G2NumX.S3S10IterM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10IterM used by S10. Hand blocks
scripts/n3s10hand/S3S10IterN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10IterM.
-/
import G2NumX.S3S10IterM
import G2NumX.S3S10SignN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- **the deep bound**: for the top eigenvector φ = σ φ_1 of T on H with ⟨φ, b⟩ > 0 and any n, i, a positive multiple of
T^i b lies within ((1 + T_) R e + T_) ‖x‖ of x, once M T^n b lies within T_ ‖x‖ of x, ‖eT(φ, Mb b)‖ ≤ e and
(λ_2/λ_1)^i + (λ_2/λ_1)^n ≤ R -/
theorem s3_deepN3 {J : ℝ} (hJ : 0 < J) {σ : ℝ} (hσ : σ * σ = 1) {M Mb T_ e R : ℝ} (hM : 0 < M) (hMb : 0 < Mb)
    {x : Lp ℝ 2 (mu3 3)} {n i : ℕ} (hX : ‖M • (Top 3 J ^ n) (bvec 3 J) - x‖ ≤ T_ * ‖x‖)
    (hβ : 0 < ⟪σ • phi 3 J 1, bvec 3 J⟫_ℝ) (he : ‖eT (σ • phi 3 J 1) (Mb • bvec 3 J)‖ ≤ e)
    (hR : (lam 3 J 2 / lam 3 J 1) ^ i + (lam 3 J 2 / lam 3 J 1) ^ n ≤ R) :
    ∃ μ : ℝ, 0 < μ ∧ ‖μ • (Top 3 J ^ i) (bvec 3 J) - x‖ ≤ ((1 + T_) * R * e + T_) * ‖x‖ := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hg := S0op_good hN hJ
  have hphi : phi 3 J 1 = dPhi (S0op 3 J) 0 := rfl
  have hl1e : lam 3 J 1 = dLam (S0op 3 J) 0 := rfl
  have hl2e : lam 3 J 2 = dLam (S0op 3 J) 1 := rfl
  rw [hphi] at hβ he
  rw [hl1e, hl2e] at hR
  have hl1 : 0 < dLam (S0op 3 J) 0 := lam1_pos hN hJ
  have hl2 : 0 ≤ dLam (S0op 3 J) 1 := dLam_nonneg _ hg 1
  have hd1 : ‖dPhi (S0op 3 J) 0‖ = 1 := dPhi_unit_of_pos _ hg 0 hl1
  have hσa : |σ| = 1 := by
    have h := abs_mul_abs_self σ
    rw [hσ] at h
    have h2 : (|σ| - 1) * (|σ| + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith [abs_nonneg σ]
  have hφ1 : ‖σ • dPhi (S0op 3 J) 0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hd1, one_mul]
  have hbH : bvec 3 J ∈ Hinv 3 := bvec_mem hN hJ
  have hd0H : dPhi (S0op 3 J) 0 ∈ Hinv 3 := dPhi_mem hN hJ 0
  have hTd : ∀ k : ℕ, (Top 3 J ^ k) (dPhi (S0op 3 J) 0) = dLam (S0op 3 J) 0 ^ k • dPhi (S0op 3 J) 0 :=
    fun k => Top_pow_dPhi hN hJ 0 k
  set d0 := dPhi (S0op 3 J) 0 with hd0
  set b := bvec 3 J with hb
  set φ := σ • d0 with hφ
  set β := ⟪φ, b⟫_ℝ with hβdef
  set w := b - β • φ with hw
  set l1 := dLam (S0op 3 J) 0 with hl1d
  set l2 := dLam (S0op 3 J) 1 with hl2d
  have hwH : w ∈ Hinv 3 := (Hinv 3).sub_mem hbH ((Hinv 3).smul_mem _ ((Hinv 3).smul_mem _ hd0H))
  have hw0 : ⟪d0, w⟫_ℝ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, hφ, real_inner_smul_right, real_inner_self_eq_norm_sq, hd1,
      hβdef, hφ, real_inner_smul_left]
    linear_combination (-⟪d0, b⟫_ℝ) * hσ
  have hTφ : ∀ k : ℕ, (Top 3 J ^ k) φ = l1 ^ k • φ := fun k => by
    rw [hφ, map_smul, hTd, smul_comm]
  have hTw0 : ∀ k : ℕ, ⟪φ, (Top 3 J ^ k) w⟫_ℝ = 0 := fun k => by
    rw [← Top_pow_isSelfAdjoint hN hJ k φ w, hTφ, real_inner_smul_left, hφ, real_inner_smul_left, hw0, mul_zero,
      mul_zero]
  have hTwn : ∀ k : ℕ, ‖(Top 3 J ^ k) w‖ ≤ l2 ^ k * ‖w‖ := fun k =>
    norm_Top_pow_le hN hJ 1 w hwH (fun j hj => by obtain rfl : j = 0 := (by omega); exact hw0) k
  have hbd : b = β • φ + w := by rw [hw]; abel
  have hTb : ∀ k : ℕ, (Top 3 J ^ k) b = (β * l1 ^ k) • φ + (Top 3 J ^ k) w := fun k => by
    conv_lhs => rw [hbd]
    rw [map_add, map_smul, hTφ, smul_smul]
  have hl1n : l1 ^ n ≠ 0 := (pow_pos hl1 n).ne'
  have hl1i : l1 ^ i ≠ 0 := (pow_pos hl1 i).ne'
  have hX0 : ⟪φ, (Top 3 J ^ n) b⟫_ℝ = β * l1 ^ n := by
    rw [hTb, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ1, hTw0]; ring
  set X := M • (Top 3 J ^ n) b with hXd
  have hφX : ⟪φ, X⟫_ℝ = M * (β * l1 ^ n) := by rw [hXd, real_inner_smul_right, hX0]
  have hφXle : ⟪φ, X⟫_ℝ ≤ ‖X‖ := by have := real_inner_le_norm φ X; rwa [hφ1, one_mul] at this
  set μ := M * l1 ^ n / l1 ^ i with hμd
  have hμ : 0 < μ := div_pos (mul_pos hM (pow_pos hl1 n)) (pow_pos hl1 i)
  have hμl : μ * (β * l1 ^ i) = M * (β * l1 ^ n) := by
    rw [hμd]
    calc M * l1 ^ n / l1 ^ i * (β * l1 ^ i) = M * (β * l1 ^ n) * (l1 ^ i / l1 ^ i) := by ring
      _ = M * (β * l1 ^ n) := by rw [div_self hl1i, mul_one]
  have hdiff : μ • (Top 3 J ^ i) b - X = μ • (Top 3 J ^ i) w - M • (Top 3 J ^ n) w := by
    rw [hXd, hTb i, hTb n, smul_add, smul_add, smul_smul μ (β * l1 ^ i) φ, smul_smul M (β * l1 ^ n) φ, hμl]
    abel
  have hnd : ‖μ • (Top 3 J ^ i) w - M • (Top 3 J ^ n) w‖ ≤ M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) := by
    calc ‖μ • (Top 3 J ^ i) w - M • (Top 3 J ^ n) w‖ ≤ ‖μ • (Top 3 J ^ i) w‖ + ‖M • (Top 3 J ^ n) w‖ :=
          norm_sub_le _ _
      _ = μ * ‖(Top 3 J ^ i) w‖ + M * ‖(Top 3 J ^ n) w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ, abs_of_pos hM]
      _ ≤ μ * (l2 ^ i * ‖w‖) + M * (l2 ^ n * ‖w‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hTwn i) hμ.le) (mul_le_mul_of_nonneg_left (hTwn n) hM.le)
      _ = M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) := by
          have e2 : M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) =
              M * l1 ^ n / l1 ^ i * (l2 ^ i * ‖w‖) + M * (l2 ^ n * ‖w‖) * (l1 ^ n / l1 ^ n) := by
            rw [div_pow, div_pow]; ring
          rw [e2, div_self hl1n, mul_one, hμd]
  have heTb : eT φ b = β⁻¹ • w := by
    rw [eT_eq φ b hβ.ne', ← hβdef]
    conv_lhs => rw [hbd]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  have hwβ : ‖eT φ b‖ = ‖w‖ / β := by
    rw [heTb, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hβ]; ring
  have hte : ‖w‖ / β ≤ e := by rw [← hwβ, ← s3_eT_smul φ b hMb.ne']; exact he
  have hwβ0 : 0 ≤ ‖w‖ / β := div_nonneg (norm_nonneg _) hβ.le
  refine ⟨μ, hμ, ?_⟩
  have hXn : ‖X‖ ≤ (1 + T_) * ‖x‖ := by
    have := norm_sub_norm_le X x
    linarith [hX]
  have hXn0 : 0 ≤ (1 + T_) * ‖x‖ := le_trans (norm_nonneg _) hXn
  have hRt0 : 0 ≤ (l2 / l1) ^ i + (l2 / l1) ^ n :=
    add_nonneg (pow_nonneg (div_nonneg hl2 hl1.le) _) (pow_nonneg (div_nonneg hl2 hl1.le) _)
  have hMw : M * l1 ^ n * ‖w‖ ≤ ‖X‖ * (‖w‖ / β) := by
    have e3 : ⟪φ, X⟫_ℝ * (‖w‖ / β) = M * l1 ^ n * ‖w‖ := by
      rw [hφX]
      calc M * (β * l1 ^ n) * (‖w‖ / β) = M * l1 ^ n * ‖w‖ * (β / β) := by ring
        _ = M * l1 ^ n * ‖w‖ := by rw [div_self hβ.ne', mul_one]
    rw [← e3]; exact mul_le_mul_of_nonneg_right hφXle hwβ0
  calc ‖μ • (Top 3 J ^ i) b - x‖ ≤ ‖μ • (Top 3 J ^ i) b - X‖ + ‖X - x‖ := by
        calc ‖μ • (Top 3 J ^ i) b - x‖ = ‖(μ • (Top 3 J ^ i) b - X) + (X - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
    _ ≤ M * l1 ^ n * ‖w‖ * ((l2 / l1) ^ i + (l2 / l1) ^ n) + T_ * ‖x‖ := by rw [hdiff]; exact add_le_add hnd hX
    _ ≤ ‖X‖ * (‖w‖ / β) * ((l2 / l1) ^ i + (l2 / l1) ^ n) + T_ * ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hMw hRt0) le_rfl
    _ ≤ (1 + T_) * ‖x‖ * e * R + T_ * ‖x‖ :=
        add_le_add (mul_le_mul (mul_le_mul hXn hte hwβ0 hXn0) hR hRt0
          (mul_nonneg hXn0 (le_trans hwβ0 hte))) le_rfl
    _ = ((1 + T_) * R * e + T_) * ‖x‖ := by ring

/-- the class (0,0) of the cut start vector: for every ψ within √2 θ_0 of v̂_0, ⟨ψ, x_0⟩ > 0 and ‖eT(ψ, x_0)‖ ≤ eps0 -/
theorem s3_eps0_class0N3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {s : ItSt}
    {data0 : Array CData} (hd : data0Of iv s = some data0) {φ : ℝ → ℕ → ℝ}
    (hφ : VT.Encl (G2Num.L5.hQ iv) s.1[0]! (nSt iv) φ) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 3))
    (hψ : ‖vhatL3 iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    0 < ⟪ψ, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ ∧
      ‖eT ψ (embS3 (stE iv) (vecAt (nSt iv) φ t))‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hsz, h0c⟩ := s3_clsOf_zero iv s
  have hd' : (clsOf iv s).mapM (classDataOf iv s) = some data0 := hd
  obtain ⟨hsz', hk⟩ := array_mapM_some (classDataOf iv s) (clsOf iv s) data0 hd'
  have hcd := hk 0 hsz
  rw [h0c] at hcd
  obtain ⟨-, hlt, -, -, -, hpos, -, -⟩ := classData_neps hcd
  obtain ⟨hU, hE⟩ := class_epsN3 h0 hC2 hF hcd hφ ht ψ hψ
  refine ⟨lt_of_lt_of_le ?_ hU, le_trans hE ?_⟩
  · exact div_pos (by exact_mod_cast (show (0 : ℤ) < cdUun iv s.1[0]! - cdDU iv s.1[0]! by omega)) hQ0
  · apply div_le_div_of_nonneg_right _ hQ0.le
    exact_mod_cast s3_eps0_ge (by omega) hpos

end G2Num.Cert5c
