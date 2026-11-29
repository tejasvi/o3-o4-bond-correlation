/- generated from G2SJ3.S10HzR2S 8765261e -/
/- generated from S10HzR2.lean 396178d3; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzR2S, S10HzR2 ported to the small-J world, op mode): one step back,
M_{i+1} R_τ K^{1/2} ℓ_{i+1} - s4hRc x_{i+1} = m_i (RT (X_i - x_i) + Q_L RT x_i + s4hRc((T - K^V) x_i)) with X_i = M_i T^i b and the
cut step x_{i+1} = m_i P_L K^V x_i (K^V = kOpV .S J L, MOp4_kind); the step bound with rTf ≥ rQm (1 + (cQs + τs)/llo0) and
λ_T ≤ ρ λS; RdLraw against the closed form of the op-mode recursion (constant step (epsVs + cQs)(1 + eps0)/llo0, as my S8TruncS
trel_ge; with rTf, the extra ρ on trelA and RQb at the start).
-/
import G2NumX.S10HzRS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

theorem s4h_chain_succ {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (i : ℕ) :
    RKhalf 3 J τ (chainVec 3 J (i + 1)) = RKhalf 3 J τ (Vop 3 J (Khalf 3 J ((Top 3 J ^ i) (bvec 3 J)))) := by
  have e1 : chainVec 3 J (i + 1) = Vop 3 J (Kop 3 J (chainVec 3 J i)) := by
    rw [chainVec, chainVec, pow_succ']
    rfl
  rw [e1, ← Khalf_comp_Khalf (by norm_num) hJ, ContinuousLinearMap.comp_apply, Khalf_chainVec (by norm_num) hJ]

/-- one step back of the rate-weighted difference (op mode: the cut step is P_L K^V x_i) -/
theorem s4h_RD_eq {iv : IvData} (hC : HypSJ iv) (s : ItSt) (q0 : TM) {t : ℝ} (hJ : 0 < J0S3 iv + t) (τ : Fin 3)
    (i : ℕ) :
    MIt iv s q0 t (i + 1) • RKhalf 3 (J0S3 iv + t) τ (chainVec 3 (J0S3 iv + t) (i + 1)) -
        s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t (i + 1)) =
      (qFn s.2.1[i + 1]! t * sR iv t) • (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t)
          (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)) - xIt iv s q0 t i))) +
        QL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) (xIt iv s q0 t i)))) +
        s4hRc iv (J0S3 iv + t) τ ((Top 3 (J0S3 iv + t) - kOpV .S (J0S3 iv + t) iv.L) (xIt iv s q0 t i))) := by
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hxH : xIt iv s q0 t i ∈ Hinv 3 := embS_mem_HinvN3 _ _
  have hx1 : xIt iv s q0 t (i + 1) = (qFn s.2.1[i + 1]! t * sR iv t) •
      embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t)) :=
    embS_phiIt_succ iv s q0 i t
  have hKV : s4hRc iv (J0S3 iv + t) τ (embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t))) =
      s4hRc iv (J0S3 iv + t) τ (kOpV .S (J0S3 iv + t) iv.L (xIt iv s q0 t i)) := by
    unfold s4hRc
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_eS_embSN3 hst, s3_coord_op (stE iv) (kOpV .S (J0S3 iv + t) iv.L) (ML iv t)
      (fun i j => MOp4_kind (hC.2.1 iv.L) hst hJ .S i j)]
    rfl
  have hT : s4hRc iv (J0S3 iv + t) τ (Top 3 (J0S3 iv + t) (xIt iv s q0 t i)) =
      s4hRc iv (J0S3 iv + t) τ (Khalf 3 (J0S3 iv + t) (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) (xIt iv s q0 t i)))) := rfl
  have hRc : s4hRc iv (J0S3 iv + t) τ (xIt iv s q0 t (i + 1)) = (qFn s.2.1[i + 1]! t * sR iv t) •
      (PL 3 iv.L (RKhalf 3 (J0S3 iv + t) τ (Vop 3 (J0S3 iv + t) (Khalf 3 (J0S3 iv + t) (xIt iv s q0 t i)))) -
        s4hRc iv (J0S3 iv + t) τ ((Top 3 (J0S3 iv + t) - kOpV .S (J0S3 iv + t) iv.L) (xIt iv s q0 t i))) := by
    rw [hx1, s4h_Rc_smul, hKV, s4h_PL_RK hC hJ τ _ (Vop_mem _ _ (Khalf_mem (by norm_num) hJ _ hxH)),
      ContinuousLinearMap.sub_apply, s4h_Rc_sub, hT, sub_sub_cancel]
  have hM : MIt iv s q0 t (i + 1) = qFn s.2.1[i + 1]! t * sR iv t * MIt iv s q0 t i := rfl
  rw [hRc, hM, s4h_chain_succ hJ τ i, QL_apply]
  simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul]
  abel

/-- the step inequality (all quantities real, no scale) -/
theorem s4h_step_alg {r rm K ρ A B ℓ sl sn E bq bl : ℝ} (hr0 : 0 ≤ r) (hrm : rm ≤ r) (hsn0 : 0 ≤ sn)
    (hsn : sn ≤ ρ * sl) (hA : 0 ≤ A) (hB : 0 ≤ B) (hℓ : 0 < ℓ) (hsl : ℓ ≤ sl) (hρ : 1 ≤ ρ)
    (hK : r * (1 + (A + B) / ℓ) ≤ K) (hE : 0 ≤ E) (hbq : bq = bl * ℓ) (hbl : 0 ≤ bl) :
    (rm * sn + (r * A + r * B)) * E + r * bq ≤ K * (ρ * E + bl) * sl := by
  have hsl0 : 0 < sl := lt_of_lt_of_le hℓ hsl
  have hAB : 0 ≤ (A + B) / ℓ := div_nonneg (add_nonneg hA hB) hℓ.le
  have hrK : r ≤ K := le_trans (le_mul_of_one_le_right hr0 (by linarith)) hK
  have hK1 : r * sl + r * (A + B) ≤ K * sl := by
    have h2 : r * (A + B) ≤ r * ((A + B) / ℓ) * sl := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hr0
      rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
      exact mul_le_mul_of_nonneg_left hsl (add_nonneg hA hB)
    have h3 := mul_le_mul_of_nonneg_right hK hsl0.le
    have e : r * (1 + (A + B) / ℓ) * sl = r * sl + r * ((A + B) / ℓ) * sl := by ring
    linarith [h2, h3, e]
  have hE1 : (rm * sn + (r * A + r * B)) * E ≤ K * (ρ * E) * sl := by
    have h4 : rm * sn ≤ r * (ρ * sl) := le_trans (mul_le_mul_of_nonneg_right hrm hsn0) (mul_le_mul_of_nonneg_left hsn hr0)
    have h5 : r * A + r * B ≤ ρ * (r * (A + B)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (mul_nonneg hr0 (add_nonneg hA hB))]
    have h7 := mul_le_mul_of_nonneg_left hK1 (show (0 : ℝ) ≤ ρ by linarith)
    have h6 : rm * sn + (r * A + r * B) ≤ ρ * (K * sl) := by nlinarith [h4, h5, h7]
    calc (rm * sn + (r * A + r * B)) * E ≤ ρ * (K * sl) * E := mul_le_mul_of_nonneg_right h6 hE
      _ = K * (ρ * E) * sl := by ring
  have hb1 : r * bq ≤ K * bl * sl := by
    rw [hbq]
    calc r * (bl * ℓ) ≤ K * (bl * sl) :=
          mul_le_mul hrK (mul_le_mul_of_nonneg_left hsl hbl) (mul_nonneg hbl hℓ.le) (le_trans hr0 hrK)
      _ = K * bl * sl := by ring
  have e2 : K * (ρ * E + bl) * sl = K * (ρ * E) * sl + K * bl * sl := by ring
  linarith [hE1, hb1, e2]

theorem rTfOf_def : rTfOf = fun iv =>
    (SI.pt (rQmOf iv) * (SI.one + (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv 0))).hi := rfl

theorem s4h_rTf_ge {iv : IvData} (hllo : 0 < lloOf iv 0) :
    (rQmOf iv : ℝ) / 2 ^ Q * (1 + ((cQsOf iv : ℝ) / 2 ^ Q + (tausOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q)) ≤
      (rTfOf iv : ℝ) / 2 ^ Q := by
  have h1 := SI.mem_div (SI.mem_add (SI.mem_pt (cQsOf iv)) (SI.mem_pt (tausOf iv))) (SI.mem_pt (lloOf iv 0))
    (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hllo))
  have h2 := SI.mem_mul (SI.mem_pt (rQmOf iv)) (SI.mem_add mem_one' h1)
  rw [show rTfOf iv = _ from congrFun rTfOf_def iv]
  exact le_hi_of_mem h2

theorem RdLrawOf_def : RdLrawOf = fun iv _s data => (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv data) +
    SI.pt (max (tcOf iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))) (tcOf iv).Qb)) * SI.pt (ebsOf iv) /
      SI.pt (u0bOf iv)).hi := rfl

/-- ★ RdLraw against the closed form of the recursion (with rTf) and against the start term RQb ebs/u0b -/
theorem s4h_RdL_ge (iv : IvData) (s : ItSt) (data0 : Array CData) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOf iv)
    (hr : 0 ≤ (rhoOf iv : ℝ)) (hρ1 : 1 ≤ (rhoOf iv : ℝ) / 2 ^ Q) (hQb : 0 ≤ ((tcOf iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ))
    (hec : 0 ≤ (epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) (he0 : 0 ≤ (eps0Of data0 : ℝ) / 2 ^ Q)
    (hrTf : 0 ≤ (rTfOf iv : ℝ)) :
    (rTfOf iv : ℝ) / 2 ^ Q * truncE ((rhoOf iv : ℝ) / 2 ^ Q) (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
        (fun _ => ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
          ((lloOf iv 0 : ℝ) / 2 ^ Q)) (iv.II + 2) ≤ (RdLrawOf iv s data0 : ℝ) / 2 ^ Q ∧
      ((tcOf iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) ≤ (RdLrawOf iv s data0 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) := by exact_mod_cast hllo
  have hub : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  set ρ' := (rhoOf iv : ℝ) / 2 ^ Q with hρ'
  have hρ0 : 0 ≤ ρ' := div_nonneg hr hQ0.le
  -- the sum part below trelA (as my S8TruncS trel_ge, constant step C)
  set C := ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
    ((lloOf iv 0 : ℝ) / 2 ^ Q) with hC
  have hl' : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos hl hQ0
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg hec (by linarith)) hl'.le
  have hsum : ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1 - j) * C ≤ ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * C) := by
    calc ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1 - j) * C ≤ ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1) * C :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 (by omega)) hC0
      _ = ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * C) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hA : ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * C) ≤ (trelAOf iv data0 : ℝ) / 2 ^ Q := by
    have hm := (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_smulN ((iv.II + 2 : ℕ) : Int)
      (SI.mem_pt (rhoPowOf iv (iv.II + 2 - 1)))) (SI.mem_add (SI.mem_pt (epsVsOf iv)) (SI.mem_pt (cQsOf iv))))
      (SI.mem_pt (lloOf iv 0)) (Or.inl (show (0 : ℤ) < (SI.pt (lloOf iv 0)).lo from hllo)))
      (SI.mem_add mem_one' (SI.mem_pt (eps0Of data0)))).2
    have hP := rhoPow_ge iv hr (iv.II + 2 - 1)
    have hP' : ρ' ^ (iv.II + 2 - 1) ≤ (rhoPowOf iv (iv.II + 2 - 1) : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hP
    unfold trelAOf
    rw [le_div_iff₀ hQ0]
    refine le_trans ?_ hm
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    have hn0 : (0 : ℝ) ≤ (((iv.II + 2 : ℕ) : ℤ) : ℝ) := by positivity
    have e1 : (((iv.II + 2 : ℕ) : ℤ) : ℝ) = ((iv.II + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at hn0 ⊢
    rw [hC]
    have hq : 0 ≤ (1 + (eps0Of data0 : ℝ) / 2 ^ Q) := by linarith
    have hk : 0 ≤ ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
        ((lloOf iv 0 : ℝ) / 2 ^ Q) := hC0
    calc ((iv.II + 2 : ℕ) : ℝ) * (ρ' ^ (iv.II + 2 - 1) * (((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) *
          (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q)))
        ≤ ((iv.II + 2 : ℕ) : ℝ) * ((rhoPowOf iv (iv.II + 2 - 1) : ℝ) / 2 ^ Q * (((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) *
          (1 + (eps0Of data0 : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q))) := by
          apply mul_le_mul_of_nonneg_left _ hn0
          exact mul_le_mul_of_nonneg_right hP' hk
      _ = _ := by ring
  have htA0 : 0 ≤ (trelAOf iv data0 : ℝ) / 2 ^ Q :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hρ0 _) hC0)) hA
  -- the start part below the max
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℤ, Mx = max (tcOf iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))) (tcOf iv).Qb) :=
    ⟨_, rfl⟩
  have hMx1 : (rTfOf iv : ℝ) / 2 ^ Q * ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) ≤ (Mx : ℝ) := by
    have h1 := s4h_umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))
    have h2 := s4h_umul (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))) (tcOf iv).Qb
    have h3 := rhoPow_ge iv hr (iv.II + 2)
    have h4 : (rTfOf iv : ℝ) * ρ' ^ (iv.II + 2) ≤ (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2)) : ℝ) := by
      calc (rTfOf iv : ℝ) * ρ' ^ (iv.II + 2) = (rTfOf iv : ℝ) * (ρ' ^ (iv.II + 2) * 2 ^ Q) / 2 ^ Q := by field_simp
        _ ≤ (rTfOf iv : ℝ) * (rhoPowOf iv (iv.II + 2) : ℝ) / 2 ^ Q := by gcongr
        _ ≤ _ := h1
    have h5 : (umul (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2))) (tcOf iv).Qb : ℝ) ≤ (Mx : ℝ) := by
      rw [hMx]
      exact_mod_cast le_max_right _ _
    calc (rTfOf iv : ℝ) / 2 ^ Q * ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) =
          (rTfOf iv : ℝ) * ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) / 2 ^ Q := by ring
      _ ≤ (umul (rTfOf iv) (rhoPowOf iv (iv.II + 2)) : ℝ) * ((tcOf iv).Qb : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := le_trans h2 h5
  have hMx2 : ((tcOf iv).RQb : ℝ) ≤ (Mx : ℝ) := by
    rw [hMx]
    exact_mod_cast le_max_left _ _
  -- the enclosure of RdLraw
  have hmem := SI.mem_add (SI.mem_mul (SI.mem_mul (SI.mem_pt (rTfOf iv)) (SI.mem_pt (rhoOf iv))) (SI.mem_pt (trelAOf iv data0)))
    (SI.mem_div (SI.mem_mul (SI.mem_pt Mx) (SI.mem_pt (ebsOf iv))) (SI.mem_pt (u0bOf iv))
      (Or.inl (show (0 : ℤ) < (SI.pt (u0bOf iv)).lo from hu0b)))
  have hV : (rTfOf iv : ℝ) / 2 ^ Q * ((rhoOf iv : ℝ) / 2 ^ Q) * ((trelAOf iv data0 : ℝ) / 2 ^ Q) +
      (Mx : ℝ) / 2 ^ Q * ((ebsOf iv : ℝ) / 2 ^ Q) / ((u0bOf iv : ℝ) / 2 ^ Q) ≤ (RdLrawOf iv s data0 : ℝ) / 2 ^ Q := by
    rw [show RdLrawOf iv s data0 = _ from congrFun (congrFun (congrFun RdLrawOf_def iv) s) data0, ← hMx]
    exact le_hi_of_mem hmem
  rw [← hρ'] at hV
  have e3 : (Mx : ℝ) / 2 ^ Q * ((ebsOf iv : ℝ) / 2 ^ Q) / ((u0bOf iv : ℝ) / 2 ^ Q) =
      (Mx : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by field_simp
  rw [e3] at hV
  have hfirst : 0 ≤ (rTfOf iv : ℝ) / 2 ^ Q * ρ' * ((trelAOf iv data0 : ℝ) / 2 ^ Q) :=
    mul_nonneg (mul_nonneg (div_nonneg hrTf hQ0.le) hρ0) htA0
  have hden : (0 : ℝ) < 2 ^ Q * u0bOf iv := mul_pos hQ0 hub
  refine ⟨?_, ?_⟩
  · rw [truncE_closed]
    have hpart1 : (rTfOf iv : ℝ) / 2 ^ Q * ∑ j ∈ Finset.range (iv.II + 2), ρ' ^ (iv.II + 2 - 1 - j) * C ≤
        (rTfOf iv : ℝ) / 2 ^ Q * ρ' * ((trelAOf iv data0 : ℝ) / 2 ^ Q) := by
      calc _ ≤ (rTfOf iv : ℝ) / 2 ^ Q * ((trelAOf iv data0 : ℝ) / 2 ^ Q) :=
            mul_le_mul_of_nonneg_left (le_trans hsum hA) (div_nonneg hrTf hQ0.le)
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left htA0 hρ1) (div_nonneg hrTf hQ0.le)
    have hpart2 : (rTfOf iv : ℝ) / 2 ^ Q * (ρ' ^ (iv.II + 2) * (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))) ≤
        (Mx : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
      rw [show (rTfOf iv : ℝ) / 2 ^ Q * (ρ' ^ (iv.II + 2) * (((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))) =
          (rTfOf iv : ℝ) / 2 ^ Q * ρ' ^ (iv.II + 2) * ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMx1 hebs) hden.le
    rw [mul_add]
    linarith [hpart1, hpart2, hV]
  · have h1 : ((tcOf iv).RQb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) ≤ (Mx : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMx2 hebs) hden.le
    linarith [h1, hV, hfirst]

end G2Num.CertSJ3Y.S10
