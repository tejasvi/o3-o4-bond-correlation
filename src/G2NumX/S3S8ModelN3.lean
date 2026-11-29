/-
G2NumX.S3S8ModelN3 (kernel-only; generated from G2NumX.S3S8ModelM with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S8ModelM used by S10. Hand blocks
scripts/n3s10hand/S3S8ModelN3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S8ModelM.
-/
import G2NumX.S3S8ModelM
import G2NumX.SixjLinkPropsN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the compression P_L S0 P_L at J0 + t -/
def compSN3 (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3) :=
  PL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L

/-- its top eigenvalue and eigenvector -/
def lamSN3 (iv : IvData) (t : ℝ) : ℝ := dLam (compSN3 iv t) 0
def phiS0N3 (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 3) := dPhi (compSN3 iv t) 0

/-- the orientation of φS towards v̂_0 -/
def sgnSN3 (iv : IvData) (t : ℝ) : ℝ := if 0 ≤ ⟪vhatL3 iv 0 t, phiS0N3 iv t⟫_ℝ then 1 else -1
def phiSN3 (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 3) := sgnSN3 iv t • phiS0N3 iv t

/-- the embedded cut iterates and the scaled true iterates -/
def xItN3 (iv : IvData) (s : ItSt) (q0 : TM) (t : ℝ) (i : ℕ) : Lp ℝ 2 (mu3 3) :=
  embS3 (stE iv) (vecAt (nSt iv) (phiItN3 iv s q0 i) t)
theorem compS_goodN3 (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) : GoodOp (compSN3 iv t) :=
  good_compress (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (S0op 3 (J0F iv + t)) (S0op_good (by norm_num) hJ)

theorem compS_eigN3 (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) : compSN3 iv t (phiS0N3 iv t) = lamSN3 iv t • phiS0N3 iv t :=
  deflOp_dPhi (compSN3 iv t) (compS_goodN3 iv hJ) 0

theorem dPhi0_unitN3 (S : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) (hS : GoodOp S) (hl : 0 < dLam S 0) : ‖dPhi S 0‖ = 1 := by
  have hpos : 0 < ‖deflOp S 0‖ := by rw [← dLam_eq_norm _ hS 0]; exact hl
  have h' : GoodOp (deflOp S 0) ∧ 0 < ‖deflOp S 0‖ := ⟨deflOp_good _ hS 0, hpos⟩
  have hs := Classical.choose_spec (exists_top_eigen (deflOp S 0) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)
  have e : topPair (deflOp S 0) = (‖deflOp S 0‖,
      Classical.choose (exists_top_eigen (deflOp S 0) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)) := by
    unfold topPair; exact dite_eq_left h'
  show ‖(topPair (deflOp S 0)).2‖ = 1
  rw [e]
  exact hs.1

theorem phiS_unitN3 (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) (hl : 0 < lamSN3 iv t) : ‖phiSN3 iv t‖ = 1 := by
  have hu : ‖phiS0N3 iv t‖ = 1 := dPhi0_unitN3 _ (compS_goodN3 iv hJ) hl
  unfold phiSN3 sgnSN3
  rw [norm_smul, hu]
  split_ifs <;> simp

/-- ⟨φS, P_L S0 x⟩ = λS ⟨φS, x⟩ for x ∈ ran P_L -/
theorem phiS_compN3 (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) (x : Lp ℝ 2 (mu3 3)) (hx : PL 3 iv.L x = x) :
    ⟪phiSN3 iv t, PL 3 iv.L (S0op 3 (J0F iv + t) x)⟫_ℝ = lamSN3 iv t * ⟪phiSN3 iv t, x⟫_ℝ := by
  have e : PL 3 iv.L (S0op 3 (J0F iv + t) x) = compSN3 iv t x := by
    show _ = PL 3 iv.L (S0op 3 (J0F iv + t) (PL 3 iv.L x)); rw [hx]
  rw [e]
  unfold phiSN3
  rw [real_inner_smul_left, real_inner_smul_left, ← sa_inner _ (compS_goodN3 iv hJ).2.1, compS_eigN3 iv hJ,
    real_inner_smul_left]
  ring

theorem vhatL_unitN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4)
    {t : ℝ} (ht : InI iv t) : ‖vhatL3 iv k t‖ = 1 := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hpos := frDen_posN3 h0 hC2 hF hk ht
  unfold vhatL3
  rw [norm_embSN3 hst, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, vhat, div_pow]
  rw [← Finset.sum_div, normR, Real.sq_sqrt hpos.le]
  have e : ∑ i, vFr iv k t i ^ 2 = dotR (vFr iv k t) (vFr iv k t) := by
    unfold dotR; exact Finset.sum_congr rfl fun i _ => sq (vFr iv k t i)
  rw [e, div_self hpos.ne', Real.sqrt_one]

/-- the frame-0 vector of the core (phi0Of) encloses v̂_0 coordinatewise -/
theorem phi0_enclN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) :
    VT.Encl (G2Num.L5.hQ iv) (phi0Of iv) (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j) :=
  encl_vsmul (nrm2_enclN3 h0 hC2 hF (k := 0) (by norm_num)) (G2S4a.Cert.frame_enclN3 iv hC2.1 0 (by norm_num))

/-- **the frame lower bound**: for v enclosing ψ and φ within √2 θ_0 of v̂_0, the core's lower end minus √2 θ_0 ‖v‖ is below
⟨φ, embS3 ψ⟩ (cxl, u0b) -/
theorem cxl_leN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) {v : VT} {ψ : ℝ → ℕ → ℝ}
    (hv : VT.Encl (G2Num.L5.hQ iv) v (nSt iv) ψ) {t : ℝ} (ht : InI iv t) (φ : Lp ℝ 2 (mu3 3))
    (hφ : ‖vhatL3 iv 0 t - φ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ((TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) v) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v) : ℤ) : ℝ)
      / 2 ^ Q ≤ ⟪φ, embS3 (stE iv) (vecAt (nSt iv) ψ t)⟫_ℝ := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  set n := nSt iv with hn
  set x := embS3 (stE iv) (vecAt n ψ t) with hx
  set Nv := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNv'
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) hφ
    have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 hsq2) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hlow := TM.lower_le (encl_vdot (phi0_enclN3 h0 hC2 hF) hv) ht
  have ha : ∑ i ∈ Finset.range n, 1 / Nv * G2Num.S3L.vFn iv 0 t i * ψ t i = ⟪vhatL3 iv 0 t, x⟫_ℝ := by
    rw [hx, inner_vhat0N3, Finset.sum_range (fun i => 1 / Nv * G2Num.S3L.vFn iv 0 t i * ψ t i)]
    refine Finset.sum_congr rfl (fun (i : Fin n) _ => ?_)
    show 1 / Nv * G2Num.S3L.vFn iv 0 t i.val * ψ t i.val = vFr iv 0 t i / normR (vFr iv 0 t) * ψ t i.val
    rw [show normR (vFr iv 0 t) = Nv from rfl, show vFr iv 0 t i = G2Num.S3L.vFn iv 0 t i.val from rfl]
    ring
  have hxn : ‖x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) v : ℝ) := by
    have h := vnorm_ge hv ht
    rw [hx, norm_embSN3 hst]
    show ‖(WithLp.toLp 2 (fun i : Fin n => ψ t i.val) : EuclideanSpace ℝ (Fin n))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact h
  have hxq : ‖x‖ ≤ (vnorm (ctxOf iv) v : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hxn
  have hm1 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (umul sq2C (thetaOf iv 0) : ℝ) := by
    have h1 := s3eps_umul_ge sq2C (thetaOf iv 0)
    have h2 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := by
      calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q = (Real.sqrt 2 * 2 ^ Q) * (thetaOf iv 0 : ℝ) := by ring
        _ ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := mul_le_mul_of_nonneg_right s3eps_sq2C_ge hθ
    calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact h2
      _ ≤ _ := h1
  have hm0 : 0 ≤ Real.sqrt 2 * (thetaOf iv 0 : ℝ) := mul_nonneg hsq2.le hθ
  have hdU : ‖vhatL3 iv 0 t - φ‖ * ‖x‖ ≤ (umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v) : ℝ) / 2 ^ Q := by
    have h2 := s3eps_umul_ge (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v)
    calc ‖vhatL3 iv 0 t - φ‖ * ‖x‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg x)
      _ = (Real.sqrt 2 * (thetaOf iv 0 : ℝ)) * ‖x‖ / 2 ^ Q := by ring
      _ ≤ (umul sq2C (thetaOf iv 0) : ℝ) * ((vnorm (ctxOf iv) v : ℝ) / 2 ^ Q) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hxq (norm_nonneg x) (le_trans hm0 hm1)) hQ0.le
      _ = (umul sq2C (thetaOf iv 0) : ℝ) * (vnorm (ctxOf iv) v : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hQ0.le
  have hin : ⟪vhatL3 iv 0 t, x⟫_ℝ - ‖vhatL3 iv 0 t - φ‖ * ‖x‖ ≤ ⟪φ, x⟫_ℝ := by
    have h := abs_real_inner_le_norm (vhatL3 iv 0 t - φ) x
    rw [inner_sub_left] at h
    rw [abs_le] at h
    linarith [h.2]
  have hlow' : ((TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) v) : ℤ) : ℝ) / 2 ^ Q ≤ ⟪vhatL3 iv 0 t, x⟫_ℝ := by
    rw [div_le_iff₀ hQ0, ← ha]
    exact hlow
  push_cast
  rw [sub_div]
  linarith

theorem sR_le_scN3 {iv : IvData} (hC2 : HypC2_3 iv) {t : ℝ} (ht : InI iv t) : sR iv t * 2 ^ Q ≤ (scOf iv : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hc0 : (0 : ℝ) ≤ cR iv := by unfold cR; exact div_nonneg (by exact_mod_cast hC2.2.2) hQ0.le
  have hcw : (cwOf iv).Mem (cR iv) := SI.mem_pt iv.cwQ
  have hE := mem_expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))
  have hprod := (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul hcw hcw) hcw) hcw) hcw)
    (SI.mem_pt (eEupOf iv))).2
  have hEe : Real.exp (-(kapR iv * t)) ≤ (eEupOf iv : ℝ) / 2 ^ Q := by
    have h1 := hE.2
    have htq : |t| ≤ (G2Num.L5.hQ iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact ht
    have hk : |kapR iv| * 2 ^ Q ≤ (SI.mag (kapOf iv) : ℝ) := TM.mem_mag (SI.mem_pt iv.kapQ)
    have hc := le_cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv)
    push_cast at hc
    have hm : (0 : ℝ) ≤ (SI.mag (kapOf iv) : ℝ) := le_trans (by positivity) hk
    have harg : -(kapR iv * t) ≤ ((cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
      have h3 : -(kapR iv * t) ≤ |kapR iv| * |t| := by rw [← abs_mul]; exact neg_le_abs _
      have h4 : |kapR iv| * |t| ≤ (SI.mag (kapOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) := by
        apply mul_le_mul _ htq (abs_nonneg t) (div_nonneg hm hQ0.le)
        rw [le_div_iff₀ hQ0]; exact hk
      have h5 : (SI.mag (kapOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) ≤
          ((cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
        rw [show (SI.mag (kapOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) =
          ((SI.mag (kapOf iv) : ℝ) * (G2Num.L5.hQ iv : ℝ) / 2 ^ Q) / 2 ^ Q by ring]
        exact div_le_div_of_nonneg_right hc hQ0.le
      linarith
    calc Real.exp (-(kapR iv * t)) ≤ Real.exp (((cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q) :=
          Real.exp_le_exp.mpr harg
      _ ≤ _ := by rw [le_div_iff₀ hQ0]; exact h1
  unfold sR
  refine le_trans ?_ hprod
  have hp : 0 ≤ cR iv ^ 5 := pow_nonneg hc0 5
  calc cR iv ^ 5 * Real.exp (-(kapR iv * t)) * 2 ^ Q ≤ cR iv ^ 5 * ((eEupOf iv : ℝ) / 2 ^ Q) * 2 ^ Q := by gcongr
    _ = cR iv * cR iv * cR iv * cR iv * cR iv * ((eEupOf iv : ℝ) / 2 ^ Q) * 2 ^ Q := by ring

theorem trunc_recNN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S P : E →L[ℝ] E) (φS : E) {lamT lamSN3 ρ : ℝ} (m : ℕ → ℝ) (X x : ℕ → E) (b : ℕ → ℝ) (N : ℕ)
    (hlamS : 0 < lamSN3) (hlamT : 0 ≤ lamT) (hρ : lamT ≤ ρ * lamSN3) (hT : ∀ y, ‖S y‖ ≤ lamT * ‖y‖)
    (hm : ∀ i < N, 0 < m i) (hX : ∀ i < N, X (i + 1) = m i • S (X i))
    (hx : ∀ i < N, x (i + 1) = m i • P (S (x i)))
    (hu : ∀ i < N, ⟪φS, P (S (x i))⟫_ℝ = lamSN3 * ⟪φS, x i⟫_ℝ) (hu0 : 0 < ⟪φS, x 0⟫_ℝ)
    (hb : ∀ i < N, ‖S (x i) - P (S (x i))‖ ≤ b i * ⟪φS, x i⟫_ℝ) :
    ∀ i ≤ N, 0 < ⟪φS, x i⟫_ℝ ∧
      ‖X i - x i‖ ≤ truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamSN3) i * ⟪φS, x i⟫_ℝ := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hu0, ?_⟩
    show ‖X 0 - x 0‖ ≤ ‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ * ⟪φS, x 0⟫_ℝ
    rw [div_mul_cancel₀ _ hu0.ne']
  | succ i ih =>
    intro hi
    obtain ⟨hui, hDi⟩ := ih (by omega)
    have hi' : i < N := by omega
    set u := ⟪φS, x i⟫_ℝ with hu'
    set Ei := truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamSN3) i with hEi
    have hmi := hm i hi'
    have hui1 : ⟪φS, x (i + 1)⟫_ℝ = m i * lamSN3 * u := by rw [hx i hi', real_inner_smul_right, hu i hi']; ring
    have hpos : 0 < ⟪φS, x (i + 1)⟫_ℝ := by rw [hui1]; positivity
    refine ⟨hpos, ?_⟩
    have hD : X (i + 1) - x (i + 1) = m i • (S (X i - x i) + (S (x i) - P (S (x i)))) := by
      rw [hX i hi', hx i hi', map_sub, smul_add, smul_sub, smul_sub]; abel
    have hEu : 0 ≤ Ei * u := le_trans (norm_nonneg _) hDi
    have h1 : ‖S (X i - x i) + (S (x i) - P (S (x i)))‖ ≤ lamT * (Ei * u) + b i * u :=
      le_trans (norm_add_le _ _) (add_le_add (le_trans (hT _) (mul_le_mul_of_nonneg_left hDi hlamT)) (hb i hi'))
    have h2 : lamT * (Ei * u) ≤ ρ * lamSN3 * (Ei * u) := mul_le_mul_of_nonneg_right hρ hEu
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hmi, hui1]
    show m i * ‖S (X i - x i) + (S (x i) - P (S (x i)))‖ ≤ (ρ * Ei + b i / lamSN3) * (m i * lamSN3 * u)
    have e : (ρ * Ei + b i / lamSN3) * (m i * lamSN3 * u) = m i * (ρ * lamSN3 * (Ei * u) + b i * u) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hmi.le

theorem lamT_le_rhoN3 {iv : IvData} {t : ℝ} (hJ : 0 < J0F iv + t) (hs0 : 0 < sR iv t)
    (h1 : sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q)
    (h2 : sR iv t * ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L QL 3 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q)
    (h3 : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamSN3 iv t) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    ‖S0op 3 (J0F iv + t)‖ ≤ (rhoOf iv : ℝ) / 2 ^ Q * lamSN3 iv t := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  set c := ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L PL 3 iv.L‖ with hc
  set τ := ‖QL 3 iv.L ∘L S0op 3 (J0F iv + t) ∘L QL 3 iv.L‖ with hτ
  set μ := lamSN3 iv t with hμ
  set lo := (lloOf iv 0 : ℝ) / 2 ^ Q with hlo
  set ta := (tausOf iv : ℝ) / 2 ^ Q with hta
  set cq := (cQsOf iv : ℝ) / 2 ^ Q with hcq
  have hta0 : 0 ≤ ta := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hlt : ta < lo := div_lt_div_of_pos_right (by exact_mod_cast htl) hQ0
  have hlo0 : 0 < lo := lt_of_le_of_lt hta0 hlt
  have hc0 : 0 ≤ c := norm_nonneg _
  have hμ0 : 0 < μ := pos_of_mul_pos_right (lt_of_lt_of_le hlo0 h3) hs0.le
  have hτμ : τ < μ := lt_of_mul_lt_mul_left (lt_of_le_of_lt h2 (lt_of_lt_of_le hlt h3)) hs0.le
  have hsch := dLam_le_schur_of_le (PL 3 iv.L) (PL_isSelfAdjoint iv.L) (PL_idem (by norm_num) iv.L)
    (S0op 3 (J0F iv + t)) (S0op_good (by norm_num) hJ) 0 c τ μ le_rfl le_rfl le_rfl hτμ
  rw [dLam_zero_eq_norm _ (S0op_good (by norm_num) hJ)] at hsch
  have hr := rho_ge htl ht0
  have hsc : c ^ 2 / (μ - τ) ≤ μ * (cq * cq / (lo - ta) / lo) := by
    have hden : (lo - ta) * lo ≤ (sR iv t * μ - sR iv t * τ) * (sR iv t * μ) :=
      mul_le_mul (by linarith) h3 hlo0.le (by linarith)
    have hnum : (sR iv t * c) ^ 2 ≤ cq ^ 2 := pow_le_pow_left₀ (mul_nonneg hs0.le hc0) h1 2
    have hpos1 : 0 < (lo - ta) * lo := mul_pos (by linarith) hlo0
    have key : (sR iv t * c) ^ 2 / ((sR iv t * μ - sR iv t * τ) * (sR iv t * μ)) ≤ cq ^ 2 / ((lo - ta) * lo) :=
      div_le_div₀ (sq_nonneg _) hnum hpos1 hden
    have hμτ' : 0 < μ - τ := by linarith
    have hsne := hs0.ne'
    have hμne := hμ0.ne'
    have hdne := hμτ'.ne'
    have e1 : (sR iv t * c) ^ 2 / ((sR iv t * μ - sR iv t * τ) * (sR iv t * μ)) = c ^ 2 / ((μ - τ) * μ) := by
      rw [show sR iv t * μ - sR iv t * τ = sR iv t * (μ - τ) by ring]; field_simp
    have e2 : cq ^ 2 / ((lo - ta) * lo) = cq * cq / (lo - ta) / lo := by rw [sq, div_div]
    rw [e1, e2] at key
    calc c ^ 2 / (μ - τ) = μ * (c ^ 2 / ((μ - τ) * μ)) := by field_simp
      _ ≤ μ * (cq * cq / (lo - ta) / lo) := mul_le_mul_of_nonneg_left key hμ0.le
  calc ‖S0op 3 (J0F iv + t)‖ ≤ μ + c ^ 2 / (μ - τ) := hsch
    _ ≤ μ + μ * (cq * cq / (lo - ta) / lo) := by linarith
    _ = (1 + cq * cq / (lo - ta) / lo) * μ := by ring
    _ ≤ (rhoOf iv : ℝ) / 2 ^ Q * μ := by
        apply mul_le_mul_of_nonneg_right _ hμ0.le
        rw [le_div_iff₀ hQ0]; exact hr

theorem phiS_nearN3 {iv : IvData} {t : ℝ} (hv1 : ‖vhatL3 iv 0 t‖ = 1) (hS1 : ‖phiS0N3 iv t‖ = 1)
    (hdk : ‖vhatL3 iv 0 t - ⟪phiS0N3 iv t, vhatL3 iv 0 t⟫_ℝ • phiS0N3 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q)
    (htr0 : 0 ≤ (thTrOf iv 0 : ℝ)) :
    ‖vhatL3 iv 0 t - phiSN3 iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := norm_sub_sgn_smul_le (vhatL3 iv 0 t) (phiS0N3 iv t) hv1 hS1
  have hθ : (thDKOf iv 0 : ℝ) / 2 ^ Q ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := by
    unfold thetaOf; push_cast; rw [add_div]
    have : (0 : ℝ) ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q := div_nonneg htr0 hQ0.le
    linarith
  unfold phiSN3 sgnSN3
  calc _ ≤ Real.sqrt 2 * ‖vhatL3 iv 0 t - ⟪phiS0N3 iv t, vhatL3 iv 0 t⟫_ℝ • phiS0N3 iv t‖ := h
    _ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by gcongr; exact le_trans hdk hθ

theorem embS_bFnN3 {iv : IvData} (hC : HypC3 iv) {t : ℝ} (hJ : 0 < J0F iv + t) :
    embS3 (stE iv) (vecAt (nSt iv) (bFnN3 iv) t) = Real.exp (-(kbR iv * t)) • PL 3 iv.L (bvec 3 (J0F iv + t)) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have e : vecAt (nSt iv) (bFnN3 iv) t = Real.exp (-(kbR iv * t)) • coordS3 (stE iv) (PL 3 iv.L (bvec 3 (J0F iv + t))) := by
    rw [coordS_PLN3 iv.L hst]
    ext j
    simp only [vecAt, PiLp.toLp_apply, bFnN3, dite_eq_left j.isLt, PiLp.smul_apply, smul_eq_mul, coordS3]
  have hb := bvec_mem (N := 3) (by norm_num) hJ
  rw [e, embS_smulN3, embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R (hC.2.2.1 iv.L) hst _ (PL_mem iv.L _ hb) (PL_PLN3 iv.L _)]

theorem QL_applyN3 (L : ℕ) (y : Lp ℝ 2 (mu3 3)) : QL 3 L y = y - PL 3 L y := rfl

end G2Num.Cert5c
