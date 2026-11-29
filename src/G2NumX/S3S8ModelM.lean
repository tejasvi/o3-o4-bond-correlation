/-
G2Num.S3S8Model (S10 stage S8, part 3; core 5c, model 4): the model side of the truncation recursion at one t of the
interval: the top eigenvector φS of the compression P_L S0 P_L (unit, oriented towards v̂_0), λS and λT = ‖S0‖, the scale
bounds s ≤ sc and e^{-kb t} ≤ ebs, the frame lower bound cxl of ⟨φ, embS x⟩ for φ near v̂_0, and the bounded recursion.
-/
import G2NumX.S3S8TruncM
import G2S4a.GenLA4
import G2S4a.GenLA5
import G2Num.L5QbH
import G2Num.L5CTc
import G2Num.SixjLinkProps

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### the objects at t -/

/-- the compression P_L S0 P_L at J0 + t -/
def compS (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4) :=
  PL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L

/-- its top eigenvalue and eigenvector -/
def lamS (iv : IvData) (t : ℝ) : ℝ := dLam (compS iv t) 0
def phiS0 (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 4) := dPhi (compS iv t) 0

/-- the orientation of φS towards v̂_0 -/
def sgnS (iv : IvData) (t : ℝ) : ℝ := if 0 ≤ ⟪vhatL iv 0 t, phiS0 iv t⟫_ℝ then 1 else -1
def phiS (iv : IvData) (t : ℝ) : Lp ℝ 2 (mu3 4) := sgnS iv t • phiS0 iv t

/-- the embedded cut iterates and the scaled true iterates -/
def xIt (iv : IvData) (s : ItSt) (q0 : TM) (t : ℝ) (i : ℕ) : Lp ℝ 2 (mu3 4) :=
  embS 4 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 i) t)
def MIt (iv : IvData) (s : ItSt) (q0 : TM) (t : ℝ) : ℕ → ℝ
  | 0 => qFn q0 t * Real.exp (-(kbR iv * t))
  | i + 1 => qFn s.2.1[i + 1]! t * sR iv t * MIt iv s q0 t i

/-- the core's lower bound cxl of ⟨φ, x_j⟩ (inside bxOf) -/
def cxlOf (iv : IvData) (s : ItSt) (j : ℕ) : Int :=
  TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[j]!) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) s.1[j]!)

/-! ### the compression -/

theorem compS_good (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) : GoodOp (compS iv t) :=
  good_compress (PL 4 iv.L) (PL_isSelfAdjoint iv.L) (S0op 4 (J0F iv + t)) (S0op_good (by norm_num) hJ)

theorem compS_eig (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) : compS iv t (phiS0 iv t) = lamS iv t • phiS0 iv t :=
  deflOp_dPhi (compS iv t) (compS_good iv hJ) 0

theorem dPhi0_unit (S : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4)) (hS : GoodOp S) (hl : 0 < dLam S 0) : ‖dPhi S 0‖ = 1 := by
  have hpos : 0 < ‖deflOp S 0‖ := by rw [← dLam_eq_norm _ hS 0]; exact hl
  have h' : GoodOp (deflOp S 0) ∧ 0 < ‖deflOp S 0‖ := ⟨deflOp_good _ hS 0, hpos⟩
  have hs := Classical.choose_spec (exists_top_eigen (deflOp S 0) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)
  have e : topPair (deflOp S 0) = (‖deflOp S 0‖,
      Classical.choose (exists_top_eigen (deflOp S 0) h'.1.1 h'.1.2.1 h'.1.2.2 h'.2)) := by
    unfold topPair; exact dite_eq_left h'
  show ‖(topPair (deflOp S 0)).2‖ = 1
  rw [e]
  exact hs.1

theorem phiS_unit (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) (hl : 0 < lamS iv t) : ‖phiS iv t‖ = 1 := by
  have hu : ‖phiS0 iv t‖ = 1 := dPhi0_unit _ (compS_good iv hJ) hl
  unfold phiS sgnS
  rw [norm_smul, hu]
  split_ifs <;> simp

/-- ⟨φS, P_L S0 x⟩ = λS ⟨φS, x⟩ for x ∈ ran P_L -/
theorem phiS_comp (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) (x : Lp ℝ 2 (mu3 4)) (hx : PL 4 iv.L x = x) :
    ⟪phiS iv t, PL 4 iv.L (S0op 4 (J0F iv + t) x)⟫_ℝ = lamS iv t * ⟪phiS iv t, x⟫_ℝ := by
  have e : PL 4 iv.L (S0op 4 (J0F iv + t) x) = compS iv t x := by
    show _ = PL 4 iv.L (S0op 4 (J0F iv + t) (PL 4 iv.L x)); rw [hx]
  rw [e]
  unfold phiS
  rw [real_inner_smul_left, real_inner_smul_left, ← sa_inner _ (compS_good iv hJ).2.1, compS_eig iv hJ,
    real_inner_smul_left]
  ring

theorem norm_compS (iv : IvData) {t : ℝ} (hJ : 0 < J0F iv + t) : ‖compS iv t‖ = lamS iv t :=
  (dLam_zero_eq_norm _ (compS_good iv hJ)).symm

/-! ### the frame vector -/

theorem vhatL_unit (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4)
    {t : ℝ} (ht : InI iv t) : ‖vhatL iv k t‖ = 1 := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have hpos := frDen_pos h0 hC2 hF hk ht
  unfold vhatL
  rw [norm_embS hst, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, vhat, div_pow]
  rw [← Finset.sum_div, normR, Real.sq_sqrt hpos.le]
  have e : ∑ i, vFr iv k t i ^ 2 = dotR (vFr iv k t) (vFr iv k t) := by
    unfold dotR; exact Finset.sum_congr rfl fun i _ => sq (vFr iv k t i)
  rw [e, div_self hpos.ne', Real.sqrt_one]

/-- the frame-0 vector of the core (phi0Of) encloses v̂_0 coordinatewise -/
theorem phi0_encl (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) :
    VT.Encl (G2Num.L5.hQ iv) (phi0Of iv) (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j) :=
  encl_vsmul (nrm2_encl h0 hC2 hF (k := 0) (by norm_num)) (G2Num.S3L.frame_encl iv hC2.1 0 (by norm_num))

/-- **the frame lower bound**: for v enclosing ψ and φ within √2 θ_0 of v̂_0, the core's lower end minus √2 θ_0 ‖v‖ is below
⟨φ, embS ψ⟩ (cxl, u0b) -/
theorem cxl_le (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {v : VT} {ψ : ℝ → ℕ → ℝ}
    (hv : VT.Encl (G2Num.L5.hQ iv) v (nSt iv) ψ) {t : ℝ} (ht : InI iv t) (φ : Lp ℝ 2 (mu3 4))
    (hφ : ‖vhatL iv 0 t - φ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ((TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) v) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v) : ℤ) : ℝ)
      / 2 ^ Q ≤ ⟪φ, embS 4 (stE iv) (vecAt (nSt iv) ψ t)⟫_ℝ := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  set n := nSt iv with hn
  set x := embS 4 (stE iv) (vecAt n ψ t) with hx
  set Nv := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNv'
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) hφ
    have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 hsq2) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hlow := TM.lower_le (encl_vdot (phi0_encl h0 hC2 hF) hv) ht
  have ha : ∑ i ∈ Finset.range n, 1 / Nv * G2Num.S3L.vFn iv 0 t i * ψ t i = ⟪vhatL iv 0 t, x⟫_ℝ := by
    rw [hx, inner_vhat0, Finset.sum_range (fun i => 1 / Nv * G2Num.S3L.vFn iv 0 t i * ψ t i)]
    refine Finset.sum_congr rfl (fun (i : Fin n) _ => ?_)
    show 1 / Nv * G2Num.S3L.vFn iv 0 t i.val * ψ t i.val = vFr iv 0 t i / normR (vFr iv 0 t) * ψ t i.val
    rw [show normR (vFr iv 0 t) = Nv from rfl, show vFr iv 0 t i = G2Num.S3L.vFn iv 0 t i.val from rfl]
    ring
  have hxn : ‖x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) v : ℝ) := by
    have h := vnorm_ge hv ht
    rw [hx, norm_embS hst]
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
  have hdU : ‖vhatL iv 0 t - φ‖ * ‖x‖ ≤ (umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v) : ℝ) / 2 ^ Q := by
    have h2 := s3eps_umul_ge (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v)
    calc ‖vhatL iv 0 t - φ‖ * ‖x‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg x)
      _ = (Real.sqrt 2 * (thetaOf iv 0 : ℝ)) * ‖x‖ / 2 ^ Q := by ring
      _ ≤ (umul sq2C (thetaOf iv 0) : ℝ) * ((vnorm (ctxOf iv) v : ℝ) / 2 ^ Q) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hxq (norm_nonneg x) (le_trans hm0 hm1)) hQ0.le
      _ = (umul sq2C (thetaOf iv 0) : ℝ) * (vnorm (ctxOf iv) v : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hQ0.le
  have hin : ⟪vhatL iv 0 t, x⟫_ℝ - ‖vhatL iv 0 t - φ‖ * ‖x‖ ≤ ⟪φ, x⟫_ℝ := by
    have h := abs_real_inner_le_norm (vhatL iv 0 t - φ) x
    rw [inner_sub_left] at h
    rw [abs_le] at h
    linarith [h.2]
  have hlow' : ((TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) v) : ℤ) : ℝ) / 2 ^ Q ≤ ⟪vhatL iv 0 t, x⟫_ℝ := by
    rw [div_le_iff₀ hQ0, ← ha]
    exact hlow
  push_cast
  rw [sub_div]
  linarith

/-! ### the scales -/

theorem sR_le_sc {iv : IvData} (hC2 : HypC2 iv) {t : ℝ} (ht : InI iv t) : sR iv t * 2 ^ Q ≤ (scOf iv : ℝ) := by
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

theorem ekb_le_ebs (iv : IvData) {t : ℝ} (ht : InI iv t) : Real.exp (-(kbR iv * t)) * 2 ^ Q ≤ (ebsOf iv : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hE := (mem_expPt (cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv))).2
  have htq : |t| ≤ (G2Num.L5.hQ iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact ht
  have hk : |kbR iv| * 2 ^ Q ≤ (SI.mag (kbOf iv) : ℝ) := TM.mem_mag (SI.mem_pt iv.kbQ)
  have hc := le_cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv)
  push_cast at hc
  have hm : (0 : ℝ) ≤ (SI.mag (kbOf iv) : ℝ) := le_trans (by positivity) hk
  have harg : -(kbR iv * t) ≤ ((cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
    have h3 : -(kbR iv * t) ≤ |kbR iv| * |t| := by rw [← abs_mul]; exact neg_le_abs _
    have h4 : |kbR iv| * |t| ≤ (SI.mag (kbOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) := by
      apply mul_le_mul _ htq (abs_nonneg t) (div_nonneg hm hQ0.le)
      rw [le_div_iff₀ hQ0]; exact hk
    have h5 : (SI.mag (kbOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) ≤
        ((cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q := by
      rw [show (SI.mag (kbOf iv) : ℝ) / 2 ^ Q * ((G2Num.L5.hQ iv : ℝ) / 2 ^ Q) =
        ((SI.mag (kbOf iv) : ℝ) * (G2Num.L5.hQ iv : ℝ) / 2 ^ Q) / 2 ^ Q by ring]
      exact div_le_div_of_nonneg_right hc hQ0.le
    linarith
  calc Real.exp (-(kbR iv * t)) * 2 ^ Q ≤ Real.exp (((cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv) : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hQ0.le
    _ ≤ _ := hE

/-! ### the bounded recursion -/

theorem truncE_congr {ρ E0 : ℝ} {c c' : ℕ → ℝ} : ∀ i, (∀ j < i, c j = c' j) → truncE ρ E0 c i = truncE ρ E0 c' i
  | 0, _ => rfl
  | i + 1, h => by
    show ρ * truncE ρ E0 c i + c i = ρ * truncE ρ E0 c' i + c' i
    rw [truncE_congr i (fun j hj => h j (by omega)), h i (by omega)]

theorem trunc_recN {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S P : E →L[ℝ] E) (φS : E) {lamT lamS ρ : ℝ} (m : ℕ → ℝ) (X x : ℕ → E) (b : ℕ → ℝ) (N : ℕ)
    (hlamS : 0 < lamS) (hlamT : 0 ≤ lamT) (hρ : lamT ≤ ρ * lamS) (hT : ∀ y, ‖S y‖ ≤ lamT * ‖y‖)
    (hm : ∀ i < N, 0 < m i) (hX : ∀ i < N, X (i + 1) = m i • S (X i))
    (hx : ∀ i < N, x (i + 1) = m i • P (S (x i)))
    (hu : ∀ i < N, ⟪φS, P (S (x i))⟫_ℝ = lamS * ⟪φS, x i⟫_ℝ) (hu0 : 0 < ⟪φS, x 0⟫_ℝ)
    (hb : ∀ i < N, ‖S (x i) - P (S (x i))‖ ≤ b i * ⟪φS, x i⟫_ℝ) :
    ∀ i ≤ N, 0 < ⟪φS, x i⟫_ℝ ∧
      ‖X i - x i‖ ≤ truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamS) i * ⟪φS, x i⟫_ℝ := by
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
    set Ei := truncE ρ (‖X 0 - x 0‖ / ⟪φS, x 0⟫_ℝ) (fun j => b j / lamS) i with hEi
    have hmi := hm i hi'
    have hui1 : ⟪φS, x (i + 1)⟫_ℝ = m i * lamS * u := by rw [hx i hi', real_inner_smul_right, hu i hi']; ring
    have hpos : 0 < ⟪φS, x (i + 1)⟫_ℝ := by rw [hui1]; positivity
    refine ⟨hpos, ?_⟩
    have hD : X (i + 1) - x (i + 1) = m i • (S (X i - x i) + (S (x i) - P (S (x i)))) := by
      rw [hX i hi', hx i hi', map_sub, smul_add, smul_sub, smul_sub]; abel
    have hEu : 0 ≤ Ei * u := le_trans (norm_nonneg _) hDi
    have h1 : ‖S (X i - x i) + (S (x i) - P (S (x i)))‖ ≤ lamT * (Ei * u) + b i * u :=
      le_trans (norm_add_le _ _) (add_le_add (le_trans (hT _) (mul_le_mul_of_nonneg_left hDi hlamT)) (hb i hi'))
    have h2 : lamT * (Ei * u) ≤ ρ * lamS * (Ei * u) := mul_le_mul_of_nonneg_right hρ hEu
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hmi, hui1]
    show m i * ‖S (X i - x i) + (S (x i) - P (S (x i)))‖ ≤ (ρ * Ei + b i / lamS) * (m i * lamS * u)
    have e : (ρ * Ei + b i / lamS) * (m i * lamS * u) = m i * (ρ * lamS * (Ei * u) + b i * u) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hmi.le

/-! ### ρ ≥ λT/λS -/

theorem rho_ge {iv : IvData} (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    (1 + (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q)) * 2 ^ Q ≤ (rhoOf iv : ℝ) := by
  have hd1 : 0 < (SI.pt (lloOf iv 0) - SI.pt (tausOf iv)).lo := by
    show (0 : ℤ) < lloOf iv 0 - tausOf iv; omega
  have hd2 : 0 < (SI.pt (lloOf iv 0)).lo := show (0 : ℤ) < lloOf iv 0 by omega
  exact (SI.mem_add mem_one' (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt (cQsOf iv)) (SI.mem_pt (cQsOf iv)))
    (SI.mem_sub (SI.mem_pt (lloOf iv 0)) (SI.mem_pt (tausOf iv))) (Or.inl hd1)) (SI.mem_pt (lloOf iv 0)) (Or.inl hd2))).2

theorem rho_ge_one {iv : IvData} (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    1 ≤ (rhoOf iv : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := rho_ge htl ht0
  have hlo : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 by omega)) hQ0
  have hd : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q - (tausOf iv : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < lloOf iv 0 - tausOf iv by omega)) hQ0
  have hnn : 0 ≤ (cQsOf iv : ℝ) / 2 ^ Q * ((cQsOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q -
      (tausOf iv : ℝ) / 2 ^ Q) / ((lloOf iv 0 : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (mul_self_nonneg _) hd.le) hlo.le
  rw [le_div_iff₀ hQ0, one_mul]
  exact le_trans (le_mul_of_one_le_left hQ0.le (by linarith)) h

theorem lamT_le_rho {iv : IvData} {t : ℝ} (hJ : 0 < J0F iv + t) (hs0 : 0 < sR iv t)
    (h1 : sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ ≤ (cQsOf iv : ℝ) / 2 ^ Q)
    (h2 : sR iv t * ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ ≤ (tausOf iv : ℝ) / 2 ^ Q)
    (h3 : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ sR iv t * lamS iv t) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) :
    ‖S0op 4 (J0F iv + t)‖ ≤ (rhoOf iv : ℝ) / 2 ^ Q * lamS iv t := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  set c := ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L PL 4 iv.L‖ with hc
  set τ := ‖QL 4 iv.L ∘L S0op 4 (J0F iv + t) ∘L QL 4 iv.L‖ with hτ
  set μ := lamS iv t with hμ
  set lo := (lloOf iv 0 : ℝ) / 2 ^ Q with hlo
  set ta := (tausOf iv : ℝ) / 2 ^ Q with hta
  set cq := (cQsOf iv : ℝ) / 2 ^ Q with hcq
  have hta0 : 0 ≤ ta := div_nonneg (by exact_mod_cast ht0) hQ0.le
  have hlt : ta < lo := div_lt_div_of_pos_right (by exact_mod_cast htl) hQ0
  have hlo0 : 0 < lo := lt_of_le_of_lt hta0 hlt
  have hc0 : 0 ≤ c := norm_nonneg _
  have hμ0 : 0 < μ := pos_of_mul_pos_right (lt_of_lt_of_le hlo0 h3) hs0.le
  have hτμ : τ < μ := lt_of_mul_lt_mul_left (lt_of_le_of_lt h2 (lt_of_lt_of_le hlt h3)) hs0.le
  have hsch := dLam_le_schur_of_le (PL 4 iv.L) (PL_isSelfAdjoint iv.L) (PL_idem (by norm_num) iv.L)
    (S0op 4 (J0F iv + t)) (S0op_good (by norm_num) hJ) 0 c τ μ le_rfl le_rfl le_rfl hτμ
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
  calc ‖S0op 4 (J0F iv + t)‖ ≤ μ + c ^ 2 / (μ - τ) := hsch
    _ ≤ μ + μ * (cq * cq / (lo - ta) / lo) := by linarith
    _ = (1 + cq * cq / (lo - ta) / lo) * μ := by ring
    _ ≤ (rhoOf iv : ℝ) / 2 ^ Q * μ := by
        apply mul_le_mul_of_nonneg_right _ hμ0.le
        rw [le_div_iff₀ hQ0]; exact hr

/-! ### φS near v̂_0, E0 and the leaks -/

theorem phiS_near {iv : IvData} {t : ℝ} (hv1 : ‖vhatL iv 0 t‖ = 1) (hS1 : ‖phiS0 iv t‖ = 1)
    (hdk : ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ ≤ (thDKOf iv 0 : ℝ) / 2 ^ Q)
    (htr0 : 0 ≤ (thTrOf iv 0 : ℝ)) :
    ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := norm_sub_sgn_smul_le (vhatL iv 0 t) (phiS0 iv t) hv1 hS1
  have hθ : (thDKOf iv 0 : ℝ) / 2 ^ Q ≤ (thetaOf iv 0 : ℝ) / 2 ^ Q := by
    unfold thetaOf; push_cast; rw [add_div]
    have : (0 : ℝ) ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q := div_nonneg htr0 hQ0.le
    linarith
  unfold phiS sgnS
  calc _ ≤ Real.sqrt 2 * ‖vhatL iv 0 t - ⟪phiS0 iv t, vhatL iv 0 t⟫_ℝ • phiS0 iv t‖ := h
    _ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := by gcongr; exact le_trans hdk hθ

theorem embS_bFn {iv : IvData} (hC : HypC iv) {t : ℝ} (hJ : 0 < J0F iv + t) :
    embS 4 (stE iv) (vecAt (nSt iv) (bFn iv) t) = Real.exp (-(kbR iv * t)) • PL 4 iv.L (bvec 4 (J0F iv + t)) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have e : vecAt (nSt iv) (bFn iv) t = Real.exp (-(kbR iv * t)) • coordS 4 (stE iv) (PL 4 iv.L (bvec 4 (J0F iv + t))) := by
    rw [coordS_PL iv.L hst]
    ext j
    simp only [vecAt, PiLp.toLp_apply, bFn, dite_eq_left j.isLt, PiLp.smul_apply, smul_eq_mul, coordS]
  have hb := bvec_mem (N := 4) (by norm_num) hJ
  rw [e, embS_smul, embS_coordS G2Num.Link.sixjSqR (hC.2.2.1 iv.L) hst _ (PL_mem iv.L _ hb) (PL_PL iv.L _)]

theorem QL_apply (L : ℕ) (y : Lp ℝ 2 (mu3 4)) : QL 4 L y = y - PL 4 L y := rfl

/-- **E0**: ⟨φS, x0⟩ > 0 and ‖X0 - x0‖/⟨φS, x0⟩ ≤ Qb ebs/(2^Q u0b) -/
theorem trunc_E0 (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) (htc : (tcC iv).ok = true)
    {s : ItSt} {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hu0b : 0 < u0bOf iv) :
    0 < ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ∧
      ‖MIt iv s q0 t 0 • bvec 4 (J0F iv + t) - xIt iv s q0 t 0‖ / ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ≤
        ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hC := hC2.1
  have hJ := pos_of_abs iv hC (inI_abs iv hC ht)
  have hx0 : xIt iv s q0 t 0 = (qFn q0 t * Real.exp (-(kbR iv * t))) • PL 4 iv.L (bvec 4 (J0F iv + t)) :=
    embS_phiIt_zero hC s q0 hJ
  have hq := qpoly_pos hq0 ht
  have he := Real.exp_pos (-(kbR iv * t))
  have hM : 0 < MIt iv s q0 t 0 := mul_pos hq he
  have hcx := cxl_le h0 hC2 hF (bvt_encl iv hC) ht (phiS iv t) hnear
  rw [embS_bFn hC hJ, real_inner_smul_right] at hcx
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  set w := ⟪phiS iv t, PL 4 iv.L (bvec 4 (J0F iv + t))⟫_ℝ with hw
  have hlow : (u0bOf iv : ℝ) / 2 ^ Q ≤ Real.exp (-(kbR iv * t)) * w := hcx
  have hw0 : 0 < w := by
    have : 0 < Real.exp (-(kbR iv * t)) * w := lt_of_lt_of_le (div_pos hu0b' hQ0) hlow
    exact pos_of_mul_pos_right this he.le
  have hu : ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ = MIt iv s q0 t 0 * w := by
    rw [hx0, real_inner_smul_right]; rfl
  refine ⟨by rw [hu]; positivity, ?_⟩
  have hD : MIt iv s q0 t 0 • bvec 4 (J0F iv + t) - xIt iv s q0 t 0 = MIt iv s q0 t 0 • QL 4 iv.L (bvec 4 (J0F iv + t)) := by
    rw [hx0, QL_apply, smul_sub]; rfl
  have hQb := Qb_holds iv (cfOf iv) (hyp4_of_hypC iv hC) htc (J0F iv + t) (ivl_of_abs iv (inI_abs iv hC ht))
  have hebs := ekb_le_ebs iv ht
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hM, hu]
  have hratio : MIt iv s q0 t 0 * ‖QL 4 iv.L (bvec 4 (J0F iv + t))‖ / (MIt iv s q0 t 0 * w) =
      ‖QL 4 iv.L (bvec 4 (J0F iv + t))‖ / w := by field_simp
  rw [hratio]
  have hQbn : ‖QL 4 iv.L (bvec 4 (J0F iv + t))‖ ≤ ((tcOf iv (cfOf iv)).Qb : ℝ) / 2 ^ Q := hQb
  have hQb0 : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) / 2 ^ Q := le_trans (norm_nonneg _) hQbn
  calc ‖QL 4 iv.L (bvec 4 (J0F iv + t))‖ / w ≤ ((tcC iv).Qb : ℝ) / 2 ^ Q / w := div_le_div_of_nonneg_right hQbn hw0.le
    _ ≤ ((tcC iv).Qb : ℝ) / 2 ^ Q / ((u0bOf iv : ℝ) / 2 ^ Q / Real.exp (-(kbR iv * t))) := by
        apply div_le_div_of_nonneg_left hQb0 (div_pos (div_pos hu0b' hQ0) he)
        rw [div_le_iff₀ he]; linarith
    _ = ((tcC iv).Qb : ℝ) * (Real.exp (-(kbR iv * t)) * 2 ^ Q) / (2 ^ Q * u0bOf iv) := by field_simp
    _ ≤ ((tcC iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hebs
        have : (0 : ℝ) ≤ ((tcC iv).Qb : ℝ) := by have := mul_nonneg hQb0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this
        exact this

end G2Num.Cert5c
