/- generated from G2SJ3.S8BoundS 87ef7eba -/
/-
G2SJ3.S8BoundS (small-J S10 port, stage S8 part 5): the truncation bound in op mode. For i ≤ II + 1 the scaled true
iterate M_i T^i b lies within (trel/2^Q) ⟨φS, x_i⟩ of the embedded cut iterate x_i, with φS the oriented top eigenvector of X~
embedded (S8OpS), and ‖eT(φS, x_i)‖ ≤ rS^i eps0 (the contraction of the matrix step, rS = ν/eigR(X~, 0) ≤ 1).
- eT under scaling and decomposition (my N = 3 G2Num.S3S10Iter/S3S10Vt1 helpers, same text), eT commutes with embS3;
- the contraction of a symmetric map with a unit eigenvector φ (eigenvalue λ0 > 0) whose restriction to φ^⊥ has norm ≤ ν, then
  for X~ through Mathlib's eigenvector basis (s3_norm_apply_le_of_orth with ν = nuS);
- the class (0,0) gives ⟨φS, x_0⟩ > 0 and ‖eT(φS, x_0)‖ ≤ eps0 (S9EpsS.class_eps at ψ = φS, near v̂_0 by the D4 sine);
- E0 (‖X_0 - x_0‖/⟨φS, x_0⟩ ≤ Qb ebs/(2^Q u0b): the S4 row Qb, the frame lower bound at u0b);
- the step leak ‖S0 x_i - embS3(M_L c_i)‖ ≤ ((cQs + epsVs)/2^Q)/s ‖x_i‖ ≤ ((cQs + epsVs)/2^Q)/s (1 + eps0/2^Q) ⟨φS, x_i⟩;
- trunc_recY with ‖S0‖ ≤ ρ λS (S8OpRS) and S8TruncS.trel_ge.
-/
import G2SJ.S9EpsS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

/-! ### eT (my N = 3 helpers, same text) -/

theorem s3_eT_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) {c : ℝ} (hc : c ≠ 0) :
    eT φ (c • x) = eT φ x := by
  unfold eT
  rw [real_inner_smul_right]
  have e : c • x - (c * ⟪φ, x⟫_ℝ) • φ = c • (x - ⟪φ, x⟫_ℝ • φ) := by rw [smul_sub, smul_smul]
  rw [e, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

theorem s3_eT_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) (hφ : ‖φ‖ = 1) :
    ⟪φ, eT φ x⟫_ℝ = 0 := by
  unfold eT
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ]
  ring

theorem s3_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) (h : ⟪φ, x⟫_ℝ ≠ 0) :
    x = ⟪φ, x⟫_ℝ • (φ + eT φ x) := by
  rw [eT_eq φ x h]
  have e : φ + ((⟪φ, x⟫_ℝ)⁻¹ • x - φ) = (⟪φ, x⟫_ℝ)⁻¹ • x := by abel
  rw [e, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem s3_unit_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : ⟪a, b⟫_ℝ = 1 - ‖a - b‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, ha, hb]; ring

theorem s3_eT_add_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ w : E) (hφ : ‖φ‖ = 1)
    (hw : ⟪φ, w⟫_ℝ = 0) : eT φ (φ + w) = w := by
  have h1 : ⟪φ, φ + w⟫_ℝ = 1 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hφ, hw]; norm_num
  rw [eT_eq φ _ (by rw [h1]; norm_num), h1, inv_one, one_smul]; abel

/-- ‖x‖ ≤ (1 + ‖eT φ x‖) ⟨φ, x⟩ for a unit φ with ⟨φ, x⟩ > 0 -/
theorem s3_norm_le_eT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ x : E} (hφ : ‖φ‖ = 1)
    (hu : 0 < ⟪φ, x⟫_ℝ) : ‖x‖ ≤ (1 + ‖eT φ x‖) * ⟪φ, x⟫_ℝ := by
  conv_lhs => rw [s3_decomp φ x hu.ne']
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hu.le
  calc ‖φ + eT φ x‖ ≤ ‖φ‖ + ‖eT φ x‖ := norm_add_le _ _
    _ = 1 + ‖eT φ x‖ := by rw [hφ]

/-- eT commutes with the isometric embedding of the cut states -/
theorem s3_eT_embS (iv : IvData) (u z : EuclideanSpace ℝ (Fin (nSt iv))) :
    eT (embS3 (stE iv) u) (embS3 (stE iv) z) = embS3 (stE iv) (eT u z) := by
  have hst := s3_hst iv
  unfold eT
  rw [inner_embS_embS3h hst, embS_smul, s3_embS_sub, embS_smul]

/-! ### the contraction of the cut step -/

/-- a symmetric map with a unit eigenvector φ (eigenvalue λ0 > 0), of norm ≤ ν on φ^⊥, contracts eT by ν/λ0 -/
theorem s3_contract_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    {φ : E} (hφ : ‖φ‖ = 1) {l0 ν : ℝ} (hl : 0 < l0) (hAφ : A φ = l0 • φ) (hν : ∀ w, ⟪φ, w⟫_ℝ = 0 → ‖A w‖ ≤ ν * ‖w‖)
    {x : E} {c : ℝ} (hc : 0 < c) (hu : 0 < ⟪φ, x⟫_ℝ) :
    0 < ⟪φ, c • A x⟫_ℝ ∧ ‖eT φ (c • A x)‖ ≤ ν / l0 * ‖eT φ x‖ := by
  have he0 : ⟪φ, eT φ x⟫_ℝ = 0 := s3_eT_orth φ x hφ
  have hx : x = ⟪φ, x⟫_ℝ • (φ + eT φ x) := s3_decomp φ x hu.ne'
  have hφAe : ⟪φ, A (eT φ x)⟫_ℝ = 0 := by
    rw [← hA φ (eT φ x), hAφ, real_inner_smul_left, he0, mul_zero]
  have hAx : A x = (⟪φ, x⟫_ℝ * l0) • (φ + l0⁻¹ • A (eT φ x)) := by
    have e1 : A x = ⟪φ, x⟫_ℝ • (l0 • φ + A (eT φ x)) := by
      conv_lhs => rw [hx]
      rw [map_smul, map_add, hAφ]
    rw [e1, smul_add, smul_add, smul_smul ⟪φ, x⟫_ℝ l0, smul_smul (⟪φ, x⟫_ℝ * l0) l0⁻¹, mul_assoc,
      mul_inv_cancel₀ hl.ne', mul_one]
  have hpos : 0 < ⟪φ, c • A x⟫_ℝ := by
    rw [real_inner_smul_right, ← hA φ x, hAφ, real_inner_smul_left]
    exact mul_pos hc (mul_pos hl hu)
  refine ⟨hpos, ?_⟩
  have hne : ⟪φ, x⟫_ℝ * l0 ≠ 0 := (mul_pos hu hl).ne'
  have horth : ⟪φ, l0⁻¹ • A (eT φ x)⟫_ℝ = 0 := by rw [real_inner_smul_right, hφAe, mul_zero]
  rw [s3_eT_smul _ _ hc.ne', hAx, s3_eT_smul _ _ hne, s3_eT_add_orth _ _ hφ horth, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hl]
  have hn := hν (eT φ x) he0
  calc l0⁻¹ * ‖A (eT φ x)‖ ≤ l0⁻¹ * (ν * ‖eT φ x‖) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hl.le)
    _ = ν / l0 * ‖eT φ x‖ := by ring

/-- **the contraction of the op-mode cut step**: x = embS3 c ↦ m embS3(M_L c), m > 0 -/
theorem s3_contract_S {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) (hn : 0 < nSt iv)
    (hl : 0 < eigR (Xtil iv .S t) 0) (hs : 0 < sR iv t) {c : EuclideanSpace ℝ (Fin (nSt iv))} {m : ℝ} (hm : 0 < m)
    (hu : 0 < ⟪phiS iv t, embS3 (stE iv) c⟫_ℝ) :
    0 < ⟪phiS iv t, m • embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) c)⟫_ℝ ∧
      ‖eT (phiS iv t) (m • embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) c))‖ ≤
        rS iv t * ‖eT (phiS iv t) (embS3 (stE iv) c)‖ := by
  have hst := s3_hst iv
  have hA := s3_Xsymm iv hH t
  set v0 := SM.eigvecR (Xtil iv .S t) 0 with hv0
  set u := sgnS iv t • v0 with hu'
  have hσ := s3_sgnS_sq iv t
  have hφ : phiS iv t = embS3 (stE iv) u := by unfold phiS phiS0; rw [embS_smul]
  have hu1 : ‖u‖ = 1 := by
    rw [hu', norm_smul, s3_eigvec_norm hA hn]
    unfold sgnS; split_ifs <;> simp
  have hAu : Matrix.toEuclideanLin (Xtil iv .S t) u = eigR (Xtil iv .S t) 0 • u := by
    rw [hu', map_smul, s3_eigvec_apply hA hn, smul_comm]
  have hν : ∀ w, ⟪u, w⟫_ℝ = 0 → ‖Matrix.toEuclideanLin (Xtil iv .S t) w‖ ≤ nuS iv t * ‖w‖ := by
    intro w hw
    have hw0 : ⟪v0, w⟫_ℝ = 0 := by
      have e : v0 = sgnS iv t • u := by rw [hu', smul_smul, hσ, one_smul]
      rw [e, real_inner_smul_left, hw, mul_zero]
    exact s3_norm_apply_le_of_orth hA hn (s3_nu_nonneg iv hJ) (s3_nu_bound hH hJ) w hw0
  have hML : m • embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) c) =
      embS3 (stE iv) ((m / sR iv t) • Matrix.toEuclideanLin (Xtil iv .S t) c) := by
    rw [embS_smul, Xtil_S_eq, map_smul, LinearMap.smul_apply, embS_smul, smul_smul, div_mul_cancel₀ _ hs.ne']
  have hu2 : 0 < ⟪u, c⟫_ℝ := by rw [hφ, inner_embS_embS3h hst] at hu; exact hu
  obtain ⟨h1, h2⟩ := s3_contract_gen (Matrix.toEuclideanLin (Xtil iv .S t)) hA hu1 hl hAu hν (div_pos hm hs) hu2
  rw [hML, hφ, inner_embS_embS3h hst, s3_eT_embS, s3_eT_embS, norm_embSN3 hst, norm_embSN3 hst]
  exact ⟨h1, h2⟩

/-! ### the class (0,0) -/

theorem s3_clsOf_zero (iv : IvData) (s : ItSt) :
    0 < (clsOf iv s).size ∧ (clsOf iv s)[0]! = (0, 0, s.1[0]!, vdm (ctxOf iv) (rtOf iv)[0]! s.1[0]!) := by
  constructor
  · exact Nat.succ_pos _
  · unfold clsOf clsS
    rfl

/-- the class (0,0) of the cut start vector: for every ψ within √2 θ_0 of v̂_0, ⟨ψ, x_0⟩ > 0 and ‖eT(ψ, x_0)‖ ≤ eps0 -/
theorem s3_eps0_class0 {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {s : ItSt}
    {data0 : Array CData} (hd : data0Of iv s = some data0) {φ : ℝ → ℕ → ℝ}
    (hφ : VTEncl ((s0Of iv).hq) s.1[0]! (nSt iv) φ) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 3))
    (hψ : ‖vhatL iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    0 < ⟪ψ, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ ∧
      ‖eT ψ (embS3 (stE iv) (vecAt (nSt iv) φ t))‖ ≤ (eps0Of data0 : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hsz, h0c⟩ := s3_clsOf_zero iv s
  have hd' : (clsOf iv s).mapM (classDataOf iv s) = some data0 := hd
  obtain ⟨hsz', hk⟩ := array_mapM_some (classDataOf iv s) (clsOf iv s) data0 hd'
  have hcd := hk 0 hsz
  rw [h0c] at hcd
  obtain ⟨-, hlt, -, -, -, hpos, -, -⟩ := classData_neps hcd
  obtain ⟨hU, hE⟩ := class_eps hH hF hcd hφ ht ψ hψ
  refine ⟨lt_of_lt_of_le ?_ hU, le_trans hE ?_⟩
  · exact div_pos (by exact_mod_cast (show (0 : ℤ) < cdUun iv s.1[0]! - cdDU iv s.1[0]! by omega)) hQ0
  · apply div_le_div_of_nonneg_right _ hQ0.le
    exact_mod_cast IR.s3_eps0_ge (by omega) hpos

/-! ### the frame lower bound and E0 -/

/-- the frame-0 vector of the iteration encloses v̂_0 coordinatewise -/
theorem phi0_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) :
    VTEncl ((s0Of iv).hq) (phi0Of iv) (nSt iv)
      (fun t j => 1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j) :=
  encl_vsmul (nrm2_encl hH hF (k := 0) (by norm_num)) (VF_encl iv hH (k := 0) (by norm_num))

/-- **the frame lower bound**: for v enclosing ψ and φ within √2 θ_0 of v̂_0, the core's lower end minus √2 θ_0 ‖v‖ is below
⟨φ, embS3 ψ⟩ (cxl, u0b) -/
theorem cxl_le {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {v : VT} {ψ : ℝ → ℕ → ℝ}
    (hv : VTEncl ((s0Of iv).hq) v (nSt iv) ψ) {t : ℝ} (ht : InI iv t) (φ : Lp ℝ 2 (mu3 3))
    (hφ : ‖vhatL iv 0 t - φ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ((TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) v) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v) : ℤ) : ℝ)
      / 2 ^ Q ≤ ⟪φ, embS3 (stE iv) (vecAt (nSt iv) ψ t)⟫_ℝ := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  set n := nSt iv with hn
  set x := embS3 (stE iv) (vecAt n ψ t) with hx
  set Nv := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNv'
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) hφ
    have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 hsq2) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hlow := TM.lower_le (encl_vdot (phi0_encl hH hF) hv) ht
  have ha : ∑ i ∈ Finset.range n, 1 / Nv * P14.vFrN iv 0 t i * ψ t i = ⟪vhatL iv 0 t, x⟫_ℝ := by
    rw [hx, inner_vhat0, Finset.sum_range (fun i => 1 / Nv * P14.vFrN iv 0 t i * ψ t i)]
    refine Finset.sum_congr rfl (fun (i : Fin n) _ => ?_)
    show 1 / Nv * P14.vFrN iv 0 t i.val * ψ t i.val = vFr iv 0 t i / normR (vFr iv 0 t) * ψ t i.val
    rw [show normR (vFr iv 0 t) = Nv from rfl, show vFr iv 0 t i = P14.vFrN iv 0 t i.val from rfl]
    ring
  have hxn : ‖x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) v : ℝ) := by
    have h := vnorm_ge hv ht
    rw [hx, norm_embSN3 hst]
    show ‖(WithLp.toLp 2 (fun i : Fin n => ψ t i.val) : EuclideanSpace ℝ (Fin n))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact h
  have hxq : ‖x‖ ≤ (vnorm (ctxOf iv) v : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hxn
  have hm1 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (umul sq2C (thetaOf iv 0) : ℝ) := by
    have h1 := s3_umul_ge sq2C (thetaOf iv 0)
    have h2 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := by
      calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q = (Real.sqrt 2 * 2 ^ Q) * (thetaOf iv 0 : ℝ) := by ring
        _ ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := mul_le_mul_of_nonneg_right sq2C_ge hθ
    calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact h2
      _ ≤ _ := h1
  have hm0 : 0 ≤ Real.sqrt 2 * (thetaOf iv 0 : ℝ) := mul_nonneg hsq2.le hθ
  have hdU : ‖vhatL iv 0 t - φ‖ * ‖x‖ ≤ (umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v) : ℝ) / 2 ^ Q := by
    have h2 := s3_umul_ge (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) v)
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

theorem ekb_le_ebs (iv : IvData) {t : ℝ} (ht : InI iv t) : Real.exp (-(M.S10.kbR iv * t)) * 2 ^ Q ≤ (ebsOf iv : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hE := (mem_expPt (cdQ (SI.mag ((s0Of iv).kb) * (s0Of iv).hq))).2
  have htq : |t| ≤ ((s0Of iv).hq : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact ht
  have hk : |M.S10.kbR iv| * 2 ^ Q ≤ (SI.mag ((s0Of iv).kb) : ℝ) := TM.mem_mag (SI.mem_pt iv.kbQ)
  have hc := le_cdQ (SI.mag ((s0Of iv).kb) * (s0Of iv).hq)
  push_cast at hc
  have hm : (0 : ℝ) ≤ (SI.mag ((s0Of iv).kb) : ℝ) := le_trans (by positivity) hk
  have harg : -(M.S10.kbR iv * t) ≤ ((cdQ (SI.mag ((s0Of iv).kb) * (s0Of iv).hq) : ℤ) : ℝ) / 2 ^ Q := by
    have h3 : -(M.S10.kbR iv * t) ≤ |M.S10.kbR iv| * |t| := by rw [← abs_mul]; exact neg_le_abs _
    have h4 : |M.S10.kbR iv| * |t| ≤ (SI.mag ((s0Of iv).kb) : ℝ) / 2 ^ Q * (((s0Of iv).hq : ℝ) / 2 ^ Q) := by
      apply mul_le_mul _ htq (abs_nonneg t) (div_nonneg hm hQ0.le)
      rw [le_div_iff₀ hQ0]; exact hk
    have h5 : (SI.mag ((s0Of iv).kb) : ℝ) / 2 ^ Q * (((s0Of iv).hq : ℝ) / 2 ^ Q) ≤
        ((cdQ (SI.mag ((s0Of iv).kb) * (s0Of iv).hq) : ℤ) : ℝ) / 2 ^ Q := by
      rw [show (SI.mag ((s0Of iv).kb) : ℝ) / 2 ^ Q * (((s0Of iv).hq : ℝ) / 2 ^ Q) =
        ((SI.mag ((s0Of iv).kb) : ℝ) * ((s0Of iv).hq : ℝ) / 2 ^ Q) / 2 ^ Q by ring]
      exact div_le_div_of_nonneg_right hc hQ0.le
    linarith
  calc Real.exp (-(M.S10.kbR iv * t)) * 2 ^ Q ≤ Real.exp (((cdQ (SI.mag ((s0Of iv).kb) * (s0Of iv).hq) : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hQ0.le
    _ ≤ _ := hE


theorem s3_ivl {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hI : InI iv t) : J0S3 iv + t ∈ G2Num.L5S3.IvlS3 iv := by
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hE : iv.hExp ≤ Q := (S0b.setup_facts3 iv hH.2.2.1).2.1
  have h1 : |t| * 2 ^ Q ≤ G2Num.LinkS3c.hS3 iv * 2 ^ Q := by rw [← hQ_castS8 iv hE]; exact hI
  have h2 : |t| ≤ G2Num.LinkS3c.hS3 iv := le_of_mul_le_mul_right h1 hQp
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  exact ⟨by linarith, by linarith⟩

/-- the S4 row Qb at J0 + t -/
theorem s3_Qb (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (htc : truncOk iv = true) {t : ℝ} (ht : InI iv t) :
    ‖QL 3 iv.L (bvec 3 (J0S3 iv + t))‖ ≤ ((tcOf iv).Qb : ℝ) / 2 ^ Q := by
  have hHS : G2Num.L5S3.HypS3 iv (s0Of iv).cf := M.hyp4_of_hypC iv ⟨(BS0.hypC_of3 iv hH).1, hH.1, hH.2.1, hH.2.2.1⟩
  have htc' : (G2Num.L5S3.tcOfS3 iv (s0Of iv).cf).ok = true := by rw [← tcOf_eq]; exact htc
  exact h4.2.2.2.2.2.2.2.2.2.1 iv _ hHS htc' _ (s3_ivl hH ht)

theorem embS_bFnS {iv : IvData} (hH : HypSJ iv) {t : ℝ} (hJ : 0 < J0S3 iv + t) :
    embS3 (stE iv) (vecAt (nSt iv) (M.S10.bFnS iv) t) =
      Real.exp (-(M.S10.kbR iv * t)) • PL 3 iv.L (bvec 3 (J0S3 iv + t)) := by
  have hst := s3_hst iv
  have e : vecAt (nSt iv) (M.S10.bFnS iv) t =
      Real.exp (-(M.S10.kbR iv * t)) • coordS3 (stE iv) (PL 3 iv.L (bvec 3 (J0S3 iv + t))) := by
    rw [coordS_PL iv.L hst]
    ext j
    simp only [vecAt, PiLp.toLp_apply, M.S10.bFnS, dite_eq_left j.isLt, PiLp.smul_apply, smul_eq_mul, coordS3]
  have hb := bvec_mem (N := 3) (by norm_num) hJ
  rw [e, embS_smul, embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hst _ (PL_mem iv.L _ hb) (PL_PL iv.L _)]

theorem QL_apply (L : ℕ) (y : Lp ℝ 2 (mu3 3)) : QL 3 L y = y - PL 3 L y := rfl

/-! ### the iterates -/

/-- the embedded cut iterates and the scaled true iterates -/
def xIt (iv : IvData) (s : ItSt) (q0 : TM) (t : ℝ) (i : ℕ) : Lp ℝ 2 (mu3 3) :=
  embS3 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 i) t)
def MIt (iv : IvData) (s : ItSt) (q0 : TM) (t : ℝ) : ℕ → ℝ
  | 0 => qFn q0 t * Real.exp (-(M.S10.kbR iv * t))
  | i + 1 => qFn s.2.1[i + 1]! t * sR iv t * MIt iv s q0 t i

theorem topPow_mem {J : ℝ} (hJ : 0 < J) : ∀ i : ℕ, (Top 3 J ^ i) (bvec 3 J) ∈ Hinv 3
  | 0 => by rw [pow_zero]; exact bvec_mem (by norm_num) hJ
  | i + 1 => by rw [pow_apply_succ]; exact Top_mem (by norm_num) hJ _ (topPow_mem hJ i)

theorem MIt_succ_smul {iv : IvData} (s : ItSt) (q0 : TM) {t : ℝ} (hJ : 0 < J0S3 iv + t) (i : ℕ) :
    MIt iv s q0 t (i + 1) • (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)) =
      (qFn s.2.1[i + 1]! t * sR iv t) • S0op 3 (J0S3 iv + t) (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) := by
  have hmem := topPow_mem hJ i
  have e1 : S0op 3 (J0S3 iv + t) (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t))) =
      MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)) := by
    show Top 3 (J0S3 iv + t) (PH 3 (MIt iv s q0 t i • (Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)))) = _
    rw [map_smul, PH_of_mem _ hmem, map_smul, pow_apply_succ]
  rw [e1, smul_smul]
  rfl

theorem MIt_pos {iv : IvData} {s : ItSt} {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    (hok : ∀ i < iv.II + 1, StepOK iv s i) {t : ℝ} (ht : InI iv t) (hs0 : 0 < sR iv t) :
    ∀ i ≤ iv.II + 1, 0 < MIt iv s q0 t i
  | 0, _ => mul_pos (qpoly_pos hq0 ht) (Real.exp_pos _)
  | i + 1, hi => by
    obtain ⟨qj, hq, -, f2, -⟩ := hok i (by omega)
    show 0 < qFn s.2.1[i + 1]! t * sR iv t * MIt iv s q0 t i
    rw [f2]
    exact mul_pos (mul_pos (qpoly_pos hq ht) hs0) (MIt_pos hq0 hok ht hs0 i (by omega))

/-- **E0**: ⟨φS, x0⟩ > 0 and ‖X0 - x0‖/⟨φS, x0⟩ ≤ Qb ebs/(2^Q u0b) -/
theorem trunc_E0 (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) (htc : truncOk iv = true)
    {s : ItSt} {q0 : TM} (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    {t : ℝ} (ht : InI iv t) (hnear : ‖vhatL iv 0 t - phiS iv t‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hu0b : 0 < u0bOf iv) :
    0 < ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ∧
      ‖MIt iv s q0 t 0 • bvec 3 (J0S3 iv + t) - xIt iv s q0 t 0‖ / ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ ≤
        ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := S0b.InI_pos3 iv hH ht
  have hx0 : xIt iv s q0 t 0 = (qFn q0 t * Real.exp (-(M.S10.kbR iv * t))) • PL 3 iv.L (bvec 3 (J0S3 iv + t)) :=
    embS_phiIt_zero hH s q0 hJ
  have hq := qpoly_pos hq0 ht
  have he := Real.exp_pos (-(M.S10.kbR iv * t))
  have hM : 0 < MIt iv s q0 t 0 := mul_pos hq he
  have hcx := cxl_le hH hF (M.S10.bvt_encl_S iv hH) ht (phiS iv t) hnear
  rw [embS_bFnS hH hJ, real_inner_smul_right] at hcx
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  set w := ⟪phiS iv t, PL 3 iv.L (bvec 3 (J0S3 iv + t))⟫_ℝ with hw
  have hlow : (u0bOf iv : ℝ) / 2 ^ Q ≤ Real.exp (-(M.S10.kbR iv * t)) * w := hcx
  have hw0 : 0 < w := by
    have : 0 < Real.exp (-(M.S10.kbR iv * t)) * w := lt_of_lt_of_le (div_pos hu0b' hQ0) hlow
    exact pos_of_mul_pos_right this he.le
  have hu : ⟪phiS iv t, xIt iv s q0 t 0⟫_ℝ = MIt iv s q0 t 0 * w := by
    rw [hx0, real_inner_smul_right]; rfl
  refine ⟨by rw [hu]; positivity, ?_⟩
  have hD : MIt iv s q0 t 0 • bvec 3 (J0S3 iv + t) - xIt iv s q0 t 0 = MIt iv s q0 t 0 • QL 3 iv.L (bvec 3 (J0S3 iv + t)) := by
    rw [hx0, QL_apply, smul_sub]; rfl
  have hQbn := s3_Qb h4 hH htc ht
  have hebs := ekb_le_ebs iv ht
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hM, hu]
  have hratio : MIt iv s q0 t 0 * ‖QL 3 iv.L (bvec 3 (J0S3 iv + t))‖ / (MIt iv s q0 t 0 * w) =
      ‖QL 3 iv.L (bvec 3 (J0S3 iv + t))‖ / w := by field_simp
  rw [hratio]
  have hQb0 : (0 : ℝ) ≤ ((tcOf iv).Qb : ℝ) / 2 ^ Q := le_trans (norm_nonneg _) hQbn
  calc ‖QL 3 iv.L (bvec 3 (J0S3 iv + t))‖ / w ≤ ((tcOf iv).Qb : ℝ) / 2 ^ Q / w := div_le_div_of_nonneg_right hQbn hw0.le
    _ ≤ ((tcOf iv).Qb : ℝ) / 2 ^ Q / ((u0bOf iv : ℝ) / 2 ^ Q / Real.exp (-(M.S10.kbR iv * t))) := by
        apply div_le_div_of_nonneg_left hQb0 (div_pos (div_pos hu0b' hQ0) he)
        rw [div_le_iff₀ he]; linarith
    _ = ((tcOf iv).Qb : ℝ) * (Real.exp (-(M.S10.kbR iv * t)) * 2 ^ Q) / (2 ^ Q * u0bOf iv) := by field_simp
    _ ≤ ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hebs
        have := mul_nonneg hQb0 hQ0.le; rwa [div_mul_cancel₀ _ hQ0.ne'] at this

end G2Num.CertSJ3Y.S10
