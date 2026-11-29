/-
G2NumX.CertS14 (kernel-only): stage 14 of cert_of_verdict for core 5c, model 4, the (C1) parity of φ3, from the stage
statements it uses, taken as hypotheses:
  S14_parity2_of : stmt_S1_frame2 → stmt_S6_angles2 → (∀ iv, HypC iv → FlipFacts iv) → stmt_stRep_isEnum → stmt_S14_parity2
(the revised stages of G2Num.CertStmts5e, under HypC2), and the same for the statements of G2Num.CertStmts5c:
  S14_parity_of : stmt_S1_frame → stmt_S6_angles → (∀ iv, HypC iv → FlipFacts iv) → stmt_stRep_isEnum → stmt_S14_parity.
Route. The verdict gives every stage check, orderOkOf and parityOkOf (verdict_parts). The frame data enclose the frame vector v_2
exactly (VF_encl; the frame has 12 nS entries by DataSize); S1's enclosure of |v_2|², the margin of frameOk and encl_invsqrt
enclose vln_2 = |v_2|⁻¹ v_2 (vln_encl). FlipFacts turns flipL on the embedded vector into the core's permutation, so ⟨v̂_2, F v̂_2⟩
is the enclosed dot product of vln_2 and its permutation, at most parOf/2^Q (inner_vhat_flip_le). With a = ±φ3 and b = v̂_2:
⟨a, Fa⟩ ≤ ⟨b, Fb⟩ + 2‖a - b‖ for ‖a‖, ‖b‖ ≤ 1 and F an isometry (inner_flip_le), and S6 at l = 2 bounds ‖a - b‖. The margin
follows from parityOkOf, sq2C ≥ √2 2^Q and θ_2 ≥ 0 (S6 bounds a norm by √2 θ_2/2^Q).
-/
import G2NumX.CertS8bStmts2
import G2S4a.Flip3
import G2S4a.Link4
import G2S4a.Spec
import G2S4a.ModesA

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### the stage checks of the verdict -/

theorem verdict_parts {iv : IvData} (h : verdictOf iv = true) :
    frameOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧ schurOk2 iv = true ∧
      angleOk iv = true ∧ orderOkOf iv = true ∧ parityOkOf iv = true := by
  unfold verdictOf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hm⟩ := h
  refine ⟨h2, h3, h4, h5, h6, h7, ?_⟩
  split at hm
  · exact absurd hm Bool.false_ne_true
  · split at hm
    · exact absurd hm Bool.false_ne_true
    · simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · simp only [Bool.and_eq_true] at hm
        obtain ⟨_, hm⟩ := hm
        split at hm
        · exact absurd hm Bool.false_ne_true
        · simp only [Bool.and_eq_true] at hm
          exact ⟨hm.1.1.1.1.1.1.1.1.1.1.1.1, hm.2⟩
/-! ### the interval -/

theorem hQ_nonneg (iv : IvData) : 0 ≤ G2Num.L5.hQ iv := by
  unfold G2Num.L5.hQ; positivity

theorem hQ_castS8 (iv : IvData) (h : iv.hExp ≤ Q) : ((G2Num.L5.hQ iv : ℤ) : ℝ) = G2Num.Link5c.hF iv * 2 ^ Q := by
  unfold G2Num.L5.hQ G2Num.Link5c.hF
  push_cast
  have e : (2 : ℝ) ^ Q = 2 ^ (Q - iv.hExp) * 2 ^ iv.hExp := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

theorem inI_of_mem {iv : IvData} (hC : HypC iv) {J : ℝ} (hJ : J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv)) :
    InI iv (J - J0F iv) := by
  have hE : iv.hExp ≤ Q := hC.2.1.1.2.1
  unfold InI
  rw [hQ_castS8 iv hE]
  have h1 : |J - J0F iv| ≤ hF iv := abs_le.mpr ⟨by linarith [hJ.1], by linarith [hJ.2]⟩
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ### the frame data enclose the frame vectors -/

theorem nS_tsS8 (L P' : ℕ) : (G2Num.StripS.buildStruct L P').nS = (G2Num.StripS.buildStruct L P').ts.size := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure]

theorem ts_PS8 (L P' : ℕ) : (G2Num.StripS.buildStruct L P').ts = (G2Num.StripS.buildStruct L 0).ts := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure]

theorem cfOf_m4S8 (iv : IvData) (hm : iv.model = 4) :
    cfOf iv = ⟨iv.L, (G2Num.StripS.buildStruct iv.L P).nS, (G2Num.StripS.buildStruct iv.L P).nH⟩ := by
  unfold cfOf; rw [hm]; rfl

theorem cf_nS (iv : IvData) (hm : iv.model = 4) : (cfOf iv).nS = nSt iv := by
  rw [cfOf_m4S8 iv hm]
  show (G2Num.StripS.buildStruct iv.L P).nS = (G2Num.StripS.buildStruct iv.L 0).nS
  rw [nS_tsS8, nS_tsS8 iv.L 0, ts_PS8]

theorem frames_size (iv : IvData) (hC : HypC iv) : (unpackI iv.frames).size = 12 * (cfOf iv).nS := by
  have h := hC.2.1.1.2.2.1
  unfold nSF at h
  rw [if_neg (show ¬ iv.model = 3 by rw [hC.1]; norm_num)] at h
  rw [cfOf_m4S8 iv hC.1]
  exact h

theorem VOf_get (iv : IvData) {k b : ℕ} (hk : k < 4) (hb : b < 3) :
    ((VOf iv)[k]!)[b]! =
      (unpackI iv.frames).extract ((3 * k + b) * (cfOf iv).nS) ((3 * k + b + 1) * (cfOf iv).nS) := by
  unfold VOf
  simp [hk, hb]

theorem VOf_size (iv : IvData) (hsz : (unpackI iv.frames).size = 12 * (cfOf iv).nS) {k b : ℕ} (hk : k < 4)
    (hb : b < 3) : (((VOf iv)[k]!)[b]!).size = (cfOf iv).nS := by
  rw [VOf_get iv hk hb, Array.size_extract, hsz]
  have h1 : (3 * k + b + 1) * (cfOf iv).nS ≤ 12 * (cfOf iv).nS := Nat.mul_le_mul_right _ (by omega)
  rw [min_eq_left h1, Nat.add_mul (3 * k + b) 1, one_mul, Nat.add_sub_cancel_left]

theorem VFOf_get (iv : IvData) {k : ℕ} (hk : k < 4) :
    (VFOf iv)[k]! = ⟨IVec.ofPoint ((VOf iv)[k]!)[0]!, IVec.ofPoint ((VOf iv)[k]!)[1]!, IVec.ofPoint ((VOf iv)[k]!)[2]!,
      IVec.zero (cfOf iv).nS⟩ := by
  have hs : k < (VOf iv).size := by unfold VOf; simp [hk]
  unfold VFOf
  rw [getElem!_amap _ _ hs]

/-- the frame vector v_k(t), indexed by ℕ (vFr iv k t i = vFrN iv k t i.val) -/
def vFrN (iv : IvData) (k : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  (((((VOf iv)[k]!)[0]!)[i]! : ℝ) + ((((VOf iv)[k]!)[1]!)[i]! : ℝ) * t + ((((VOf iv)[k]!)[2]!)[i]! : ℝ) * t ^ 2) / 2 ^ P

theorem VF_encl (iv : IvData) (hC : HypC iv) {k : ℕ} (hk : k < 4) :
    VT.Encl (G2Num.L5.hQ iv) (VFOf iv)[k]! (nSt iv) (vFrN iv k) := by
  have hsz := frames_size iv hC
  have e := cf_nS iv hC.1
  rw [VFOf_get iv hk]
  have m0 := IVec.mem_ofPoint ((VOf iv)[k]!)[0]!
  have m1 := IVec.mem_ofPoint ((VOf iv)[k]!)[1]!
  have m2 := IVec.mem_ofPoint ((VOf iv)[k]!)[2]!
  rw [VOf_size iv hsz hk (b := 0) (by norm_num), e] at m0
  rw [VOf_size iv hsz hk (b := 1) (by norm_num), e] at m1
  rw [VOf_size iv hsz hk (b := 2) (by norm_num), e] at m2
  have mz : (IVec.zero (cfOf iv).nS).Mem (nSt iv) (fun _ => 0) := by
    have h := IVec.mem_zero (cfOf iv).nS
    rw [e] at h ⊢
    exact h
  refine ⟨_, _, _, m0, m1, m2, fun t _ => ⟨_, mz, fun i _ => ?_⟩⟩
  unfold vFrN
  ring

/-- the normalized frame vector vln_k = nrm2_k · VF_k encloses |v_k|⁻¹ v_k -/
theorem vln_encl (iv : IvData) (hC : HypC iv) (hfr : frameOk iv = true) {k : ℕ} (hk : k < 4)
    (hden : TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t))) :
    VT.Encl (G2Num.L5.hQ iv) (vlnOf iv k) (nSt iv)
      (fun t i => 1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t)) * vFrN iv k t i) := by
  have hmar : (2 : ℤ) ^ 128 ≤ (TM.range (mkCtx (G2Num.L5.hQ iv)) (frDen iv k)).lo := by
    unfold frameOk at hfr
    rw [List.all_eq_true] at hfr
    have h := hfr k (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
    unfold TM.rangePos at h
    exact of_decide_eq_true h
  exact encl_vsmul (TM.encl_invsqrt (hQ_nonneg iv) hden hmar) (VF_encl iv hC hk)

/-! ### the model side -/

theorem inner_embS_embS {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y z : EuclideanSpace ℝ (Fin m)) :
    ⟪embS 4 st y, embS 4 st z⟫_ℝ = ⟪y, z⟫_ℝ :=
  inner_embE_embE (orthonormal_eS_enum hst) y z

theorem norm_topPairS8 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (S : E →L[ℝ] E) :
    ‖(topPair S).2‖ ≤ 1 := by
  unfold topPair
  split
  · next h => exact (Classical.choose_spec (exists_top_eigen S h.1.1 h.1.2.1 h.1.2.2 h.2)).1.le
  · simp

theorem norm_phi_le (J : ℝ) (k : ℕ) : ‖phi 4 J k‖ ≤ 1 := by
  unfold phi dPhi
  exact norm_topPairS8 _

/-- ⟨a, Fa⟩ ≤ ⟨b, Fb⟩ + 2‖a - b‖ for ‖a‖, ‖b‖ ≤ 1 (F = flipL, an isometry) -/
theorem inner_flip_le {N : ℕ} {a b : Lp ℝ 2 (mu3 N)} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ⟪a, flipL N a⟫_ℝ ≤ ⟪b, flipL N b⟫_ℝ + 2 * ‖a - b‖ := by
  have e : ⟪a, flipL N a⟫_ℝ - ⟪b, flipL N b⟫_ℝ = ⟪a - b, flipL N a⟫_ℝ + ⟪b, flipL N (a - b)⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h1 : ⟪a - b, flipL N a⟫_ℝ ≤ ‖a - b‖ := by
    have h := real_inner_le_norm (a - b) (flipL N a)
    rw [norm_flipL] at h
    nlinarith [norm_nonneg (a - b)]
  have h2 : ⟪b, flipL N (a - b)⟫_ℝ ≤ ‖a - b‖ := by
    have h := real_inner_le_norm b (flipL N (a - b))
    rw [norm_flipL] at h
    nlinarith [norm_nonneg (a - b), norm_nonneg b]
  linarith

theorem sigF_sq (iv : IvData) (l : ℕ) (t : ℝ) : sigF iv l t * sigF iv l t = 1 := by
  unfold sigF sgnR; split_ifs <;> norm_num

theorem abs_sigF (iv : IvData) (l : ℕ) (t : ℝ) : |sigF iv l t| = 1 := by
  unfold sigF sgnR; split_ifs <;> norm_num

theorem norm_vhat_le (iv : IvData) (l : ℕ) (t : ℝ) :
    ‖(WithLp.toLp 2 (vhat iv l t) : EuclideanSpace ℝ (Fin (nSt iv)))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  have hD0 : 0 ≤ dotR (vFr iv l t) (vFr iv l t) := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have e : ∑ i, ‖(WithLp.toLp 2 (vhat iv l t) : EuclideanSpace ℝ (Fin (nSt iv))) i‖ ^ 2 =
      (∑ i, vFr iv l t i * vFr iv l t i) / dotR (vFr iv l t) (vFr iv l t) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    unfold vhat normR
    rw [div_pow, Real.sq_sqrt hD0]
    ring
  rw [e]
  change Real.sqrt (dotR (vFr iv l t) (vFr iv l t) / dotR (vFr iv l t) (vFr iv l t)) ≤ 1
  calc Real.sqrt (dotR (vFr iv l t) (vFr iv l t) / dotR (vFr iv l t) (vFr iv l t)) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (div_self_le_one _)
    _ = 1 := Real.sqrt_one

/-! ### the parity reading -/

/-- ⟨v̂_2, F v̂_2⟩ is the enclosed dot product of vln_2 and its permutation by the flip: at most parOf/2^Q -/
theorem inner_vhat_flip_le (iv : IvData) (hC : HypC iv) (hfr : frameOk iv = true)
    (hden : TM.Encl (G2Num.L5.hQ iv) (frDen iv 2) (fun t => dotR (vFr iv 2 t) (vFr iv 2 t)))
    (hFl : FlipFacts iv) (hE : IsEnum iv.L (stE iv)) {t : ℝ} (hI : InI iv t) :
    ⟪vhatL iv 2 t, flipL 4 (vhatL iv 2 t)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q := by
  obtain ⟨hps, hpl, hpe⟩ := hFl
  have hv := vln_encl iv hC hfr (k := 2) (by norm_num) hden
  have hp : ∀ i < (stOf iv).flip.size, (stOf iv).flip[i]! < nSt iv := by rw [hps]; exact hpl
  have hperm := VT.encl_perm hv (stOf iv).flip hp
  rw [hps] at hperm
  have hup := TM.le_upper (encl_vdot hv hperm) hI
  have e : ⟪vhatL iv 2 t, flipL 4 (vhatL iv 2 t)⟫_ℝ =
      ∑ i ∈ range (nSt iv), (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t)) * vFrN iv 2 t i) *
        (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t)) * vFrN iv 2 t (stOf iv).flip[i]!) := by
    unfold vhatL
    rw [hpe, inner_embS_embS hE, inner_eucl, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only
    rw [dif_pos (hpl i i.2)]
    unfold vhat normR
    show vFrN iv 2 t i.val / _ * (vFrN iv 2 t (stOf iv).flip[i.val]! / _) = _
    ring
  rw [e, le_div_iff₀ (by positivity)]
  exact hup

/-! ### the margin of the parity check -/

/-- the parity check as a function (unfolded at the function level: checking `parityOkOf iv = decide _` directly makes the
kernel unfold `decide` first and evaluate thetaOf on a symbolic interval, which recurses too deeply) -/
theorem parityOkOf_eqS8 :
    parityOkOf = fun iv => decide (parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2)) := by
  delta parityOkOf
  rfl

theorem parity_int {iv : IvData} (hpar : parityOkOf iv = true) : parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2) := by
  rw [congrFun parityOkOf_eqS8 iv] at hpar
  rw [decide_eq_true_eq] at hpar
  exact hpar

theorem two_memS8 : (2 : SI).Mem 2 := by
  have h := SI.mem_ofInt ((2 : ℕ) : ℤ)
  have e : ((((2 : ℕ) : ℤ)) : ℝ) = 2 := by norm_num
  rw [e] at h
  exact h

theorem sq2C_ge : Real.sqrt 2 * 2 ^ Q ≤ (sq2C : ℝ) :=
  (SI.mem_sqrt two_memS8 (by norm_num)).2

theorem umul_sq2C_ge {θ : ℤ} (hθ : (0 : ℝ) ≤ (θ : ℝ)) : Real.sqrt 2 * (θ : ℝ) ≤ (umul sq2C θ : ℝ) := by
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hu1 : ((sq2C * θ : ℤ) : ℝ) / 2 ^ Q ≤ (umul sq2C θ : ℝ) := le_cdQ _
  rw [Int.cast_mul] at hu1
  have h3 : Real.sqrt 2 * 2 ^ Q * (θ : ℝ) ≤ (sq2C : ℝ) * (θ : ℝ) := mul_le_mul_of_nonneg_right sq2C_ge hθ
  have h5 : Real.sqrt 2 * (θ : ℝ) ≤ (sq2C : ℝ) * (θ : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQp]; linarith
  linarith

theorem parity_margin {iv : IvData} (hpar : parityOkOf iv = true) (hθ : (0 : ℝ) ≤ (thetaOf iv 2 : ℝ)) :
    (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) < 1 := by
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hp1 := parity_int hpar
  have h : ((parOf iv : ℤ) : ℝ) < ((SQ - 2 * umul sq2C (thetaOf iv 2) : ℤ) : ℝ) := Int.cast_lt.mpr hp1
  rw [Int.cast_sub, Int.cast_mul, SQ_cast] at h
  have hu := umul_sq2C_ge hθ
  have e : (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) =
      ((parOf iv : ℝ) + 2 * (Real.sqrt 2 * (thetaOf iv 2 : ℝ))) / 2 ^ Q := by ring
  rw [e, div_lt_one hQp]
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at h
  linarith

/-! ### stage 14 -/

/-- the first bound of S14 at one J, from S6 at l = 2 and the parity reading -/
theorem parity_bound (iv : IvData) (hC : HypC iv) (hfr : frameOk iv = true)
    (hden : TM.Encl (G2Num.L5.hQ iv) (frDen iv 2) (fun t => dotR (vFr iv 2 t) (vFr iv 2 t)))
    (hFl : FlipFacts iv) (hE : IsEnum iv.L (stE iv)) {J : ℝ} (hI : InI iv (J - J0F iv))
    (h6 : ‖vhatL iv 2 (J - J0F iv) - sigF iv 2 (J - J0F iv) • phi 4 J 3‖ ≤
      Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q)) :
    ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
  have hpb := inner_vhat_flip_le iv hC hfr hden hFl hE hI
  have hσ2 := sigF_sq iv 2 (J - J0F iv)
  have hna : ‖sigF iv 2 (J - J0F iv) • phi 4 J 3‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_sigF, one_mul]; exact norm_phi_le J 3
  have hnb : ‖vhatL iv 2 (J - J0F iv)‖ ≤ 1 := by
    unfold vhatL; rw [norm_embS hE]; exact norm_vhat_le iv 2 _
  have key := inner_flip_le hna hnb
  have hsig : ⟪sigF iv 2 (J - J0F iv) • phi 4 J 3, flipL 4 (sigF iv 2 (J - J0F iv) • phi 4 J 3)⟫_ℝ =
      ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hσ2, one_mul]
  have h6' : ‖sigF iv 2 (J - J0F iv) • phi 4 J 3 - vhatL iv 2 (J - J0F iv)‖ ≤
      Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
    rw [norm_sub_rev]; exact h6
  linarith

/-- S6's single-mode angles at t = J - J0, read at l = 2 -/
theorem angle2_at {iv : IvData} {J : ℝ}
    (h : ∀ l < 4, ‖vhatL iv l (J - J0F iv) - sigF iv l (J - J0F iv) • phi 4 (J0F iv + (J - J0F iv)) (l + 1)‖ ≤
      Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) :
    ‖vhatL iv 2 (J - J0F iv) - sigF iv 2 (J - J0F iv) • phi 4 J 3‖ ≤ Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
  have h2 := h 2 (by norm_num)
  have hJt : J0F iv + (J - J0F iv) = J := by ring
  rw [hJt] at h2
  exact h2

theorem theta2_nonneg {iv : IvData} {x : ℝ}
    (h6 : x ≤ Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q)) (hx : 0 ≤ x) : (0 : ℝ) ≤ (thetaOf iv 2 : ℝ) := by
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hs2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (0 : ℝ) ≤ Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := hx.trans h6
  have h2 : (0 : ℝ) ≤ (thetaOf iv 2 : ℝ) / 2 ^ Q := (mul_nonneg_iff_of_pos_left hs2p).mp h1
  have h3 := mul_nonneg h2 hQp.le
  rwa [div_mul_cancel₀ _ hQp.ne'] at h3

/-- **S14'** (C1 parity, under HypC2) from the revised S1 and S6, FlipFacts and the enumeration of the cut states -/
theorem S14_parity2_of (hS1 : stmt_S1_frame2) (hS6 : stmt_S6_angles2) (hFl : ∀ iv : IvData, HypC iv → FlipFacts iv)
    (hEnum : G2Num.Link.stmt_stRep_isEnum) : stmt_S14_parity2 := by
  intro iv hC2 hv J hJ
  obtain ⟨hfr, hgp, htr, hs1, hs2, han, hord, hpar⟩ := verdict_parts hv
  have hI : InI iv (J - J0F iv) := inI_of_mem hC2.1 hJ
  have h6 := angle2_at (hS6 iv hC2 hfr hgp htr hs1 hs2 han hord (J - J0F iv) hI).2.1
  exact ⟨parity_bound iv hC2.1 hfr (hS1 iv hC2 hfr 2 (by norm_num)).1 (hFl iv hC2.1) (hEnum iv.L) hI h6,
    parity_margin hpar (theta2_nonneg h6 (norm_nonneg _))⟩

/-- **S14** (C1 parity) from S1, S6 of G2Num.CertStmts5c, FlipFacts and the enumeration of the cut states -/
theorem S14_parity_of (hS1 : stmt_S1_frame) (hS6 : stmt_S6_angles) (hFl : ∀ iv : IvData, HypC iv → FlipFacts iv)
    (hEnum : G2Num.Link.stmt_stRep_isEnum) : stmt_S14_parity := by
  intro iv hC hv J hJ
  obtain ⟨hfr, hgp, htr, hs1, hs2, han, -, hpar⟩ := verdict_parts hv
  have hI : InI iv (J - J0F iv) := inI_of_mem hC hJ
  have h6 := angle2_at (hS6 iv hC hfr hgp htr hs1 hs2 han (J - J0F iv) hI).2.1
  exact ⟨parity_bound iv hC hfr (hS1 iv hC hfr 2 (by norm_num)).1 (hFl iv hC) (hEnum iv.L) hI h6,
    parity_margin hpar (theta2_nonneg h6 (norm_nonneg _))⟩

end G2Num.Cert5c

#check @G2Num.Cert5c.S14_parity2_of
#check @G2Num.Cert5c.S14_parity_of
#print axioms G2Num.Cert5c.S14_parity2_of
#print axioms G2Num.Cert5c.S14_parity_of
