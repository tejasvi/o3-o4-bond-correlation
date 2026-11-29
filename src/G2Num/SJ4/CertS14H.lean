/- generated (mode x2h) from CertS14.lean d41034fa -/
/- patched from CertS14.lean a639bd0f with (25 replacements) -/
/- generated (mode s8b2sj4) from CertS14.lean 5ac69c56 -/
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
import G2SJ.Spec4h
import G2SJ.BridgeS1H
import G2S4a.Link4
import G2S4a.Flip3
import G2S4a.Spec
import G2S4a.ModesA

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.P14

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### the stage checks of the verdict -/

theorem verdict_parts {iv : IvData} (h : verdictOfB iv = true) :
    frameOk iv = true ∧ pointOk iv = true ∧ gapsOk iv = true ∧ truncOk iv = true ∧ schurOk1 iv = true ∧
      schurOk2 iv = true ∧ angleOk iv = true ∧ orderOkOf iv = true ∧ parityOkS (s0Of iv) (s6Of iv) = true := by
  unfold verdictOfB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h1, h2, h3, h4, ⟨h5, h6⟩, h7, hm⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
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
          exact ⟨hm.1.1.1.1.1.1.1.1.1.1, hm.2⟩

theorem hQ_nonneg (iv : IvData) : 0 ≤ (s0Of iv).hq := M.hF_nonneg iv

theorem hQ_castS8 (iv : IvData) (h : iv.hExp ≤ Q) : (((s0Of iv).hq : ℤ) : ℝ) = G2Num.Link5c.hS iv * 2 ^ Q := by
  show (((iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int) : Int) : ℝ) = G2Num.Link5c.hS iv * 2 ^ Q
  unfold G2Num.Link5c.hS
  push_cast
  rw [pow_sub₀ (2 : ℝ) two_ne_zero h]
  ring

theorem inI_of_mem {iv : IvData} (hH : HypSJ iv) {J : ℝ} (hJ : J ∈ Set.Icc (J0S iv - hS iv) (J0S iv + hS iv)) :
    InI iv (J - J0S iv) := by
  have hE : iv.hExp ≤ Q := (S0b.setup_facts iv hH.2.2.1).2.1
  unfold InI
  rw [hQ_castS8 iv hE]
  have h1 : |J - J0S iv| ≤ hS iv := abs_le.mpr ⟨by linarith [hJ.1], by linarith [hJ.2]⟩
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ### the frame data enclose the frame vectors -/

theorem dens_size (iv : IvData) : (s1Of iv).dens.size = 4 := by
  show (frameS (s0Of iv)).dens.size = 4
  simp only [frameS, Array.size_map, Array.size_range]

/-- the normalized frame vector of stage 6 at k < 4 -/
theorem vln_eq (iv : IvData) {k : ℕ} (hk : k < 4) :
    (s6Of iv).vln[k]! = vsmul (s0Of iv).c (TM.invsqrt (s0Of iv).c (frDen iv k)) (s0Of iv).VF[k]! := by
  unfold s6Of anglesS
  dsimp only
  rw [M.get_range_map _ hk, getElem!_amap _ _ (by rw [dens_size]; exact hk)]
  rfl

/-- an enumeration of the cut states, read through a cast of its index type -/
theorem isEnum_reindex {L m m' : ℕ} {st : Fin m → Fin 3 → ℕ} {st' : Fin m' → Fin 3 → ℕ} (e : m' = m)
    (h : ∀ i : Fin m', st' i = st (Fin.cast e i)) (hE : IsEnum L st) : IsEnum L st' := by
  obtain ⟨hinj, hmem⟩ := hE
  refine ⟨fun i j hij => ?_, fun s => ?_⟩
  · rw [h, h] at hij
    exact Fin.cast_injective e (hinj hij)
  · rw [hmem s]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Fin.cast e.symm i, ?_⟩
      rw [h, show Fin.cast e (Fin.cast e.symm i) = i from Fin.ext rfl]
      exact hi
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast e i, by rw [← hi, h]⟩

/-- the cut states of the check (stE, the states of buildStructV L L) enumerate admBox L -/
theorem stE_isEnum (hE : G2Num.Link.stmt_stRep_isEnum) (iv : IvData) : IsEnum iv.L (stE iv) :=
  isEnum_reindex (S0b.nSt_eq iv) (fun i => S0b.stE_eq iv i) (hE iv.L)









/-- the frame vector v_k(t), indexed by ℕ (vFr iv k t i = vFrN iv k t i.val) -/
def vFrN (iv : IvData) (k : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  ((((((s0Of iv).V)[k]!)[0]!)[i]! : ℝ) + (((((s0Of iv).V)[k]!)[1]!)[i]! : ℝ) * t + (((((s0Of iv).V)[k]!)[2]!)[i]! : ℝ) * t ^ 2) / 2 ^ P

theorem VF_encl (iv : IvData) (hH : HypSJ iv) {k : ℕ} (hk : k < 4) :
    VT.Encl (s0Of iv).hq (s0Of iv).VF[k]! (nSt iv) (vFrN iv k) := by
  have h := S3L.frame_encl iv (BS0.hypC_of iv hH) k hk
  rw [← BS0.nSt_eqM iv] at h
  exact h

/-- the normalized frame vector vln_k = nrm2_k · VF_k encloses |v_k|⁻¹ v_k -/
theorem vln_encl (iv : IvData) (hH : HypSJ iv) (hfr : frameOk iv = true) {k : ℕ} (hk : k < 4)
    (hden : TM.Encl (s0Of iv).hq (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t))) :
    VT.Encl (s0Of iv).hq ((s6Of iv).vln[k]!) (nSt iv)
      (fun t i => 1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t)) * vFrN iv k t i) := by
  have hmar := BS1.margin iv hfr k hk
  rw [← BS1.den_eq iv k hk] at hmar
  rw [vln_eq iv hk]
  exact encl_vsmul (TM.encl_invsqrt (hQ_nonneg iv) hden hmar) (VF_encl iv hH hk)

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
theorem inner_vhat_flip_le (iv : IvData) (hH : HypSJ iv) (hfr : frameOk iv = true)
    (hden : TM.Encl ((s0Of iv).hq) (frDen iv 2) (fun t => dotR (vFr iv 2 t) (vFr iv 2 t)))
    (hFl : FlipFacts iv) (hE : IsEnum iv.L (stE iv)) {t : ℝ} (hI : InI iv t) :
    ⟪vhatL iv 2 t, flipL 4 (vhatL iv 2 t)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q := by
  obtain ⟨hps, hpl, hpe⟩ := hFl
  have hv := vln_encl iv hH hfr (k := 2) (by norm_num) hden
  have hp : ∀ i < ((s0Of iv).st).flip.size, ((s0Of iv).st).flip[i]! < nSt iv := by rw [hps]; exact hpl
  have hperm := VT.encl_perm hv ((s0Of iv).st).flip hp
  rw [hps] at hperm
  have hup := TM.le_upper (encl_vdot hv hperm) hI
  have e : ⟪vhatL iv 2 t, flipL 4 (vhatL iv 2 t)⟫_ℝ =
      ∑ i ∈ range (nSt iv), (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t)) * vFrN iv 2 t i) *
        (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t)) * vFrN iv 2 t ((s0Of iv).st).flip[i]!) := by
    unfold vhatL
    rw [hpe, inner_embS_embS hE, inner_eucl, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only
    rw [dif_pos (hpl i i.2)]
    unfold vhat normR
    show vFrN iv 2 t i.val / _ * (vFrN iv 2 t ((s0Of iv).st).flip[i.val]! / _) = _
    ring
  rw [e, le_div_iff₀ (by positivity)]
  exact hup

/-! ### the margin of the parity check -/

/-- the parity check as a function (unfolded at the function level: checking `parityOkOf iv = decide _` directly makes the
kernel unfold `decide` first and evaluate thetaOf on a symbolic interval, which recurses too deeply) -/
theorem parityOkS_eqS8 :
    parityOkS = fun r a => decide (parS r a < SQ - 2 * umul sq2C a.theta[2]!) := by
  delta parityOkS
  rfl

theorem parity_int {iv : IvData} (hpar : parityOkS (s0Of iv) (s6Of iv) = true) :
    parOf iv < SQ - 2 * umul sq2C (thetaOf iv 2) := by
  rw [congrFun (congrFun parityOkS_eqS8 (s0Of iv)) (s6Of iv)] at hpar
  simp only [decide_eq_true_eq] at hpar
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

theorem parity_margin {iv : IvData} (hpar : parityOkS (s0Of iv) (s6Of iv) = true) (hθ : (0 : ℝ) ≤ (thetaOf iv 2 : ℝ)) :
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
theorem parity_bound (iv : IvData) (hH : HypSJ iv) (hfr : frameOk iv = true)
    (hden : TM.Encl ((s0Of iv).hq) (frDen iv 2) (fun t => dotR (vFr iv 2 t) (vFr iv 2 t)))
    (hFl : FlipFacts iv) (hE : IsEnum iv.L (stE iv)) {J : ℝ} (hI : InI iv (J - J0S iv))
    (h6 : ‖vhatL iv 2 (J - J0S iv) - sigF iv 2 (J - J0S iv) • phi 4 J 3‖ ≤
      Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q)) :
    ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ ≤ (parOf iv : ℝ) / 2 ^ Q + 2 * Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
  have hpb := inner_vhat_flip_le iv hH hfr hden hFl hE hI
  have hσ2 := sigF_sq iv 2 (J - J0S iv)
  have hna : ‖sigF iv 2 (J - J0S iv) • phi 4 J 3‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_sigF, one_mul]; exact norm_phi_le J 3
  have hnb : ‖vhatL iv 2 (J - J0S iv)‖ ≤ 1 := by
    unfold vhatL; rw [norm_embS hE]; exact norm_vhat_le iv 2 _
  have key := inner_flip_le hna hnb
  have hsig : ⟪sigF iv 2 (J - J0S iv) • phi 4 J 3, flipL 4 (sigF iv 2 (J - J0S iv) • phi 4 J 3)⟫_ℝ =
      ⟪phi 4 J 3, flipL 4 (phi 4 J 3)⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hσ2, one_mul]
  have h6' : ‖sigF iv 2 (J - J0S iv) • phi 4 J 3 - vhatL iv 2 (J - J0S iv)‖ ≤
      Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
    rw [norm_sub_rev]; exact h6
  linarith

/-- S6's single-mode angles at t = J - J0, read at l = 2 -/
theorem angle2_at {iv : IvData} {J : ℝ}
    (h : ∀ l < 4, ‖vhatL iv l (J - J0S iv) - sigF iv l (J - J0S iv) • phi 4 (J0S iv + (J - J0S iv)) (l + 1)‖ ≤
      Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q)) :
    ‖vhatL iv 2 (J - J0S iv) - sigF iv 2 (J - J0S iv) • phi 4 J 3‖ ≤ Real.sqrt 2 * ((thetaOf iv 2 : ℝ) / 2 ^ Q) := by
  have h2 := h 2 (by norm_num)
  have hJt : J0S iv + (J - J0S iv) = J := by ring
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

/-- **S14** (C1 parity) for the small-J core c, from S1, S6 (op form; XOK_SJ passed through) and the enumeration of the cut
states; FlipFacts is a hypothesis of the statement (its provider is stmt_flip_SJ4) -/
theorem S14_holds (hS1 : stmt_S1_frame) (hS6 : stmt_S6_angles4) (hEnum : G2Num.Link.stmt_stRep_isEnum) :
    stmt_S14_parity := by
  intro iv hH hX hFl hv J hJ
  obtain ⟨hfr, hpt, hgp, htr, hs1, hs2, han, hord, hpar⟩ := verdict_parts hv
  have hI : InI iv (J - J0S iv) := inI_of_mem hH hJ
  have h6 := angle2_at (hS6 iv hH hX hfr hpt hgp htr hs1 hs2 hord han (J - J0S iv) hI).2.1
  exact ⟨parity_bound iv hH hfr (hS1 iv hH hfr 2 (by norm_num)).1 hFl (stE_isEnum hEnum iv) hI h6,
    parity_margin hpar (theta2_nonneg h6 (norm_nonneg _))⟩

/-- S14 with the proved S1 (G2SJ.BridgeS1G, under the enumeration and the small-J L5.3): the remaining stage hypothesis is S6 -/
theorem S14_holds_S1 (hEnum : G2Num.Link.stmt_stRep_isEnum) (hL53 : L5.stmt_L53V) (hS6 : stmt_S6_angles4) :
    stmt_S14_parity :=
  S14_holds (BS1.S1_holds hEnum hL53) hS6 hEnum

end G2Num.CertSJ4.P14

#check @G2Num.CertSJ4.P14.S14_holds
#check @G2Num.CertSJ4.P14.S14_holds_S1
#print axioms G2Num.CertSJ4.P14.S14_holds
#print axioms G2Num.CertSJ4.P14.S14_holds_S1
