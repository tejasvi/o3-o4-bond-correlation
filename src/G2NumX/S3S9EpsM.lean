/-
G2Num.S3S9Eps (S10 stage S9, part 1; core 5c, model 4): the Option-mapM of the classes, the normalized frame vector
phi0Of (enclosing v̂_0), inner products of embedded cut vectors, the perturbation of eT under a change of φ, and the eps bound of
the class data: for a class whose L1 encloses x and every ψ within √2 θ_0 of v̂_0, ‖eT(ψ, embS x)‖ ≤ neps and
⟨ψ, embS x⟩ ≥ (uUn - dU)/2^Q > 0.
-/
import G2Num.S3S8Iter
import G2Num.S3S1Frame2

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### Option-mapM -/

theorem list_mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length ∧
      ∀ k (hk : k < l.length) (hk' : k < r.length), f l[k] = some r[k]
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr', h3⟩ := Option.bind_eq_some_iff.mp h2
    simp only [Option.pure_def, Option.some.injEq] at h3
    subst h3
    obtain ⟨hl, hk⟩ := list_mapM_some f l r' hr'
    refine ⟨by simp [hl], fun k hk1 hk2 => ?_⟩
    cases k with
    | zero => simpa using hb
    | succ k => simpa using hk k (by simpa using hk1) (by simpa using hk2)

theorem array_mapM_some {α β : Type} [Inhabited α] [Inhabited β] (f : α → Option β) (xs : Array α) (ys : Array β)
    (h : xs.mapM f = some ys) : ys.size = xs.size ∧ ∀ k < xs.size, f xs[k]! = some ys[k]! := by
  rw [Array.mapM_eq_mapM_toList] at h
  obtain ⟨r, hr, e⟩ : ∃ r, xs.toList.mapM f = some r ∧ r.toArray = ys := by
    cases hm : xs.toList.mapM f with
    | none => rw [hm] at h; exact absurd h (by simp)
    | some r => rw [hm] at h; exact ⟨r, rfl, by simpa using h⟩
  subst e
  obtain ⟨hl, hk⟩ := list_mapM_some f _ r hr
  refine ⟨by simpa using hl, fun k hk1 => ?_⟩
  have hk1' : k < xs.toList.length := by simpa using hk1
  have hk2 : k < r.length := by rw [hl]; exact hk1'
  rw [getElem!_pos xs k hk1, getElem!_pos r.toArray k (by simpa using hk2)]
  simpa using hk k hk1' hk2

/-! ### the normalized frame vector -/

theorem rangePos_frDen {iv : IvData} (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    (2 : ℤ) ^ 128 ≤ (TM.range (ctxOf iv) (frDen iv k)).lo := by
  unfold frameOk at hF
  have h := List.all_eq_true.mp hF k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  unfold TM.rangePos at h
  simpa [MARGIN] using h

theorem frDen_encl (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl (G2Num.L5.hQ iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) :=
  (G2Num.S3L.S1_frame2_of_vtmv2 h0 iv hC2 hF k hk).1

theorem nrm2_encl (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl (G2Num.L5.hQ iv) (nrm2Of iv k) (fun t => 1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t))) :=
  TM.encl_invsqrt (hF_nonneg iv) (frDen_encl h0 hC2 hF hk) (rangePos_frDen hF hk)

theorem sq0_encl (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) :
    TM.Encl (G2Num.L5.hQ iv) (sq0Of iv) (fun t => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) :=
  TM.encl_sqrt (hF_nonneg iv) (frDen_encl h0 hC2 hF (by norm_num))
    (lt_of_lt_of_le (by positivity) (rangePos_frDen hF (k := 0) (by norm_num)))

/-- the frame vector 0 is nonzero on the interval -/
theorem frDen_pos (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4)
    {t : ℝ} (ht : InI iv t) : 0 < dotR (vFr iv k t) (vFr iv k t) := by
  have hm := (TM.mem_range (frDen_encl h0 hC2 hF hk) ht).1
  have hr := rangePos_frDen hF hk
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 : (0 : ℝ) < ((TM.range (ctxOf iv) (frDen iv k)).lo : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hr
  have h3 : (0 : ℝ) < dotR (vFr iv k t) (vFr iv k t) * 2 ^ Q := lt_of_lt_of_le h2 hm
  exact (mul_pos_iff_of_pos_right hQ0).mp h3

theorem s3eps_inner_embS_embS (iv : IvData) (a b : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪embS 4 (stE iv) a, embS 4 (stE iv) b⟫_ℝ = ∑ i, a i * b i := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  conv_lhs => rw [show embS 4 (stE iv) a = ∑ i, a i • eS 4 (stE iv i) from rfl]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_eS_embS hst]

/-! ### eT under a change of φ -/

theorem eT_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ x : E) (h : ⟪φ, x⟫_ℝ ≠ 0) :
    eT φ x = (⟪φ, x⟫_ℝ)⁻¹ • x - φ := by
  unfold eT; rw [smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem eT_perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v ψ x : E) {u dU : ℝ}
    (hd : ‖v - ψ‖ * ‖x‖ ≤ dU) (hu : u ≤ ⟪v, x⟫_ℝ) (hud : dU < u) :
    u - dU ≤ ⟪ψ, x⟫_ℝ ∧ ‖eT ψ x‖ ≤ ‖eT v x‖ + ‖x‖ * (dU / (u * (u - dU))) + ‖v - ψ‖ := by
  have hdU : 0 ≤ dU := le_trans (by positivity) hd
  have hab : |⟪v, x⟫_ℝ - ⟪ψ, x⟫_ℝ| ≤ dU := by
    rw [← inner_sub_left]; exact le_trans (abs_real_inner_le_norm _ _) hd
  have hb : u - dU ≤ ⟪ψ, x⟫_ℝ := by rw [abs_le] at hab; linarith [hab.2]
  have hu0 : 0 < u := by linarith
  have hw : 0 < u - dU := by linarith
  have ha0 : 0 < ⟪v, x⟫_ℝ := lt_of_lt_of_le hu0 hu
  have hb0 : 0 < ⟪ψ, x⟫_ℝ := lt_of_lt_of_le hw hb
  refine ⟨hb, ?_⟩
  rw [eT_eq ψ x hb0.ne', eT_eq v x ha0.ne']
  have e : (⟪ψ, x⟫_ℝ)⁻¹ • x - ψ = ((⟪v, x⟫_ℝ)⁻¹ • x - v) + (((⟪ψ, x⟫_ℝ)⁻¹ - (⟪v, x⟫_ℝ)⁻¹) • x + (v - ψ)) := by
    rw [sub_smul]; abel
  rw [e]
  have hq : |(⟪ψ, x⟫_ℝ)⁻¹ - (⟪v, x⟫_ℝ)⁻¹| ≤ dU / (u * (u - dU)) := by
    rw [inv_sub_inv hb0.ne' ha0.ne', abs_div, abs_of_pos (mul_pos hb0 ha0)]
    have h1 : |⟪v, x⟫_ℝ - ⟪ψ, x⟫_ℝ| ≤ dU := hab
    have h2 : u * (u - dU) ≤ ⟪ψ, x⟫_ℝ * ⟪v, x⟫_ℝ := by
      calc u * (u - dU) = (u - dU) * u := by ring
        _ ≤ ⟪ψ, x⟫_ℝ * ⟪v, x⟫_ℝ := mul_le_mul hb hu hu0.le hb0.le
    calc |⟪v, x⟫_ℝ - ⟪ψ, x⟫_ℝ| / (⟪ψ, x⟫_ℝ * ⟪v, x⟫_ℝ) ≤ dU / (⟪ψ, x⟫_ℝ * ⟪v, x⟫_ℝ) :=
          div_le_div_of_nonneg_right h1 (mul_pos hb0 ha0).le
      _ ≤ dU / (u * (u - dU)) := div_le_div_of_nonneg_left hdU (mul_pos hu0 hw) h2
  calc ‖((⟪v, x⟫_ℝ)⁻¹ • x - v) + (((⟪ψ, x⟫_ℝ)⁻¹ - (⟪v, x⟫_ℝ)⁻¹) • x + (v - ψ))‖
      ≤ ‖(⟪v, x⟫_ℝ)⁻¹ • x - v‖ + (‖((⟪ψ, x⟫_ℝ)⁻¹ - (⟪v, x⟫_ℝ)⁻¹) • x‖ + ‖v - ψ‖) :=
        le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖(⟪v, x⟫_ℝ)⁻¹ • x - v‖ + (‖x‖ * (dU / (u * (u - dU))) + ‖v - ψ‖) := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left hq (norm_nonneg x)
    _ = _ := by ring

/-! ### the class data: the lets of classDataOf that enter neps -/

def cdU (iv : IvData) (L1 : VT) : TM := vdot (ctxOf iv) (VFOf iv)[0]! L1
def cdIu0 (iv : IvData) (L1 : VT) : TM := TM.mul (ctxOf iv) (sq0Of iv) (TM.inv (ctxOf iv) (cdU iv L1))
def cdEps (iv : IvData) (L1 : VT) : VT :=
  (vsmul (ctxOf iv) (cdIu0 iv L1) L1).sub (vsmul (ctxOf iv) (nrm2Of iv 0) (VFOf iv)[0]!)
def cdUun (iv : IvData) (L1 : VT) : Int := TM.lower (ctxOf iv) (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0))
def cdDU (iv : IvData) (L1 : VT) : Int := umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) L1)
def cdDinv (iv : IvData) (L1 : VT) : Int :=
  (SI.pt (cdDU iv L1) / SI.pt (cdUun iv L1) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1))).hi

theorem classData_neps {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) :
    TM.rangeNZ (ctxOf iv) (cdU iv L1) = true ∧ cdDU iv L1 < cdUun iv L1 ∧ 0 ≤ cdDU iv L1 ∧
      d.neps = vnorm (ctxOf iv) (cdEps iv L1) + umul (vnorm (ctxOf iv) L1) (cdDinv iv L1) + umul sq2C (thetaOf iv 0) ∧
      d.typ = typ ∧ d.pos = pos ∧ d.L1 = L1 ∧ d.LE = LE := by
  unfold classDataOf at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    have h2' := h2
    simp at h2'
    exact ⟨by simpa [cdU] using h1, h2'.1, h2'.2, rfl, rfl, rfl, rfl, rfl⟩

/-- sq2C bounds √2 -/
theorem s3eps_sq2C_ge : Real.sqrt 2 * 2 ^ Q ≤ (sq2C : ℝ) := by
  have h2 : (2 : SI).Mem 2 := by
    have := SI.mem_ofInt ((2 : ℕ) : ℤ); push_cast at this; exact this
  exact (SI.mem_sqrt h2 (by norm_num)).2

theorem s3eps_umul_ge (a b : ℤ) : (a : ℝ) * b / 2 ^ Q ≤ (umul a b : ℝ) := by
  have := le_cdQ (a * b); push_cast at this; exact this

/-- the frame-0 inner product of an embedded cut vector -/
theorem inner_vhat0 (iv : IvData) (t : ℝ) (y : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪vhatL iv 0 t, embS 4 (stE iv) y⟫_ℝ = ∑ i, vhat iv 0 t i * y i := by
  unfold vhatL; rw [s3eps_inner_embS_embS]

theorem norm_toLp_eq (n : ℕ) (g : ℕ → ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin n => g i.val) : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (∑ i ∈ Finset.range n, g i ^ 2) := by
  rw [EuclideanSpace.norm_eq, Finset.sum_range (fun i => g i ^ 2)]
  simp [Real.norm_eq_abs, sq_abs]

theorem embS_sub {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a b : EuclideanSpace ℝ (Fin m)) :
    embS 4 st (a - b) = embS 4 st a - embS 4 st b := by
  unfold embS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, sub_smul]

theorem rangeNZ_spec {c : Ctx} {f : TM} (h : TM.rangeNZ c f = true) :
    (2 : ℤ) ^ 128 ≤ (TM.range c f).lo ∨ (TM.range c f).hi ≤ -(2 : ℤ) ^ 128 := by
  unfold TM.rangeNZ at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · exact Or.inl (of_decide_eq_true h1)
  · exact Or.inr (of_decide_eq_true h1)

/-- **the eps bound of a class**: for a class whose L1 encloses φ, at t of the interval and every ψ within √2 θ_0 of v̂_0 -/
theorem class_eps (h0 : stmt_S0_vtmv2) {iv : IvData} (hC2 : HypC2 iv) (hF : frameOk iv = true) {s : ItSt}
    {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ : ℝ → ℕ → ℝ} (hL1 : VT.Encl (G2Num.L5.hQ iv) L1 (nSt iv) φ) {t : ℝ} (ht : InI iv t)
    (ψ : Lp ℝ 2 (mu3 4)) (hψ : ‖vhatL iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ((cdUun iv L1 - cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q ≤ ⟪ψ, embS 4 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ ∧
      ‖eT ψ (embS 4 (stE iv) (vecAt (nSt iv) φ t))‖ ≤ (d.neps : ℝ) / 2 ^ Q := by
  obtain ⟨hNZ, hlt, hdU0, hneps, -, -, -, -⟩ := classData_neps hd
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  set n := nSt iv with hn
  set y : EuclideanSpace ℝ (Fin n) := vecAt n φ t with hy
  set x := embS 4 (stE iv) y with hx
  set Nv := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNv'
  have hNv : 0 < Nv := Real.sqrt_pos.mpr (frDen_pos h0 hC2 hF (k := 0) (by norm_num) ht)
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) hψ
    have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 hsq2) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  -- the frame vector, U and the products
  have hVF := G2Num.S3L.frame_encl iv hC2.1 0 (by norm_num)
  have hU : TM.Encl (G2Num.L5.hQ iv) (cdU iv L1) (fun t => ∑ i ∈ Finset.range n, G2Num.S3L.vFn iv 0 t i * φ t i) :=
    encl_vdot hVF hL1
  set Uv := ∑ i ∈ Finset.range n, G2Num.S3L.vFn iv 0 t i * φ t i with hUv
  have ha : ⟪vhatL iv 0 t, x⟫_ℝ = Uv / Nv := by
    rw [hx, inner_vhat0, hUv, Finset.sum_div, Finset.sum_range (fun i => G2Num.S3L.vFn iv 0 t i * φ t i / Nv)]
    refine Finset.sum_congr rfl (fun (i : Fin n) _ => ?_)
    show vFr iv 0 t i / normR (vFr iv 0 t) * φ t i.val = G2Num.S3L.vFn iv 0 t i.val * φ t i.val / Nv
    rw [show normR (vFr iv 0 t) = Nv from rfl, div_mul_eq_mul_div]
    rfl
  have hUN := TM.lower_le (TM.encl_mul hU (nrm2_encl h0 hC2 hF (k := 0) (by norm_num))) ht
  have hu : ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q ≤ ⟪vhatL iv 0 t, x⟫_ℝ := by
    rw [ha, div_le_iff₀ hQ0]
    have e : Uv / Nv = Uv * (1 / Nv) := by ring
    rw [e]; exact hUN
  -- the norm of x and dU
  have hxn : ‖x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) L1 : ℝ) := by
    have h := vnorm_ge hL1 ht
    rw [hx, norm_embS hst, hy]
    show ‖(WithLp.toLp 2 (fun i : Fin n => φ t i.val) : EuclideanSpace ℝ (Fin n))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact h
  have hs2 := s3eps_sq2C_ge
  have hm1 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (umul sq2C (thetaOf iv 0) : ℝ) := by
    have h1 := s3eps_umul_ge sq2C (thetaOf iv 0)
    have h2 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := by
      calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q = (Real.sqrt 2 * 2 ^ Q) * (thetaOf iv 0 : ℝ) := by ring
        _ ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := mul_le_mul_of_nonneg_right hs2 hθ
    calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact h2
      _ ≤ _ := h1
  have hm0 : 0 ≤ Real.sqrt 2 * (thetaOf iv 0 : ℝ) := mul_nonneg hsq2.le hθ
  have hxq : ‖x‖ ≤ (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hxn
  have hdUge : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by
    have h2 := s3eps_umul_ge (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) L1)
    unfold cdDU
    calc Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ = (Real.sqrt 2 * (thetaOf iv 0 : ℝ)) * ‖x‖ / 2 ^ Q := by ring
      _ ≤ (umul sq2C (thetaOf iv 0) : ℝ) * ((vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hxq (norm_nonneg x) (le_trans hm0 hm1)) hQ0.le
      _ = (umul sq2C (thetaOf iv 0) : ℝ) * (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ (umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) L1) : ℝ) / 2 ^ Q := div_le_div_of_nonneg_right h2 hQ0.le
  have hd : ‖vhatL iv 0 t - ψ‖ * ‖x‖ ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg x)) hdUge
  have hud : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) hQ0
  obtain ⟨hb, hpert⟩ := eT_perturb (vhatL iv 0 t) ψ x hd hu hud
  refine ⟨by push_cast; rw [sub_div]; exact hb, ?_⟩
  -- ‖eT(v̂0, x)‖ from the eps vector
  have hdU0r : (0 : ℝ) ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdU0) hQ0.le
  have ha0 : 0 < Uv / Nv := by rw [← ha]; linarith
  have hU0 : 0 < Uv := (div_pos_iff_of_pos_right hNv).mp ha0
  have hiu := TM.encl_mul (sq0_encl h0 hC2 hF) (TM.encl_inv (hF_nonneg iv) hU (rangeNZ_spec hNZ))
  have heps := VT.encl_sub (encl_vsmul hiu hL1) (encl_vsmul (nrm2_encl h0 hC2 hF (k := 0) (by norm_num)) hVF)
  have hepsn := vnorm_ge heps ht
  have hev : ‖eT (vhatL iv 0 t) x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) := by
    refine le_trans (le_of_eq ?_) hepsn
    rw [eT_eq _ x (by rw [ha]; exact ha0.ne'), ha]
    have e : (Uv / Nv)⁻¹ • x - vhatL iv 0 t = embS 4 (stE iv)
        (WithLp.toLp 2 (fun i : Fin n => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / Uv) * φ t i.val -
          1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t i.val)) := by
      rw [hx, ← embS_smul, show vhatL iv 0 t = embS 4 (stE iv) (WithLp.toLp 2 (vhat iv 0 t)) from rfl, ← embS_sub]
      congr 1
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      show (Uv / Nv)⁻¹ * φ t i.val - vFr iv 0 t i / normR (vFr iv 0 t) = Nv * (1 / Uv) * φ t i.val -
        1 / Nv * G2Num.S3L.vFn iv 0 t i.val
      rw [show normR (vFr iv 0 t) = Nv from rfl, show vFr iv 0 t i = G2Num.S3L.vFn iv 0 t i.val from rfl]
      field_simp
    rw [e, norm_embS hst, norm_toLp_eq n (fun j => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / Uv) * φ t j -
      1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * G2Num.S3L.vFn iv 0 t j)]
  -- dinv
  have hu0 : (0 : ℤ) < cdUun iv L1 := lt_of_le_of_lt hdU0 hlt
  have hdinv : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) /
      (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (cdDinv iv L1 : ℝ) := by
    have h1 := SI.mem_div (SI.mem_pt (cdDU iv L1)) (SI.mem_pt (cdUun iv L1))
      (Or.inl (show (0 : ℤ) < (SI.pt (cdUun iv L1)).lo from hu0))
    have h2 := SI.mem_div h1 (SI.mem_sub (SI.mem_pt (cdUun iv L1)) (SI.mem_pt (cdDU iv L1)))
      (Or.inl (show (0 : ℤ) < (SI.sub (SI.pt (cdUun iv L1)) (SI.pt (cdDU iv L1))).lo by
        show (0 : ℤ) < cdUun iv L1 - cdDU iv L1; omega))
    exact h2.2
  set u := ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q with hu'
  set dU := ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q with hdU'
  have hw : 0 < u - dU := by linarith
  have hupos : 0 < u := by linarith
  have hterm : ‖x‖ * (dU / (u * (u - dU))) ≤ (umul (vnorm (ctxOf iv) L1) (cdDinv iv L1) : ℝ) / 2 ^ Q := by
    have h1 := s3eps_umul_ge (vnorm (ctxOf iv) L1) (cdDinv iv L1)
    have e : dU / (u * (u - dU)) = dU / u / (u - dU) := (div_div dU u (u - dU)).symm
    have hq0 : 0 ≤ dU / u / (u - dU) := div_nonneg (div_nonneg hdU0r hupos.le) hw.le
    have hdq : dU / u / (u - dU) ≤ (cdDinv iv L1 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hdinv
    rw [e]
    calc ‖x‖ * (dU / u / (u - dU)) ≤ ((vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q) * ((cdDinv iv L1 : ℝ) / 2 ^ Q) :=
          mul_le_mul hxq hdq hq0 (le_trans (norm_nonneg x) hxq)
      _ = (vnorm (ctxOf iv) L1 : ℝ) * (cdDinv iv L1 : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hQ0.le
  have hlast : ‖vhatL iv 0 t - ψ‖ ≤ (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
    refine le_trans hψ ?_
    calc Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) = Real.sqrt 2 * (thetaOf iv 0 : ℝ) / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hm1 hQ0.le
  have hev' : ‖eT (vhatL iv 0 t) x‖ ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) / 2 ^ Q := by
    rw [le_div_iff₀ hQ0]; exact hev
  rw [hneps]
  push_cast
  calc ‖eT ψ x‖ ≤ ‖eT (vhatL iv 0 t) x‖ + ‖x‖ * (dU / (u * (u - dU))) + ‖vhatL iv 0 t - ψ‖ := hpert
    _ ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) / 2 ^ Q + (umul (vnorm (ctxOf iv) L1) (cdDinv iv L1) : ℝ) / 2 ^ Q +
        (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by linarith
    _ = _ := by ring

end G2Num.Cert5c
