/- generated from G2SJ3.S9EpsS 9a548b83 -/
/-
G2SJ3.S9EpsS (small-J S10 port, stage S9 part 1): my N = 3 G2Num.S3S9Eps (47740c31) in the staged small-J world
(scripted renames, then hand patches): the Option-mapM of the classes, the frame-0 objects of the class data (VFOf, nrm2Of, sq0Of
over the stage records; S1 closed, T3.S1_frame_full; the frameOk margin3 BS1.margin3; the staged frame enclosure P14.VF_encl), eT under
a change of φ, and the eps bound of a class: for a class whose L1 encloses φ and every ψ within √2 θ_0 of v̂_0,
‖eT(ψ, embS3 φ)‖ ≤ neps and ⟨ψ, embS3 φ⟩ ≥ (uUn - dU)/2^Q > 0.
-/
import G2SJ.S8TruncS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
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

/-! ### the frame-0 objects of the class data (over the stage records) -/

def VFOf (iv : IvData) : Array VT := (s0Of iv).VF
def nrm2Of (iv : IvData) (k : ℕ) : TM := (s6Of iv).nrm2[k]!
def sq0Of (iv : IvData) : TM := TM.sqrt (ctxOf iv) (s1Of iv).dens[0]!

theorem nrm2_eq (iv : IvData) {k : ℕ} (hk : k < 4) : nrm2Of iv k = TM.invsqrt (ctxOf iv) (frDen iv k) := by
  unfold nrm2Of s6Of anglesS
  dsimp only
  rw [getElem!_amap _ _ (by rw [dens_size]; exact hk)]
  rfl

theorem rangePos_frDen {iv : IvData} (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    (2 : ℤ) ^ 128 ≤ (TM.range (ctxOf iv) (frDen iv k)).lo := by
  have h := BS1.margin3 iv hF k hk
  rw [← BS1.den_eq3 iv k hk] at h
  exact h

theorem frDen_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl ((s0Of iv).hq) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) :=
  (T3.S1_frame_full iv hH hF k hk).1

theorem nrm2_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl ((s0Of iv).hq) (nrm2Of iv k) (fun t => 1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t))) := by
  rw [nrm2_eq iv hk]
  exact TM.encl_invsqrt (hQ_nonneg iv) (frDen_encl hH hF hk) (rangePos_frDen hF hk)

theorem sq0_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) :
    TM.Encl ((s0Of iv).hq) (sq0Of iv) (fun t => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) :=
  TM.encl_sqrt (hQ_nonneg iv) (frDen_encl hH hF (by norm_num))
    (lt_of_lt_of_le (by positivity) (rangePos_frDen hF (k := 0) (by norm_num)))

/-- the frame vector k is nonzero on the interval -/
theorem frDen_pos {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {k : ℕ} (hk : k < 4)
    {t : ℝ} (ht : InI iv t) : 0 < dotR (vFr iv k t) (vFr iv k t) := by
  have hm := (TM.mem_range (frDen_encl hH hF hk) ht).1
  have hr := rangePos_frDen hF hk
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h2 : (0 : ℝ) < ((TM.range (ctxOf iv) (frDen iv k)).lo : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hr
  have h3 : (0 : ℝ) < dotR (vFr iv k t) (vFr iv k t) * 2 ^ Q := lt_of_lt_of_le h2 hm
  exact (mul_pos_iff_of_pos_right hQ0).mp h3

theorem s3_inner_embS_iv (iv : IvData) (a b : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪embS3 (stE iv) a, embS3 (stE iv) b⟫_ℝ = ∑ i, a i * b i := by
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  conv_lhs => rw [show embS3 (stE iv) a = ∑ i, a i • eS3 (stE iv i) from rfl]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_eS_embSN3 hst]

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
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    have h2' := h2
    simp at h2'
    exact ⟨by simpa [cdU, ctxOf, VFOf] using h1, h2'.1, h2'.2, rfl, rfl, rfl, rfl, rfl⟩

/-- the frame-0 inner product of an embedded cut vector -/
theorem inner_vhat0 (iv : IvData) (t : ℝ) (y : EuclideanSpace ℝ (Fin (nSt iv))) :
    ⟪vhatL iv 0 t, embS3 (stE iv) y⟫_ℝ = ∑ i, vhat iv 0 t i * y i := by
  unfold vhatL; rw [s3_inner_embS_iv]

theorem norm_toLp_eq (n : ℕ) (g : ℕ → ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin n => g i.val) : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (∑ i ∈ Finset.range n, g i ^ 2) := by
  rw [EuclideanSpace.norm_eq, Finset.sum_range (fun i => g i ^ 2)]
  simp [Real.norm_eq_abs, sq_abs]

theorem embS_sub {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a b : EuclideanSpace ℝ (Fin m)) :
    embS3 st (a - b) = embS3 st a - embS3 st b := by
  unfold embS3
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
theorem class_eps {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {s : ItSt}
    {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ : ℝ → ℕ → ℝ} (hL1 : VTEncl ((s0Of iv).hq) L1 (nSt iv) φ) {t : ℝ} (ht : InI iv t)
    (ψ : Lp ℝ 2 (mu3 3)) (hψ : ‖vhatL iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ((cdUun iv L1 - cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q ≤ ⟪ψ, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ ∧
      ‖eT ψ (embS3 (stE iv) (vecAt (nSt iv) φ t))‖ ≤ (d.neps : ℝ) / 2 ^ Q := by
  obtain ⟨hNZ, hlt, hdU0, hneps, -, -, -, -⟩ := classData_neps hd
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  set n := nSt iv with hn
  set y : EuclideanSpace ℝ (Fin n) := vecAt n φ t with hy
  set x := embS3 (stE iv) y with hx
  set Nv := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNv'
  have hNv : 0 < Nv := Real.sqrt_pos.mpr (frDen_pos hH hF (k := 0) (by norm_num) ht)
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ : 0 ≤ (thetaOf iv 0 : ℝ) := by
    have h1 : 0 ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) hψ
    have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 hsq2) hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  -- the frame vector, U and the products
  have hVF := VF_encl iv hH (k := 0) (by norm_num)
  have hU : TM.Encl ((s0Of iv).hq) (cdU iv L1) (fun t => ∑ i ∈ Finset.range n, P14.vFrN iv 0 t i * φ t i) :=
    encl_vdot hVF hL1
  set Uv := ∑ i ∈ Finset.range n, P14.vFrN iv 0 t i * φ t i with hUv
  have ha : ⟪vhatL iv 0 t, x⟫_ℝ = Uv / Nv := by
    rw [hx, inner_vhat0, hUv, Finset.sum_div, Finset.sum_range (fun i => P14.vFrN iv 0 t i * φ t i / Nv)]
    refine Finset.sum_congr rfl (fun (i : Fin n) _ => ?_)
    show vFr iv 0 t i / normR (vFr iv 0 t) * φ t i.val = P14.vFrN iv 0 t i.val * φ t i.val / Nv
    rw [show normR (vFr iv 0 t) = Nv from rfl, div_mul_eq_mul_div]
    rfl
  have hUN := TM.lower_le (TM.encl_mul hU (nrm2_encl hH hF (k := 0) (by norm_num))) ht
  have hu : ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q ≤ ⟪vhatL iv 0 t, x⟫_ℝ := by
    rw [ha, div_le_iff₀ hQ0]
    have e : Uv / Nv = Uv * (1 / Nv) := by ring
    rw [e]; exact hUN
  -- the norm of x and dU
  have hxn : ‖x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) L1 : ℝ) := by
    have h := vnorm_ge hL1 ht
    rw [hx, norm_embSN3 hst, hy]
    show ‖(WithLp.toLp 2 (fun i : Fin n => φ t i.val) : EuclideanSpace ℝ (Fin n))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact h
  have hs2 := sq2C_ge
  have hm1 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (umul sq2C (thetaOf iv 0) : ℝ) := by
    have h1 := s3_umul_ge sq2C (thetaOf iv 0)
    have h2 : Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := by
      calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) * 2 ^ Q = (Real.sqrt 2 * 2 ^ Q) * (thetaOf iv 0 : ℝ) := by ring
        _ ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) := mul_le_mul_of_nonneg_right hs2 hθ
    calc Real.sqrt 2 * (thetaOf iv 0 : ℝ) ≤ (sq2C : ℝ) * (thetaOf iv 0 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact h2
      _ ≤ _ := h1
  have hm0 : 0 ≤ Real.sqrt 2 * (thetaOf iv 0 : ℝ) := mul_nonneg hsq2.le hθ
  have hxq : ‖x‖ ≤ (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hxn
  have hdUge : Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q) * ‖x‖ ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by
    have h2 := s3_umul_ge (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) L1)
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
  have hiu := TM.encl_mul (sq0_encl hH hF) (TM.encl_inv (hQ_nonneg iv) hU (rangeNZ_spec hNZ))
  have heps := VT.encl_sub (encl_vsmul hiu hL1) (encl_vsmul (nrm2_encl hH hF (k := 0) (by norm_num)) hVF)
  have hepsn := vnorm_ge heps ht
  have hev : ‖eT (vhatL iv 0 t) x‖ * 2 ^ Q ≤ (vnorm (ctxOf iv) (cdEps iv L1) : ℝ) := by
    refine le_trans (le_of_eq ?_) hepsn
    rw [eT_eq _ x (by rw [ha]; exact ha0.ne'), ha]
    have e : (Uv / Nv)⁻¹ • x - vhatL iv 0 t = embS3 (stE iv)
        (WithLp.toLp 2 (fun i : Fin n => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / Uv) * φ t i.val -
          1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t i.val)) := by
      rw [hx, ← embS_smul, show vhatL iv 0 t = embS3 (stE iv) (WithLp.toLp 2 (vhat iv 0 t)) from rfl, ← embS_sub]
      congr 1
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      show (Uv / Nv)⁻¹ * φ t i.val - vFr iv 0 t i / normR (vFr iv 0 t) = Nv * (1 / Uv) * φ t i.val -
        1 / Nv * P14.vFrN iv 0 t i.val
      rw [show normR (vFr iv 0 t) = Nv from rfl, show vFr iv 0 t i = P14.vFrN iv 0 t i.val from rfl]
      field_simp
    rw [e, norm_embSN3 hst, norm_toLp_eq n (fun j => Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / Uv) * φ t j -
      1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * P14.vFrN iv 0 t j)]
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
    have h1 := s3_umul_ge (vnorm (ctxOf iv) L1) (cdDinv iv L1)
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

end G2Num.CertSJ3Y.S10
