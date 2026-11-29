/-
G2Num.S3S10Vt2 (S10b, the vertical classes, part 2; core 5c, model 4): the core's data for the vertical classes.
(1) The iteration also records, at every step i ≤ II, the range check of ⟨φ_0, x_i⟩ and the ratio nst[i+1] (StepOK2).
(2) The folds afr (min), bxmax and Tqa (max).
(3) The insertion kinds on the cut space: embS (X~_k y) = s P_L Op_k (embS y) for Op = T_X, T_Y (hRecoupling4 (iii)); T_X, T_Y
    preserve H, are symmetric and are bounded by λ_1 on H (M1, KindNorm1).
(4) Real lower bounds of the core's integers alo, d1, dE, nfzv, dvv, geo, yvf.
-/
import G2NumX.S3S10Vt1M
import G2S4a.KindNorm1

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-! ### (1) the iteration: range checks and ratios -/

theorem iterStep_nz {iv : IvData} {s s' : ItSt} {i : ℕ} (h : iterStep iv s i = some s') :
    TM.rangeNZ (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!) = true := by
  unfold iterStep at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · split_ifs at h with hc
    simpa using hc

/-- step i: the range check of ⟨φ_0, x_i⟩ and the ratio nst[i+1] = ⟨φ_0, X~_S x_i⟩ / ⟨φ_0, x_i⟩ -/
def StepOK2 (iv : IvData) (s : ItSt) (i : ℕ) : Prop :=
  TM.rangeNZ (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!) = true ∧
    s.2.2.1[i + 1]! = TM.mul (ctxOf iv)
      (vdot (ctxOf iv) (phi0Of iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!))
      (TM.inv (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!))

theorem fold_spec2 (iv : IvData) (x0 : VT) (n : ℕ) (s : ItSt)
    (h : (List.range' 0 n).foldlM (iterStep iv) ((#[x0], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) = some s) :
    ∀ i < n, StepOK2 iv s i := by
  induction n generalizing s with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have h' := h
    rw [List.range'_1_concat, List.foldlM_append] at h'
    simp only [Nat.zero_add, List.foldlM_cons, List.foldlM_nil] at h'
    obtain ⟨s0, h0, h1⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨hs1, hs2, hs3, hs4, -, -⟩ := fold_spec iv x0 n s0 h0
    have h1' : iterStep iv s0 n = some s := by
      obtain ⟨s1, hs1', hs1''⟩ := Option.bind_eq_some_iff.mp h1
      rw [hs1']; simpa using hs1''
    obtain ⟨qj, hq, e1, e2, e3, e4⟩ := iterStep_some h1'
    have hnz := iterStep_nz h1'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · obtain ⟨f1, f2⟩ := ih s0 h0 i hi
      have g0 : s.1[i]! = s0.1[i]! := by rw [e1, push_get_lt _ _ (by omega)]
      refine ⟨by rw [g0]; exact f1, ?_⟩
      rw [e3, push_get_lt _ _ (by omega), g0]; exact f2
    · rw [hi]
      have g0 : s.1[n]! = s0.1[n]! := by rw [e1, push_get_lt _ _ (by omega)]
      refine ⟨by rw [g0]; exact hnz, ?_⟩
      rw [g0, e3, show n + 1 = s0.2.2.1.size by omega, push_get_eq]

theorem itOf_spec2 {iv : IvData} {s : ItSt} (h : itOf iv = some s) : ∀ i < II + 1, StepOK2 iv s i := by
  unfold itOf at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i s' hs'
      obtain rfl := (Option.some.inj h)
      exact fold_spec2 iv _ (II + 1) s' hs'

/-! ### (2) the folds -/

theorem s3_foldl_min_le_init (g : ℕ → ℤ) : ∀ (l : List ℕ) (a : ℤ), l.foldl (fun a y => min a (g y)) a ≤ a
  | [], _ => le_rfl
  | y :: ys, a => le_trans (s3_foldl_min_le_init g ys (min a (g y))) (min_le_left _ _)

theorem s3_foldl_min_le (g : ℕ → ℤ) : ∀ (l : List ℕ) (a : ℤ) {x : ℕ}, x ∈ l →
    l.foldl (fun a y => min a (g y)) a ≤ g x
  | [], _, _, hx => absurd hx (List.not_mem_nil)
  | y :: ys, a, x, hx => by
    rcases List.mem_cons.mp hx with h | hx'
    · rw [h]; exact le_trans (s3_foldl_min_le_init g ys (min a (g y))) (min_le_right _ _)
    · exact s3_foldl_min_le g ys (min a (g y)) hx'

theorem s3_afr_le (iv : IvData) (s : ItSt) {j : ℕ} (hj : j < II + 1) :
    afrOf iv s ≤ TM.lower (ctxOf iv) s.2.2.1[j + 1]! := by
  unfold afrOf
  rw [arr_range_foldl]
  exact s3_foldl_min_le (fun j => TM.lower (ctxOf iv) s.2.2.1[j + 1]!) _ _ (List.mem_range.mpr hj)

theorem s3_bxmax_ge (iv : IvData) (s : ItSt) {j : ℕ} (hj : j < II + 1) : bxOf iv s j ≤ bxmaxOf iv s := by
  unfold bxmaxOf
  rw [arr_range_foldl]
  exact mem_le_foldl_max (fun j => bxOf iv s j) _ _ (List.mem_range.mpr hj)

theorem s3_foldl2_ge_init (F : ℕ → ℕ → ℤ) (l2 : List ℕ) : ∀ (l1 : List ℕ) (a : ℤ),
    a ≤ l1.foldl (fun a l => l2.foldl (fun a q => max a (F l q)) a) a
  | [], _ => le_rfl
  | z :: zs, a => le_trans (le_foldl_max (fun q => F z q) l2 a) (s3_foldl2_ge_init F l2 zs _)

theorem s3_foldl2_max (F : ℕ → ℕ → ℤ) (l2 : List ℕ) : ∀ (l1 : List ℕ) (a : ℤ) {x y : ℕ}, x ∈ l1 → y ∈ l2 →
    F x y ≤ l1.foldl (fun a l => l2.foldl (fun a q => max a (F l q)) a) a
  | [], _, _, _, hx, _ => absurd hx (List.not_mem_nil)
  | z :: zs, a, x, y, hx, hy => by
    rcases List.mem_cons.mp hx with h | hx'
    · rw [h]; exact le_trans (mem_le_foldl_max (fun q => F z q) l2 a hy) (s3_foldl2_ge_init F l2 zs _)
    · exact s3_foldl2_max F l2 zs _ hx' hy

theorem s3_tqa_ge (iv : IvData) {q : ℕ} (hq : q < 2) :
    vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv 0)).1[q]! +
      umul (umul (lhiOf iv 0) sq2C) (thetaOf iv 0) + 2 * cQsOf iv ≤ TqaOf iv := by
  have hT : TqaOf = fun (iv : IvData) => (List.range' 0 4).foldl (fun a l => (List.range' 0 2).foldl (fun a q =>
      max a (vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv l)).1[q]! +
        umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv)) a) 0 := rfl
  have hT' : TqaOf iv = (List.range' 0 4).foldl (fun a l => (List.range' 0 2).foldl (fun a q =>
      max a (vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv l)).1[q]! +
        umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv)) a) 0 := congrFun hT iv
  rw [hT']
  exact s3_foldl2_max (fun l q => vnorm (ctxOf iv) (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY]
    (vlnOf iv l)).1[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv) _ _ 0
    (List.mem_range'_1.mpr ⟨by norm_num, by norm_num⟩) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-! ### (3) the insertion kinds -/

theorem s3_TX_mem {J : ℝ} (hJ : 0 < J) (y : Lp ℝ 2 (mu3 4)) (hy : y ∈ Hinv 4) : TX 4 J y ∈ Hinv 4 :=
  Khalf_mem (by norm_num) hJ _ (mopIns_mem J (XC 4) XC_rot _ (Khalf_mem (by norm_num) hJ y hy))

theorem s3_TY_mem {J : ℝ} (hJ : 0 < J) (y : Lp ℝ 2 (mu3 4)) (hy : y ∈ Hinv 4) : TY 4 J y ∈ Hinv 4 :=
  Khalf_mem (by norm_num) hJ _ (mopIns_mem J (YC 4) YC_rot _ (Khalf_mem (by norm_num) hJ y hy))

theorem s3_TX_sa {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 4)) : ⟪TX 4 J f, g⟫_ℝ = ⟪f, TX 4 J g⟫_ℝ := by
  have hK := Khalf_isSelfAdjoint (N := 4) (by norm_num) hJ
  have hX : IsSelfAdjoint (XVop 4 J) := mop_isSelfAdjoint (mu3 4) _
  show ⟪Khalf 4 J (XVop 4 J (Khalf 4 J f)), g⟫_ℝ = ⟪f, Khalf 4 J (XVop 4 J (Khalf 4 J g))⟫_ℝ
  rw [inner_map_sa _ hK, inner_map_sa _ hX, inner_map_sa _ hK]

theorem s3_TY_sa {J : ℝ} (hJ : 0 < J) (f g : Lp ℝ 2 (mu3 4)) : ⟪TY 4 J f, g⟫_ℝ = ⟪f, TY 4 J g⟫_ℝ := by
  have hK := Khalf_isSelfAdjoint (N := 4) (by norm_num) hJ
  have hY : IsSelfAdjoint (YVop 4 J) := mop_isSelfAdjoint (mu3 4) _
  show ⟪Khalf 4 J (YVop 4 J (Khalf 4 J f)), g⟫_ℝ = ⟪f, Khalf 4 J (YVop 4 J (Khalf 4 J g))⟫_ℝ
  rw [inner_map_sa _ hK, inner_map_sa _ hY, inner_map_sa _ hK]

/-- an operator that preserves H and has |⟨f, Op g⟩| ≤ λ_1 ‖f‖ ‖g‖ on H is bounded by λ_1 on H -/
theorem s3_norm_le_lam {J : ℝ} (hl : 0 ≤ lam 4 J 1) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (z : Lp ℝ 2 (mu3 4)) (hz : z ∈ Hinv 4) (hOz : Op z ∈ Hinv 4)
    (hM : ∀ f g, f ∈ Hinv 4 → g ∈ Hinv 4 → |⟪f, Op g⟫_ℝ| ≤ lam 4 J 1 * (‖f‖ * ‖g‖)) :
    ‖Op z‖ ≤ lam 4 J 1 * ‖z‖ := by
  have h1 : ‖Op z‖ ^ 2 ≤ lam 4 J 1 * (‖Op z‖ * ‖z‖) := by
    rw [← real_inner_self_eq_norm_sq]; exact le_trans (le_abs_self _) (hM _ _ hOz hz)
  by_cases h0 : ‖Op z‖ = 0
  · rw [h0]; exact mul_nonneg hl (norm_nonneg _)
  · have hpos : 0 < ‖Op z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 : ‖Op z‖ * ‖Op z‖ ≤ (lam 4 J 1 * ‖z‖) * ‖Op z‖ := by nlinarith [h1]
    exact le_of_mul_le_mul_right h2 hpos

/-- the cut operators of the kinds, embedded: embS (X~_k y) = s P_L Op (embS y) when the replay matrix holds Op's entries -/
theorem s3_embS_kfun {iv : IvData} (hC : HypC iv) {t : ℝ} (k : Kind) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hOpH : ∀ y ∈ Hinv 4, Op y ∈ Hinv 4)
    (hent : ∀ i j, MOp4 G2Num.Link.sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA k (J0F iv + t)) (wB k (J0F iv + t)) (stE iv) i j =
      ⟪eS 4 (stE iv i), Op (eS 4 (stE iv j))⟫_ℝ) (φ : ℝ → ℕ → ℝ) :
    embS 4 (stE iv) (vecAt (nSt iv) (fun t j => if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * φ t k'.val else 0) t) =
      sR iv t • PL 4 iv.L (Op (embS 4 (stE iv) (vecAt (nSt iv) φ t))) := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  have e : vecAt (nSt iv) (fun t j => if h : j < nSt iv then
      ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * φ t k'.val else 0) t =
      sR iv t • Matrix.toEuclideanLin (MOp4 G2Num.Link.sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA k (J0F iv + t))
        (wB k (J0F iv + t)) (stE iv)) (vecAt (nSt iv) φ t) := by
    ext j
    rw [PiLp.smul_apply, toEuclideanLin_apply_coord]
    simp only [vecAt, PiLp.toLp_apply, dite_eq_left j.isLt, Xtil, Matrix.smul_apply, smul_eq_mul, sR]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  rw [e, embS_smul, ← PL_op_embS G2Num.Link.sixjSqR (hC.2.2.1 iv.L) hst Op hOpH _ hent]

theorem s3_ent_TX {iv : IvData} (hC : HypC iv) {t : ℝ} (hJ : 0 < J0F iv + t) (i j : Fin (nSt iv)) :
    MOp4 G2Num.Link.sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA Kind.TX (J0F iv + t)) (wB Kind.TX (J0F iv + t)) (stE iv) i j =
      ⟪eS 4 (stE iv i), TX 4 (J0F iv + t) (eS 4 (stE iv j))⟫_ℝ := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [MOp4_eq_vertMat G2Num.Link.sixjSqR (hC.2.2.1 iv.L) hJ hst]
  exact ((hC.2.2.1 iv.L).2.2 (J0F iv + t) hJ (stE iv j) (mem_enum hst j) (stE iv i) (mem_enum hst i)).2.1.symm

theorem s3_ent_TY {iv : IvData} (hC : HypC iv) {t : ℝ} (hJ : 0 < J0F iv + t) (i j : Fin (nSt iv)) :
    MOp4 G2Num.Link.sixjSqR (J0F iv + t) iv.L (2 * iv.L) (wA Kind.TY (J0F iv + t)) (wB Kind.TY (J0F iv + t)) (stE iv) i j =
      ⟪eS 4 (stE iv i), TY 4 (J0F iv + t) (eS 4 (stE iv j))⟫_ℝ := by
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  rw [MOp4_eq_vertMat G2Num.Link.sixjSqR (hC.2.2.1 iv.L) hJ hst]
  exact ((hC.2.2.1 iv.L).2.2 (J0F iv + t) hJ (stE iv j) (mem_enum hst j) (stE iv i) (mem_enum hst i)).2.2.1.symm

/-! ### (4) the core's integers -/

theorem s3_lo_le_of_mem {A : SI} {x : ℝ} (h : A.Mem x) : (A.lo : ℝ) / 2 ^ Q ≤ x := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  rw [div_le_iff₀ hQ]; exact h.1

theorem s3_umul_ge (a b : ℤ) : (a : ℝ) / 2 ^ Q * ((b : ℝ) / 2 ^ Q) ≤ (umul a b : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3eps_umul_ge a b
  have e : (a : ℝ) / 2 ^ Q * ((b : ℝ) / 2 ^ Q) = (a : ℝ) * b / 2 ^ Q / 2 ^ Q := by ring
  rw [e]
  exact div_le_div_of_nonneg_right h hQ.le

theorem s3_sq2_ge' : Real.sqrt 2 ≤ (sq2C : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  rw [le_div_iff₀ hQ]; exact s3eps_sq2C_ge

/-- √2 a' b' ≤ umul (umul sq2C a) b / 2^Q for a, b ≥ 0 (primes: /2^Q) -/
theorem s3_sq2u (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt 2 * ((a : ℝ) / 2 ^ Q) * ((b : ℝ) / 2 ^ Q) ≤ (umul (umul sq2C a) b : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have ha' : (0 : ℝ) ≤ (a : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast ha) hQ.le
  have hb' : (0 : ℝ) ≤ (b : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hb) hQ.le
  have h1 : Real.sqrt 2 * ((a : ℝ) / 2 ^ Q) ≤ (umul sq2C a : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_right s3_sq2_ge' ha') (s3_umul_ge _ _)
  exact le_trans (mul_le_mul_of_nonneg_right h1 hb') (s3_umul_ge _ _)

/-- √2 a' b' c' ≤ umul (umul (umul sq2C a) b) c / 2^Q for a, b, c ≥ 0 -/
theorem s3_sq2u3 (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt 2 * ((a : ℝ) / 2 ^ Q) * ((b : ℝ) / 2 ^ Q) * ((c : ℝ) / 2 ^ Q) ≤
      (umul (umul (umul sq2C a) b) c : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hc' : (0 : ℝ) ≤ (c : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hc) hQ.le
  exact le_trans (mul_le_mul_of_nonneg_right (s3_sq2u a b ha hb) hc') (s3_umul_ge _ _)

/-- the core's Tqa term: √2 l' θ' ≤ umul (umul l sq2C) θ / 2^Q -/
theorem s3_sq2u' (l θ : ℤ) (hl : 0 ≤ l) (hθ : 0 ≤ θ) :
    (l : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q)) ≤ (umul (umul l sq2C) θ : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hl' : (0 : ℝ) ≤ (l : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hl) hQ.le
  have hθ' : (0 : ℝ) ≤ (θ : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hθ) hQ.le
  have h1 : (l : ℝ) / 2 ^ Q * Real.sqrt 2 ≤ (umul l sq2C : ℝ) / 2 ^ Q :=
    le_trans (mul_le_mul_of_nonneg_left s3_sq2_ge' hl') (s3_umul_ge _ _)
  calc (l : ℝ) / 2 ^ Q * (Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q)) = (l : ℝ) / 2 ^ Q * Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) := by
        ring
    _ ≤ (umul l sq2C : ℝ) / 2 ^ Q * ((θ : ℝ) / 2 ^ Q) := mul_le_mul_of_nonneg_right h1 hθ'
    _ ≤ _ := s3_umul_ge _ _

theorem s3_alo_gen (af X Y : ℤ) (hd : 0 < (SI.one + SI.pt Y).lo) :
    ((((SI.pt af - SI.pt X) / (SI.one + SI.pt Y)).lo : ℤ) : ℝ) / 2 ^ Q * (1 + (Y : ℝ) / 2 ^ Q) ≤
      (af : ℝ) / 2 ^ Q - (X : ℝ) / 2 ^ Q := by
  have hmY := SI.mem_add mem_one' (SI.mem_pt Y)
  have hm := SI.mem_div (SI.mem_sub (SI.mem_pt af) (SI.mem_pt X)) hmY (Or.inl hd)
  have h1 := s3_lo_le_of_mem hm
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hpos : 0 < 1 + (Y : ℝ) / 2 ^ Q := by
    have h2 := s3_lo_le_of_mem hmY
    have h3 : (0 : ℝ) < ((SI.one.add (SI.pt Y)).lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd) hQ
    linarith
  calc ((((SI.pt af - SI.pt X) / (SI.one + SI.pt Y)).lo : ℤ) : ℝ) / 2 ^ Q * (1 + (Y : ℝ) / 2 ^ Q) ≤
        ((af : ℝ) / 2 ^ Q - (X : ℝ) / 2 ^ Q) / (1 + (Y : ℝ) / 2 ^ Q) * (1 + (Y : ℝ) / 2 ^ Q) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
    _ = (af : ℝ) / 2 ^ Q - (X : ℝ) / 2 ^ Q := div_mul_cancel₀ _ hpos.ne'

theorem s3_alo_ge {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < (dAlOf iv s data).lo) :
    (aloOf iv s data : ℝ) / 2 ^ Q * (1 + (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data) : ℝ) / 2 ^ Q) ≤
      (afrOf iv s : ℝ) / 2 ^ Q - (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOf iv s data) : ℝ) / 2 ^ Q := by
  have ha : aloOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => ((SI.pt (afrOf iv s) -
      SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOf iv s data))) / dAlOf iv s data).lo := rfl
  have hD : dAlOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data)) := rfl
  have ha1 : aloOf iv s data = ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0))
      (yvfOf iv s data))) / dAlOf iv s data).lo := congrFun (congrFun (congrFun ha iv) s) data
  have hD1 : dAlOf iv s data = SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data)) :=
    congrFun (congrFun (congrFun hD iv) s) data
  rw [ha1, hD1]
  rw [hD1] at hd
  exact s3_alo_gen _ _ _ hd

theorem s3_d1_ge {iv : IvData} {s : ItSt} {data : Array CData} (hk : 0 < kap0Of iv data) :
    (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data : ℝ) / 2 ^ Q) +
      (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤ (d1Of iv s data : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_pt (bxmaxOf iv s)) (SI.mem_pt (kap0Of iv data))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data)).lo from hk))
  have h1 : (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤
      ((SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi : ℝ) / 2 ^ Q := le_hi_of_mem hm
  have h2 := s3_umul_ge (lhiOf iv 0) (dyOf iv s data)
  unfold d1Of
  push_cast
  rw [add_div]
  linarith

theorem s3_dE_ge (iv : IvData) (s : ItSt) (data : Array CData) :
    (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOf iv s data : ℝ) / 2 ^ Q) +
      2 * ((cQsOf iv : ℝ) / 2 ^ Q) * ((yv0Of iv data : ℝ) / 2 ^ Q) ≤ (dEOf iv s data : ℝ) / 2 ^ Q := by
  have h1 := s3_umul_ge (lhiOf iv 0) (dyOf iv s data)
  have h2 := s3_umul_ge (2 * cQsOf iv) (yv0Of iv data)
  unfold dEOf
  push_cast at h2 ⊢
  rw [add_div]
  have e : 2 * ((cQsOf iv : ℝ) / 2 ^ Q) * ((yv0Of iv data : ℝ) / 2 ^ Q) =
      2 * (cQsOf iv : ℝ) / 2 ^ Q * ((yv0Of iv data : ℝ) / 2 ^ Q) := by ring
  linarith

theorem s3_nfzv_gen (L1n LEn eab al am d1 dE : ℤ) (hal : 0 < al) (ham : 0 < am) :
    (dE : ℝ) / 2 ^ Q / ((am : ℝ) / 2 ^ Q) + (LEn : ℝ) / 2 ^ Q * ((d1 : ℝ) / 2 ^ Q) / ((al : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) +
      (dE : ℝ) / 2 ^ Q * ((L1n : ℝ) / 2 ^ Q + (d1 : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) +
      (eab : ℝ) / 2 ^ Q * ((d1 : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) +
      (eab : ℝ) / 2 ^ Q * ((L1n : ℝ) / 2 ^ Q) * ((d1 : ℝ) / 2 ^ Q) * (2 * ((al : ℝ) / 2 ^ Q) + (d1 : ℝ) / 2 ^ Q) /
        ((al : ℝ) / 2 ^ Q) / ((al : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) ≤
    ((SI.pt dE / SI.pt am + SI.pt LEn * SI.pt d1 / SI.pt al / SI.pt am +
      SI.pt dE * (SI.pt L1n + SI.pt d1) / SI.pt am / SI.pt am + SI.pt eab * SI.pt d1 / SI.pt am / SI.pt am +
      SI.pt eab * SI.pt L1n * SI.pt d1 * (SI.smulN 2 (SI.pt al) + SI.pt d1) / SI.pt al / SI.pt al / SI.pt am /
        SI.pt am).hi : ℝ) / 2 ^ Q := by
  have hA : (0 : ℤ) < (SI.pt al).lo := hal
  have hM : (0 : ℤ) < (SI.pt am).lo := ham
  have mA := SI.mem_pt al
  have mM := SI.mem_pt am
  have mD := SI.mem_pt d1
  have mE := SI.mem_pt dE
  have m1 := SI.mem_div mE mM (Or.inl hM)
  have m2 := SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt LEn) mD) mA (Or.inl hA)) mM (Or.inl hM)
  have m3 := SI.mem_div (SI.mem_div (SI.mem_mul mE (SI.mem_add (SI.mem_pt L1n) mD)) mM (Or.inl hM)) mM (Or.inl hM)
  have m4 := SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_pt eab) mD) mM (Or.inl hM)) mM (Or.inl hM)
  have m5 := SI.mem_div (SI.mem_div (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_pt eab)
    (SI.mem_pt L1n)) mD) (SI.mem_add (SI.mem_smulN 2 mA) mD)) mA (Or.inl hA)) mA (Or.inl hA)) mM (Or.inl hM)) mM
    (Or.inl hM)
  have h := le_hi_of_mem (SI.mem_add (SI.mem_add (SI.mem_add (SI.mem_add m1 m2) m3) m4) m5)
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  simp only [s3_si_div, s3_si_mul, s3_si_add]
  exact h

theorem s3_nfzv_ge {iv : IvData} {s : ItSt} {data : Array CData} (hal : 0 < aloOf iv s data) (ham : 0 < amOf iv s data) :
    (dEOf iv s data : ℝ) / 2 ^ Q / ((amOf iv s data : ℝ) / 2 ^ Q) +
      (umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1Of iv s data : ℝ) / 2 ^ Q) / ((aloOf iv s data : ℝ) / 2 ^ Q) /
        ((amOf iv s data : ℝ) / 2 ^ Q) +
      (dEOf iv s data : ℝ) / 2 ^ Q * ((umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q + (d1Of iv s data : ℝ) / 2 ^ Q) /
        ((amOf iv s data : ℝ) / 2 ^ Q) / ((amOf iv s data : ℝ) / 2 ^ Q) +
      (umul (TqaOf iv) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1Of iv s data : ℝ) / 2 ^ Q) / ((amOf iv s data : ℝ) / 2 ^ Q) /
        ((amOf iv s data : ℝ) / 2 ^ Q) +
      (umul (TqaOf iv) (yv0Of iv data) : ℝ) / 2 ^ Q * ((umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q) *
        ((d1Of iv s data : ℝ) / 2 ^ Q) * (2 * ((aloOf iv s data : ℝ) / 2 ^ Q) + (d1Of iv s data : ℝ) / 2 ^ Q) /
        ((aloOf iv s data : ℝ) / 2 ^ Q) / ((aloOf iv s data : ℝ) / 2 ^ Q) / ((amOf iv s data : ℝ) / 2 ^ Q) /
        ((amOf iv s data : ℝ) / 2 ^ Q) ≤ (nfzvOf iv s data : ℝ) / 2 ^ Q := by
  have hn : nfzvOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      (SI.pt (dEOf iv s data) / SI.pt (amOf iv s data) +
        SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1Of iv s data) / SI.pt (aloOf iv s data) /
          SI.pt (amOf iv s data) +
        SI.pt (dEOf iv s data) * (SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) + SI.pt (d1Of iv s data)) /
          SI.pt (amOf iv s data) / SI.pt (amOf iv s data) +
        SI.pt (umul (TqaOf iv) (yv0Of iv data)) * SI.pt (d1Of iv s data) / SI.pt (amOf iv s data) /
          SI.pt (amOf iv s data) +
        SI.pt (umul (TqaOf iv) (yv0Of iv data)) * SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1Of iv s data) *
          (SI.smulN 2 (SI.pt (aloOf iv s data)) + SI.pt (d1Of iv s data)) / SI.pt (aloOf iv s data) /
          SI.pt (aloOf iv s data) / SI.pt (amOf iv s data) / SI.pt (amOf iv s data)).hi := rfl
  have hn' := congrFun (congrFun (congrFun hn iv) s) data
  beta_reduce at hn'
  rw [hn']
  exact s3_nfzv_gen _ _ _ _ _ _ _ hal ham

theorem s3_dvv_gen (L1n LEn al am d1 dE : ℤ) (hal : 0 < al) (ham : 0 < am) :
    ((d1 : ℝ) / 2 ^ Q + (L1n : ℝ) / 2 ^ Q * ((d1 : ℝ) / 2 ^ Q) / ((al : ℝ) / 2 ^ Q)) / ((am : ℝ) / 2 ^ Q) ≤
        ((((SI.pt d1 + SI.pt L1n * SI.pt d1 / SI.pt al) / SI.pt am).hi : ℤ) : ℝ) / 2 ^ Q ∧
      ((dE : ℝ) / 2 ^ Q + (LEn : ℝ) / 2 ^ Q * ((d1 : ℝ) / 2 ^ Q) / ((al : ℝ) / 2 ^ Q)) / ((am : ℝ) / 2 ^ Q) ≤
        ((((SI.pt dE + SI.pt LEn * SI.pt d1 / SI.pt al) / SI.pt am).hi : ℤ) : ℝ) / 2 ^ Q := by
  have hA : (0 : ℤ) < (SI.pt al).lo := hal
  have hM : (0 : ℤ) < (SI.pt am).lo := ham
  exact ⟨le_hi_of_mem (SI.mem_div (SI.mem_add (SI.mem_pt d1) (SI.mem_div (SI.mem_mul (SI.mem_pt L1n) (SI.mem_pt d1))
      (SI.mem_pt al) (Or.inl hA))) (SI.mem_pt am) (Or.inl hM)),
    le_hi_of_mem (SI.mem_div (SI.mem_add (SI.mem_pt dE) (SI.mem_div (SI.mem_mul (SI.mem_pt LEn) (SI.mem_pt d1))
      (SI.mem_pt al) (Or.inl hA))) (SI.mem_pt am) (Or.inl hM))⟩

theorem s3_dvv_ge {iv : IvData} {s : ItSt} {data : Array CData} (hal : 0 < aloOf iv s data) (ham : 0 < amOf iv s data) :
    ∃ a b : ℤ, dvvOf iv s data = (a, b) ∧
      ((d1Of iv s data : ℝ) / 2 ^ Q + (umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1Of iv s data : ℝ) / 2 ^ Q) /
        ((aloOf iv s data : ℝ) / 2 ^ Q)) / ((amOf iv s data : ℝ) / 2 ^ Q) ≤ (a : ℝ) / 2 ^ Q ∧
      ((dEOf iv s data : ℝ) / 2 ^ Q + (umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1Of iv s data : ℝ) / 2 ^ Q) /
        ((aloOf iv s data : ℝ) / 2 ^ Q)) / ((amOf iv s data : ℝ) / 2 ^ Q) ≤ (b : ℝ) / 2 ^ Q := by
  have hv : dvvOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      (((SI.pt (d1Of iv s data) + SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1Of iv s data) /
          SI.pt (aloOf iv s data)) / SI.pt (amOf iv s data)).hi,
        ((SI.pt (dEOf iv s data) + SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1Of iv s data) /
          SI.pt (aloOf iv s data)) / SI.pt (amOf iv s data)).hi) := rfl
  have hv' := congrFun (congrFun (congrFun hv iv) s) data
  beta_reduce at hv'
  exact ⟨_, _, hv', s3_dvv_gen _ _ _ _ _ _ hal ham⟩

theorem s3_geo_gen (e R dn th : ℤ) (hd : 0 < dn) :
    2 * (1 + (e : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((e : ℝ) / 2 ^ Q) / ((dn : ℝ) / 2 ^ Q) + (th : ℝ) / 2 ^ Q ≤
      ((SI.smulN 2 (SI.one + SI.pt e) * SI.pt R * SI.pt e / SI.pt dn + SI.pt th).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_add (SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_smulN 2 (SI.mem_add mem_one' (SI.mem_pt e)))
    (SI.mem_pt R)) (SI.mem_pt e)) (SI.mem_pt dn) (Or.inl (show (0 : ℤ) < (SI.pt dn).lo from hd))) (SI.mem_pt th)
  have h := le_hi_of_mem hm
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h
  exact h

theorem s3_geo_ge {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < deneOf iv s data) (i : ℕ) :
    2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) * ((r21POf iv i : ℝ) / 2 ^ Q) * ((eps0fOf iv s data : ℝ) / 2 ^ Q) /
        ((deneOf iv s data : ℝ) / 2 ^ Q) + (thtr0Of iv : ℝ) / 2 ^ Q ≤ (geoOf iv s data i : ℝ) / 2 ^ Q := by
  have hg : geoOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) =>
      (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOf iv s data) /
        SI.pt (deneOf iv s data) + SI.pt (thtr0Of iv)).hi := rfl
  have hg' := congrFun (congrFun (congrFun (congrFun hg iv) s) data) i
  beta_reduce at hg'
  rw [hg']
  exact s3_geo_gen _ _ _ _ hd

theorem s3_thtr0_nonneg {iv : IvData} (hth : 0 ≤ thTrOf iv 0) (hlo : 0 < (SI.one - SI.pt (thTrOf iv 0)).lo) :
    (0 : ℝ) ≤ (thtr0Of iv : ℝ) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have ht : thtr0Of = fun (iv : IvData) => (SI.pt (thTrOf iv 0) / (SI.one - SI.pt (thTrOf iv 0))).hi := rfl
  have hm1 := SI.mem_sub mem_one' (SI.mem_pt (thTrOf iv 0))
  have hm := SI.mem_div (SI.mem_pt (thTrOf iv 0)) hm1 (Or.inl hlo)
  have h1 := le_hi_of_mem hm
  have h2 := s3_lo_le_of_mem hm1
  have hpos : 0 < 1 - (thTrOf iv 0 : ℝ) / 2 ^ Q := lt_of_lt_of_le (div_pos (by exact_mod_cast hlo) hQ) h2
  have h3 : 0 ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q / (1 - (thTrOf iv 0 : ℝ) / 2 ^ Q) :=
    div_nonneg (div_nonneg (by exact_mod_cast hth) hQ.le) hpos.le
  have ht' : thtr0Of iv = (SI.pt (thTrOf iv 0) / (SI.one - SI.pt (thTrOf iv 0))).hi := congrFun ht iv
  rw [ht']
  have h4 := le_trans h3 h1
  have h5 := mul_nonneg h4 hQ.le
  rwa [div_mul_cancel₀ _ hQ.ne'] at h5

end G2Num.Cert5c
