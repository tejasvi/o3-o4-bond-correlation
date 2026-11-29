/-
G2S4a.Exact (Phase 3 stage A, §4 T3): the vertical cutoff 2L is exact between cut states. In
⟪I_s', Π_a(x0,x1) Π_b(x1,x2) I_s⟫ the x0-integral and the x2-integral are the theta nets I_(s'0,s0,a)(u,v,x1) and
I_(s'2,s2,b)(u,v,x1) (`integral_theta_Zpq`), and a theta net with Θ = 0 is the zero vector, so the terms with a or b
above 2L vanish between cut states (`vertMat_eq_cut`); Trunc7's tail bounds then give ⟪e_s', T e_s⟫ = vertMat (2L), and
likewise for T_X, T_Y, T_XY. With hRec3_0 (Theta3) the recoupling hypotheses reduce to their parts (i) and (ii).
-/
import G2S4a.Theta3
import G2S4a.VecN3a

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### Fubini with the bottom row outside -/

theorem integral_col_last' (f : Col N → ℝ) (hf : Continuous f) :
    ∫ y, f y ∂(mu3 N) =
      ∫ z, ∫ w, f (Fin.insertNth (2 : Fin 3) w z) ∂(omega N) ∂(Measure.pi fun _ : Fin 2 => omega N) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Sph N) 2
  have hmp : MeasurePreserving e (mu3 N) ((omega N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => omega N) 2
  have hmp' := MeasurePreserving.symm e hmp
  have hint : Integrable (fun p => f (e.symm p)) ((omega N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_compact _ hf)
  rw [← hmp'.integral_comp e.symm.measurableEmbedding f, integral_prod_symm _ hint]
  rfl

theorem insertNth_two_zero (w : Sph N) (z : Fin 2 → Sph N) : (Fin.insertNth (2 : Fin 3) w z : Col N) 0 = z 0 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Sph N) (2 : Fin 3) w z 0
  | rfl

theorem insertNth_two_one (w : Sph N) (z : Fin 2 → Sph N) : (Fin.insertNth (2 : Fin 3) w z : Col N) 1 = z 1 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Sph N) (2 : Fin 3) w z 1
  | rfl

theorem insertNth_two_two (w : Sph N) (z : Fin 2 → Sph N) : (Fin.insertNth (2 : Fin 3) w z : Col N) 2 = w := by
  first
  | exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => Sph N) (2 : Fin 3) w z
  | rfl

theorem cont_zonal_comp {X : Type*} [TopologicalSpace X] (l : ℕ) {f g : X → Sph N} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => zonal N l (f x) (g x) :=
  (continuous_zonal N l).comp (hf.prodMk hg)

/-! ### The recoupling Fubini identity -/

/-- the integrand of ⟪I_s', Π_a Π_b I_s⟫ with the two theta-net vertices u = z 0, v = z 1 written out -/
def phiZ (s s' : Fin 3 → ℕ) (a b : ℕ) (x : Col N) (z : Fin 2 → Sph N) : ℝ :=
  zonal N a (x 0) (x 1) * zonal N b (x 1) (x 2) *
    ((zonal N (s' 0) (x 0) (z 0) * zonal N (s' 1) (x 1) (z 0) * zonal N (s' 2) (x 2) (z 0)) *
      (zonal N (s 0) (x 0) (z 1) * zonal N (s 1) (x 1) (z 1) * zonal N (s 2) (x 2) (z 1)))

theorem continuous_phiZ (s s' : Fin 3 → ℕ) (a b : ℕ) :
    Continuous fun p : Col N × (Fin 2 → Sph N) => phiZ s s' a b p.1 p.2 := by
  have c0 : Continuous fun p : Col N × (Fin 2 → Sph N) => p.1 0 := (continuous_apply 0).comp continuous_fst
  have c1 : Continuous fun p : Col N × (Fin 2 → Sph N) => p.1 1 := (continuous_apply 1).comp continuous_fst
  have c2 : Continuous fun p : Col N × (Fin 2 → Sph N) => p.1 2 := (continuous_apply 2).comp continuous_fst
  have d0 : Continuous fun p : Col N × (Fin 2 → Sph N) => p.2 0 := (continuous_apply 0).comp continuous_snd
  have d1 : Continuous fun p : Col N × (Fin 2 → Sph N) => p.2 1 := (continuous_apply 1).comp continuous_snd
  unfold phiZ
  exact ((cont_zonal_comp a c0 c1).mul (cont_zonal_comp b c1 c2)).mul
    ((((cont_zonal_comp (s' 0) c0 d0).mul (cont_zonal_comp (s' 1) c1 d0)).mul (cont_zonal_comp (s' 2) c2 d0)).mul
      (((cont_zonal_comp (s 0) c0 d1).mul (cont_zonal_comp (s 1) c1 d1)).mul (cont_zonal_comp (s 2) c2 d1)))

/-- the integrand of the right side: two theta nets and the two middle-row zonal functions -/
def rhsZ (s s' : Fin 3 → ℕ) (a b : ℕ) (y : Col N) : ℝ :=
  thetaC N ![s' 0, s 0, a] y * thetaC N ![s' 2, s 2, b] y * (zonal N (s' 1) (y 2) (y 0) * zonal N (s 1) (y 2) (y 1))

theorem continuous_rhsZ (s s' : Fin 3 → ℕ) (a b : ℕ) : Continuous (rhsZ (N := N) s s' a b) := by
  have c0 : Continuous fun y : Col N => y 0 := continuous_apply 0
  have c1 : Continuous fun y : Col N => y 1 := continuous_apply 1
  have c2 : Continuous fun y : Col N => y 2 := continuous_apply 2
  unfold rhsZ
  exact ((thetaC N _).continuous.mul (thetaC N _).continuous).mul
    ((cont_zonal_comp (s' 1) c2 c0).mul (cont_zonal_comp (s 1) c2 c1))

/-- ★ ⟪I_s', Π_a(x0,x1) Π_b(x1,x2) I_s⟫ as an integral over (u, v, x1): the x0- and x2-integrals are theta nets -/
theorem integral_theta_Zpq (s s' : Fin 3 → ℕ) (a b : ℕ) :
    ∫ x, thetaC N s' x * (zonal N a (x 0) (x 1) * zonal N b (x 1) (x 2) * thetaC N s x) ∂(mu3 N) =
      ∫ y, rhsZ s s' a b y ∂(mu3 N) := by
  have L1 : ∀ x : Col N, thetaC N s' x * (zonal N a (x 0) (x 1) * zonal N b (x 1) (x 2) * thetaC N s x) =
      ∫ z, phiZ s s' a b x z ∂(Measure.pi fun _ : Fin 2 => omega N) := by
    intro x
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph N) (μ := fun _ : Fin 2 => omega N)
      (![fun u => zonal N (s' 0) (x 0) u * zonal N (s' 1) (x 1) u * zonal N (s' 2) (x 2) u,
        fun u => zonal N (s 0) (x 0) u * zonal N (s 1) (x 1) u * zonal N (s 2) (x 2) u])
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hprod
    unfold phiZ
    rw [integral_const_mul, hprod, thetaC_apply, thetaC_apply]
    ring
  have L3 : ∀ z : Fin 2 → Sph N, ∫ x, phiZ s s' a b x z ∂(mu3 N) =
      ∫ w, rhsZ s s' a b (Fin.insertNth (2 : Fin 3) w z) ∂(omega N) := by
    intro z
    have hc : Continuous fun x : Col N => phiZ s s' a b x z :=
      (continuous_phiZ s s' a b).comp (continuous_id.prodMk continuous_const)
    rw [integral_col_mid _ hc]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph N) (μ := fun _ : Fin 2 => omega N)
      (![fun u => zonal N (s' 0) (z 0) u * zonal N (s 0) (z 1) u * zonal N a w u,
        fun u => zonal N (s' 2) (z 0) u * zonal N (s 2) (z 1) u * zonal N b w u])
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hprod
    have e1 : ∀ t : Fin 2 → Sph N, phiZ s s' a b (Fin.insertNth (1 : Fin 3) w t) z =
        (zonal N (s' 1) w (z 0) * zonal N (s 1) w (z 1)) *
          ((zonal N (s' 0) (z 0) (t 0) * zonal N (s 0) (z 1) (t 0) * zonal N a w (t 0)) *
            (zonal N (s' 2) (z 0) (t 1) * zonal N (s 2) (z 1) (t 1) * zonal N b w (t 1))) := by
      intro t
      simp only [phiZ, insertNth_one_zero, insertNth_one_one, insertNth_one_two]
      rw [zonal_symm N a (t 0) w, zonal_symm N (s' 0) (t 0) (z 0), zonal_symm N (s' 2) (t 1) (z 0),
        zonal_symm N (s 0) (t 0) (z 1), zonal_symm N (s 2) (t 1) (z 1)]
      ring
    simp only [e1]
    rw [integral_const_mul, hprod]
    simp only [rhsZ, thetaC_apply, insertNth_two_zero, insertNth_two_one, insertNth_two_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hint : Integrable (Function.uncurry (phiZ (N := N) s s' a b))
      ((mu3 N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    integrable_of_continuous_compact _ (continuous_phiZ s s' a b)
  calc ∫ x, thetaC N s' x * (zonal N a (x 0) (x 1) * zonal N b (x 1) (x 2) * thetaC N s x) ∂(mu3 N)
      = ∫ x, ∫ z, phiZ s s' a b x z ∂(Measure.pi fun _ : Fin 2 => omega N) ∂(mu3 N) :=
        integral_congr_ae (Eventually.of_forall L1)
    _ = ∫ z, ∫ x, phiZ s s' a b x z ∂(mu3 N) ∂(Measure.pi fun _ : Fin 2 => omega N) := integral_integral_swap hint
    _ = ∫ z, ∫ w, rhsZ s s' a b (Fin.insertNth (2 : Fin 3) w z) ∂(omega N) ∂(Measure.pi fun _ : Fin 2 => omega N) :=
        integral_congr_ae (Eventually.of_forall L3)
    _ = ∫ y, rhsZ s s' a b y ∂(mu3 N) := (integral_col_last' _ (continuous_rhsZ s s' a b)).symm

/-- ⟪I_s', Π_a Π_b I_s⟫ through the theta nets I_(s'0,s0,a), I_(s'2,s2,b) -/
theorem inner_thetaFn_mop_Zpq {A a b : ℕ} (ha : a ≤ A) (hb : b ≤ A) (s s' : Fin 3 → ℕ) :
    ⟪thetaFn N s', mop (mu3 N) (Zpq N A a b) (thetaFn N s)⟫_ℝ = ∫ y, rhsZ s s' a b y ∂(mu3 N) := by
  rw [thetaFn, thetaFn, mop_toL2, inner_toL2_left, ← integral_theta_Zpq]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 N) (Zpq N A a b * thetaC N s)] with x hx
  rw [hx, ContinuousMap.mul_apply, Zpq_apply N A a b ha hb]

/-- a theta net with Θ = 0 integrates to 0 against every continuous function -/
theorem integral_thetaC_mul_eq_zero (p : Fin 3 → ℕ) (hp : Theta N p = 0) (G : C(Col N, ℝ)) :
    ∫ y, thetaC N p y * G y ∂(mu3 N) = 0 := by
  have h0 : thetaFn N p = 0 := by
    rw [← norm_eq_zero, norm_thetaFn, hp, Real.sqrt_zero]
  have e : ∫ y, thetaC N p y * G y ∂(mu3 N) = ⟪thetaFn N p, toL2 (mu3 N) G⟫_ℝ := by
    rw [thetaFn, inner_toL2_left]
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 N) G] with y hy
    rw [hy]
  rw [e, h0, inner_zero_left]

/-- the middle-row factor as a continuous map -/
def midC (s s' : Fin 3 → ℕ) : C(Col N, ℝ) :=
  ⟨fun y => zonal N (s' 1) (y 2) (y 0) * zonal N (s 1) (y 2) (y 1),
    (cont_zonal_comp (s' 1) (continuous_apply 2) (continuous_apply 0)).mul
      (cont_zonal_comp (s 1) (continuous_apply 2) (continuous_apply 1))⟩

/-- ★ T3: the x0-vertex vanishes when Θ(s'0, s0, a) = 0 -/
theorem inner_thetaFn_mop_Zpq_left {A a b : ℕ} (ha : a ≤ A) (hb : b ≤ A) (s s' : Fin 3 → ℕ)
    (h : Theta N ![s' 0, s 0, a] = 0) : ⟪thetaFn N s', mop (mu3 N) (Zpq N A a b) (thetaFn N s)⟫_ℝ = 0 := by
  rw [inner_thetaFn_mop_Zpq ha hb, ← integral_thetaC_mul_eq_zero _ h (thetaC N ![s' 2, s 2, b] * midC s s')]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rhsZ, midC, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  ring

/-- ★ T3: the x2-vertex vanishes when Θ(s'2, s2, b) = 0 -/
theorem inner_thetaFn_mop_Zpq_right {A a b : ℕ} (ha : a ≤ A) (hb : b ≤ A) (s s' : Fin 3 → ℕ)
    (h : Theta N ![s' 2, s 2, b] = 0) : ⟪thetaFn N s', mop (mu3 N) (Zpq N A a b) (thetaFn N s)⟫_ℝ = 0 := by
  rw [inner_thetaFn_mop_Zpq ha hb, ← integral_thetaC_mul_eq_zero _ h (thetaC N ![s' 0, s 0, a] * midC s s')]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rhsZ, midC, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  ring

/-! ### Θ off the triangle -/

theorem Theta4_eq_zero_of_lt {p q r : ℕ} (h : p + q < r) : Theta 4 ![p, q, r] = 0 := by
  rw [Theta_N4, if_neg]
  rintro ⟨_, _, _, h3⟩
  omega

theorem Theta3_eq_zero_of_lt {p q r : ℕ} (h : p + q < r) : Theta 3 ![p, q, r] = 0 := by
  have hq : G2Num.SixJ.three0Sq p q r = 0 := by
    unfold G2Num.SixJ.three0Sq
    rw [if_neg (by omega)]
  rw [Theta_N3]
  simp [hq]

/-! ### The cutoff 2L is exact -/

theorem norm_eS_le_one (s : Fin 3 → ℕ) : ‖eS N s‖ ≤ 1 := by
  by_cases h : Theta N s = 0
  · rw [eS, h, Real.sqrt_zero, inv_zero, zero_smul, norm_zero]
    exact zero_le_one
  · rw [norm_eS s h]

theorem inner_eS_mop_vertC (A : ℕ) (cA cB : ℕ → ℝ) (s s' : Fin 3 → ℕ) :
    ⟪eS N s', mop (mu3 N) (vertC N A cA cB) (eS N s)⟫_ℝ =
      ∑ p ∈ Finset.range (A + 1), ∑ q ∈ Finset.range (A + 1),
        (cA p * cB q) * ⟪eS N s', mop (mu3 N) (Zpq N A p q) (eS N s)⟫_ℝ := by
  rw [vertC_decomp, mop_sum]
  simp only [mop_sum, mop_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sum, real_inner_smul_right]

/-- the terms with a vertical label above 2L vanish between cut states -/
theorem inner_eS_mop_Zpq_eq_zero (hTh : ∀ p q r : ℕ, p + q < r → Theta N ![p, q, r] = 0) {A a b L : ℕ} (ha : a ≤ A)
    (hb : b ≤ A) {s s' : Fin 3 → ℕ} (hs : s ∈ box L) (hs' : s' ∈ box L) (hab : 2 * L < a ∨ 2 * L < b) :
    ⟪eS N s', mop (mu3 N) (Zpq N A a b) (eS N s)⟫_ℝ = 0 := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_range] at hs hs'
  have h0 := hs 0
  have h2 := hs 2
  have h0' := hs' 0
  have h2' := hs' 2
  rw [eS, eS, map_smul, real_inner_smul_left, real_inner_smul_right]
  rcases hab with h | h
  · rw [inner_thetaFn_mop_Zpq_left ha hb s s' (hTh _ _ _ (by omega))]
    simp
  · rw [inner_thetaFn_mop_Zpq_right ha hb s s' (hTh _ _ _ (by omega))]
    simp

/-- ★ T3: between cut states V_A and V_{2L} have the same matrix for A ≥ 2L -/
theorem vertMat_eq_cut (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hTh : ∀ p q r : ℕ, p + q < r → Theta N ![p, q, r] = 0)
    {L A : ℕ} (hA : 2 * L ≤ A) (cA cB : ℕ → ℝ) {s s' : Fin 3 → ℕ} (hs : s ∈ box L) (hs' : s' ∈ box L) :
    vertMat N J A cA cB s' s = vertMat N J (2 * L) cA cB s' s := by
  rw [vertMat_eqN hN hJ, vertMat_eqN hN hJ, inner_eS_mop_vertC, inner_eS_mop_vertC]
  congr 1
  have hsub : Finset.range (2 * L + 1) ⊆ Finset.range (A + 1) := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢
    omega
  have hz : ∀ p q : ℕ, p ≤ A → q ≤ A → (2 * L < p ∨ 2 * L < q) →
      (cA p * cB q) * ⟪eS N s', mop (mu3 N) (Zpq N A p q) (eS N s)⟫_ℝ = 0 := by
    intro p q hp hq hpq
    rw [inner_eS_mop_Zpq_eq_zero hTh hp hq hs hs' hpq, mul_zero]
  calc ∑ p ∈ Finset.range (A + 1), ∑ q ∈ Finset.range (A + 1),
        (cA p * cB q) * ⟪eS N s', mop (mu3 N) (Zpq N A p q) (eS N s)⟫_ℝ
      = ∑ p ∈ Finset.range (2 * L + 1), ∑ q ∈ Finset.range (A + 1),
          (cA p * cB q) * ⟪eS N s', mop (mu3 N) (Zpq N A p q) (eS N s)⟫_ℝ := by
        refine (Finset.sum_subset hsub fun p hpA hp2 => Finset.sum_eq_zero fun q hq => ?_).symm
        simp only [Finset.mem_range] at hpA hp2 hq
        exact hz p q (by omega) (by omega) (Or.inl (by omega))
    _ = ∑ p ∈ Finset.range (2 * L + 1), ∑ q ∈ Finset.range (2 * L + 1),
          (cA p * cB q) * ⟪eS N s', mop (mu3 N) (Zpq N A p q) (eS N s)⟫_ℝ := by
        refine Finset.sum_congr rfl fun p hp => (Finset.sum_subset hsub fun q hqA hq2 => ?_).symm
        simp only [Finset.mem_range] at hp hqA hq2
        exact hz p q (by omega) (by omega) (Or.inr (by omega))
    _ = ∑ p ∈ Finset.range (2 * L + 1), ∑ q ∈ Finset.range (2 * L + 1),
          (cA p * cB q) * ⟪eS N s', mop (mu3 N) (Zpq N (2 * L) p q) (eS N s)⟫_ℝ := by
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_range] at hp hq
        have e : Zpq N A p q = Zpq N (2 * L) p q := by
          ext x
          rw [Zpq_apply N A p q (by omega) (by omega), Zpq_apply N (2 * L) p q (by omega) (by omega)]
        rw [e]

theorem tsum_ite_range_eq (g : ℕ → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hsum : Summable g) (A : ℕ) :
    (∑' a, if a ∈ Finset.range (A + 1) then 0 else g a) = ∑' k, g (k + (A + 1)) := by
  have hs : Summable fun a => if a ∈ Finset.range (A + 1) then 0 else g a :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> simp [hg0 a]) (fun a => by split_ifs <;> simp [hg0 a]) hsum
  have h1 := hs.sum_add_tsum_nat_add (A + 1)
  rw [Finset.sum_eq_zero (fun i hi => if_pos hi), zero_add] at h1
  rw [← h1]
  congr 1
  funext k
  rw [if_neg (by simp only [Finset.mem_range]; omega)]

theorem tendsto_ktail (hN : 2 ≤ N) (J : ℝ) : Tendsto (ktail N J) atTop (𝓝 0) := by
  have e : ∀ A, ktail N J A = ∑' k, |kConc N (k + (A + 1)) J| * dConc N (k + (A + 1)) := fun A =>
    tsum_ite_range_eq (fun a => |kConc N a J| * dConc N a)
      (fun a => mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le) (summable_kConc_dConc hN J) A
  have ht := (tendsto_sum_nat_add fun a => |kConc N a J| * dConc N a).comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun A => ?_
  rw [e A]
  rfl

theorem tendsto_dktail (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : Tendsto (dktail N J) atTop (𝓝 0) := by
  have e : ∀ A, dktail N J A = ∑' k, |deriv (kConc N (k + (A + 1))) J| * dConc N (k + (A + 1)) := fun A =>
    tsum_ite_range_eq (fun a => |deriv (kConc N a) J| * dConc N a)
      (fun a => mul_nonneg (abs_nonneg _) (dConc_pos_S1 hN a).le) (summable_dk hN hJ) A
  have ht := (tendsto_sum_nat_add fun a => |deriv (kConc N a) J| * dConc N a).comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun A => ?_
  rw [e A]
  rfl

/-- an operator within ε(A) → 0 of K^{1/2} V_A K^{1/2} has the matrix vertMat (2L) between cut states -/
theorem inner_eS_eq_vertMat_of_tail (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J)
    (hTh : ∀ p q r : ℕ, p + q < r → Theta N ![p, q, r] = 0) {L : ℕ} {s s' : Fin 3 → ℕ} (hs : s ∈ box L)
    (hs' : s' ∈ box L) (Op : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (cA cB : ℕ → ℝ) (ε : ℕ → ℝ)
    (hε : ∀ A, ‖Op - Khalf N J ∘L mop (mu3 N) (vertC N A cA cB) ∘L Khalf N J‖ ≤ ε A)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    ⟪eS N s', Op (eS N s)⟫_ℝ = vertMat N J (2 * L) cA cB s' s := by
  have hb : ∀ A, 2 * L ≤ A → |⟪eS N s', Op (eS N s)⟫_ℝ - vertMat N J (2 * L) cA cB s' s| ≤ ε A := by
    intro A hA
    rw [← vertMat_eq_cut hN hJ hTh hA cA cB hs hs', vertMat, ← inner_sub_right, ← ContinuousLinearMap.sub_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖eS N s'‖ * ‖(Op - Khalf N J ∘L mop (mu3 N) (vertC N A cA cB) ∘L Khalf N J) (eS N s)‖
        ≤ 1 * (‖Op - Khalf N J ∘L mop (mu3 N) (vertC N A cA cB) ∘L Khalf N J‖ * 1) := by
          gcongr
          · exact norm_eS_le_one s'
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (norm_eS_le_one s) (norm_nonneg _))
      _ ≤ ε A := by simpa using hε A
  have h0 : |⟪eS N s', Op (eS N s)⟫_ℝ - vertMat N J (2 * L) cA cB s' s| ≤ 0 :=
    ge_of_tendsto hε0 (eventually_atTop.mpr ⟨2 * L, hb⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- the four tail bounds of Trunc7 tend to 0 -/
theorem exact_cut_all (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hTh : ∀ p q r : ℕ, p + q < r → Theta N ![p, q, r] = 0)
    {L : ℕ} {s s' : Fin 3 → ℕ} (hs : s ∈ box L) (hs' : s' ∈ box L) :
    ⟪eS N s', Top N J (eS N s)⟫_ℝ = vertMat N J (2 * L) (fun a => kConc N a J) (fun a => kConc N a J) s' s ∧
    ⟪eS N s', TX N J (eS N s)⟫_ℝ = vertMat N J (2 * L) (fun a => deriv (kConc N a) J) (fun a => kConc N a J) s' s ∧
    ⟪eS N s', TY N J (eS N s)⟫_ℝ = vertMat N J (2 * L) (fun a => kConc N a J) (fun a => deriv (kConc N a) J) s' s ∧
    ⟪eS N s', TXY N J (eS N s)⟫_ℝ =
      vertMat N J (2 * L) (fun a => deriv (kConc N a) J) (fun a => deriv (kConc N a) J) s' s := by
  have ht := tendsto_ktail hN J
  have hdt := tendsto_dktail hN hJ
  have cK : Tendsto (fun _ : ℕ => kConc N 0 J ^ 3) atTop (𝓝 (kConc N 0 J ^ 3)) := tendsto_const_nhds
  have cE : Tendsto (fun _ : ℕ => Real.exp J) atTop (𝓝 (Real.exp J)) := tendsto_const_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine inner_eS_eq_vertMat_of_tail hN hJ hTh hs hs' _ _ _ _ (norm_Top_sub_vert_le hN hJ) ?_
    simpa using cK.mul (ht.mul ((cE.const_mul 2).add ht))
  · refine inner_eS_eq_vertMat_of_tail hN hJ hTh hs hs' _ _ _ _ (norm_TX_sub_vert_le hN hJ) ?_
    simpa using cK.mul ((hdt.mul (cE.add ht)).add (cE.mul ht))
  · refine inner_eS_eq_vertMat_of_tail hN hJ hTh hs hs' _ _ _ _ (norm_TY_sub_vert_le hN hJ) ?_
    simpa using cK.mul ((hdt.mul (cE.add ht)).add (cE.mul ht))
  · refine inner_eS_eq_vertMat_of_tail hN hJ hTh hs hs' _ _ _ _ (norm_TXY_sub_vert_le hN hJ) ?_
    simpa using cK.mul (hdt.mul ((cE.const_mul 2).add hdt))

/-- ★ T3 at N = 4 -/
theorem hRec4_iii_holds (L : ℕ) : hRec4_iii L := by
  intro J hJ s hs s' hs'
  exact exact_cut_all (by norm_num) hJ (fun p q r h => Theta4_eq_zero_of_lt h) (Finset.mem_filter.mp hs).1
    (Finset.mem_filter.mp hs').1

/-- ★ T3 at N = 3 -/
theorem hRec3_iii_holds (L : ℕ) : hRec3_iii L := by
  intro J hJ s hs s' hs'
  exact exact_cut_all (by norm_num) hJ (fun p q r h => Theta3_eq_zero_of_lt h) (Finset.mem_filter.mp hs).1
    (Finset.mem_filter.mp hs').1

/-- ★ with stage A, hRecoupling4 reduces to its parts (i) and (ii) -/
theorem hRecoupling4_of {sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} {L : ℕ} (h1 : hRec4_i L) (h2 : hRec4_ii sixjSq L) :
    hRecoupling4 sixjSq L :=
  (hRecoupling4_iff sixjSq L).mpr ⟨h1, h2, hRec4_iii_holds L⟩

/-- ★ with stage A, hRecoupling3 reduces to its parts (i) and (ii) -/
theorem hRecoupling3_of {sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} {three0 : ℕ → ℕ → ℕ → ℝ} {L : ℕ} (h1 : hRec3_i L)
    (h2 : hRec3_ii sixj three0 L) : hRecoupling3 sixj three0 L :=
  (hRecoupling3_iff sixj three0 L).mpr ⟨hRec3_0_holds L, h1, h2, hRec3_iii_holds L⟩

end G2S4a
