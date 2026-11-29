/-
G2S4a.Hub3 (Phase 3 stage D, §3, D7): the hub expansion at N = 3, as G2S4a.Hub at N = 4 (every
statement and proof of Hub with S² in place of S³): the vertical matrix element ⟪I_s', Π_a(x0,x1) Π_b(x1,x2) I_s⟫ is the
integral of G Ψ; the product formula on S² (ZProd3) in the variable y2 makes G = Σ_g P_{h_g} Δ, and multiplicity one at
N = 3 (MO3) makes each hub term ⟪I_h, Ψ⟫ ⟪Δ, I_h⟫ / Θ_h, a product of two tetrahedra at N = 3.
-/
import G2S4a.ZProd3

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

theorem three0Sq_swap23 (p q r : ℕ) : G2Num.SixJ.three0Sq p q r = G2Num.SixJ.three0Sq p r q := by
  unfold G2Num.SixJ.three0Sq
  rw [show p + r + q = p + q + r by ring]
  by_cases h : (p + q + r) % 2 = 0 ∧ p ≤ q + r ∧ q ≤ p + r ∧ r ≤ p + q
  · rw [if_pos h, if_pos ⟨h.1, by omega, by omega, by omega⟩]
    ring
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by omega, by omega, by omega⟩)]

theorem Theta3_swap12 (p q r : ℕ) : Theta 3 ![p, q, r] = Theta 3 ![p, r, q] := by
  rw [Theta_N3, Theta_N3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [three0Sq_swap23]
  ring

/-! ### Rearranging product integrals -/

theorem insertNth3_three_zero (u : Sph 3) (y : Fin 3 → Sph 3) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 3) 0 = y 0 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => Sph 3) (3 : Fin 4) u y 0
  | rfl

theorem insertNth3_three_one (u : Sph 3) (y : Fin 3 → Sph 3) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 3) 1 = y 1 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => Sph 3) (3 : Fin 4) u y 1
  | rfl

theorem insertNth3_three_two (u : Sph 3) (y : Fin 3 → Sph 3) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 3) 2 = y 2 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => Sph 3) (3 : Fin 4) u y 2
  | rfl

theorem insertNth3_three_three (u : Sph 3) (y : Fin 3 → Sph 3) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 3) 3 = u := by
  first
  | exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => Sph 3) (3 : Fin 4) u y
  | rfl

/-- ∫ over four points = ∫ over three, then the fourth -/
theorem integral_fin4_split3 (T : (Fin 4 → Sph 3) → ℝ) (hT : Continuous T) :
    ∫ x, T x ∂(freeMeasure 3 (Fin 4)) = ∫ y, ∫ u, T (Fin.insertNth (3 : Fin 4) u y) ∂(omega 3) ∂(mu3 3) := by
  have h4 := omega_isProbabilityMeasure 3 (by norm_num)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Sph 3) 3
  have hmp : MeasurePreserving e (freeMeasure 3 (Fin 4)) ((omega 3).prod (Measure.pi fun _ : Fin 3 => omega 3)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 4 => omega 3) 3
  have hmp' := MeasurePreserving.symm e hmp
  have hint : Integrable (fun p => T (e.symm p)) ((omega 3).prod (Measure.pi fun _ : Fin 3 => omega 3)) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_compact _ hT)
  rw [← hmp'.integral_comp e.symm.measurableEmbedding T, integral_prod_symm _ hint]
  rfl

/-- ∫ over Col × (Fin 2 → Sph) as one integral over Fin 3 ⊕ Fin 2 → Sph -/
theorem integral_col_pair3 (F : Col 3 × (Fin 2 → Sph 3) → ℝ) (hF : Continuous F) :
    ∫ x, ∫ p, F (x, p) ∂(Measure.pi fun _ : Fin 2 => omega 3) ∂(mu3 3) =
      ∫ t, F (fun i => t (Sum.inl i), fun j => t (Sum.inr j)) ∂(Measure.pi fun _ : Fin 3 ⊕ Fin 2 => omega 3) := by
  have h4 := omega_isProbabilityMeasure 3 (by norm_num)
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin 3 ⊕ Fin 2 => Sph 3) (fun _ => omega 3)
  rw [← integral_prod F (integrable_of_continuous_compact _ hF),
    show mu3 3 = Measure.pi fun _ : Fin 3 => omega 3 from rfl,
    ← hmp.integral_comp (MeasurableEquiv.sumPiEquivProdPi _).measurableEmbedding F]
  rfl

/-! ### The triangle functions -/

theorem cont_zij3 (l : ℕ) (i j : Fin 3) : Continuous fun y : Col 3 => zonal 3 l (y i) (y j) :=
  cont_zonal_comp l (continuous_apply i) (continuous_apply j)

/-- Δ(y) = Π_{s0}(y0,y1) Π_a(y0,y2) Π_{s1}(y1,y2), rows y = (x0, w, v) -/
def triA3 (a : ℕ) (s : Fin 3 → ℕ) : C(Col 3, ℝ) :=
  ⟨fun y => zonal 3 (s 0) (y 0) (y 1) * zonal 3 a (y 0) (y 2) * zonal 3 (s 1) (y 1) (y 2),
    ((cont_zij3 (s 0) 0 1).mul (cont_zij3 a 0 2)).mul (cont_zij3 (s 1) 1 2)⟩

/-- Ψ(z) = Π_{s'2}(z0,z1) Π_b(z1,z2) Π_{s'1}(z0,z2), rows z = (w', x2, x1) -/
def triB3 (b : ℕ) (s' : Fin 3 → ℕ) : C(Col 3, ℝ) :=
  ⟨fun z => zonal 3 (s' 2) (z 0) (z 1) * zonal 3 b (z 1) (z 2) * zonal 3 (s' 1) (z 0) (z 2),
    ((cont_zij3 (s' 2) 0 1).mul (cont_zij3 b 1 2)).mul (cont_zij3 (s' 1) 0 2)⟩

theorem triA3_apply (a : ℕ) (s : Fin 3 → ℕ) (y : Col 3) :
    triA3 a s y = zonal 3 (s 0) (y 0) (y 1) * zonal 3 a (y 0) (y 2) * zonal 3 (s 1) (y 1) (y 2) := rfl

theorem triB3_apply (b : ℕ) (s' : Fin 3 → ℕ) (z : Col 3) :
    triB3 b s' z = zonal 3 (s' 2) (z 0) (z 1) * zonal 3 b (z 1) (z 2) * zonal 3 (s' 1) (z 0) (z 2) := rfl

theorem triB3_rot (b : ℕ) (s' : Fin 3 → ℕ) (A : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : Col 3) :
    triB3 b s' (rotC A z) = triB3 b s' z := by
  show zonal 3 (s' 2) (rotS A (z 0)) (rotS A (z 1)) * zonal 3 b (rotS A (z 1)) (rotS A (z 2)) *
    zonal 3 (s' 1) (rotS A (z 0)) (rotS A (z 2)) = _
  rw [zonal_rotS, zonal_rotS, zonal_rotS]
  rfl

theorem toL2_triB3_mem (b : ℕ) (s' : Fin 3 → ℕ) : toL2 (mu3 3) (triB3 b s') ∈ Hinv 3 := by
  have h := mop_mem_Hinv (triB3 b s') (fun A x => triB3_rot b s' A x) (one 3) one_mem_Hinv
  rwa [one, mop_toL2, mul_one] at h

theorem inner_toL2_toL2_3 (f g : C(Col 3, ℝ)) :
    ⟪toL2 (mu3 3) f, toL2 (mu3 3) g⟫_ℝ = ∫ x, f x * g x ∂(mu3 3) := by
  rw [inner_toL2_left]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 3) g] with x hx
  rw [hx]

/-! ### One hub term -/

/-- ⟪Δ, P_h Ψ⟫ = ⟪I_h, Ψ⟫ ⟪Δ, I_h⟫ / Θ_h (multiplicity one) -/
theorem inner_triA3_PiS_triB3 (a b : ℕ) (s s' h : Fin 3 → ℕ) :
    ⟪toL2 (mu3 3) (triA3 a s), PiS 3 h (toL2 (mu3 3) (triB3 b s'))⟫_ℝ =
      (∫ z, thetaC 3 h z * triB3 b s' z ∂(mu3 3)) * (∫ y, triA3 a s y * thetaC 3 h y ∂(mu3 3)) / Theta 3 h := by
  have hv : PiS 3 h (toL2 (mu3 3) (triB3 b s')) ∈ Hinv 3 := PiS_mem_Hinv h (toL2_triB3_mem b s')
  have hPv : PiS 3 h (PiS 3 h (toL2 (mu3 3) (triB3 b s'))) = PiS 3 h (toL2 (mu3 3) (triB3 b s')) :=
    PiS_idem (by norm_num) h _
  have hMO := MO3 h hv hPv
  have h1 : ⟪eS 3 h, PiS 3 h (toL2 (mu3 3) (triB3 b s'))⟫_ℝ = ⟪eS 3 h, toL2 (mu3 3) (triB3 b s')⟫_ℝ := by
    rw [← sa_inner _ (PiS_isSelfAdjoint h), PiS_eS (by norm_num)]
  rw [hMO, real_inner_smul_right, h1, eS, real_inner_smul_left, real_inner_smul_right, thetaFn, inner_toL2_toL2_3,
    inner_toL2_toL2_3]
  have hΘ : 0 ≤ Theta 3 h := by unfold Theta; positivity
  have hs : (Real.sqrt (Theta 3 h))⁻¹ * (Real.sqrt (Theta 3 h))⁻¹ = (Theta 3 h)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hΘ]
  rw [div_eq_mul_inv, ← hs]
  ring

/-- ⟪Δ, I_h⟫ is the tetrahedron tet a s0 s'0 s2 g s1 -/
theorem integral_triA3_thetaC (a : ℕ) (s s' : Fin 3 → ℕ) (g : ℕ) :
    ∫ y, triA3 a s y * thetaC 3 ![s' 0, s 2, g] y ∂(mu3 3) = tet 3 a (s 0) (s' 0) (s 2) g (s 1) := by
  have h4 := omega_isProbabilityMeasure 3 (by norm_num)
  set T : (Fin 4 → Sph 3) → ℝ := fun x => zonal 3 a (x 0) (x 1) * zonal 3 (s 0) (x 0) (x 2) *
    zonal 3 (s' 0) (x 0) (x 3) * zonal 3 (s 2) (x 2) (x 3) * zonal 3 g (x 1) (x 3) * zonal 3 (s 1) (x 1) (x 2) with hT
  have hTc : Continuous T := by
    have c := fun (l : ℕ) (i j : Fin 4) => cont_zonal_comp (N := 3) l (continuous_apply (A := fun _ : Fin 4 => Sph 3) i)
      (continuous_apply (A := fun _ : Fin 4 => Sph 3) j)
    exact (((((c a 0 1).mul (c (s 0) 0 2)).mul (c (s' 0) 0 3)).mul (c (s 2) 2 3)).mul (c g 1 3)).mul (c (s 1) 1 2)
  have htet : tet 3 a (s 0) (s' 0) (s 2) g (s 1) = ∫ x, T x ∂(freeMeasure 3 (Fin 4)) := rfl
  rw [htet, integral_fin4_split3 T hTc]
  -- swap the rows 1 and 2 of y
  have hsw : ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u y) ∂(omega 3)) ∂(Measure.pi fun _ : Fin 3 => omega 3) =
      ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u (fun i => y (Equiv.swap (1 : Fin 3) 2 i))) ∂(omega 3))
        ∂(Measure.pi fun _ : Fin 3 => omega 3) := integral_pi_permN 3 (Equiv.swap (1 : Fin 3) 2) _
  rw [show (mu3 3) = Measure.pi fun _ : Fin 3 => omega 3 from rfl, hsw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have e1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have e2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  simp only [thetaC_apply, triA3_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hT, insertNth3_three_zero, insertNth3_three_one, insertNth3_three_two, insertNth3_three_three, e0, e1, e2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [zonal_symm 3 (s 1) (y 2) (y 1)]
  ring

/-- ⟪I_h, Ψ⟫ is the tetrahedron tet b s'1 g s'0 s2 s'2 -/
theorem integral_thetaC_triB3 (b : ℕ) (s s' : Fin 3 → ℕ) (g : ℕ) :
    ∫ z, thetaC 3 ![s' 0, s 2, g] z * triB3 b s' z ∂(mu3 3) = tet 3 b (s' 1) g (s' 0) (s 2) (s' 2) := by
  have h4 := omega_isProbabilityMeasure 3 (by norm_num)
  set T : (Fin 4 → Sph 3) → ℝ := fun x => zonal 3 b (x 0) (x 1) * zonal 3 (s' 1) (x 0) (x 2) *
    zonal 3 g (x 0) (x 3) * zonal 3 (s' 0) (x 2) (x 3) * zonal 3 (s 2) (x 1) (x 3) * zonal 3 (s' 2) (x 1) (x 2) with hT
  have hTc : Continuous T := by
    have c := fun (l : ℕ) (i j : Fin 4) => cont_zonal_comp (N := 3) l (continuous_apply (A := fun _ : Fin 4 => Sph 3) i)
      (continuous_apply (A := fun _ : Fin 4 => Sph 3) j)
    exact (((((c b 0 1).mul (c (s' 1) 0 2)).mul (c g 0 3)).mul (c (s' 0) 2 3)).mul (c (s 2) 1 3)).mul (c (s' 2) 1 2)
  have htet : tet 3 b (s' 1) g (s' 0) (s 2) (s' 2) = ∫ x, T x ∂(freeMeasure 3 (Fin 4)) := rfl
  rw [htet, integral_fin4_split3 T hTc]
  -- reverse the rows of z
  have hsw : ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u y) ∂(omega 3)) ∂(Measure.pi fun _ : Fin 3 => omega 3) =
      ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u (fun i => y (Equiv.swap (0 : Fin 3) 2 i))) ∂(omega 3))
        ∂(Measure.pi fun _ : Fin 3 => omega 3) := integral_pi_permN 3 (Equiv.swap (0 : Fin 3) 2) _
  rw [show (mu3 3) = Measure.pi fun _ : Fin 3 => omega 3 from rfl, hsw]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have e1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have e2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  simp only [thetaC_apply, triB3_apply]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hT, insertNth3_three_zero, insertNth3_three_one, insertNth3_three_two, insertNth3_three_three, e0, e1, e2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [zonal_symm 3 b (z 2) (z 1), zonal_symm 3 (s' 1) (z 2) (z 0), zonal_symm 3 (s' 2) (z 1) (z 0)]
  ring

/-! ### The sum over the hubs -/

/-- G(z) = ∫ Π_{s'0}(z0,q0) Π_{s2}(z1,q1) Π_{s0}(q0,q1) Π_a(q0,z2) Π_{s1}(q1,z2) dq -/
def Gint3 (a : ℕ) (s s' : Fin 3 → ℕ) (z : Col 3) (q : Fin 2 → Sph 3) : ℝ :=
  zonal 3 (s' 0) (z 0) (q 0) * zonal 3 (s 2) (z 1) (q 1) * zonal 3 (s 0) (q 0) (q 1) *
    (zonal 3 a (q 0) (z 2) * zonal 3 (s 1) (q 1) (z 2))

theorem continuous_Gint3 (a : ℕ) (s s' : Fin 3 → ℕ) :
    Continuous fun p : Col 3 × (Fin 2 → Sph 3) => Gint3 a s s' p.1 p.2 := by
  have cz : ∀ i : Fin 3, Continuous fun p : Col 3 × (Fin 2 → Sph 3) => p.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cq : ∀ j : Fin 2, Continuous fun p : Col 3 × (Fin 2 → Sph 3) => p.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  exact (((cont_zonal_comp _ (cz 0) (cq 0)).mul (cont_zonal_comp _ (cz 1) (cq 1))).mul
    (cont_zonal_comp _ (cq 0) (cq 1))).mul ((cont_zonal_comp _ (cq 0) (cz 2)).mul (cont_zonal_comp _ (cq 1) (cz 2)))

def GC3 (a : ℕ) (s s' : Fin 3 → ℕ) : C(Col 3, ℝ) :=
  ⟨fun z => ∫ q, Gint3 a s s' z q ∂(Measure.pi fun _ : Fin 2 => omega 3), by
    have h4 := omega_isProbabilityMeasure 3 (by norm_num)
    have h := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : Fin 2 => omega 3)
      (f := fun (z : Col 3) (q : Fin 2 → Sph 3) => Gint3 a s s' z q) (continuous_Gint3 a s s') isCompact_univ
    simpa only [Measure.restrict_univ] using h⟩

theorem GC3_apply (a : ℕ) (s s' : Fin 3 → ℕ) (z : Col 3) :
    GC3 a s s' z = ∫ q, Gint3 a s s' z q ∂(Measure.pi fun _ : Fin 2 => omega 3) := rfl

/-- Σ_g P_{(s'0, s2, g)} Δ = G (the product formula in y2) -/
theorem sum_PiS_triA3 (a : ℕ) (s s' : Fin 3 → ℕ) :
    ∑ g ∈ Finset.range (a + s 1 + 1), PiS 3 ![s' 0, s 2, g] (toL2 (mu3 3) (triA3 a s)) = toL2 (mu3 3) (GC3 a s s') := by
  have h4 := omega_isProbabilityMeasure 3 (by norm_num)
  simp only [PiS, kop_apply, ← map_sum]
  congr 1
  ext z
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  simp only [kint_apply]
  have hae : ∀ g : ℕ, ∫ y, zonalSC 3 ![s' 0, s 2, g] (z, y) * (toL2 (mu3 3) (triA3 a s)) y ∂(mu3 3) =
      ∫ y, zonalSC 3 ![s' 0, s 2, g] (z, y) * triA3 a s y ∂(mu3 3) := by
    intro g
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 3) (triA3 a s)] with y hy
    rw [hy]
  simp only [hae]
  have hc : ∀ g : ℕ, Continuous fun y : Col 3 => zonalSC 3 ![s' 0, s 2, g] (z, y) * triA3 a s y := fun g =>
    ((zonalSC 3 _).continuous.comp (continuous_const.prodMk continuous_id)).mul (triA3 a s).continuous
  rw [← integral_finsetSum _ fun g _ => integrable_of_continuous_compact _ (hc g)]
  have hcs : Continuous fun y : Col 3 => ∑ g ∈ Finset.range (a + s 1 + 1),
      zonalSC 3 ![s' 0, s 2, g] (z, y) * triA3 a s y := continuous_finsetSum _ fun g _ => hc g
  rw [integral_col_last' _ hcs, GC3_apply]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have e : ∀ (g : ℕ) (v : Sph 3), zonalSC 3 ![s' 0, s 2, g] (z, Fin.insertNth (2 : Fin 3) v q) *
      triA3 a s (Fin.insertNth (2 : Fin 3) v q) =
      (zonal 3 (s' 0) (z 0) (q 0) * zonal 3 (s 2) (z 1) (q 1) * zonal 3 (s 0) (q 0) (q 1)) *
        (zonal 3 g (z 2) v * (zonal 3 a (q 0) v * zonal 3 (s 1) (q 1) v)) := by
    intro g v
    simp only [zonalSC, ContinuousMap.coe_mk, Fin.prod_univ_three, triA3_apply, insertNth_two_zero,
      insertNth_two_one, insertNth_two_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [e]
  have hcv : ∀ g : ℕ, Continuous fun v : Sph 3 =>
      (zonal 3 (s' 0) (z 0) (q 0) * zonal 3 (s 2) (z 1) (q 1) * zonal 3 (s 0) (q 0) (q 1)) *
        (zonal 3 g (z 2) v * (zonal 3 a (q 0) v * zonal 3 (s 1) (q 1) v)) := fun g =>
    continuous_const.mul ((continuous_zonal_right 3 g (z 2)).mul
      ((continuous_zonal_right 3 a (q 0)).mul (continuous_zonal_right 3 (s 1) (q 1))))
  rw [integral_finsetSum _ fun g _ => integrable_of_continuous_compact _ (hcv g)]
  simp only [integral_const_mul]
  rw [← Finset.mul_sum, ← zonal3_mul_expand a (s 1) (q 0) (q 1) (z 2)]
  rfl

/-- ⟪I_s', Π_a Π_b I_s⟫ = ∫ G Ψ -/
theorem integral_theta_Zpq_eq_GC3 (a b : ℕ) (s s' : Fin 3 → ℕ) :
    ∫ x, thetaC 3 s' x * (zonal 3 a (x 0) (x 1) * zonal 3 b (x 1) (x 2) * thetaC 3 s x) ∂(mu3 3) =
      ∫ z, GC3 a s s' z * triB3 b s' z ∂(mu3 3) := by
  have h4 := omega_isProbabilityMeasure 3 (by norm_num)
  have L1 : ∀ x : Col 3, thetaC 3 s' x * (zonal 3 a (x 0) (x 1) * zonal 3 b (x 1) (x 2) * thetaC 3 s x) =
      ∫ p, phiZ s s' a b x p ∂(Measure.pi fun _ : Fin 2 => omega 3) := by
    intro x
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph 3) (μ := fun _ : Fin 2 => omega 3)
      (![fun u => zonal 3 (s' 0) (x 0) u * zonal 3 (s' 1) (x 1) u * zonal 3 (s' 2) (x 2) u,
        fun u => zonal 3 (s 0) (x 0) u * zonal 3 (s 1) (x 1) u * zonal 3 (s 2) (x 2) u])
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hprod
    unfold phiZ
    rw [integral_const_mul, hprod, thetaC_apply, thetaC_apply]
    ring
  have L2 : ∀ z : Col 3, GC3 a s s' z * triB3 b s' z =
      ∫ q, Gint3 a s s' z q * triB3 b s' z ∂(Measure.pi fun _ : Fin 2 => omega 3) := by
    intro z
    rw [GC3_apply, integral_mul_const]
  rw [integral_congr_ae (Eventually.of_forall L1), integral_congr_ae (Eventually.of_forall L2)]
  have hc1 : Continuous fun p : Col 3 × (Fin 2 → Sph 3) => phiZ s s' a b p.1 p.2 := continuous_phiZ s s' a b
  have hc2 : Continuous fun p : Col 3 × (Fin 2 → Sph 3) => Gint3 a s s' p.1 p.2 * triB3 b s' p.1 :=
    (continuous_Gint3 a s s').mul ((triB3 b s').continuous.comp continuous_fst)
  rw [integral_col_pair3 (fun p => phiZ s s' a b p.1 p.2) hc1,
    integral_col_pair3 (fun p => Gint3 a s s' p.1 p.2 * triB3 b s' p.1) hc2]
  -- the coordinate change (x0,x1,x2,w',w) ↦ ((w',x2,x1),(x0,w))
  let τ : (Fin 3 ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 2) :=
    (Equiv.swap (Sum.inl 0) (Sum.inr 0)).trans (Equiv.swap (Sum.inl 1) (Sum.inl 2))
  rw [integral_pi_permN 3 τ (fun t => Gint3 a s s' (fun i => t (Sum.inl i)) (fun j => t (Sum.inr j)) *
    triB3 b s' (fun i => t (Sum.inl i)))]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have t0 : τ (Sum.inl 0) = Sum.inr 0 := by decide
  have t1 : τ (Sum.inl 1) = Sum.inl 2 := by decide
  have t2 : τ (Sum.inl 2) = Sum.inl 1 := by decide
  have t3 : τ (Sum.inr 0) = Sum.inl 0 := by decide
  have t4 : τ (Sum.inr 1) = Sum.inr 1 := by decide
  simp only [phiZ, Gint3, triB3_apply, t0, t1, t2, t3, t4]
  rw [zonal_symm 3 b (t (Sum.inl 2)) (t (Sum.inl 1)), zonal_symm 3 (s' 0) (t (Sum.inr 0)) (t (Sum.inl 0)),
    zonal_symm 3 (s 1) (t (Sum.inr 1)) (t (Sum.inl 1)), zonal_symm 3 (s' 2) (t (Sum.inr 0)) (t (Sum.inl 2)),
    zonal_symm 3 (s' 1) (t (Sum.inr 0)) (t (Sum.inl 1))]
  ring

/-- ★ the hub expansion of the vertical matrix element -/
theorem integral_theta_Zpq_hub3 (a b : ℕ) (s s' : Fin 3 → ℕ) :
    ∫ x, thetaC 3 s' x * (zonal 3 a (x 0) (x 1) * zonal 3 b (x 1) (x 2) * thetaC 3 s x) ∂(mu3 3) =
      ∑ g ∈ Finset.range (a + s 1 + 1),
        tet 3 a (s 0) (s' 0) (s 2) g (s 1) * tet 3 b (s' 1) g (s' 0) (s 2) (s' 2) / Theta 3 ![s' 0, g, s 2] := by
  rw [integral_theta_Zpq_eq_GC3, ← inner_toL2_toL2_3, ← sum_PiS_triA3, sum_inner]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sa_inner _ (PiS_isSelfAdjoint _), inner_triA3_PiS_triB3, integral_thetaC_triB3, integral_triA3_thetaC,
    Theta3_swap12]
  ring

end G2S4a
