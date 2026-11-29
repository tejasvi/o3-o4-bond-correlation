/-
G2S4a.MOGen (Phase 3 stage B, §1): the trace bound for the invariant vectors of H_s. Every F ∈ H_s has
the continuous representative rep s F = kint Π_s F; if F is O(N)-invariant, so is rep s F, pointwise. Averaging over a
compact family of rotations ρ(g), rep s F (x) = ⟪k_x, F⟫ with k_x(y) = ∫ Π_s(ρ(g) x, y) dν(g), so by Bessel an orthonormal
family of such F has at most ∫∫ k² members, and ∫∫ k² = ∫ tr_s(ρ g) dν(g) when the family is closed under ρ(g)⁻¹ρ(h).
Hence multiplicity one (or zero) for H_s from a trace integral, and part (i) of the recoupling hypotheses.
-/
import G2S4a.Exact
import G2S4a.Link4

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### Traces of rotations on H_l and H_s -/

/-- tr(A | H_l) = ∫ Π_l(u, A u) dω(u) -/
def trZ (N l : ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) : ℝ := ∫ u, zonal N l u (rotS A u) ∂(omega N)

/-- tr(A | H_s) = ∫ Π_s(y, A y) dω³(y) -/
def trS (N : ℕ) (s : Fin 3 → ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) : ℝ := ∫ y, zonalSC N s (y, rotC A y) ∂(mu3 N)

theorem trS_eq_prod (s : Fin 3 → ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) : trS N s A = ∏ τ, trZ N (s τ) A := by
  unfold trS trZ
  have e : (fun y : Col N => zonalSC N s (y, rotC A y)) =
      fun y => ∏ τ, (fun τ u => zonal N (s τ) u (rotS A u)) τ (y τ) := by
    funext y
    rfl
  rw [e]
  exact integral_fintype_prod_eq_prod (ι := Fin 3) (E := fun _ => Sph N) (μ := fun _ : Fin 3 => omega N)
    (fun τ u => zonal N (s τ) u (rotS A u))

theorem PiS_mem_Hinv (s : Fin 3 → ℕ) {x : Lp ℝ 2 (mu3 N)} (hx : x ∈ Hinv N) : PiS N s x ∈ Hinv N :=
  kop_mem_Hinv (zonalSC N s) (fun A x y => zonalSC_rot s A x y) x hx

theorem rotS_rotS_symm (A : Amb N ≃ₗᵢ[ℝ] Amb N) (v : Sph N) : rotS A (rotS A.symm v) = v :=
  Subtype.ext (by simp [rotS])

theorem rotS_symm_rotS (A : Amb N ≃ₗᵢ[ℝ] Amb N) (v : Sph N) : rotS A.symm (rotS A v) = v :=
  Subtype.ext (by simp [rotS])

theorem zonal_rotS_left (A : Amb N ≃ₗᵢ[ℝ] Amb N) (l : ℕ) (u v : Sph N) :
    zonal N l (rotS A u) v = zonal N l u (rotS A.symm v) := by
  conv_lhs => rw [← rotS_rotS_symm A v]
  rw [zonal_rotS]

theorem zonalSC_rotC_left (s : Fin 3 → ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x y : Col N) :
    zonalSC N s (rotC A x, y) = zonalSC N s (x, rotC A.symm y) := by
  simp only [zonalSC, ContinuousMap.coe_mk, rotC]
  exact Finset.prod_congr rfl fun τ _ => zonal_rotS_left A (s τ) (x τ) (y τ)

theorem continuous_rotS (A : Amb N ≃ₗᵢ[ℝ] Amb N) : Continuous (rotS A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _

theorem continuous_rotC (A : Amb N ≃ₗᵢ[ℝ] Amb N) : Continuous (rotC A) :=
  continuous_pi fun τ => (continuous_rotS A).comp (continuous_apply τ)

/-- Π_s(u, ·) Π_s(v, ·) integrates to Π_s(u, v) -/
theorem integral_zonalSC_mul (hN : 2 ≤ N) (s : Fin 3 → ℕ) (u v : Col N) :
    ∫ y, zonalSC N s (u, y) * zonalSC N s (v, y) ∂(mu3 N) = zonalSC N s (u, v) := by
  have h := kcomp_rows (fun τ => zonal N (s τ)) (fun τ => zonal N (s τ)) (zonalSC N s) (zonalSC N s) (fun _ => rfl)
    (fun _ => rfl) u v
  rw [kcomp_apply] at h
  have e : ∀ y : Col N, zonalSC N s (v, y) = zonalSC N s (y, v) := fun y => by
    simp only [zonalSC, ContinuousMap.coe_mk]
    exact Finset.prod_congr rfl fun τ _ => zonal_symm N (s τ) (v τ) (y τ)
  simp only [e]
  rw [h]
  simp only [zonal_proj hN, ite_true]
  rfl

/-! ### The continuous invariant representative -/

/-- the continuous representative kint Π_s F of F ∈ H_s -/
def rep (s : Fin 3 → ℕ) (F : Lp ℝ 2 (mu3 N)) : C(Col N, ℝ) := kint (mu3 N) (zonalSC N s) F

theorem toL2_rep (s : Fin 3 → ℕ) {F : Lp ℝ 2 (mu3 N)} (hPF : PiS N s F = F) : toL2 (mu3 N) (rep s F) = F := hPF

theorem norm_sq_eq_int_rep (s : Fin 3 → ℕ) {F : Lp ℝ 2 (mu3 N)} (hPF : PiS N s F = F) :
    ‖F‖ ^ 2 = ∫ x, rep s F x ^ 2 ∂(mu3 N) := by
  conv_lhs => rw [← toL2_rep s hPF]
  rw [← real_inner_self_eq_norm_sq, inner_toL2_left]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 N) (rep s F)] with x hx
  rw [hx, sq]

theorem rep_rot (s : Fin 3 → ℕ) {F : Lp ℝ 2 (mu3 N)} (hF : F ∈ Hinv N) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) :
    rep s F (rotC A x) = rep s F x := by
  unfold rep
  rw [kint_apply, kint_apply]
  have hmeas : AEStronglyMeasurable (fun y => zonalSC N s (x, rotC A.symm y) * F y) (mu3 N) :=
    (((zonalSC N s).continuous.comp (continuous_const.prodMk (continuous_rotC A.symm))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable F)
  have hinv : rotL N A F = F := (mem_Hinv F).mp hF A
  calc ∫ y, zonalSC N s (rotC A x, y) * F y ∂(mu3 N)
      = ∫ y, zonalSC N s (x, rotC A.symm y) * F y ∂(mu3 N) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [zonalSC_rotC_left]
    _ = ∫ z, zonalSC N s (x, rotC A.symm (rotC A z)) * F (rotC A z) ∂(mu3 N) :=
        (integral_comp_mp (mu3 N) (rotC A) (mp_rotC A) _ hmeas).symm
    _ = ∫ z, zonalSC N s (x, z) * F z ∂(mu3 N) := by
        refine integral_congr_ae ?_
        filter_upwards [compL_ae (mu3 N) (rotC A) (mp_rotC A) F] with z hz
        have e1 : rotC A.symm (rotC A z) = z := funext fun τ => rotS_symm_rotS A (z τ)
        have e2 : (F : Col N → ℝ) (rotC A z) = (rotL N A F : Col N → ℝ) z := hz.symm
        rw [e1, e2, hinv]

/-! ### The trace bound -/

section Bound

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (ν : Measure G) [IsProbabilityMeasure ν]

omit [CompactSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem continuous_act (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) :
    Continuous fun p : G × Col N => rotC (ρ p.1) p.2 := by
  refine continuous_pi fun τ => ?_
  have h : Continuous fun p : G × Col N => ρ p.1 ((p.2 τ : Sph N) : Amb N) :=
    hρ.comp (continuous_fst.prodMk (continuous_subtype_val.comp ((continuous_apply τ).comp continuous_snd)))
  exact h.subtype_mk _

omit [CompactSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem continuous_act_comp {Z : Type*} [TopologicalSpace Z] (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) {fg : Z → G} {fx : Z → Col N} (hg : Continuous fg)
    (hx : Continuous fx) : Continuous fun z => rotC (ρ (fg z)) (fx z) :=
  (continuous_act ρ hρ).comp (hg.prodMk hx)

/-- the averaged kernel k(x, y) = ∫ Π_s(ρ(g) x, y) dν(g) -/
def avgK (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) (s : Fin 3 → ℕ) :
    C(Col N × Col N, ℝ) :=
  ⟨fun p => ∫ g, zonalSC N s (rotC (ρ g) p.1, p.2) ∂ν, by
    have hc : Continuous (Function.uncurry fun (p : Col N × Col N) (g : G) => zonalSC N s (rotC (ρ g) p.1, p.2)) := by
      show Continuous fun q : (Col N × Col N) × G => zonalSC N s (rotC (ρ q.2) q.1.1, q.1.2)
      exact (zonalSC N s).continuous.comp
        ((continuous_act_comp ρ hρ continuous_snd (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst))
    have h := continuous_parametric_integral_of_continuous (μ := ν) hc isCompact_univ
    simpa only [Measure.restrict_univ] using h⟩

theorem avgK_apply (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2)
    (s : Fin 3 → ℕ) (x y : Col N) : avgK ν ρ hρ s (x, y) = ∫ g, zonalSC N s (rotC (ρ g) x, y) ∂ν := rfl

/-- rep s F (x) = ∫ k(x, y) F(y) dy for invariant F ∈ H_s -/
theorem rep_eq_kint_avgK (hN : 2 ≤ N) (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) {F : Lp ℝ 2 (mu3 N)} (hF : F ∈ Hinv N) (x : Col N) :
    rep s F x = kint (mu3 N) (avgK ν ρ hρ s) F x := by
  have := omega_isProbabilityMeasure N (by omega)
  rw [kint_apply]
  have hint : Integrable (Function.uncurry fun (g : G) (y : Col N) => zonalSC N s (rotC (ρ g) x, y) * F y)
      (ν.prod (mu3 N)) := by
    have hb : Integrable (fun p : G × Col N => ‖zonalSC N s‖ * ‖F p.2‖) (ν.prod (mu3 N)) :=
      ((L2_integrable (mu3 N) F).norm.const_mul _).comp_snd ν
    refine hb.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : G × Col N => zonalSC N s (rotC (ρ p.1) x, p.2) :=
        (zonalSC N s).continuous.comp ((continuous_act_comp ρ hρ continuous_fst continuous_const).prodMk continuous_snd)
      exact hc.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    · show ‖zonalSC N s (rotC (ρ p.1) x, p.2) * F p.2‖ ≤ ‖zonalSC N s‖ * ‖F p.2‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)
  calc rep s F x = ∫ _ : G, rep s F x ∂ν := by simp
    _ = ∫ g, rep s F (rotC (ρ g) x) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        exact (rep_rot s hF (ρ g) x).symm
    _ = ∫ g, ∫ y, zonalSC N s (rotC (ρ g) x, y) * F y ∂(mu3 N) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp only [rep, kint_apply]
    _ = ∫ y, ∫ g, zonalSC N s (rotC (ρ g) x, y) * F y ∂ν ∂(mu3 N) := integral_integral_swap hint
    _ = ∫ y, avgK ν ρ hρ s (x, y) * F y ∂(mu3 N) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [avgK_apply]
        exact integral_mul_const _ _

/-- Bessel at a point -/
theorem sum_rep_sq_le (hN : 2 ≤ N) (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) {n : ℕ} (F : Fin n → Lp ℝ 2 (mu3 N)) (hF : Orthonormal ℝ F)
    (hW : ∀ j, F j ∈ Hinv N ∧ PiS N s (F j) = F j) (x : Col N) :
    ∑ j, rep s (F j) x ^ 2 ≤ ∫ y, avgK ν ρ hρ s (x, y) ^ 2 ∂(mu3 N) := by
  set k := toL2 (mu3 N) ((avgK ν ρ hρ s).curry x) with hk
  have e : ∀ j, rep s (F j) x = ⟪F j, k⟫_ℝ := by
    intro j
    rw [rep_eq_kint_avgK ν hN s ρ hρ (hW j).1 x, kint_apply, real_inner_comm, hk, inner_toL2_left]
    rfl
  have hB : ∑ j : Fin n, ‖⟪F j, k⟫_ℝ‖ ^ 2 ≤ ‖k‖ ^ 2 := hF.sum_inner_products_le k
  have hk2 : ‖k‖ ^ 2 = ∫ y, avgK ν ρ hρ s (x, y) ^ 2 ∂(mu3 N) := by
    rw [← real_inner_self_eq_norm_sq, hk, inner_toL2_left]
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 N) ((avgK ν ρ hρ s).curry x)] with y hy
    rw [hy, sq]
    rfl
  calc ∑ j, rep s (F j) x ^ 2 = ∑ j, ‖⟪F j, k⟫_ℝ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e j, Real.norm_eq_abs, sq_abs]
    _ ≤ ‖k‖ ^ 2 := hB
    _ = _ := hk2

/-- the integrand Π_s(ρ g x, y) Π_s(ρ h x, y) -/
def phi2 (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (x y : Col N) (q : G × G) : ℝ :=
  zonalSC N s (rotC (ρ q.1) x, y) * zonalSC N s (rotC (ρ q.2) x, y)

/-- the integrand Π_s(x, ρ(δ g h) x) -/
def psiTr (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (δ : G → G → G) (x : Col N) (q : G × G) : ℝ :=
  zonalSC N s (x, rotC (ρ (δ q.1 q.2)) x)

omit [CompactSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem continuous_phi2_comp {Z : Type*} [TopologicalSpace Z] (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) {fx fy : Z → Col N} {fq : Z → G × G}
    (hx : Continuous fx) (hy : Continuous fy) (hq : Continuous fq) :
    Continuous fun z => phi2 s ρ (fx z) (fy z) (fq z) := by
  have h1 : Continuous fun z => rotC (ρ (fq z).1) (fx z) := continuous_act_comp ρ hρ (continuous_fst.comp hq) hx
  have h2 : Continuous fun z => rotC (ρ (fq z).2) (fx z) := continuous_act_comp ρ hρ (continuous_snd.comp hq) hx
  exact ((zonalSC N s).continuous.comp (h1.prodMk hy)).mul ((zonalSC N s).continuous.comp (h2.prodMk hy))

theorem avgK_sq_eq (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2)
    (x y : Col N) : avgK ν ρ hρ s (x, y) ^ 2 = ∫ q, phi2 s ρ x y q ∂(ν.prod ν) := by
  rw [sq, avgK_apply]
  exact (integral_prod_mul (fun g => zonalSC N s (rotC (ρ g) x, y)) (fun h => zonalSC N s (rotC (ρ h) x, y))).symm

omit [TopologicalSpace G] [CompactSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
theorem integral_phi2 (hN : 2 ≤ N) (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N)) (δ : G → G → G)
    (hδ : ∀ g h u, (ρ g).symm (ρ h u) = ρ (δ g h) u) (x : Col N) (q : G × G) :
    ∫ y, phi2 s ρ x y q ∂(mu3 N) = psiTr s ρ δ x q := by
  have hrot : rotC (ρ q.1).symm (rotC (ρ q.2) x) = rotC (ρ (δ q.1 q.2)) x := by
    funext τ
    exact Subtype.ext (hδ q.1 q.2 _)
  unfold phi2 psiTr
  rw [integral_zonalSC_mul hN, zonalSC_rotC_left, hrot]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_psiTr (hN : 2 ≤ N) (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) (δ : G → G → G)
    (hδ : ∀ g h u, (ρ g).symm (ρ h u) = ρ (δ g h) u) :
    Continuous fun p : Col N × (G × G) => psiTr s ρ δ p.1 p.2 := by
  have hc : Continuous (Function.uncurry fun (p : Col N × (G × G)) (y : Col N) => phi2 s ρ p.1 y p.2) := by
    show Continuous fun r : (Col N × (G × G)) × Col N => phi2 s ρ r.1.1 r.2 r.1.2
    exact continuous_phi2_comp s ρ hρ (continuous_fst.comp continuous_fst) continuous_snd
      (continuous_snd.comp continuous_fst)
  have h := continuous_parametric_integral_of_continuous (μ := mu3 N) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h.congr fun p => integral_phi2 hN s ρ δ hδ p.1 p.2

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_trS_comp (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) : Continuous fun k : G => trS N s (ρ k) := by
  have hc : Continuous (Function.uncurry fun (k : G) (y : Col N) => zonalSC N s (y, rotC (ρ k) y)) := by
    show Continuous fun r : G × Col N => zonalSC N s (r.2, rotC (ρ r.1) r.2)
    exact (zonalSC N s).continuous.comp (continuous_snd.prodMk (continuous_act_comp ρ hρ continuous_fst continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := mu3 N) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h.congr fun k => rfl

/-- ∫∫ k² = ∫ tr_s(ρ g) dν(g) -/
theorem int_avgK_sq (hN : 2 ≤ N) (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) (δ : G → G → G)
    (hδ : ∀ g h u, (ρ g).symm (ρ h u) = ρ (δ g h) u) (hδm : ∀ g, MeasurePreserving (δ g) ν ν) :
    ∫ x, ∫ y, avgK ν ρ hρ s (x, y) ^ 2 ∂(mu3 N) ∂(mu3 N) = ∫ g, trS N s (ρ g) ∂ν := by
  have := omega_isProbabilityMeasure N (by omega)
  have hΨ := continuous_psiTr hN s ρ hρ δ hδ
  have htr := continuous_trS_comp s ρ hρ
  have hI1 : ∀ x : Col N, Integrable (Function.uncurry fun (y : Col N) (q : G × G) => phi2 s ρ x y q)
      ((mu3 N).prod (ν.prod ν)) := by
    intro x
    have hcx : Continuous fun p : Col N × (G × G) => phi2 s ρ x p.1 p.2 :=
      continuous_phi2_comp s ρ hρ continuous_const continuous_fst continuous_snd
    exact integrable_of_continuous_compact _ hcx
  have hI2 : Integrable (Function.uncurry fun (x : Col N) (q : G × G) => psiTr s ρ δ x q) ((mu3 N).prod (ν.prod ν)) :=
    integrable_of_continuous_compact _ hΨ
  have hT : ∀ q : G × G, ∫ x, psiTr s ρ δ x q ∂(mu3 N) = trS N s (ρ (δ q.1 q.2)) := fun q => rfl
  have hI3 : Integrable (fun q : G × G => trS N s (ρ (δ q.1 q.2))) (ν.prod ν) := by
    have hc0 := hΨ.comp (continuous_snd.prodMk continuous_fst : Continuous fun r : (G × G) × Col N => ((r.2, r.1) : Col N × (G × G)))
    have hc : Continuous fun r : (G × G) × Col N => psiTr s ρ δ r.2 r.1 := hc0
    have h := continuous_parametric_integral_of_continuous (μ := mu3 N)
      (f := fun (q : G × G) (x : Col N) => psiTr s ρ δ x q) hc isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact integrable_of_continuous_compact _ (h.congr hT)
  calc ∫ x, ∫ y, avgK ν ρ hρ s (x, y) ^ 2 ∂(mu3 N) ∂(mu3 N)
      = ∫ x, ∫ y, ∫ q, phi2 s ρ x y q ∂(ν.prod ν) ∂(mu3 N) ∂(mu3 N) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact avgK_sq_eq ν s ρ hρ x y
    _ = ∫ x, ∫ q, ∫ y, phi2 s ρ x y q ∂(mu3 N) ∂(ν.prod ν) ∂(mu3 N) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact integral_integral_swap (hI1 x)
    _ = ∫ x, ∫ q, psiTr s ρ δ x q ∂(ν.prod ν) ∂(mu3 N) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        exact integral_phi2 hN s ρ δ hδ x q
    _ = ∫ q, ∫ x, psiTr s ρ δ x q ∂(mu3 N) ∂(ν.prod ν) := integral_integral_swap hI2
    _ = ∫ q, trS N s (ρ (δ q.1 q.2)) ∂(ν.prod ν) := integral_congr_ae (Eventually.of_forall hT)
    _ = ∫ g, ∫ h, trS N s (ρ (δ g h)) ∂ν ∂ν := integral_prod _ hI3
    _ = ∫ _ : G, ∫ k, trS N s (ρ k) ∂ν ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        have h := integral_map (μ := ν) (hδm g).measurable.aemeasurable (f := fun k => trS N s (ρ k))
          (by rw [(hδm g).map_eq]; exact htr.aestronglyMeasurable)
        rw [(hδm g).map_eq] at h
        exact h.symm
    _ = ∫ k, trS N s (ρ k) ∂ν := by simp

/-- ★ the trace bound: an orthonormal family of O(N)-invariant vectors of H_s has at most ∫ tr_s(ρ g) dν(g) members -/
theorem card_le_int_trS (hN : 2 ≤ N) (s : Fin 3 → ℕ) (ρ : G → (Amb N ≃ₗᵢ[ℝ] Amb N))
    (hρ : Continuous fun p : G × Amb N => ρ p.1 p.2) (δ : G → G → G)
    (hδ : ∀ g h u, (ρ g).symm (ρ h u) = ρ (δ g h) u) (hδm : ∀ g, MeasurePreserving (δ g) ν ν)
    {n : ℕ} (F : Fin n → Lp ℝ 2 (mu3 N)) (hF : Orthonormal ℝ F) (hW : ∀ j, F j ∈ Hinv N ∧ PiS N s (F j) = F j) :
    (n : ℝ) ≤ ∫ g, trS N s (ρ g) ∂ν := by
  have := omega_isProbabilityMeasure N (by omega)
  have hrc : ∀ j, Continuous fun x : Col N => rep s (F j) x ^ 2 := fun j =>
    (continuous_pow 2).comp (rep s (F j)).continuous
  have hKc : Continuous fun x : Col N => ∫ y, avgK ν ρ hρ s (x, y) ^ 2 ∂(mu3 N) := by
    have hc : Continuous (Function.uncurry fun (x : Col N) (y : Col N) => avgK ν ρ hρ s (x, y) ^ 2) := by
      show Continuous fun r : Col N × Col N => avgK ν ρ hρ s (r.1, r.2) ^ 2
      exact (continuous_pow 2).comp ((avgK ν ρ hρ s).continuous.comp (continuous_fst.prodMk continuous_snd))
    have h := continuous_parametric_integral_of_continuous (μ := mu3 N) hc isCompact_univ
    simpa only [Measure.restrict_univ] using h
  calc (n : ℝ) = ∑ j, ‖F j‖ ^ 2 := by
        simp [hF.1]
    _ = ∑ j, ∫ x, rep s (F j) x ^ 2 ∂(mu3 N) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact norm_sq_eq_int_rep s (hW j).2
    _ = ∫ x, ∑ j, rep s (F j) x ^ 2 ∂(mu3 N) :=
        (integral_finset_sum _ fun j _ => integrable_of_continuous_compact _ (hrc j)).symm
    _ ≤ ∫ x, ∫ y, avgK ν ρ hρ s (x, y) ^ 2 ∂(mu3 N) ∂(mu3 N) := by
        refine integral_mono (integrable_of_continuous_compact _ (continuous_finsetSum _ fun j _ => hrc j))
          (integrable_of_continuous_compact _ hKc) fun x => ?_
        exact sum_rep_sq_le ν hN s ρ hρ F hF hW x
    _ = ∫ g, trS N s (ρ g) ∂ν := int_avgK_sq ν hN s ρ hρ δ hδ hδm

end Bound

/-! ### Multiplicity one and zero from the bound -/

theorem eq_smul_eS_of_card (hN : 2 ≤ N) (s : Fin 3 → ℕ) (hΘ : Theta N s ≠ 0)
    (hb : ∀ (n : ℕ) (F : Fin n → Lp ℝ 2 (mu3 N)), Orthonormal ℝ F → (∀ j, F j ∈ Hinv N ∧ PiS N s (F j) = F j) → n ≤ 1)
    {F : Lp ℝ 2 (mu3 N)} (hF : F ∈ Hinv N) (hPF : PiS N s F = F) : F = ⟪eS N s, F⟫_ℝ • eS N s := by
  set e := eS N s with he
  have he1 : ‖e‖ = 1 := norm_eS s hΘ
  have heW : e ∈ Hinv N ∧ PiS N s e = e := ⟨eS_mem_Hinv hN s, PiS_eS hN s⟩
  set G0 := F - ⟪e, F⟫_ℝ • e with hG0
  have hG0W : G0 ∈ Hinv N ∧ PiS N s G0 = G0 := by
    refine ⟨(Hinv N).sub_mem hF ((Hinv N).smul_mem _ heW.1), ?_⟩
    rw [hG0, map_sub, map_smul, hPF, heW.2]
  have horth : ⟪e, G0⟫_ℝ = 0 := by
    rw [hG0, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he1]
    ring
  by_contra hne
  have hG0ne : G0 ≠ 0 := fun h => hne (by rw [← sub_eq_zero]; exact h)
  have hn : ‖G0‖ ≠ 0 := norm_ne_zero_iff.mpr hG0ne
  set v : Fin 2 → Lp ℝ 2 (mu3 N) := ![e, ‖G0‖⁻¹ • G0] with hv
  have hvo : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · simpa [hv] using he1
      · simp [hv, norm_smul, hn]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [hv, real_inner_smul_right, horth]
      · have horth2 : ⟪G0, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
        simp [hv, real_inner_smul_left, horth2]
      · exact absurd rfl hij
  have hvW : ∀ j, v j ∈ Hinv N ∧ PiS N s (v j) = v j := by
    intro j
    fin_cases j
    · simpa [hv] using heW
    · refine ⟨(Hinv N).smul_mem _ hG0W.1, ?_⟩
      show PiS N s (‖G0‖⁻¹ • G0) = ‖G0‖⁻¹ • G0
      rw [map_smul, hG0W.2]
  have := hb 2 v hvo hvW
  omega

theorem eq_zero_of_card (s : Fin 3 → ℕ)
    (hb : ∀ (n : ℕ) (F : Fin n → Lp ℝ 2 (mu3 N)), Orthonormal ℝ F → (∀ j, F j ∈ Hinv N ∧ PiS N s (F j) = F j) → n = 0)
    {F : Lp ℝ 2 (mu3 N)} (hF : F ∈ Hinv N) (hPF : PiS N s F = F) : F = 0 := by
  by_contra hne
  have hn : ‖F‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  set v : Fin 1 → Lp ℝ 2 (mu3 N) := ![‖F‖⁻¹ • F] with hv
  have hvo : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    fin_cases i
    simp [hv, norm_smul, hn]
  have hvW : ∀ j, v j ∈ Hinv N ∧ PiS N s (v j) = v j := by
    intro j
    fin_cases j
    refine ⟨(Hinv N).smul_mem _ hF, ?_⟩
    simp only [hv, Matrix.cons_val_zero, Fin.zero_eta, map_smul, hPF]
  have := hb 1 v hvo hvW
  omega

/-- part (i) of the recoupling hypotheses from multiplicity one -/
theorem PL_eq_sum_of_MO (hN : 2 ≤ N) (hMO : ∀ s F, F ∈ Hinv N → PiS N s F = F → F = ⟪eS N s, F⟫_ℝ • eS N s)
    (hΘ : ∀ s : Fin 3 → ℕ, ¬ adm (s 0) (s 1) (s 2) → Theta N s = 0) (L : ℕ) :
    ∀ x ∈ Hinv N, PL N L x = ∑ s ∈ admBox L, ⟪eS N s, x⟫_ℝ • eS N s := by
  intro x hx
  have h1 : ∀ s, PiS N s x = ⟪eS N s, x⟫_ℝ • eS N s := by
    intro s
    have h := hMO s (PiS N s x) (PiS_mem_Hinv s hx) (PiS_idem hN s x)
    have e : ⟪eS N s, PiS N s x⟫_ℝ = ⟪eS N s, x⟫_ℝ := by
      rw [← sa_inner _ (PiS_isSelfAdjoint s), PiS_eS hN s]
    rw [h, e]
  have h0 : ∀ s : Fin 3 → ℕ, ¬ adm (s 0) (s 1) (s 2) → eS N s = 0 := fun s hs => by
    rw [eS, hΘ s hs, Real.sqrt_zero, inv_zero, zero_smul]
  simp only [PL, ContinuousLinearMap.sum_apply, h1]
  rw [admBox, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rfl
  · rw [h0 s hs, smul_zero]

theorem hAdmVanish_of_MO (hN : 2 ≤ N) (hMO : ∀ s F, F ∈ Hinv N → PiS N s F = F → F = ⟪eS N s, F⟫_ℝ • eS N s)
    (hΘ : ∀ s : Fin 3 → ℕ, ¬ adm (s 0) (s 1) (s 2) → Theta N s = 0) : hAdmVanish N := by
  intro s x hx hs
  have h := hMO s (PiS N s x) (PiS_mem_Hinv s hx) (PiS_idem hN s x)
  rw [h, eS, hΘ s hs, Real.sqrt_zero, inv_zero, zero_smul, smul_zero]

end G2S4a
