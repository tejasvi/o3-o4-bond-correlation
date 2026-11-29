/-
G2S4a.Trunc1 (Phase 2): the projections Π_s onto H_t ⊗ H_h ⊗ H_b (s = (t, h, b) : Fin 3 → ℕ), their orthogonality,
K^{1/2} Π_s = √k_s Π_s, and the expansion K^{1/2} = Σ_s √k_s Π_s (proof of Theorem 6.6, tex l.1865-1868: "the labels
above the cutoff").
-/
import G2S4a.Final

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem continuous_zonalSFn (s : Fin 3 → ℕ) :
    Continuous fun p : Col N × Col N => ∏ τ, zonal N (s τ) (p.1 τ) (p.2 τ) := by
  refine continuous_finsetProd _ fun τ _ => ?_
  have h1 : Continuous fun p : Col N × Col N => ((p.1 τ, p.2 τ) : Sph N × Sph N) :=
    ((continuous_apply τ).comp continuous_fst).prodMk ((continuous_apply τ).comp continuous_snd)
  exact (continuous_zonal N (s τ)).comp h1

/-- the kernel Π_s(x, y) = ∏_τ Π_{s τ}(x_τ, y_τ) -/
def zonalSC (N : ℕ) (s : Fin 3 → ℕ) : C(Col N × Col N, ℝ) :=
  ⟨fun p => ∏ τ, zonal N (s τ) (p.1 τ) (p.2 τ), continuous_zonalSFn s⟩

/-- Π_s, the orthogonal projection onto H_{s 0} ⊗ H_{s 1} ⊗ H_{s 2} -/
def PiS (N : ℕ) (s : Fin 3 → ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := kop (mu3 N) (zonalSC N s)

/-- k_s = k_t k_h k_b -/
def kS (N : ℕ) (J : ℝ) (s : Fin 3 → ℕ) : ℝ := ∏ τ, kConc N (s τ) J

/-- the product over the three rows of one-spin integrals -/
theorem kcomp_rows (k₁ k₂ : Fin 3 → Sph N → Sph N → ℝ) (K₁ K₂ : C(Col N × Col N, ℝ))
    (h₁ : ∀ p, K₁ p = ∏ τ, k₁ τ (p.1 τ) (p.2 τ)) (h₂ : ∀ p, K₂ p = ∏ τ, k₂ τ (p.1 τ) (p.2 τ)) (x y : Col N) :
    kcomp (mu3 N) K₁ K₂ (x, y) = ∏ τ, ∫ w, k₁ τ (x τ) w * k₂ τ w (y τ) ∂(omega N) := by
  rw [kcomp_apply]
  have e1 : (fun z : Col N => K₁ (x, z) * K₂ (z, y)) =
      fun z => ∏ τ, (fun τ w => k₁ τ (x τ) w * k₂ τ w (y τ)) τ (z τ) := by
    funext z
    rw [h₁, h₂, ← Finset.prod_mul_distrib]
  rw [e1]
  exact integral_fintype_prod_eq_prod (ι := Fin 3) (E := fun _ => Sph N) (μ := fun _ : Fin 3 => omega N)
    (fun τ w => k₁ τ (x τ) w * k₂ τ w (y τ))

theorem PiS_comp (hN : 2 ≤ N) (s s' : Fin 3 → ℕ) :
    PiS N s ∘L PiS N s' = if s = s' then PiS N s else 0 := by
  rw [PiS, PiS, kop_comp]
  have hk : kcomp (mu3 N) (zonalSC N s) (zonalSC N s') = if s = s' then zonalSC N s else 0 := by
    ext ⟨x, y⟩
    rw [kcomp_rows (fun τ => zonal N (s τ)) (fun τ => zonal N (s' τ)) _ _ (fun _ => rfl) (fun _ => rfl)]
    simp only [zonal_proj hN]
    split_ifs with h
    · subst h; simp [zonalSC]
    · obtain ⟨τ, hτ⟩ : ∃ τ, s τ ≠ s' τ := by
        by_contra hc; push Not at hc; exact h (funext hc)
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (by rw [if_neg hτ])]
      simp
  rw [hk]
  split_ifs
  · rfl
  · rw [← kopL_apply, map_zero]

theorem PiS_isSelfAdjoint (s : Fin 3 → ℕ) : IsSelfAdjoint (PiS N s) :=
  kop_isSelfAdjoint _ _ fun x y => by
    simp only [zonalSC, ContinuousMap.coe_mk]
    exact Finset.prod_congr rfl fun τ _ => zonal_symm _ _ _ _

theorem zser_single (hN : 2 ≤ N) (a : ℕ) (x y : Sph N) : zser N (Pi.single a 1) x y = zonal N a x y := by
  unfold zser
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [Pi.single_apply, hb]

/-- ∫ Π_a(x, w) g(w, y) dω(w) = √k_a Π_a(x, y) -/
theorem zonal_gHalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 ≤ J) (a : ℕ) (x y : Sph N) :
    ∫ w, zonal N a x w * gHalf N J w y ∂(omega N) = Real.sqrt (kConc N a J) * zonal N a x y := by
  have hc : Summable fun b => |(Pi.single a (1 : ℝ) : ℕ → ℝ) b| * dConc N b := by
    refine summable_of_ne_finset_zero (s := {a}) fun b hb => ?_
    simp only [Finset.mem_singleton] at hb
    simp [Pi.single_apply, hb]
  have h := zser_comp hN (Pi.single a 1) (sqk N J) hc (summable_sqk hN hJ) x y
  simp only [zser_single hN] at h
  rw [show (∫ w, zonal N a x w * gHalf N J w y ∂(omega N)) = ∫ w, zonal N a x w * zser N (sqk N J) w y ∂(omega N)
    from rfl, ← h.tsum_eq, tsum_eq_single a]
  · simp [sqk]
  · intro b hb; simp [Pi.single_apply, hb]

/-- **Π_s K^{1/2} = √k_s Π_s** -/
theorem PiS_comp_Khalf (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) :
    PiS N s ∘L Khalf N J = Real.sqrt (kS N J s) • PiS N s := by
  rw [PiS, Khalf, kop_comp, ← kop_smul]
  congr 1
  ext ⟨x, y⟩
  rw [kcomp_rows (fun τ => zonal N (s τ)) (fun τ => gHalf N J) _ _ (fun _ => rfl)
    (fun p => by rw [kerC_apply hN hJ]; simp [kerFn, rowK])]
  simp only [zonal_gHalf hN hJ.le, ContinuousMap.smul_apply, smul_eq_mul, zonalSC, ContinuousMap.coe_mk, kS]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [Fin.prod_univ_three]
  rw [Real.sqrt_mul (mul_nonneg (kConc_nonneg' hN _ hJ.le) (kConc_nonneg' hN _ hJ.le)),
    Real.sqrt_mul (kConc_nonneg' hN _ hJ.le)]

end G2S4a
