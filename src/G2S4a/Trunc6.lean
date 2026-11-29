/-
G2S4a.Trunc6 (Phase 2b): Θ(s) = ‖I_s‖² is the theta-net ∫∫ Π_t(w,w') Π_h(w,w') Π_b(w,w') dω(w) dω(w') (Fubini with the column
variable innermost, and ∫ Π_a(u,w) Π_a(u,w') dω(u) = Π_a(w,w')); ∫ Π_a(w,w') Π_c(w,w') dω(w') = δ_{ac} d_a.
-/
import G2S4a.Trunc5

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- the integrand of the theta-net function I_s -/
def thetaIntegrand (N : ℕ) (s : Fin 3 → ℕ) (x : Col N) (w : Sph N) : ℝ :=
  zonal N (s 0) (x 0) w * zonal N (s 1) (x 1) w * zonal N (s 2) (x 2) w

theorem continuous_thetaIntegrand (s : Fin 3 → ℕ) :
    Continuous fun p : Col N × Sph N => thetaIntegrand N s p.1 p.2 :=
  continuous_thetaInt s

theorem zonal_sq_int (hN : 2 ≤ N) (a : ℕ) (w w' : Sph N) :
    ∫ u, zonal N a u w * zonal N a u w' ∂(omega N) = zonal N a w w' := by
  have h := zonal_proj hN a a w w'
  rw [if_pos rfl] at h
  rw [← h]
  congr 1
  funext u
  rw [zonal_symm N a u w]

theorem zonal_int_orth (hN : 2 ≤ N) (a c : ℕ) (w : Sph N) :
    ∫ w', zonal N a w w' * zonal N c w w' ∂(omega N) = if a = c then dConc N a else 0 := by
  have h1 := zonal_proj hN a c w w
  rw [zonal_self hN] at h1
  rw [← h1]
  congr 1
  funext w'
  rw [zonal_symm N c w w']

/-- ★ Θ(s) = ∫∫ Π_t(w,w') Π_h(w,w') Π_b(w,w') dω dω (the theta-net) -/
theorem Theta_eq_net (hN : 2 ≤ N) (s : Fin 3 → ℕ) :
    Theta N s = ∫ w, ∫ w', zonal N (s 0) w w' * zonal N (s 1) w w' * zonal N (s 2) w w' ∂(omega N) ∂(omega N) := by
  have h1 : Theta N s = ∫ x, thetaC N s x * thetaC N s x ∂(mu3 N) := by
    rw [Theta, ← real_inner_self_eq_norm_sq, thetaFn, inner_toL2_left]
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 N) (thetaC N s)] with x hx
    rw [hx]
  have h2 : ∀ x, thetaC N s x * thetaC N s x =
      ∫ p : Sph N × Sph N, thetaIntegrand N s x p.1 * thetaIntegrand N s x p.2 ∂((omega N).prod (omega N)) :=
    fun x => (integral_prod_mul (thetaIntegrand N s x) (thetaIntegrand N s x)).symm
  have hint : Integrable (Function.uncurry fun (x : Col N) (p : Sph N × Sph N) =>
      thetaIntegrand N s x p.1 * thetaIntegrand N s x p.2) ((mu3 N).prod ((omega N).prod (omega N))) := by
    refine integrable_of_continuous_compact _ ?_
    have hc := continuous_thetaIntegrand (N := N) s
    have e1 : Continuous fun q : Col N × (Sph N × Sph N) => ((q.1, q.2.1) : Col N × Sph N) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have e2 : Continuous fun q : Col N × (Sph N × Sph N) => ((q.1, q.2.2) : Col N × Sph N) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (hc.comp e1).mul (hc.comp e2)
  have h3 : ∀ p : Sph N × Sph N, ∫ x, thetaIntegrand N s x p.1 * thetaIntegrand N s x p.2 ∂(mu3 N) =
      zonal N (s 0) p.1 p.2 * zonal N (s 1) p.1 p.2 * zonal N (s 2) p.1 p.2 := by
    intro p
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 3) (E := fun _ => Sph N) (μ := fun _ : Fin 3 => omega N)
      (fun τ u => zonal N (s τ) u p.1 * zonal N (s τ) u p.2)
    have e : ∀ x : Col N, thetaIntegrand N s x p.1 * thetaIntegrand N s x p.2 =
        ∏ τ, (fun τ u => zonal N (s τ) u p.1 * zonal N (s τ) u p.2) τ (x τ) := by
      intro x
      simp only [thetaIntegrand, Fin.prod_univ_three]
      ring
    simp only [e]
    refine hprod.trans ?_
    simp only [Fin.prod_univ_three]
    rw [zonal_sq_int hN, zonal_sq_int hN, zonal_sq_int hN]
  have hint2 : Integrable (fun p : Sph N × Sph N => zonal N (s 0) p.1 p.2 * zonal N (s 1) p.1 p.2 * zonal N (s 2) p.1 p.2)
      ((omega N).prod (omega N)) :=
    integrable_of_continuous_compact _
      (((continuous_zonal N (s 0)).mul (continuous_zonal N (s 1))).mul (continuous_zonal N (s 2)))
  rw [h1]
  simp only [h2]
  rw [integral_integral_swap hint]
  simp only [h3]
  rw [integral_prod _ hint2]

end G2S4a
