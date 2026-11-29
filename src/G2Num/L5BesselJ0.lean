/-
G2Num.L5BesselJ0 (kernel-only; L5.1 for core 5c, model 4, fifth part): `bessel_J0_holds : stmt_bessel_J0` — the Bessel table at J0
(B0, data iMid at both ends, jlo = jhi = J0) encloses k_l, W_l = (l + 1) k_l, r_l, r_l' and r_l'' at J0 (bt_rate_mem with the
degenerate interval [J0, J0]).
-/
import G2Num.L5BesselR

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

theorem bessel_J0_holds : stmt_bessel_J0 := by
  intro iv cf hH l hl
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, _, _, hmid⟩, _, _, hpos, hcf⟩ := hH
  have hLV : cf.LV = 2 * iv.L := by unfold Cfg.LV; omega
  rw [if_neg (by omega)] at hsz
  obtain ⟨_, _, hszm⟩ := hsz
  rw [hmod] at hmid
  have hcl := J0Q_cast iv he
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hj0 : 0 < J0Q iv := by omega
  have hJ0 : 0 < G2Num.Link5c.J0F iv := by
    have hq : (0 : ℝ) < ((J0Q iv : ℤ) : ℝ) := by exact_mod_cast hj0
    rw [hcl] at hq
    nlinarith
  have hcols := besselTab_eq iv.model (J0Q iv) (J0Q iv) (pairsSI iv.iMid) (pairsSI iv.iMid) cf.LV
  have hl' : l < cf.LV + 1 := by omega
  unfold B0of
  rw [hcols]
  dsimp only
  rw [getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl',
    getElem!_map_range' _ hl', hmod]
  have h43 : ((4 : ℕ) == 3) = false := rfl
  have hA := mem_k_of_pair l hmid (by omega) hcl hJ0 hj0
  have hK : (btK 4 (J0Q iv) (J0Q iv) (pairsSI iv.iMid) (pairsSI iv.iMid) l).Mem (kConc 4 l (G2Num.Link5c.J0F iv)) := by
    simp only [btK, h43, if_false, Bool.false_eq_true]
    exact SI.mem_hull_left _ hA
  have hU := mem_u_of_pairs l hmid (by omega) hJ0
  obtain ⟨r0, r1, r2, _⟩ := bt_rate_mem l (jlo := J0Q iv) (jhi := J0Q iv) hcl hcl hJ0 hj0 hj0 le_rfl le_rfl hU hU
  refine ⟨hK, ?_, r0, r1, r2⟩
  have hc : (SI.ofInt ((l : ℤ) + 1)).Mem ((l : ℝ) + 1) := by
    have := SI.mem_ofInt ((l : ℤ) + 1); push_cast at this; exact this
  simp only [btWc, h43, if_false, Bool.false_eq_true]
  exact SI.mem_mul hc hK

end G2Num.L5
