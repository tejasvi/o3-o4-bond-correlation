/-
G2NumX.N3Bessel (L5.1 for core 5c, model 3, first part): `ks3_holds : stmt_ks3` and `bessel_k3_holds : stmt_bessel_k3`.
Model 3 reads the Bessel data directly: Link.besselDatum 3 i J = kConc 3 i J at every index i, the k table of the truncation
constants is the iHi pair l itself, and the k column of besselTab is the hull of the two endpoint pairs (nu = l); k_l is
increasing in J (G2S4a.kConc_mono). Template: L5Bessel / L5Bessel2 (model 4), whose general lemmas are reused.
-/
import G2Num.L5Bessel2
import G2Num.L5StmtsN3

set_option autoImplicit false

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- one packed pair of model-3 data encloses k_l(J) itself -/
theorem mem_k3_of_pair {d : PackedData} {J : ℝ} (l : ℕ) (hE : G2Num.Link.PairsEncl 3 (unpackI d) J)
    (hidx : 2 * l + 1 < (unpackI d).size) : ((pairsSI d)[l]!).Mem (kConc 3 l J) := by
  have hb := hE l hidx (Or.inl rfl)
  have hdat : G2Num.Link.besselDatum 3 l J = kConc 3 l J := by
    unfold G2Num.Link.besselDatum
    exact ite_eq_left rfl
  rw [hdat] at hb
  rw [pairsSI_get d hidx]
  exact mem_pair_of hb.1 hb.2

/-- the endpoints of a model-3 interval: J0 - h > 0 and J0 + h > 0 at scale 2^Q -/
theorem endpoints_pos {iv : IvData} (he : iv.j0Exp ≤ Q) (hhe : iv.hExp ≤ Q) (hpos : 0 < J0Q iv - hQ iv) :
    0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv ∧ 0 < G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hq : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
  push_cast at hq
  rw [hcl, hch] at hq
  have hJl : 0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by nlinarith
  have hh0 : (0 : ℝ) ≤ G2Num.Link5c.hF iv := by unfold G2Num.Link5c.hF; positivity
  exact ⟨hJl, by linarith⟩

theorem ks3_holds : stmt_ks3 := by
  intro iv cf hH l hl
  obtain ⟨hmod, ⟨⟨_, _, _, hsz⟩, _, hhi, _⟩, _, _, _, hcf⟩ := hH
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  rw [ite_eq_left hmod] at hsz
  obtain ⟨_, hszi, _⟩ := hsz
  have hks : (ksOf iv cf)[l]! = (pairsSI iv.iHi)[l]! := by
    unfold ksOf
    have h1 : l < (Array.range (cf.AEX + 1)).size := by simp; omega
    rw [getElem!_amap _ _ h1]
    have h2 : (Array.range (cf.AEX + 1))[l]! = l := by
      have h3 : l < cf.AEX + 1 := by omega
      simp [h3]
    rw [h2]
    have h4 : (iv.model == 3) = true := by rw [hmod]; rfl
    rw [h4]
    rfl
  rw [hks]
  rw [hmod] at hhi
  exact mem_k3_of_pair l hhi (by omega)

theorem bessel_k3_holds : stmt_bessel_k3 := by
  intro iv cf hH l hl J hJ
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, hlo, hhi, _⟩, _, _, hpos, hcf⟩ := hH
  have hAE : cf.AE = iv.L + 59 := by unfold Cfg.AE; omega
  rw [ite_eq_left hmod] at hsz
  obtain ⟨hszl, hszi, _⟩ := hsz
  rw [hmod] at hlo hhi
  have hk : (BIof iv cf).k[l]! = btK iv.model (J0Q iv - hQ iv) (J0Q iv + hQ iv) (pairsSI iv.iLo) (pairsSI iv.iHi) l := by
    unfold BIof
    rw [besselTab_k]
    exact getElem!_map_range' _ (by omega)
  rw [hk]
  have hm3 : (iv.model == 3) = true := by rw [hmod]; rfl
  simp only [btK, hm3, ↓reduceIte]
  have hJl := (endpoints_pos he hhe hpos).1
  exact mem_hull_between (mem_k3_of_pair l hlo (by omega)) (mem_k3_of_pair l hhi (by omega))
    (kConc_mono (by norm_num) l hJl.le hJ.1) (kConc_mono (by norm_num) l (le_trans hJl.le hJ.1) hJ.2)

end G2Num.L5
